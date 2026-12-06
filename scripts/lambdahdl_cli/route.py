"""Detailed route and extracted timing for a small combinational Nangate45 study."""
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import time

from .explore import digest, pareto
from .workbench import write_page


ASSETS = ("lib/NangateOpenCellLibrary_typical.lib", "lef/NangateOpenCellLibrary.tech.lef",
          "lef/NangateOpenCellLibrary.macro.mod.lef", "make_tracks.tcl", "rcx_patterns.rules")


def platform_liberty(platform, liberty):
    for asset in ASSETS:
        if not (platform / asset).is_file():
            raise ValueError(f"missing Nangate45 asset: {platform / asset}")
    lib = platform / ASSETS[0]
    if liberty and digest(liberty) != digest(lib):
        raise ValueError("routing requires the same Nangate45 typical Liberty for synthesis and STA")
    if not shutil.which("openroad"):
        raise ValueError("OpenROAD is required for routing (use the asic Nix shell)")
    return lib


def route_finalists(work, study, platform, *, route_all=False):
    output = work / "route"
    output.mkdir()
    script = output / "route.tcl"
    shutil.copyfile(Path(__file__).with_name("route.tcl"), script)
    # Search trials can reuse a measurement. Only original synthesis directories have a netlist.
    netlists = {}
    for path in sorted(work.glob("mapped-*.v")) + sorted(work.glob("trial-*/mapped-*.v")):
        index = path.stem.split("-")[1]
        netlists[digest(path.with_name(f"{index}.sv"))] = path
    measured = {}
    settings = {a["name"]: a["settings"] for a in study.get("attempts", []) if a.get("name")}
    rows = []
    for candidate in study["candidates"]:
        name = candidate["name"]
        if not route_all and name != "reference" and name not in study["pareto"]:
            continue
        fingerprint = candidate["rtl_sha256"]
        if fingerprint not in measured:
            directory = output / str(len(measured))
            directory.mkdir()
            netlist = netlists[fingerprint]
            shutil.copyfile(netlist, directory / "mapped.v")
            started = time.monotonic()
            with (directory / "openroad.log").open("w") as log:
                proc = subprocess.run(["openroad", "-exit", "-no_init", "-threads", "1", "../route.tcl"],
                                      cwd=directory, stdout=log, stderr=subprocess.STDOUT,
                                      env={**os.environ, "QT_QPA_PLATFORM": "offscreen", "ROUTE_PLATFORM": str(platform.resolve())})
            if proc.returncode:
                raise RuntimeError(f"OpenROAD failed; see {directory / 'openroad.log'}")
            # OpenROAD emits independent place_pin commands in database order.
            pins = directory / "pins.tcl"
            placements = pins.read_text().splitlines()
            if not placements or not all(line.startswith("place_pin ") for line in placements):
                raise ValueError(f"unexpected pin-placement manifest in {directory}")
            pins.write_text("\n".join(sorted(placements)) + "\n")
            if measured and digest(directory / "pins.tcl") != digest(output / "0/pins.tcl"):
                raise ValueError(f"physical pin positions differ in {directory}")
            timing = json.loads((directory / "timing.json").read_text())["checks"]
            if not timing:
                raise ValueError(f"no input-to-output timing path in {directory}")
            delay = timing[0]["data_arrival_time"] * 1e12
            if not math.isfinite(delay) or delay < 0:
                raise ValueError(f"invalid extracted delay in {directory}")
            measured[fingerprint] = (directory.name, delay, netlist, time.monotonic() - started)
        folder, delay, netlist, elapsed = measured[fingerprint]
        source = netlist.with_name(netlist.stem.split("-")[1] + ".sv")
        rows.append({"name": name, "folder": folder, "rtl_sha256": fingerprint,
                     "settings": settings.get(name), "rtl": source.relative_to(work).as_posix(),
                     "routing_seconds": round(elapsed, 3), "mapped_sha256": digest(netlist), "pre_route": candidate["cost"],
                     "cost": {"cell_area": candidate["cost"]["cell_area"], "extracted_delay_ps": delay}})
    frontier = pareto(rows)
    report = {"platform": "Nangate45 typical", "openroad": subprocess.check_output(
        ["openroad", "-version"], text=True).strip(), "assets": {a: digest(platform / a) for a in ASSETS},
        "script_sha256": digest(script), "pins_sha256": digest(output / "0/pins.tcl"), "candidates": rows, "pareto": frontier}
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    write_page(output, rows, frontier, "search.json" if "attempts" in study else "report.json")
    print(f"Routed comparison: {output / 'index.html'}", flush=True)
