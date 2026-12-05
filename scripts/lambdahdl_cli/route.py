"""Detailed route and extracted timing for a small combinational Nangate45 study."""
import html
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import time

from .explore import digest, pareto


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


def route_finalists(work, study, platform):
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
        if name != "reference" and name not in study["pareto"]:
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


def write_page(output, rows, frontier, study_report):
    table = []
    for row in rows:
        folder = row["folder"]
        preview = ""
        if (output / folder / "layout.png").is_file():
            preview = (f'<a href="{folder}/layout.png"><img width="96" height="96" '
                       f'src="{folder}/layout.png" alt="Routed layout"></a>')
        proof = Path(row["rtl"]).with_name("Experiment.lean").as_posix()
        settings = ", ".join((row["settings"] or {}).values())
        table.append(
            f'<tr><td>{preview}</td><th>{html.escape(row["name"])}<small>{html.escape(settings)}</small></th>'
            f'<td>{row["cost"]["cell_area"]:.3f}</td><td>{row["pre_route"]["abc_delay_ps"]:.2f}</td>'
            f'<td>{row["cost"]["extracted_delay_ps"]:.2f}</td>'
            f'<td><a href="../{proof}">Lean study</a> · <a href="../{row["rtl"]}">RTL</a> · <a href="{folder}/mapped.v">Netlist</a> · '
            f'<a href="{folder}/routed.def">DEF</a> · <a href="{folder}/routed.spef">SPEF</a> · '
            f'<a href="{folder}/timing.json">Timing path</a> · <a href="{folder}/openroad.log">Log</a></td></tr>')
    page = """<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1"><title>Routed candidates</title>
<style>body{font:16px Inter,system-ui,sans-serif;margin:clamp(1em,4vw,4em);color:#172b38}
td,th{padding:.65em;text-align:left}table{border-collapse:collapse}tr{border-bottom:1px solid #ccc}
small{display:block;font-weight:normal}main{overflow-x:auto}a{color:#125695}</style>
<h1>Routed candidates</h1><p>Nangate45 typical · OpenROAD detailed routing and extracted timing</p>
<main><table><thead><tr><th>Layout</th><th>Candidate</th><th>Cell area (µm²)</th><th>ABC (ps)</th>
<th>Routed (ps)</th><th>Artifacts</th></tr></thead><tbody>"""
    page += "".join(table) + "</tbody></table></main><p>Pareto frontier: "
    page += html.escape(", ".join(frontier)) + '</p><a href="report.json">Routing metadata</a> · '
    page += f'<a href="../{study_report}">Study results</a></html>'
    (output / "index.html").write_text(page)
