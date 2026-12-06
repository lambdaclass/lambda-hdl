"""Build an offline inspector for the fixed Nangate45 exploration flow."""
import html
import json
import math
import re
import shutil
from pathlib import Path


def def_view(path):
    # OpenROAD's detailed DEF writer starts each path with explicit coordinates.
    # Draw wire centerlines and via centers. The DEF remains the full layout artifact.
    text = path.read_text()
    units = int(re.search(r"UNITS DISTANCE MICRONS (\d+)", text)[1])
    die = list(map(int, re.search(r"DIEAREA \( (-?\d+) (-?\d+) \) \( (-?\d+) (-?\d+) \)", text).groups()))
    pins = []
    pin_section = re.search(r"^PINS \d+ ;(.*?)^END PINS", text, re.M | re.S)
    if pin_section:
        for name, x, y in re.findall(r"^\s*- (\S+) [^;]+?\+ (?:FIXED|PLACED) \( (-?\d+) (-?\d+) \)", pin_section[1], re.M):
            pins.append([name, int(x), int(y)])
    wires = []
    vias = []
    net = ""
    section = re.search(r"^NETS \d+ ;(.*?)^END NETS", text, re.M | re.S)
    for line in section[1].splitlines() if section else []:
        line = line.strip()
        if line.startswith("- "):
            net = line.split()[1]
        route = re.match(r"(?:\+ ROUTED|NEW) (\w+) (.*)", line)
        if not route:
            continue
        points = []
        for x, y in re.findall(r"\( (\*|-?\d+) (\*|-?\d+)(?: -?\d+)? \)", route[2]):
            points.append([points[-1][0] if x == "*" else int(x),
                           points[-1][1] if y == "*" else int(y)])
        if len(points) > 1:
            wires.append([net, route[1], points])
        if points and re.search(r"\) (?!MASK\b)[A-Za-z_]\w*", route[2]):
            vias.append([net, route[1], points[-1]])
    length = sum(math.dist(a, b) for _, _, points in wires for a, b in zip(points, points[1:]))
    return {"units": units, "die": die, "pins": pins, "wires": wires, "vias": vias,
            "wire_um": round(length / units, 2)}


def route_view(folder):
    cells = []
    for line in (folder / "layout-cells.tsv").read_text().splitlines():
        name, master, *box = line.split("\t")
        cells.append([name, master, *map(int, box)])
    return {**def_view(folder / "routed.def"), "cells": cells}


def write_page(output, rows, frontier, study_report):
    source = Path(__file__).parent
    report = json.loads((output.parent / study_report).read_text())
    results = []
    artifacts = []
    for folder in dict.fromkeys(row["folder"] for row in rows):
        group = [row for row in rows if row["folder"] == folder]
        row = group[0]
        directory = output / folder
        settings = next((r["settings"] for r in group if r["settings"]), {})
        check = json.loads((directory / "timing.json").read_text())["checks"][0]
        drc = re.findall(r"\[INFO DRT-0199\]\s+Number of violations = (\d+)\.", (directory / "openroad.log").read_text())
        result = {**row, "aliases": [r["name"] for r in group], "settings": settings,
                  "frontier": any(r["name"] in frontier for r in group),
                  "geometry": route_view(directory), "path_nets": sorted({p["net"] for p in check["source_path"] if p.get("net")}),
                  "routing_drc": int(drc[-1]) if drc else None, "start": check["startpoint"], "end": check["endpoint"],
                  "path": [[p["pin"], p["arrival"] * 1e12] for p in check["source_path"]]}
        results.append(result)
        links = [("Lean study", "../" + str(Path(row["rtl"]).with_name("Experiment.lean"))),
                 ("Input RTL", "../" + row["rtl"]), ("Mapped netlist", folder + "/mapped.v"),
                 ("Routed DEF", folder + "/routed.def"), ("SPEF", folder + "/routed.spef"),
                 ("Timing path", folder + "/timing.json"), ("OpenROAD log", folder + "/openroad.log")]
        if (directory / "layout.png").is_file():
            links.append(("OpenROAD image", folder + "/layout.png"))
        anchors = ''.join(f'<a href="{html.escape(url, quote=True)}">{title}</a>' for title, url in links)
        artifacts.append(f'<template id="art-{folder}">{anchors}</template>')
    metadata = json.loads((output / "report.json").read_text())
    payload = {"platform": metadata.get("platform", "Unrecorded target"), "results": results, "description": report.get("description", ""),
               "rejected": [a for a in report.get("attempts", []) if a["status"] == "rejected"]}
    evidence = output.parent / "proposals.json"
    evidence_link = ""
    if evidence.is_file():
        evidence_link = '<a href="../proposals.json">Proposal evidence ↗</a>'
        proposals = json.loads(evidence.read_text())
        if isinstance(proposals, dict) and proposals.get("kind") == "routing4":
            payload["routing"] = proposals
    for ext in ("css", "js"):
        shutil.copyfile(source / ("workbench." + ext), output / ("workbench." + ext))
    page = (source / "workbench.html").read_text().replace("@@STUDY@@", study_report)
    page = page.replace("@@EVIDENCE@@", evidence_link)
    page = page.replace("@@ARTIFACTS@@", "".join(artifacts))
    page = page.replace("@@DATA@@", json.dumps(payload, separators=(",", ":")).replace("<", "\\u003c"))
    (output / "index.html").write_text(page)
