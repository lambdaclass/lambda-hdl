#!/usr/bin/env python3
"""Fail-closed Tiny Tapeout project tree checker for tt/.

Mirrors the checks of TinyTapeout/tt-support-tools (project_info.py ProjectInfo, project_checks.py
check_info_md, project.py check_sources / find_top_verilog / check_ports) without needing the
full tt-support-tools Python dependency set. Exit code is nonzero on ANY violation.

Usage: tt_check.py <tt-dir>
"""

import json
import os
import re
import subprocess
import sys
import tempfile

import yaml

YAML_VERSION = 6
# tt-support-tools tech/sky130A/tile_sizes.yaml (micro tiles are not supported by this flow)
TILE_SIZES = {
    "1x1": "0 0 161.00 111.52",
    "1x2": "0 0 161.00 225.76",
    "2x2": "0 0 334.88 225.76",
    "3x2": "0 0 508.76 225.76",
    "4x2": "0 0 682.64 225.76",
    "6x2": "0 0 1030.40 225.76",
    "8x2": "0 0 1378.16 225.76",
}
REQUIRED_PORTS = {
    "clk": ("input", 1),
    "ena": ("input", 1),
    "rst_n": ("input", 1),
    "ui_in": ("input", 8),
    "uio_in": ("input", 8),
    "uio_oe": ("output", 8),
    "uio_out": ("output", 8),
    "uo_out": ("output", 8),
}


def check(tt_dir):
    errors = []
    with open(os.path.join(tt_dir, "info.yaml")) as fh:
        data = yaml.safe_load(fh)

    if data.get("yaml_version") != YAML_VERSION:
        errors.append(f"yaml_version must be {YAML_VERSION}, got {data.get('yaml_version')!r}")
    proj = data.get("project")
    if not isinstance(proj, dict):
        return errors + ["missing 'project' section"]
    for key in ("title", "author", "description", "language"):
        if not proj.get(key):
            errors.append(f"project.{key} missing or empty")
    if proj.get("tiles") not in TILE_SIZES:
        errors.append(f"project.tiles {proj.get('tiles')!r} not one of {sorted(TILE_SIZES)}")
    clock_hz = proj.get("clock_hz")
    if not isinstance(clock_hz, int) or clock_hz <= 0:
        errors.append(f"project.clock_hz must be a positive integer, got {clock_hz!r}")
    top = proj.get("top_module", "")
    if not top.startswith("tt_um_"):
        errors.append(f"project.top_module {top!r} must start with 'tt_um_'")
    sources = proj.get("source_files") or []
    if not sources:
        errors.append("project.source_files is empty")

    pinout = data.get("pinout")
    if not isinstance(pinout, dict):
        errors.append("missing 'pinout' section")
    else:
        expected = {f"{n}[{i}]" for n in ("ui", "uo", "uio") for i in range(8)}
        missing = expected - pinout.keys()
        extra = pinout.keys() - expected
        if missing:
            errors.append(f"pinout missing {sorted(missing)}")
        if extra:
            errors.append(f"pinout has invalid keys {sorted(extra)}")
        if not any(pinout.get(k) for k in expected):
            errors.append("pinout section is empty")

    info_md = os.path.join(tt_dir, "docs", "info.md")
    if not os.path.exists(info_md):
        errors.append("missing docs/info.md")
    else:
        with open(info_md) as fh:
            md = fh.read()
        if "# How it works\n\nExplain how your project works" in md:
            errors.append("docs/info.md: 'How it works' still has template text")
        if "# How to test\n\nExplain how to use your project" in md:
            errors.append("docs/info.md: 'How to test' still has template text")
        for heading in ("## How it works", "## How to test"):
            if heading not in md:
                errors.append(f"docs/info.md: missing '{heading}' section")

    src_dir = os.path.join(tt_dir, "src")
    if not os.path.exists(os.path.join(src_dir, "config.json")):
        errors.append("missing src/config.json")
    rgx_mod = re.compile(r"(?:^|[\s])module[\s]{1,}([\w]+)")
    top_files = []
    for src in sources:
        if "*" in src:
            errors.append(f"source_files: wildcard not allowed ({src})")
            continue
        path = os.path.join(src_dir, src)
        if not os.path.exists(path):
            errors.append(f"source file src/{src} does not exist")
            continue
        with open(path) as fh:
            for line in fh:
                for m in rgx_mod.finditer(line):
                    if m.group(1) == top:
                        top_files.append(src)
                    elif not m.group(1).startswith(top):
                        errors.append(
                            f"module {m.group(1)} in src/{src} is not prefixed with {top} "
                            "(module names must be unique across the shuttle)"
                        )
    if len(top_files) != 1:
        errors.append(f"top module {top} must be defined in exactly one source file, found in {top_files}")

    if errors:
        return errors

    # Port check, exactly like tt-support-tools project.py check_ports (yosys write_json)
    with tempfile.TemporaryDirectory() as tmp:
        json_file = os.path.join(tmp, "ports.json")
        srcs = " ".join(os.path.join(src_dir, s) for s in sources)
        cmd = f"read_verilog -lib -sv {srcs}; hierarchy -top {top}; proc; write_json {json_file}"
        p = subprocess.run(["yosys", "-q", "-p", cmd], capture_output=True, text=True)
        if p.returncode != 0:
            return [f"yosys port read failed:\n{p.stdout}\n{p.stderr}"]
        with open(json_file) as fh:
            ports = json.load(fh)["modules"][top]["ports"]
    for name, (direction, width) in REQUIRED_PORTS.items():
        if name not in ports:
            errors.append(f"port {name} missing from {top}")
            continue
        if ports[name]["direction"] != direction:
            errors.append(f"port {name}: direction {ports[name]['direction']}, expected {direction}")
        if len(ports[name]["bits"]) != width:
            errors.append(f"port {name}: width {len(ports[name]['bits'])}, expected {width}")
    extra = set(ports) - set(REQUIRED_PORTS)
    if extra:
        errors.append(f"{top} has unsupported extra ports: {sorted(extra)}")
    return errors


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        sys.exit(2)
    errors = check(sys.argv[1])
    if errors:
        print("[TT CHECK FAIL]")
        for e in errors:
            print(f"  - {e}")
        sys.exit(1)
    print(f"[TT CHECK PASS] {sys.argv[1]}: info.yaml (yaml_version {YAML_VERSION}), docs/info.md, "
          "src/ layout, unique module prefixes and exact Tiny Tapeout port list")


if __name__ == "__main__":
    main()
