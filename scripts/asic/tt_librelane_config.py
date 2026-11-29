#!/usr/bin/env python3
"""Write the LibreLane config a Tiny Tapeout GDS run would use for this project.

Reproduces tt-support-tools `tt_tool.py --create-user-config` (librelane_utils.librelane_user_config
for sky130A) + `create_merged_config`: src/config.json (the official template config) overridden by
DESIGN_NAME / VERILOG_FILES / DIE_AREA / FP_DEF_TEMPLATE / VDD_PIN / GND_PIN / RT_MAX_LAYER.

Usage: tt_librelane_config.py <project-dir>
  <project-dir> must contain info.yaml, src/config.json, src/<sources> and a `tt` entry pointing
  at tt-support-tools (exactly the layout the GDS action creates). Writes
  <project-dir>/src/user_config.json and <project-dir>/src/config_merged.json.
"""

import json
import os
import sys

import yaml

# tt-support-tools tech/sky130A/tile_sizes.yaml
TILE_SIZES = {
    "1x1": "0 0 161.00 111.52",
    "1x2": "0 0 161.00 225.76",
    "2x2": "0 0 334.88 225.76",
    "3x2": "0 0 508.76 225.76",
    "4x2": "0 0 682.64 225.76",
    "6x2": "0 0 1030.40 225.76",
    "8x2": "0 0 1378.16 225.76",
}


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    proj = sys.argv[1]
    with open(os.path.join(proj, "info.yaml")) as fh:
        info = yaml.safe_load(fh)["project"]
    tiles = info["tiles"]
    def_file = os.path.join(proj, "tt", "tech", "sky130A", "def", f"tt_block_{tiles}_pg.def")
    if not os.path.isfile(def_file):
        sys.exit(f"[CONFIG FAIL] missing Tiny Tapeout DEF template {def_file}")
    user = {
        "DESIGN_NAME": info["top_module"],
        "VERILOG_FILES": [f"dir::{s}" for s in info["source_files"]],
        "DIE_AREA": TILE_SIZES[tiles],
        "FP_DEF_TEMPLATE": f"dir::../tt/tech/sky130A/def/tt_block_{tiles}_pg.def",
        "VDD_PIN": "VPWR",
        "GND_PIN": "VGND",
        "RT_MAX_LAYER": "met4",
    }
    # object_pairs_hook keeps the template's repeated "//" comment keys from clobbering anything
    with open(os.path.join(proj, "src", "config.json")) as fh:
        base = dict(
            (k, v) for k, v in json.load(fh, object_pairs_hook=lambda kv: kv) if k != "//"
        )
    merged = dict(base)
    merged.update(user)
    with open(os.path.join(proj, "src", "user_config.json"), "w") as fh:
        json.dump(user, fh, indent=2)
        fh.write("\n")
    with open(os.path.join(proj, "src", "config_merged.json"), "w") as fh:
        json.dump(merged, fh, indent=2)
        fh.write("\n")
    print(f"[CONFIG] {proj}/src/config_merged.json: {info['top_module']} {tiles} "
          f"DIE_AREA={user['DIE_AREA']} CLOCK_PERIOD={merged.get('CLOCK_PERIOD')} ns")


if __name__ == "__main__":
    main()
