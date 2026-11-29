#!/usr/bin/env bash
# Fetch TinyTapeout/tt-support-tools at a PINNED commit (verified by its git commit hash).
# Used for the official 1x1 tile DEF template (tech/sky130A/def/tt_block_1x1_pg.def, pin
# placement + power grid) that the Tiny Tapeout GDS action feeds LibreLane, and for the
# official info.yaml / docs/info.md checker (project_checks.py).
set -euo pipefail

TT_TOOLS_DIR="${TT_TOOLS_DIR:-$(pwd)/.pdk/tt-support-tools}"
TT_TOOLS_REV="af6a60182a3a9a5ded44037302ceb39101a1a0b7"
TT_TOOLS_URL="https://github.com/TinyTapeout/tt-support-tools.git"

if [ -d "$TT_TOOLS_DIR/.git" ] && [ "$(git -C "$TT_TOOLS_DIR" rev-parse HEAD 2>/dev/null)" = "$TT_TOOLS_REV" ]; then
  echo "[TT-TOOLS] tt-support-tools ${TT_TOOLS_REV:0:12} already present in $TT_TOOLS_DIR"
  exit 0
fi

rm -rf "$TT_TOOLS_DIR"
mkdir -p "$TT_TOOLS_DIR"
git -C "$TT_TOOLS_DIR" init -q
git -C "$TT_TOOLS_DIR" remote add origin "$TT_TOOLS_URL"
if ! git -C "$TT_TOOLS_DIR" fetch -q --depth 1 origin "$TT_TOOLS_REV"; then
  echo "[TT-TOOLS FAIL] could not fetch $TT_TOOLS_URL @ $TT_TOOLS_REV" >&2
  exit 1
fi
git -C "$TT_TOOLS_DIR" -c advice.detachedHead=false checkout -q FETCH_HEAD
got="$(git -C "$TT_TOOLS_DIR" rev-parse HEAD)"
if [ "$got" != "$TT_TOOLS_REV" ]; then
  echo "[TT-TOOLS FAIL] checked out $got, expected $TT_TOOLS_REV" >&2
  exit 1
fi
test -f "$TT_TOOLS_DIR/tech/sky130A/def/tt_block_1x1_pg.def"
echo "[TT-TOOLS PASS] tt-support-tools ${TT_TOOLS_REV:0:12} in $TT_TOOLS_DIR"
