#!/usr/bin/env bash
# `make asic`: open-source sky130 (sky130_fd_sc_hd) ASIC hardening of the Tiny Tapeout top.
#
#   1. pinned PDK (open_pdks 8afc8346, sha256-verified) + pinned tt-support-tools
#   2. official tt-support-tools info.yaml / docs checker
#   3. Yosys synthesis to sky130_fd_sc_hd (tt_025C_1v80 Liberty) + area / cell report
#   4. gate-level LEC: Lean-generated RTL === synthesized netlist (unbounded equiv_induct +
#      bounded miter + non-vacuity mutant)
#   5. LibreLane 3 classic flow with the Tiny Tapeout 1x1 config + DEF template:
#      floorplan / PDN / place / CTS / route / STA (all corners) / Magic DRC / Netgen LVS / GDS
#   6. fail-closed sign-off on LibreLane metrics (DRC, LVS, setup, hold) + Fmax report
#   7. gate-level LEC: RTL === post-route LibreLane netlist
#   8. gate-level cocotb test on the post-route powered netlist with the sky130 Verilog cell
#      models (the Tiny Tapeout `gl_test`), lock-step against the Lean golden trace
#
# Run inside `nix develop .#asic`. Set ASIC_SKIP_PNR=1 to stop after step 4 (no LibreLane).
# Everything is fail-closed (set -euo pipefail, every check exits nonzero on failure).
set -euo pipefail

TOP=tt_um_lambdahdl_uart_fifo
OUT=build/asic
ROOT="$(pwd)"
export PDK_ROOT="${PDK_ROOT:-$ROOT/.pdk}"
export TT_TOOLS_DIR="${TT_TOOLS_DIR:-$ROOT/.pdk/tt-support-tools}"
PDK=sky130A
SCL=sky130_fd_sc_hd
LIB="$PDK_ROOT/$PDK/libs.ref/$SCL/lib/${SCL}__tt_025C_1v80.lib"
RTL=tt/src/$TOP.sv
CLOCK_PERIOD="$(python3 -I -c "import json,sys; print(json.load(open(sys.argv[1]))['CLOCK_PERIOD'])" tt/src/config.json)"

tools="yosys python3 iverilog curl zstd"
[ "${ASIC_SKIP_PNR:-0}" = "1" ] || tools="$tools librelane openroad magic netgen klayout"
for tool in $tools; do
  command -v "$tool" >/dev/null || { echo "[ASIC FAIL] '$tool' not found (run inside 'nix develop .#asic')" >&2; exit 1; }
done
[ -s "$RTL" ] || { echo "[ASIC FAIL] $RTL missing (run 'make tt')" >&2; exit 1; }
rm -rf "$OUT"
mkdir -p "$OUT"

echo "=== [ASIC 1/8] Pinned sky130 PDK + tt-support-tools ==="
./scripts/asic/fetch_pdk.sh
./scripts/asic/fetch_tt_tools.sh

echo "=== [ASIC 2/8] Official tt-support-tools project checks ==="
(cd "$TT_TOOLS_DIR" && python3 -c \
  "import sys; sys.path.insert(0, '.'); from project_checks import check_project_docs; check_project_docs(sys.argv[1], 'sky130A')" \
  "$ROOT/tt")

echo "=== [ASIC 3/8] Yosys synthesis -> $SCL (tt_025C_1v80) ==="
DONT_USE="-dont_use ${SCL}__lpflow_* -dont_use ${SCL}__probe_* -dont_use ${SCL}__clkdlybuf*"
yosys -q -l "$OUT/synth.log" -p "
  read_liberty -lib $LIB;
  read_verilog -sv $RTL;
  hierarchy -check -top $TOP;
  synth -flatten -top $TOP;
  dfflibmap $DONT_USE -liberty $LIB;
  abc -D $(python3 -I -c "print(int(float('$CLOCK_PERIOD') * 1000))") $DONT_USE -liberty $LIB;
  setundef -zero; opt_clean;
  hilomap -singleton -hicell ${SCL}__conb_1 HI -locell ${SCL}__conb_1 LO;
  insbuf -buf ${SCL}__buf_2 A X;
  check -assert;
  tee -q -o $OUT/synth_stat.rpt stat -liberty $LIB;
  write_verilog -noattr -noexpr -nohex -nodec $OUT/${TOP}_synth.v" > /dev/null
cells="$(grep -E '^ +[0-9]+ +[0-9.E+]+ +cells$' "$OUT/synth_stat.rpt" | awk '{print $1}')"
area="$(grep -E 'Chip area for module' "$OUT/synth_stat.rpt" | awk '{print $NF}')"
seq="$(grep -E 'used for sequential elements' "$OUT/synth_stat.rpt" | sed 's/^ *//')"
flops="$(grep -E '__(dfxtp|edfxtp|dfrtp|dfstp|dfbbp|sdf)' "$OUT/synth_stat.rpt" | awk '{s += $1} END {print s + 0}')"
if [ -z "$cells" ] || [ -z "$area" ]; then
  echo "[ASIC FAIL] could not parse $OUT/synth_stat.rpt" >&2
  exit 1
fi
echo "  [SYNTH] $cells cells, $flops flip-flops, area $area um^2 ($seq)"
echo "  [SYNTH] 1x1 tile = 161.00 x 111.52 um = 17954.7 um^2 -> $(python3 -I -c "print(round(100 * $area / 17954.7, 1))") % of the tile"

echo "=== [ASIC 4/8] Gate-level LEC: RTL === Yosys sky130 netlist ==="
./scripts/asic/lec.sh "$RTL" "$OUT/${TOP}_synth.v" "$TOP" "$LIB" synth

if [ "${ASIC_SKIP_PNR:-0}" = "1" ]; then
  echo "=== ASIC PASS (synthesis + LEC only; ASIC_SKIP_PNR=1) ==="
  exit 0
fi

echo "=== [ASIC 5/8] LibreLane 3 ($(librelane --version 2>/dev/null | head -1)) with the Tiny Tapeout 1x1 config ==="
PROJ="$OUT/tt_project"
mkdir -p "$PROJ"
cp -r tt/info.yaml tt/src tt/docs "$PROJ/"
ln -s "$TT_TOOLS_DIR" "$PROJ/tt"
python3 -I scripts/asic/tt_librelane_config.py "$PROJ"
# nixpkgs' OpenROAD 26Q3 does not flush `-metrics` in `-python` mode; see openroad_metrics_shim.py
export _LLN_OVERRIDE_OPENROAD="$ROOT/scripts/asic/openroad_shim.sh"
if ! librelane --manual-pdk --pdk-root "$PDK_ROOT" --pdk "$PDK" --scl "$SCL" \
      --run-tag lambdahdl --overwrite --hide-progress-bar \
      "$PROJ/src/config_merged.json" > "$OUT/librelane.log" 2>&1; then
  tail -60 "$OUT/librelane.log"
  echo "[ASIC FAIL] LibreLane flow failed (full log: $OUT/librelane.log)" >&2
  exit 1
fi
RUN="$PROJ/src/runs/lambdahdl"
{ grep -E "Flow complete|WARNING" "$OUT/librelane.log" || true; } | tail -15 | sed "s/^/  /"

echo "=== [ASIC 6/8] Sign-off: DRC / LVS / STA (all corners) ==="
python3 -I scripts/asic/check_metrics.py "$RUN" "$TOP" "$CLOCK_PERIOD" "$OUT/signoff.rpt"

echo "=== [ASIC 7/8] Gate-level LEC: RTL === post-route LibreLane netlist ==="
./scripts/asic/lec.sh "$RTL" "$RUN/final/nl/$TOP.nl.v" "$TOP" "$LIB" postroute

echo "=== [ASIC 8/8] Gate-level cocotb (post-route powered netlist + sky130 Verilog models) ==="
cp "$RUN/final/pnl/$TOP.pnl.v" tt/test/gate_level_netlist.v
(
  cd tt/test
  rm -rf sim_build/gl results.xml
  make -s GATES=yes SIM=icarus PDK_ROOT="$PDK_ROOT"
  cp results.xml "$ROOT/$OUT/postroute-cocotb.xml"
  python3 -I -m cocotb_tools.check_results results.xml
  python3 -I -c "
import sys, xml.etree.ElementTree as ET
cases = ET.parse('results.xml').getroot().findall('.//testcase')
bad = [c for c in cases if c.find('failure') is not None or c.find('error') is not None or c.find('skipped') is not None]
if not cases or bad:
    sys.exit(f'[ASIC FAIL] GL cocotb: {len(cases)} test(s), {len(bad)} failed/skipped')
print(f'  [GL-SIM PASS] {len(cases)} gate-level test(s) passed on the post-route netlist')
"
)
cp "$RUN/final/gds/$TOP.gds" "$OUT/$TOP.gds"
echo "=== ASIC PASS: $OUT/$TOP.gds (DRC/LVS clean, timing met, RTL === gates proved) ==="
cat "$OUT/signoff.rpt"
