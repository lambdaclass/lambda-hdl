#!/usr/bin/env bash
# Fail-closed gate-level LEC: RTL (Lean-generated SV) === sky130_fd_sc_hd gate netlist.
#
# usage: lec.sh <rtl.sv> <netlist.v> <top> <liberty> <label>
#
# Cell semantics come from the sky130_fd_sc_hd Liberty `function` / `ff` groups (`read_liberty`
# without -lib turns every cell into a functional model; Yosys cannot parse the UDP-based sky130
# Verilog models, which are exercised separately by the gate-level cocotb simulation).
#   1. UNBOUNDED: equiv_make + equiv_simple + equiv_induct, `equiv_status -assert` (every
#      name-matched output / register pair proved equal for all time by temporal induction).
#      The RTL side first gets `opt_dff -sat` (SAT-proved constant flip-flops, e.g. the UART
#      stop bit shift_r[9] that is 1 in every reachable state): synthesis removes those flops,
#      and without the same reset-reachability fact a 1-step induction cannot close.
#   2. BOUNDED:   pure I/O miter, 24-cycle SAT from reset (rst_n low in cycle 1)
#   3. NON-VACUITY: a 1-bit RTL mutant (uio_oe[0] forced high) MUST be rejected by the miter
set -euo pipefail

RTL="$1"; NET="$2"; TOP="$3"; LIB="$4"; LABEL="$5"
OUT="$(dirname "$NET")"
LOG="$OUT/lec_${LABEL}"

load_gold() { # $1 = rtl file
  echo "read_verilog -sv $1; hierarchy -check -top $TOP; proc; flatten; memory_map; opt_clean; opt_dff -sat; opt_clean; splitnets; rename $TOP gold; design -stash gold;"
}
# Physical-only cells (well taps / fillers) have no Liberty entry: stub them as PORT-LESS empty
# modules, so any instance that connects a pin to one fails `hierarchy -check` (fail-closed).
STUBS="$OUT/lec_physical_stubs.v"
: > "$STUBS"
for c in tapvpwrvgnd_1 fill_1 fill_2 fill_4 fill_8; do
  echo "module sky130_fd_sc_hd__$c (); endmodule" >> "$STUBS"
done
load_gate() {
  echo "read_liberty -ignore_miss_func $LIB; read_verilog $STUBS; read_verilog $NET; hierarchy -check -top $TOP; flatten; proc; opt_clean; splitnets; rename $TOP gate; design -stash gate;"
}
COPY="design -copy-from gold -as gold gold; design -copy-from gate -as gate gate;"
MITER="miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter; hierarchy -top miter; sat -verify -prove-asserts -set-init-zero -seq 24 -set-at 1 in_rst_n 0 -prove-skip 1 -show-inputs -show-outputs miter"

# 1. Unbounded equivalence by temporal induction
yosys -q -l "${LOG}_induct.log" -p "$(load_gold "$RTL") $(load_gate) $COPY
  equiv_make gold gate equiv; hierarchy -top equiv; async2sync;
  equiv_simple -seq 5; equiv_induct -seq 5; equiv_status -assert" > /dev/null
summary="$(grep -E "Of those cells [0-9]+ are proven and 0 are unproven" "${LOG}_induct.log" | tail -1 | sed 's/^ *//')"
if [ -z "$summary" ]; then
  echo "[LEC FAIL] $LABEL: equiv_status did not report a complete proof (see ${LOG}_induct.log)" >&2
  exit 1
fi
echo "  [GATE-LEC PASS] $LABEL unbounded equiv_induct: $summary"

# 2. Bounded pure I/O miter from reset
yosys -q -l "${LOG}_miter.log" -p "$(load_gold "$RTL") $(load_gate) $COPY $MITER" > /dev/null
grep -q "SAT temporal induction proof finished\|SAT proof finished - no model found: SUCCESS" "${LOG}_miter.log" || {
  echo "[LEC FAIL] $LABEL: bounded miter did not finish with SUCCESS (see ${LOG}_miter.log)" >&2
  exit 1
}
echo "  [GATE-LEC PASS] $LABEL bounded 24-cycle I/O miter from reset: SUCCESS"

# 3. Non-vacuity: mutated RTL must be REJECTED
MUT="$OUT/${TOP}_mutant_${LABEL}.sv"
sed "s/assign uio_oe = 8'd0;/assign uio_oe = 8'd1;/" "$RTL" > "$MUT"
if cmp -s "$RTL" "$MUT"; then
  echo "[LEC FAIL] $LABEL: mutant injection did not change the RTL" >&2
  exit 1
fi
set +e
yosys -q -l "${LOG}_mutant.log" -p "$(load_gold "$MUT") $(load_gate) $COPY $MITER" > /dev/null 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ] || ! grep -q "Called with -verify and proof did fail" "${LOG}_mutant.log"; then
  echo "[LEC FAIL] $LABEL: 1-bit mutant was NOT rejected (rc=$rc) - LEC is vacuous!" >&2
  exit 1
fi
echo "  [GATE-LEC NEG PASS] $LABEL: 1-bit RTL mutant rejected by the miter"
