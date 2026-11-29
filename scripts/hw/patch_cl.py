#!/usr/bin/env python3
"""Wire lhw_harness into an aws-fpga CL created from CL_TEMPLATE (create_new_cl.py).

usage: patch_cl.py CL_DIR HARNESS_SV
Replaces the template's tied-off OCL block with an lhw_harness instance (once), copies the harness
into design/, and (re)writes multicycle timing constraints. The designs under test only update when
the one-cycle clock enable `step` is high, and the host never issues a STEP, an input write and an
output read closer than a PCIe round trip (hundreds of clk_main_a0 cycles). So paths from the input
registers, between design flops, and into the read-data register have at least 8 cycles (the
read channel waits 9 cycles after latching the address before it loads rdata). The
`step` -> clock-enable paths are NOT relaxed: they must meet a single cycle.
"""

import re
import shutil
import sys
from pathlib import Path

cl = Path(sys.argv[1])
name = cl.name
sv = cl / "design" / f"{name}.sv"
s = sv.read_text()
pat = re.compile(r"  // Cause Protocol Violations\n  always_comb begin\n    cl_ocl_bresp.*?cl_ocl_rdata   = 'b0;\n  end\n", re.S)
if "lhw_harness u_lhw" in s:
    pass
elif not pat.search(s):
    raise SystemExit("OCL tie-off block not found in " + str(sv))
s = s if "lhw_harness u_lhw" in s else pat.sub("""  lhw_harness u_lhw (
    .clk(clk_main_a0), .rst_n(rst_main_n),
    .awaddr(ocl_cl_awaddr), .awvalid(ocl_cl_awvalid), .awready(cl_ocl_awready),
    .wdata(ocl_cl_wdata),   .wvalid(ocl_cl_wvalid),   .wready(cl_ocl_wready),
    .bresp(cl_ocl_bresp),   .bvalid(cl_ocl_bvalid),   .bready(ocl_cl_bready),
    .araddr(ocl_cl_araddr), .arvalid(ocl_cl_arvalid), .arready(cl_ocl_arready),
    .rdata(cl_ocl_rdata),   .rresp(cl_ocl_rresp),     .rvalid(cl_ocl_rvalid), .rready(ocl_cl_rready));
""", s, count=1)
sv.write_text(s)
shutil.copy(sys.argv[2], cl / "design" / "lhw_harness.sv")
xdc = cl / "build" / "constraints" / "cl_timing_user.xdc"
MARK = "# lambda-hdl harness"
base = xdc.read_text().split(MARK)[0].rstrip("\n") + "\n"
xdc.write_text(base + f"""
{MARK}: designs under test advance only when `step` is high (see scripts/hw/patch_cl.py). XDC has no `concat`: one constraint per from/to pair.
set lhw_dut [get_cells -hier -filter {{NAME =~ *u_lhw/u_dut* && IS_SEQUENTIAL}}]
set lhw_in  [get_cells -hier -filter {{NAME =~ *u_lhw/in*_reg* && IS_SEQUENTIAL}}]
set lhw_rd  [get_cells -hier -filter {{NAME =~ *u_lhw/rdata_reg* && IS_SEQUENTIAL}}]
set_multicycle_path -setup 8 -from $lhw_in  -to $lhw_dut
set_multicycle_path -hold  7 -from $lhw_in  -to $lhw_dut
set_multicycle_path -setup 8 -from $lhw_dut -to $lhw_dut
set_multicycle_path -hold  7 -from $lhw_dut -to $lhw_dut
set_multicycle_path -setup 8 -from $lhw_dut -to $lhw_rd
set_multicycle_path -hold  7 -from $lhw_dut -to $lhw_rd
set_multicycle_path -setup 8 -from $lhw_in  -to $lhw_rd
set_multicycle_path -hold  7 -from $lhw_in  -to $lhw_rd
set lhw_ra  [get_cells -hier -filter {{NAME =~ *u_lhw/araddr_q_reg* && IS_SEQUENTIAL}}]
set_multicycle_path -setup 8 -from $lhw_ra  -to $lhw_rd
set_multicycle_path -hold  7 -from $lhw_ra  -to $lhw_rd
set lhw_wr  [get_cells -hier -filter {{(NAME =~ *u_lhw/aw_a_reg* || NAME =~ *u_lhw/w_d_reg* || NAME =~ *u_lhw/wr_en_reg*) && IS_SEQUENTIAL}}]
set_multicycle_path -setup 8 -from $lhw_wr  -to $lhw_in
set_multicycle_path -hold  7 -from $lhw_wr  -to $lhw_in
""")
print(f"[patch_cl] wired lhw_harness into {sv}, constraints in {xdc}")
