# Running difftest cases on an FPGA (AWS F2)

These scripts run the `make difftest` designs on real hardware and compare every cycle with the
Lean `stepModule` trace, the same reference the other backends are checked against.

- `f2_harness.py` wraps every single-clock difftest case in one SystemVerilog harness with an
  AXI4-Lite register interface (the F2 shell's OCL port). Each case gets an input register bank and
  an output read-back bank. The designs run on the shell clock but only advance when a one-cycle
  clock enable is high; the generator threads `lhw_ce` through every module and submodule.
- `f2_replay.py script` turns the Lean traces into a flat command list (writes, expected reads with
  masks, and STEPs). `f2_replay.py run` executes it on the FPGA through the PCIe BAR.
- `sim/hw/tb_f2_harness.cpp` executes the same command list against a Verilator model of the harness.
  `make hwtest-sim` runs it, plus a mutant with the clock enable stuck high that must fail.
- `patch_cl.py` wires the harness into an aws-fpga custom-logic project made from `CL_TEMPLATE` and
  writes the multicycle constraints the harness relies on.

## Building and running on F2

On the FPGA Developer AMI (Vivado 2025.2, aws-fpga v2.4.0 or later):

```bash
make difftest
python3 scripts/hw/f2_harness.py gen/hw $(python3 scripts/hw/f2_harness.py --list-cases gen/difftest)
python3 scripts/hw/f2_replay.py script gen/hw/cases.json gen/hw/cmds.txt
# in aws-fpga: source hdk_setup.sh; cd hdk/cl/examples; ./create_new_cl.py --new_cl_name cl_lambdahdl
python3 scripts/hw/patch_cl.py <aws-fpga>/hdk/cl/examples/cl_lambdahdl gen/hw/lhw_harness.sv
cd <aws-fpga>/hdk/cl/examples/cl_lambdahdl/build/scripts
python3 aws_build_dcp_from_cl.py -c cl_lambdahdl --no-encrypt   # must finish without timing failure
# upload build/checkpoints/<tag>.Developer_CL.tar to S3, then:
aws ec2 create-fpga-image --input-storage-location Bucket=...,Key=... --logs-storage-location Bucket=...,Key=...
sudo fpga-load-local-image -S 0 -I <agfi-id>
sudo python3 scripts/hw/f2_replay.py run gen/hw/cases.json gen/hw/cmds.txt --pci <app PF DBDF>
```

AWS credentials come from your environment; nothing in this repository stores them.

## Why the build needs `--no-encrypt` and multicycle constraints

The F2 shell clock is fixed at 250 MHz, and some random difftest designs have long multiplier chains.
The designs only advance on a host STEP, and the host never issues a STEP, an input write and an
output read closer than a PCIe round trip, so those paths are constrained as 8-cycle paths. The
default encrypted flow hides the design cells from `get_cells`, so the constraints would not apply.
The input banks have no reset (their power-up value holds every design in reset), and both AXI read
and write hold their address and data for 9 cycles, for the same timing reason.
