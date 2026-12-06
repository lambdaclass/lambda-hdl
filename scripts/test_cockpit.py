"""Exercise the offline CLI, including partial and failed evidence."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        cmd = [sys.executable, "-m", "lambdahdl_cli.cli", "ui", "--root", tmp, "--no-open"]
        output = root / "build/cockpit/index.html"
        subprocess.run(cmd, check=True)
        assert "Unrecorded" in output.read_text() and ">Passed<" not in output.read_text()
        routed = root / "test.def"
        routed.write_text("UNITS DISTANCE MICRONS 1000 ;\nDIEAREA ( 0 0 ) ( 10000 20000 ) ;\n"
                          "COMPONENTS 1 ;\n - u cell + PLACED ( 1000 2000 ) E ;\nEND COMPONENTS\n")
        lef = root / "test.lef"
        lef.write_text("MACRO cell\n SIZE 1 BY 3 ;\nEND cell\n")
        subprocess.run(cmd + ["--layout-def", str(routed), "--cell-lef", str(lef)], check=True)
        imported = (output.parent / "imported-layout.html").read_text()
        assert '["u","cell",1000,2000,4000,3000]' in imported
        asic = root / "build/asic"
        asic.mkdir()
        (asic / "signoff.rpt").write_text("  Magic DRC errors : 0\n  setup / hold violations : 0 / 1\n")
        (asic / "postroute-cocotb.xml").write_text("<testsuite><testcase><skipped/></testcase></testsuite>")
        (root / "Makefile").write_text("audit:\n\t@false\n")
        assert subprocess.run(cmd + ["--check", "audit"]).returncode == 1
        content = output.read_text()
        assert all(">" + state + "<" in content for state in ("Passed", "Failed", "Violations", "Incomplete"))
        (root / "Makefile").write_text("audit:\n\t@true\n")
        subprocess.run(cmd + ["--check", "audit"], check=True)
        record = json.loads((root / "build/cockpit/checks/audit.json").read_text())
        assert record["exit_code"] == 0 and ">Failed<" not in output.read_text()


if __name__ == "__main__":
    main()
