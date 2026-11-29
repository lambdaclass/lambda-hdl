"""OpenROAD `-python` bootstrap that flushes `-metrics` on exit.

The OpenROAD build shipped with nixpkgs' LibreLane (OpenROAD 26Q3) collects `utl.metric(...)`
values in `-python` mode but never writes the `-metrics <file>` JSON when the script exits, so
LibreLane steps that read metrics from odbpy scripts (e.g. Odb.ApplyDEFTemplate ->
`design__die__bbox`) crash. Tcl mode is unaffected.

`openroad_shim.sh` rewrites `openroad ... -metrics F -python script.py args` into
`openroad ... -metrics F -python openroad_metrics_shim.py F script.py args`; this file runs the
original script unchanged and then calls `utl.close_metrics(F)`, which writes the file. Exit
codes are preserved.
"""

import os
import runpy
import sys

import utl

metrics_file = sys.argv[1]
script = sys.argv[2]
sys.argv = [script] + sys.argv[3:]
# Behave like `python script.py`: the script's own directory comes first on sys.path
here = os.path.dirname(os.path.abspath(__file__))
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != here]
sys.path.insert(0, os.path.dirname(os.path.abspath(script)))
code = 0
try:
    runpy.run_path(script, run_name="__main__")
except SystemExit as e:
    code = e.code
finally:
    utl.close_metrics(metrics_file)
sys.exit(code)
