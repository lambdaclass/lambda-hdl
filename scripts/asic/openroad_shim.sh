#!/usr/bin/env bash
# LibreLane `_LLN_OVERRIDE_OPENROAD` wrapper: see openroad_metrics_shim.py for why.
# Tcl invocations are passed through untouched; `-metrics F ... -python S args` invocations run
# S through the metrics-flushing bootstrap.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
args=("$@")
metrics=""
py_idx=-1
for ((i = 0; i < ${#args[@]}; i++)); do
  case "${args[$i]}" in
    -metrics) metrics="${args[$((i + 1))]}" ;;
    -python) py_idx=$i ;;
  esac
done
if [ -n "$metrics" ] && [ "$py_idx" -ge 0 ] && [ $((py_idx + 1)) -lt ${#args[@]} ]; then
  script_idx=$((py_idx + 1))
  args=("${args[@]:0:$script_idx}" "$here/openroad_metrics_shim.py" "$metrics" "${args[@]:$script_idx}")
fi
exec openroad "${args[@]}"
