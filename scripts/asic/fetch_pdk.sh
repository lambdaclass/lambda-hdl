#!/usr/bin/env bash
# Fetch a PINNED sky130 PDK build (open_pdks rev) from the official ciel release mirror,
# verifying every tarball against a pinned SHA-256 before extracting it into $PDK_ROOT.
#
# The open_pdks revision is the one LibreLane 3.0.x pins in librelane/pdk_hashes.yaml
# (sky130: 8afc8346...), i.e. the same PDK `ciel fetch` / the Tiny Tapeout GDS action use.
# Fail-closed: any download / checksum / extraction error aborts with a nonzero exit code.
set -euo pipefail

PDK_ROOT="${PDK_ROOT:-$(pwd)/.pdk}"
OPEN_PDKS_REV="8afc8346a57fe1ab7934ba5a6056ea8b43078e71"
BASE_URL="https://github.com/fossi-foundation/ciel-releases/releases/download/sky130-${OPEN_PDKS_REV}"

# "<asset> <sha256>"
ASSETS=(
  "common.tar.zst be8a548341fd9177af9e461ad7b4fdd89afbe03dba68dc42d155321fdc3f86bf"
  "sky130_fd_sc_hd.tar.zst 17047505cfff30841bf53960b8cbf9e7c79b2a3bbb2ebec0bb254eb441e4ce1e"
  "sky130_fd_pr.tar.zst 0ce4d03701a750ee0d697d03536cb2e3ec89c8c7f4ca37d1a7736d546874fae6"
)

LIB="$PDK_ROOT/sky130A/libs.ref/sky130_fd_sc_hd/lib/sky130_fd_sc_hd__tt_025C_1v80.lib"
STAMP="$PDK_ROOT/.lambdahdl-sky130-${OPEN_PDKS_REV}"
if [ -f "$STAMP" ] && [ -f "$LIB" ]; then
  echo "[PDK] sky130A open_pdks ${OPEN_PDKS_REV:0:12} already present in $PDK_ROOT"
  exit 0
fi

for tool in curl sha256sum tar zstd; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "[PDK FAIL] required tool '$tool' not found (run inside 'nix develop')" >&2
    exit 1
  fi
done

mkdir -p "$PDK_ROOT/downloads"
for entry in "${ASSETS[@]}"; do
  name="${entry%% *}"
  sum="${entry##* }"
  dst="$PDK_ROOT/downloads/$name"
  if [ ! -f "$dst" ] || ! echo "$sum  $dst" | sha256sum -c --status; then
    echo "[PDK] downloading $name (open_pdks ${OPEN_PDKS_REV:0:12})"
    rm -f "$dst.part"
    if ! curl -sSfL --retry 3 -o "$dst.part" "$BASE_URL/$name"; then
      echo "[PDK FAIL] could not download $BASE_URL/$name" >&2
      echo "           (offline? point PDK_ROOT at an existing sky130A install of open_pdks ${OPEN_PDKS_REV})" >&2
      exit 1
    fi
    mv "$dst.part" "$dst"
  fi
  if ! echo "$sum  $dst" | sha256sum -c --status; then
    echo "[PDK FAIL] SHA-256 mismatch for $name (expected $sum)" >&2
    exit 1
  fi
  echo "[PDK] $name sha256 OK"
done

rm -rf "$PDK_ROOT/sky130A" "$PDK_ROOT/sky130B"
for entry in "${ASSETS[@]}"; do
  name="${entry%% *}"
  tar --zstd -xf "$PDK_ROOT/downloads/$name" -C "$PDK_ROOT"
done
rm -rf "$PDK_ROOT/sky130B" # only sky130A is used
if [ ! -f "$PDK_ROOT/sky130A/SOURCES" ]; then
  # Same format open_pdks writes; read by Tiny Tapeout tools (pdk.json PDK_VERSION)
  printf 'open_pdks %s\n' "$OPEN_PDKS_REV" > "$PDK_ROOT/sky130A/SOURCES"
fi
for f in "$LIB" \
         "$PDK_ROOT/sky130A/libs.ref/sky130_fd_sc_hd/verilog/sky130_fd_sc_hd.v" \
         "$PDK_ROOT/sky130A/libs.ref/sky130_fd_sc_hd/verilog/primitives.v" \
         "$PDK_ROOT/sky130A/libs.tech/openlane/config.tcl"; do
  if [ ! -f "$f" ]; then
    echo "[PDK FAIL] expected PDK file missing after extraction: $f" >&2
    exit 1
  fi
done
touch "$STAMP"
echo "[PDK PASS] sky130A (open_pdks ${OPEN_PDKS_REV:0:12}) installed in $PDK_ROOT"
