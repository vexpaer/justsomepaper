#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
LEAN="${LEAN:-lean}"
if [[ "$LEAN" == */* ]]; then LEAN="$(realpath "$LEAN")"; fi
unzip -q "$HERE/../lean/original-input.zip" -d "$TMP/original"
mkdir -p "$TMP/olean/HararyESVM"
export LEAN_PATH="$TMP/olean"
"$LEAN" --version
(
  cd "$TMP/original/lean"
  "$LEAN" -DwarningAsError=true -o "$TMP/olean/HararyESVM/Basic.olean" HararyESVM/Basic.lean
  "$LEAN" -DwarningAsError=true -o "$TMP/olean/HararyESVM/Construction.olean" HararyESVM/Construction.lean
)
cd "$HERE"
"$LEAN" -DwarningAsError=true -o "$TMP/olean/HararyK4Packets.olean" HararyK4Packets.lean
"$LEAN" -DwarningAsError=true HararyMulti.lean
python3 verify_k4_packets.py
