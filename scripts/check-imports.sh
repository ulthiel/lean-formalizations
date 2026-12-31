#!/usr/bin/env bash
# Every file in Ulthiel/ must be imported in Ulthiel.lean, since `lake build` compiles only what
# Ulthiel.lean imports.
set -euo pipefail
cd "$(dirname "$0")/.."
missing=$(comm -23 \
  <(find Ulthiel -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | sort) \
  <(sed -n 's/^\(public \)\{0,1\}import \(Ulthiel\.[^ ]*\).*$/\2/p' Ulthiel.lean | sort))
if [ -n "$missing" ]; then
  echo "Not imported in Ulthiel.lean:"
  echo "$missing"
  exit 1
fi
echo "All files in Ulthiel/ are imported in Ulthiel.lean."
