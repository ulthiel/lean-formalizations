#!/bin/sh
# Builds every book in Books/ (each directory with a main.tex) and copies its PDF to
# OUT/<path below Books>.pdf. Needs latexmk, biber and ulthiel.sty
# (https://github.com/ulthiel/ulthiel.sty) in the TeX search path.
# Usage, from the repository root: sh Books/build.sh OUT
set -e
out=$(realpath -m "$1")
for main in $(find Books -name main.tex | sort); do
  dir=$(dirname "$main")
  (cd "$dir" && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex)
  rel=${dir#Books/}
  mkdir -p "$out/$(dirname "$rel")"
  cp "$dir/main.pdf" "$out/$rel.pdf"
done
