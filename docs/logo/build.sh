#!/bin/sh
# Build the logos of the manual for light and dark themes.
set -e
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
pdflatex -interaction=batchmode -output-directory="$tmp" -jobname=logo logo.tex >/dev/null
pdflatex -interaction=batchmode -output-directory="$tmp" -jobname=logo-dark '\def\darklogo{}\input{logo.tex}' >/dev/null
for n in logo logo-dark; do
  pdftocairo -svg "$tmp/$n.pdf" "../src/assets/$n.svg"
done
