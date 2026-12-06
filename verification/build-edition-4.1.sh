#!/usr/bin/env bash
# Build the working edition without writing to either version of the sources.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
if (( $# > 1 )); then echo "Usage: $0 [new output directory]" >&2; exit 2; fi
if (( $# )); then
  mkdir -- "$1"
  out=$(cd "$1" && pwd)
else
  out=$(mktemp -d)
fi
echo "TeX output: $out"
bwrap --unshare-net --ro-bind / / --tmpfs /tmp \
  --ro-bind "$root/books/source" /tmp/work \
  --bind "$out" /tmp/build --chdir /tmp/work/elements-latex \
  /usr/bin/env -i PATH=/usr/bin:/bin LC_ALL=C.UTF-8 SOURCE_DATE_EPOCH=1790294400 FORCE_SOURCE_DATE=1 \
  /bin/bash -ec 'for job in book-i-v4 book-ii-v4 elements-i-ii-v4; do
    latexmk -pdf -interaction=nonstopmode -halt-on-error "-outdir=/tmp/build/$job" "-jobname=$job" \
      "-usepretex=\input glyphtounicode \pdfgentounicode=1" "$job.tex" > "/tmp/build/$job.console" 2>&1
  done'
for job in book-i-v4 book-ii-v4 elements-i-ii-v4; do
  if grep -Ei 'undefined (references|citations)|LaTeX Warning: (Reference|Citation).*undefined|multiply defined|destination with the same identifier' "$out/$job/$job.log"; then exit 1; fi
  cmp "$out/$job/$job.pdf" "$root/books/pdf/edition-4.1/${job%-v4}.pdf"
  sha256sum "$out/$job/$job.pdf"
done
