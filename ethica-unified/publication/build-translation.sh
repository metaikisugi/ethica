#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 sync-translation.py
python3 prepare-catalogue.py
dest="$PWD/translation-build"
mkdir -p "$dest"
export TEXMFVAR="$PWD/.texmf-var" TEXMFCONFIG="$PWD/.texmf-config"
if ! kpsewhich -format=fmt xelatex.fmt >/dev/null 2>&1; then
  tree=/usr/share/texlive/texmf-dist
  export TEXMF="$tree" TEXINPUTS=".:$tree/tex//:" TEXFONTS=".:$tree/fonts//:"
  export OPENTYPEFONTS=".:/usr/share/texmf/fonts/opentype//:$tree/fonts/opentype//:"
  mkdir -p .tex-engine/cache
  export XDG_CACHE_HOME="$PWD/.tex-engine/cache" TEXFORMATS="$PWD/.tex-engine:"
  if [[ ! -f .tex-engine/xelatex.fmt ]]; then
    (cd .tex-engine && xelatex -ini -etex -interaction=nonstopmode -halt-on-error -jobname=xelatex -progname=xelatex xelatex.ini > init.log 2>&1)
  fi
fi
if (( $# == 0 )); then set -- I II III IV V; fi
jobs=""
for part; do
  (
    cd "translation-source/$part"
    case "$part" in
      I) src=Ethica-Part-I-Integrated-I01-I36.tex;;
      II) src=Ethica-Part-II-JA-Proof-Trees-Working.tex;;
      III) src=Ethica-Part-III-JA-Opening.tex;;
      IV) src=Ethica-Part-IV-JA-Reading.tex;;
      V) src=Ethica-Part-V-JA-Reading.tex;;
    esac
    for j in 1 2; do
      xelatex -interaction=nonstopmode -halt-on-error -output-directory="$dest" -jobname="$part" "$src"
    done
    pdffonts "$dest/$part.pdf" > "$dest/$part-fonts.txt"
  ) > "$dest/$part-build.log" 2>&1 &
  jobs="$jobs $!"
done
for pid in $jobs; do wait "$pid"; done
