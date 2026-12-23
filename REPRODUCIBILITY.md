# Reproducibility

## Integrity
`sha256sum -c SHA256SUMS` from the repository root.

## Papers
Requires TeX Live (amsart, Latin Modern, microtype, booktabs) and latexmk.

```sh
(cd papers/price-of-learning && latexmk -pdf price-of-learning.tex)
(cd papers/impact-absorption && latexmk -pdf impact-absorption.tex)
```
PDF bytes can differ across TeX distributions.

## Lean
See [formal/README.md](formal/README.md) for the toolchain, build and axiom audit. Briefly, with `elan` installed:

```sh
cd formal
lake exe cache get   # optional: prebuilt Mathlib
lake build
```

## Computations
```sh
cd simulations
python -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt
```
[simulations/README.md](simulations/README.md) lists each script, the statement it illustrates and its reference output. The `figure_*.py` scripts redraw the figures.
