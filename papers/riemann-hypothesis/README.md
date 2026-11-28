# A Reciprocal-Variable Mellin Proof of the Riemann Hypothesis from Two Arithmetic Lemmas

Jan Chojnacki, 28 November 2026.

[Read the paper (PDF)](EN/riemann-hypothesis-reciprocal-mellin.pdf) · [LaTeX source](EN/main.tex)

The paper derives the location of the nontrivial zeros from two intermediate results in the shortened Alpöge–Claude Lean development. It gives the reciprocal-variable Mellin argument in full and links the exact arithmetic inputs at a pinned revision.

## Build the PDF

Run the following in a LaTeX distribution with AMS-LaTeX, Latin Modern, Geometry, Mathtools, Microtype, and Hyperref.

```sh
cd EN
latexmk -pdf -jobname=riemann-hypothesis-reciprocal-mellin -interaction=nonstopmode -halt-on-error main.tex
```
