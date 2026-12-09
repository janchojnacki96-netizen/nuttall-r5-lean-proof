# Reproducible inputs for the high-rank witnesses

The rank-142 and rank-500 replay modules use generated mass proposals.
From the repository root, prepare the inputs with:

```sh
bash tools/generate-preprint-fixtures.sh all .lake/nuttall-fixtures
```

Use `142` or `500` instead of `all` for one witness. The generators
need Bash, Python 3, a C++17 compiler with OpenMP, MPFR and GMP development
headers and libraries, `unzip`, and `sha256sum`. The proposals are
regenerated from the manuscript supplement; the generators do not
depend on the machine on which the original replay was run.
Set `OMP_NUM_THREADS` to change the number of workers.

To check existing inputs without compiling the generators:

```sh
bash tools/generate-preprint-fixtures.sh --verify-only all .lake/nuttall-fixtures
```

The check requires the exact rank-142 file and, for rank 500, the exact
concatenation of hexadecimal slices `00.hex` through `40.hex` in order.
A matching fingerprint identifies the input bytes. It does **not**
prove the sample inequalities, the moment enclosures, or the signs of
the determinants. Those remain separate Lean checks. Generate these
inputs before compiling any published witness replay that embeds them.

Implementation: [rank-142 generator](rank142/generate-masses.sh)
and [rank-500 generator](rank500/generate-masses.sh).
