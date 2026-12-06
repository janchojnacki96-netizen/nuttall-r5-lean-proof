# Rank-142 mass proposals

Generate the 16,384 fixed-point mass proposals for the origin witness:

```sh
bash tools/rank142/generate-masses.sh /path/to/rank142.mass-hex
```

Requirements: a C++17 compiler with OpenMP, MPFR and GMP development headers
and libraries, and the `unzip` and `sha256sum` commands. Set `OMP_NUM_THREADS`
to change parallelism. `CPPFLAGS` and `LDLIBS` can select non-default header
and library locations.

The script extracts the existing interval generator from the manuscript
supplement and checks its SHA-256. It writes one nonnegative hexadecimal
integer per line, in sample order; the fixed-point denominator is 2^5000.
The script verifies the output's SHA-256 before replacing the output file.
The resulting file is 10,287,888 bytes.

These values are proposals, not a proof of the moment estimates. The
formal replay must independently certify the sample inequalities and
propagate them into the rank-142 matrix check. Matching the hash alone
does not certify those inequalities.
