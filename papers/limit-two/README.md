# A candidate proof of the limit 2 for the integration order of the Riemann theta kernel
# Projekt dowodu granicy 2 dla liczby całkowań jądra theta Riemanna

Research draft for Jan Chojnacki's project · Version 1 · 1 December 2026

[Polski preprint (PDF)](PL/limit-two-preprint-PL.pdf) · [Źródło LaTeX](PL/main.tex) · [Suplementy](supplements/README.md) · [Pełny pakiet ZIP](limit-two-preprint-and-supplements.zip)

## Rosnący deficyt i równanie Toda · 3 grudnia 2026

[PDF po polsku](PL/deficit-toda-PL.pdf) · [Źródło LaTeX](PL/deficit-toda-PL.tex)

Projekt dowodu wymaga niezależnej weryfikacji. W nocie wykorzystano równanie Toda i porównanie z pierwszym składnikiem jądra theta, aby uzyskać dla pewnego $c>0$ i wszystkich dostatecznie dużych $r$ oszacowanie

$$
2r-m(r)\ge c\frac{\log r}{\log\log r}.
$$

Wynikałoby stąd, że deficyt dąży do nieskończoności. Dokładne tempo wzrostu pozostaje otwarte. Nota wskazuje kroki wymagające audytu w sekcji 10.

This draft proposes a lower bound on the deficit. It awaits independent review. To rebuild the PDF, run `xelatex deficit-toda-PL.tex` twice in `PL/`.

## Suplement o tempie zbieżności · 3 grudnia 2026

[PDF po polsku](PL/rate-PL.pdf) · [Źródło LaTeX](PL/rate-PL.tex)

Suplement proponuje wzmocnienie oszacowania z wersji 1. Przy założeniach opisanych w nocie dla dostatecznie dużych rzędów i pewnej stałej \(C>0\) otrzymujemy

\[
0\le 2-\frac{m(r)}r\le\frac{C}{\log\log r}.
\]

Argument wymaga niezależnej weryfikacji oszacowań współczynników, krzywizn Toda i jednostajnej analizy Mellina dla nowej skali. Nie wyznacza dokładnego tempa ani jawnego progu. Wersja 1 głównego tekstu pozostaje bez zmian. Archiwum ZIP zawiera również suplement.

The separate rate note proposes a conditional improvement to Sections 9–13. To rebuild it, run `xelatex rate-PL.tex` twice in `PL/`.

## Status of the original claim / status wyniku z wersji 1

**This is a candidate proof requiring independent mathematical review.** It is not peer reviewed or formally verified in Lean. The accompanying finite algebra checks do not verify the analytic or asymptotic arguments. The preprint is in Polish; the technical supplements are mainly in English.

**Jest to projekt dowodu wymagający niezależnego audytu matematycznego.** Wewnętrzne kontrole nie zastępują takiego audytu. Dokument nie zakłada hipotezy Riemanna i nie jest formalizacją w Lean. Nie wyznaczono jawnego progu rzędów, od którego obowiązuje proponowane oszacowanie.

For the global weak sign-regularity condition `RR_r` defined in Section 1 of the manuscript, the proposed result is

\[
2r-\frac{3r}{\sqrt{\log\log r}}\le m(r)\le 2r
\qquad\text{for all sufficiently large }r,
\]

and consequently `m(r)/r -> 2`.

The argument assumes `RR_(q+a+2)` for `I^(2q) Phi`, with `a = floor(q/sqrt(log log q))`, and constructs a function which the associated Chebyshev system allows to have at most `a` zeros. The perturbed Mellin analysis aims to show at least `(40/pi^2 + o(1))a` sign changes. The coefficient estimates use critical determinant/cofactor comparisons, a Geronimus identity, and Toda curvature bounds; they do not assume a bound on the norm of the entire inverse Hankel matrix.

Sekcje 3–8 wyprowadzają oszacowania wejściowe. Sekcje 9–12 zawierają analizę mnożnika, konturu Mellina, ruchomego maksimum i dominacji modów. Sekcja 13 przechodzi od sprzeczności do granicy. Szczegółową mapę zależności oraz oznaczenia historycznych not zawiera [opis suplementów](supplements/README.md).

## Files and reading order / pliki i kolejność czytania

1. [PL/main.tex](PL/main.tex) and [the PDF](PL/limit-two-preprint-PL.pdf): the assembled argument and its verification status.
2. [supplements/README.md](supplements/README.md): the dependency map and detailed notes. Read its status annotations before reusing an older intermediate claim.
3. [checks/verify_limit2_algebra.py](checks/verify_limit2_algebra.py) and [the recorded result](checks/verification_limit2_algebra.json): 32 exact rational identity checks for orders 1 through 8.
4. [SHA256SUMS](SHA256SUMS): integrity hashes. The ZIP contains a matching manifest for its own extracted payload.

All material needed to follow the present argument is included as individual files and in the ZIP. The frozen earlier preprint source is supplied as background, with its exact upstream revision recorded in the supplements index. This addition does not turn earlier exploratory notes into independently established results.

## Build the preprint / odtworzenie PDF

The LaTeX source is standalone. Use a complete LaTeX distribution with AMS-LaTeX, modern Babel with Polish locale support, Latin Modern and T1 fonts, Geometry, and Hyperref:

```sh
cd papers/limit-two/PL
latexmk -pdf -jobname=limit-two-preprint-PL -interaction=nonstopmode -halt-on-error main.tex
```

Alternatively use Tectonic, then rename its output:

```sh
tectonic main.tex
mv main.pdf limit-two-preprint-PL.pdf
```

The build commands above reproduce the typeset document; they do not verify the mathematical argument. Engine and font versions may change pagination and PDF hashes.

## Replay the algebra checks / odtworzenie kontroli

From this directory, with Python 3 and the dependency listed in `checks/requirements.txt`:

```sh
python -m pip install -r checks/requirements.txt
python checks/verify_limit2_algebra.py
```

The script uses a finite exponential-mixture fixture and exact SymPy rational arithmetic. It checks the Geronimus identity, the determinant formula for the boundary scalar, the sign convention in the operator symbol, and the polynomial Toda flow. The expected result is `passed`, with 32 checks. These are algebra checks, not interval certificates for theta and not a test of the limit.

## Integrity and packaging / integralność i pakowanie

```sh
sha256sum -c SHA256SUMS
```

The manifest in the repository also covers the ZIP. The manifest inside the ZIP covers the extracted preprint, supplements, checks and documentation. Run it from the extracted `limit-two` directory.

The packaged snapshot can be regenerated after editing the sources or replacing the PDF:

```sh
python package.py
```

The script validates that every required source file is present and includes the supplement explicitly proving the Geronimus identity. It creates a deterministic ZIP with relative paths and fresh SHA-256 manifests; temporary LaTeX output files are excluded.

## Main targets for independent review

- Section 3: the uniform critical comparison and its transfer to column-deleted cofactors.
- Sections 7–8: the actual border coefficients and the boundary Toda coefficient `lambda_q`.
- Sections 9–12: uniform control of the perturbed Mellin integral and the count of sign changes in disjoint windows.

The manuscript gives arguments for these steps; this list identifies where an independent review should concentrate.
