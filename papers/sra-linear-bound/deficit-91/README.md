# Etap 91. Zysk z oscylacji w całce kątowej

[PDF (6 s.)](Sra_etap91.pdf) · [Tekst na GitHubie](Sra_etap91.md) · [Źródło XeLaTeX](Sra_etap91.tex)

Wykorzystanie oscylacji poprawia dolną granicę z [etapu 90](../deficit-90/Sra_etap90.pdf) do $2r-m(r)\ge h_\star+3A/(2D(A))-O(1)$. Krytyczne jest wyłączenie pełnej fazy przed zastosowaniem oszacowania drugiej pochodnej.

Osiem kontroli symbolicznych dotyczy pochodnych, zaniku oraz kosztu w normie.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[angle91.py](angle91.py) · [angle91.log](angle91.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 angle91.py | cmp - angle91.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
