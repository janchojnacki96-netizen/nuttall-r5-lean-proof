# Etap 89. Poprawka dyskretna i stała w logarytmie normy

[PDF (7 s.)](Sra_etap89.pdf) · [Tekst na GitHubie](Sra_etap89.md) · [Źródło XeLaTeX](Sra_etap89.tex)

W punkcie zatrzymania z [etapu 75](../deficit-75/Sra_etap75.pdf) poprawka do logarytmu normy to $11L/4+C_*(i/m)+O(1/a)$. Wartość $C_*(1/2)=3\log\pi-(5/4)\log 2$ ma znaczenie przy wyborze liczby całkowitej. Zmiana końca do pełnego jądra wymaga [etapu 90](../deficit-90/Sra_etap90.pdf).

Test obejmuje wybrane współczynniki, znaki w rekurencji i kontrolę modelu granicznego do $m=8192$.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[audit89.py](audit89.py) · [audit89.log](audit89.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 audit89.py | cmp - audit89.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
