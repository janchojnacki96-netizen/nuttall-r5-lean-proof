# Etap 98. Dokładny wzór poza zbiorem o mniejszym wykładniku

[PDF (13 s.)](Sra_etap98.pdf) · [Tekst na GitHubie](Sra_etap98.md) · [Źródło XeLaTeX](Sra_etap98.tex)

Wzmocnienie [etapu 96](../deficit-96/Sra_etap96.pdf). Zatrzymanie pełnej zależności współczynników od parametrów pozwala zmniejszyć oszacowanie liczby wyjątków do $O(R^{3/4+o(1)})$ na przedziale $[R,2R]$ dla wersji z A6. Część A definiuje próg i uzasadnia zaokrąglanie, część B liczy wyjątki.

Test kontroluje pomocniczy rachunek dla sum trygonometrycznych. Nie jest obliczeniem wartości $m(r)$.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[count98.py](count98.py) · [count98.log](count98.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 count98.py | cmp - count98.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
