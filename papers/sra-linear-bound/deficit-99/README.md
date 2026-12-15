# Etap 99. Liczenie wyjątków przez pole trójkąta

[PDF (13 s.)](Sra_etap99.pdf) · [Tekst na GitHubie](Sra_etap99.md) · [Źródło XeLaTeX](Sra_etap99.tex)

Wzmacniamy wynik [etapu 98](../deficit-98/Sra_etap98.pdf) przez osłony pochodnych progu oraz liczenie współliniowych punktów kratowych. Przy przyjętych założeniach do $R$ wystarcza wyłączyć $O(R^{2/3}(\log R)^C)$ rzędów. Wielkość ta opisuje liczbę wyłączeń z gwarancji. Nie mówi, na ilu rzędach wzór się myli.

Test obejmuje krzywiznę logarytmu skończonych sum Gaussa oraz dokładne sprawdzenie współliniowości w 4116 blokach modelowych.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[curve99.py](curve99.py) · [curve99.log](curve99.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 curve99.py | cmp - curve99.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
