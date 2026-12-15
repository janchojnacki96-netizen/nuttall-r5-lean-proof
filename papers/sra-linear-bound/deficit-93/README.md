# Etap 93. Znak i wielkość zmiany macierzy w zerze

[PDF (23 s.)](Sra_etap93.pdf) · [Tekst na GitHubie](Sra_etap93.md) · [Źródło XeLaTeX](Sra_etap93.tex)

Główny krok wymagający niezależnego audytu. Część A wyznacza poprawkę do logarytmu wyznacznika. Części B–D wyprowadzają zmianę pełnej macierzy w zerze do dwóch wyrazów, z bezwzględną osłoną reszty także przy zaniku składnika głównego. W D7–D8 upraszczamy stałe. Opieramy się na [etapie 89](../deficit-89/Sra_etap89.pdf) i [etapie 91](../deficit-91/Sra_etap91.pdf). Zastosowanie daje [etap 94](../deficit-94/Sra_etap94.pdf).

Skrypty kontrolują rekurencję, dyskretyzację i geometrię lokalną. Nie sprawdzają jednostajności rozwinięcia całki oscylacyjnej.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[contact93.py](contact93.py) · [contact93.log](contact93.log) · [geom93.py](geom93.py) · [geom93.log](geom93.log) · [trace93.py](trace93.py) · [trace93.log](trace93.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 contact93.py | cmp - contact93.log
python3 geom93.py | cmp - geom93.log
python3 trace93.py | cmp - trace93.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
