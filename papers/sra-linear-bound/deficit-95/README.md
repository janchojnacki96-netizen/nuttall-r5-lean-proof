# Etap 95. Dopasowanie obu osłon na całej półosi

[PDF (15 s.)](Sra_etap95.pdf) · [Tekst na GitHubie](Sra_etap95.md) · [Źródło XeLaTeX](Sra_etap95.tex)

Łącząc [etap 94](../deficit-94/Sra_etap94.pdf) z osłoną całej półosi, otrzymujemy warunkowo błąd $O(1)$ po dodaniu poprawki fazowej. W §§13–14 przedstawiamy zbiór punktów skupienia oraz częstość bliskich przejść fazy przez zero. Wynik nie wyznacza liczby całkowitej przez samą operację zaokrąglania.

Test wykorzystuje zastępczy wyznacznik $(1-z/2)^q$. Sprawdza sześć przypadków ruchu kontaktu i fazy. Nie oblicza rzeczywistych wyznaczników Sry.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[s95.py](s95.py) · [s95.log](s95.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 s95.py | cmp - s95.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
