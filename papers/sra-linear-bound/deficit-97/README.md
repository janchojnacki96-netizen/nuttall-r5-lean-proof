# Etap 97. Dwa testy skalarne dla dowolnej fazy

[PDF (13 s.)](Sra_etap97.pdf) · [Tekst na GitHubie](Sra_etap97.md) · [Źródło XeLaTeX](Sra_etap97.tex)

Dla poziomów w ograniczonej odległości od oszacowania [etapu 95](../deficit-95/Sra_etap95.pdf) badamy dwa testy skalarne. Kryterium wymaga marginesu wskazanego na pierwszej stronie. Nie rozstrzyga wszystkich przypadków równości.

Skrypt sprawdza tożsamości geometryczne, 72 przypadki redukcji macierzy oraz pięć przykładów wyznaczania ekstremów na modelu. Nie stanowi certyfikatu znaków dla żadnego wskazanego rzędu.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[reduce97.py](reduce97.py) · [reduce97.log](reduce97.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 reduce97.py | cmp - reduce97.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
