# Etap 96. Kiedy można podać dokładną liczbę całkowań

[PDF (11 s.)](Sra_etap96.pdf) · [Tekst na GitHubie](Sra_etap96.md) · [Źródło XeLaTeX](Sra_etap96.tex)

Po [etapie 95](../deficit-95/Sra_etap95.pdf) uwzględniamy wartość sumy Gaussa, stałą normalizacji oraz parzystość. Dla wystarczająco dużych rzędów spełniających dwa jawne warunki na pierwszej stronie proponujemy dokładną liczbę całkowań. Zbiór tych rzędów ma gęstość 1. Część B wyprowadza rozkład i momenty reszty. Nie podajemy efektywnego początku zakresu.

Testy dotyczą stałej w modelu granicznym, wzoru na dystrybuantę oraz liczenia punktów w dyskretnym modelu. Nie są danymi empirycznymi o rzeczywistym minimum.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[const96.py](const96.py) · [const96.log](const96.log) · [count96.py](count96.py) · [count96.log](count96.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 const96.py | cmp - const96.log
python3 count96.py | cmp - count96.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
