# Etap 100. Najwyżej trzy kolejne liczby dla każdego dużego rzędu

[PDF (18 s.)](Sra_etap100.pdf) · [Tekst na GitHubie](Sra_etap100.md) · [Źródło XeLaTeX](Sra_etap100.tex)

Z dwóch funkcji [etapu 97](../deficit-97/Sra_etap97.pdf) otrzymujemy trzy kolejne możliwości dla każdego dostatecznie dużego rzędu. W §§8–10 włączamy [etap 99](../deficit-99/Sra_etap99.pdf) i wyprowadzamy warunkowe prawo przyrostów. Następnie w §§11 i dalszych badamy górną granicę przyrostu także na zbiorze wyjątkowym.

Skrypt sprawdza rachunek algebraiczny, 28 przejść po kontakcie w modelu skalarnym i 56 856 przyrostów w przykładach z progiem afinicznym. Nie wyznacza rzeczywistej wartości $m(r)$.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[steps100.py](steps100.py) · [steps100.log](steps100.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 steps100.py | cmp - steps100.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
