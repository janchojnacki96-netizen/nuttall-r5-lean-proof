# Etap 90. Wykluczenie zaokrąglania przez dodatnie przesunięcie

[PDF (11 s.)](Sra_etap90.pdf) · [Tekst na GitHubie](Sra_etap90.md) · [Źródło XeLaTeX](Sra_etap90.tex)

Przy wejściach z §1 i poprawce z [etapu 89](../deficit-89/Sra_etap89.pdf) proponowana nierówność to $2r-m(r)\ge h_\star+A/D(A)-O(1)$. Pozwala odrzucić zwykłe zaokrąglanie modelu z [etapu 83](../deficit-83/Sra_etap83.pdf), także po przesunięciu o dowolną stałą. Wniosek jest asymptotyczny.

Weryfikacja obejmuje potęgi w oszacowaniach, dwie całki radialne i 12 porównań z szeregiem po przekształceniu Poissona.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[sign90.py](sign90.py) · [sign90.log](sign90.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 sign90.py | cmp - sign90.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
