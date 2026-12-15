# Etap 94. Górna granica zależna od fazy

[PDF (15 s.)](Sra_etap94.pdf) · [Tekst na GitHubie](Sra_etap94.md) · [Źródło XeLaTeX](Sra_etap94.tex)

Przy rozwinięciu z [etapu 93](../deficit-93/Sra_etap93.pdf) otrzymujemy górną granicę z poprawką $(3A/2-\log X)/D(A)$. Zmienna $X$ jest odległością fazy od zera sumy Gaussa z odcięciem od dołu. A1–A3 to osłony szeregu, B1–B8 to lemat o znaku, a C1–C3 sprawdzają jego zastosowanie. Dolną granicę o tej samej postaci podaje [etap 95](../deficit-95/Sra_etap95.pdf).

Skrypty porównują dwie sumy i ich pochodne oraz sprawdzają wybór poziomów i redukcję wyznacznika w modelu wymiernym. W 1008 przypadkach wykonano 4858 dokładnych kontroli wyznaczników.

**Status.** Projekt argumentu warunkowego dla jądra Sry. Wymaga sprawdzenia analitycznego wraz z wcześniejszymi wejściami. Nie przeprowadzono formalizacji w Lean. Nie zakładamy ani nie dowodzimy RH.

## Odtworzenie testów

[matrix94.py](matrix94.py) · [matrix94.log](matrix94.log) · [wave93.py](wave93.py) · [wave93.log](wave93.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu. Poniżej podano wspólny zestaw bibliotek dla całej serii.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 matrix94.py | cmp - matrix94.log
python3 wave93.py | cmp - wave93.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
