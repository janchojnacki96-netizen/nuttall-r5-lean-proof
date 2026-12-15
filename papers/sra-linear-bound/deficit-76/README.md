# Etap 76. Pełna poprawka w skali odwrotności logarytmu

[Suplement, 11 stron PDF](Sra_etap76.pdf) · [Tekst na GitHubie](Sra_etap76.md) · [Źródło XeLaTeX](Sra_etap76.tex)

**Wynik warunkowy.** Przy przesłankach [etapu 75](../deficit-75/README.md) zachowujemy zależność położenia progu od małego przesunięcia rzędu. Dla $R=\log r$, $L=\log R$, $D_r=(2r-m(r))RL/r$, $y_0=\pi/\sqrt8$ i $d=y_0-1$ uzyskujemy

$$D_r=4Lz(L-\log y_0)+\frac{4dL+\mathcal C(L)}{R}+O(R^{-1-1/100}).$$

W §10 wyprowadzamy pełny wzór na $\mathcal C(L)$. Funkcja ma zbieżny szereg w $1/L$ dla dostatecznie dużego $L$. Pierwsze dwa współczynniki to 1,36565198348689… oraz 0,0483227079973373….

## Przebieg dowodu

W §§1–4 wyznaczamy położenie miejsca kontaktu dla skorygowanej normy. W §§5–6 porównujemy współczynniki w ruchomej bazie. W §§7–9 przesuwamy okno częstotliwości tak, by oba oszacowania dały tę samą funkcję $G(v)$ z §1. W §10 przechodzimy do zmiennej $r$.

To projekt dowodu do niezależnego audytu wraz z wcześniejszymi zależnościami. Nie zakłada RH. Nie został sformalizowany w Lean i nie wyznacza dokładnego minimum dla danego rzędu.

## Kontrole odtwarzalne

[Szereg i przeliczenie](series76.py) · [Wynik](series76.log) · [Drugi rachunek](check76audit.py) · [Wynik](check76audit.log) · [Sumy kontrolne](SHA256SUMS)

W katalogu etapu w Pythonie 3.12 bez optymalizacji można wykonać

~~~sh
python3 -m pip install sympy==1.14.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 series76.py | cmp - series76.log
python3 check76audit.py | cmp - check76audit.log
~~~

Skrypty badają tożsamości symboliczne, stałe i równania modelowe w arytmetyce przedziałowej dla dwóch zestawów argumentów. Największy parametr $A=10^{512}$ dotyczy modelu. Testy nie obliczają znaków wyznaczników przy tych rzędach. PDF można odtworzyć przez dwukrotne uruchomienie XeLaTeX na źródle z fontami Lato i Liberation Serif.
