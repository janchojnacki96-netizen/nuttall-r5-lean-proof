# Etap 79. Pełna trzecia grupa współczynników

[Suplement, 17 stron PDF](Sra_etap79.pdf) · [Tekst na GitHubie](Sra_etap79.md) · [Źródło XeLaTeX](Sra_etap79.tex)

Przy przesłankach [etapu 75](../deficit-75/README.md) i wynikach [76](../deficit-76/README.md), [77](../deficit-77/README.md) oraz [78](../deficit-78/README.md) wyprowadzamy funkcję całej poprawki w skali $1/R^2$. Mamy $R=\log r$, $L=\log R$, $X=L-\log y_0$, $D_r=(2r-m(r))RL/r$ i $y_0=\pi/\sqrt8$.

$$D_r=4Lz(X)+\frac{4dL+\mathcal C(L)}R+\frac{4dL^2+C_{77}L+\mathcal D(L)}{R^2}+O(R^{-2-1/10}).$$

Pełny wzór na $\mathcal D$ zawiera §15. Szereg tej funkcji w $1/L$ zaczyna się od **1,63998959864539… − 1,11661102615901… / L**. Dokładność podana w twierdzeniu wymaga pełnych funkcji.

## Co trzeba sprawdzić

- W §§1–4 przeliczamy próg z lokalnej zmiennej na fizyczny rząd. Obie postaci funkcji $G_2$ zgadzają się algebraicznie.
- W §§5–8 zachowujemy zależność norm, trzech śladów i środka okna od przesunięcia rzędu.
- W §§9–12 przesunięcie środka o dodatkowy składnik usuwa koszt ilorazu modułów na okręgu. W §§13–14 domykamy pozostałe zakresy i test sygnału.
- W §§15–16 wracamy do $r$. Błąd w liczbie całkowań na tym etapie ma skalę $O(r/(R^{3+1/10}L))$.

Projekt dowodu wymaga niezależnego audytu analitycznego i nie został sformalizowany w Lean. Nie używa RH. Nie wyznacza progu liczbowego, po którym wolno byłoby odczytać dokładną liczbę całkowań.

## Kontrole odtwarzalne

[Współczynniki lokalne](next79.py) · [Wynik](next79.log) · [Przeliczenie skali](scale79.py) · [Wynik](scale79.log) · [Sumy kontrolne](SHA256SUMS)

W katalogu etapu w Pythonie 3.12 bez optymalizacji można wykonać

~~~sh
python3 -m pip install sympy==1.14.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 next79.py | cmp - next79.log
python3 scale79.py | cmp - scale79.log
~~~

Pierwszy skrypt kontroluje tożsamości symboliczne oraz wartości stałych w arytmetyce przedziałowej. Drugi wyprowadza współczynniki z rozwinięcia w zmiennej fizycznej i sprawdza przeliczenie z małego pierwiastka równania modelowego dla ośmiu argumentów aż do $A=10^{512}$. Te obliczenia nie sprawdzają znaków wyznaczników przy takich parametrach. PDF można zbudować przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
