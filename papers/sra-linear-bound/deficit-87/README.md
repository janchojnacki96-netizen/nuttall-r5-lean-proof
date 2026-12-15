# Etap 87. Test z funkcją wymierną

[PDF, 12 stron](Sra_etap87.pdf) · [Tekst na GitHubie](Sra_etap87.md) · [Źródło XeLaTeX](Sra_etap87.tex)

**Osłona błędu z wykładnikiem 2/3.** Zostawiamy funkcję z [etapu 83](../deficit-83/Sra_etap83.pdf). W teście z [etapu 82](../deficit-82/Sra_etap82.pdf) stosujemy funkcję wymierną i odwrotną transformatę Laplace’a. Korzystamy z geometrii [etapu 85](../deficit-85/Sra_etap85.pdf) oraz tożsamości z [etapu 80, §11](../deficit-80/Sra_etap80.pdf).

Przy przyjętych przesłankach dla pewnego $c>0$, $R=\log r,\ L=\log R$ otrzymujemy

$$\left|\frac{(2r-m(r))RL}{r}-\mathcal A(1/L,L/R)\right|=O(\exp(-cR^{2/3})).$$

Po przeliczeniu na liczbę całkowań dopuszczony błąd nadal rośnie. Nie znamy jawnej wartości $c$ ani progu stosowalności. Wymagające sprawdzenia miejsca to §§2–5 o doborze biegunów, §§6–7 o znaku wagi oraz §§8–11 o jednostajności po obrocie i wyborze stałych. Wynik o istnieniu rozwinięcia do dowolnego ustalonego rzędu jest niezależny od tego wzmocnienia.

Skrypt rat87.py kontroluje dokładne tożsamości dla mianownika i obu zmian zmiennej, odwrotną transformatę przykładu wymiernego i numerycznie cztery całki zespolone. Obliczenia mpmath nie są certyfikatem przedziałowym.

Tekst jest projektem do niezależnego audytu. Nie zakłada RH i nie dowodzi jej. Nie został sformalizowany w Lean. Testy obejmują wskazane elementy rachunku.

## Odtworzenie obliczeń

[rat87.py](rat87.py) · [Wynik](rat87.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0
sha256sum -c SHA256SUMS
python3 rat87.py | cmp - rat87.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
