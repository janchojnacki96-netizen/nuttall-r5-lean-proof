# Etap 85. Przesunięty środek przybliżenia

[PDF, 11 stron](Sra_etap85.pdf) · [Tekst na GitHubie](Sra_etap85.md) · [Źródło XeLaTeX](Sra_etap85.tex)

**Mocniejsze porównanie.** Punkt wyjścia stanowią [etap 81](../deficit-81/Sra_etap81.pdf) oraz [etap 82](../deficit-82/Sra_etap82.pdf). Przesuwamy środek okręgu Taylora tak, aby dwa punkty styczności pozostały stacjonarne. Zanik drugiego śladu w granicy umożliwia zwiększenie promienia.

Dla $\pi A e^{2A}=2(r-1)$ i $\nu=2(r-1)/A$ w §10 otrzymujemy z pewną stałą $\delta_*>0$

$$|2r-m(r)-h_\star|=O\left(\frac{\nu}{\log A}\exp[-\delta_*(A/\log A)^{2/3}]\right).$$

To osłona asymptotyczna bez wyznaczonego progu. Prawa strona rośnie. [Etap 86](../deficit-86/Sra_etap86.pdf) omawia całkowitość wyniku i przyrosty. [Etap 87](../deficit-87/Sra_etap87.pdf) zmienia wielomian na funkcję wymierną.

Skrypt guard85.py weryfikuje tożsamości symboliczne oraz bada dziewięć przykładowych faz na siatkach zmiennoprzecinkowych. Wartość ujemna w kolumnie minimalnej różnicy jest dopuszczalna. Granica stosowana w §3 wynosi $-100c$.

Tekst jest projektem do niezależnego audytu. Nie zakłada RH i nie dowodzi jej. Nie został sformalizowany w Lean. Testy obejmują wskazane elementy rachunku.

## Odtworzenie obliczeń

[guard85.py](guard85.py) · [Wynik](guard85.log) · [Sumy kontrolne](SHA256SUMS)

Testowano w Pythonie 3.12 bez optymalizacji, w katalogu etapu.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0
sha256sum -c SHA256SUMS
python3 guard85.py | cmp - guard85.log
~~~

PDF można ponownie złożyć przez dwukrotne uruchomienie XeLaTeX z fontami Lato i Liberation Serif.
