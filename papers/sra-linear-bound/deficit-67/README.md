# Etap 67. Górna granica deficytu Sry

[PDF, 20 stron](Sra_etap67.pdf) · [Pełny tekst](Sra_etap67.md) · [Źródło XeLaTeX](Sra_etap67.tex) · [Algebra](check67.py) · [Jądro Sry](kernel67.py)

**Projekt dowodu do niezależnego audytu.** Dla $\Delta(r)=2r-m_{\rm Sra}(r)$ proponujemy, przy wynikach A i B wskazanych poniżej, górne ograniczenie $\Delta(r)\le Cr/\log r$. Dotyczy ono wszystkich dostatecznie dużych rzędów. W etapie 35 po prawej stronie występowało $Cr/\log\log r$. Argument nie wymaga RH.

Razem z osobnym [etapem 66](../audit-66/Sra_etap66.pdf) przedział przyjmuje postać

$$
0{,}44\,\frac{r}{\log r\,\log\log r}
\le \Delta(r) \le C\frac{r}{\log r}.
$$

Współczynnik $C$ i próg początkowy nie są wyznaczone. Nadal trzeba udowodnić dodatnią dolną granicę dla $\Delta(r)\log r/r$ lub wskazać przeszkodę w jej istnieniu. Nie ma formalizacji w Lean ani niezależnej recenzji.

## Jak sprawdzić argument

| Fragment | Przedmiot kontroli |
|---|---|
| §§1–4 | **A** to [twierdzenie 1, część druga, etap 35](../Sra_theta_modul.md) o dużym minorze z lukami. **B** wynika z [części III etapu 65](../upper-bound/Sra_dowod.pdf), zwłaszcza §§2–4 i 16. Potrzeba norm i współczynników rekurencji w zerze. |
| §§5–7 | Dwa dodatnie przyrosty, średnia po drogach i kontrola minorów przy zmianie poziomu. |
| §§8–10 | Ułamek z jednowyrazowym licznikiem przy jednoczesnej zmianie poziomu o dwa i rozmiaru o jeden. |
| §§11–13 | Odjęcie w tej samej bazie, zera w trójkącie, powrót do pochodnych i porównanie z dolną granicą minora. |
| §14 | Istnienie ujemnego wyznacznika na prawostronnym otoczeniu zera z wyłączeniem samego zera. |
| §§15–17 | Osobny wynik o odzyskiwaniu jądra z całek. Tu używamy też oszacowań po każdej ustalonej liczbie pochodnych z III §16. |
| §§18–19 | Testy skończone, ich zakres i otwarta kwestia znaków. |

W §§15–17 z pierwszych $2q$ całek w zerze powstaje funkcja całkowita $S_q$. Przy wymienionych założeniach przybliża ona $S$ na zwartych podzbiorach obszaru $|\Im\sqrt t|<1/(2\sqrt2)$. W szczególności kontrolujemy jednocześnie błędy bezwzględne współczynników Taylora do stopnia $\nu_q/32$, gdzie $\nu_q=2q/A_{2q}$ i $\pi A_{2q}e^{2A_{2q}}=2q$. Z tych oszacowań nie wynika jeszcze zachowanie znaków minorów.

## Powtórzenie testów

W katalogu tego suplementu, w środowisku z Pythonem 3, można wykonać poniższe polecenia.

~~~sh
sha256sum --quiet -c SHA256SUMS
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install sympy==1.14.0 python-flint==0.9.0
python3 check67.py
python3 kernel67.py
~~~

[Algebra na dokładnych ułamkach](checks67.log) obejmuje pięć układów, 54 kroki porównania funkcji wymiernych oraz 1513 minorów, w tym 744 niezerowe. Układy są syntetyczne. Małe liczby służą kontroli tożsamości.

[Obliczenie dla pełnego jądra](kernel67.log) korzysta z arytmetyki przedziałowej Arb przy 1280 bitach precyzji. Dla $q=4,8,\ldots,32$ zestawia błędy wartości w zerze, pierwszej pochodnej i maksimum wśród dziewięciu współczynników Taylora, łącznie z wyrazem stałym. Używa 32 odcinków na przedziale od 0 do 2 w zmiennej $u=\sqrt t$, 24 składników i wielomianów do stopnia 383. Oszacowania ogonów i dysków są w §18.

Macierz układu wyznaczającego moniczny wielomian ma wpisy $a_{2q-i-j}$ dla $0\le i,j<q$, a prawa strona ma wpisy $-a_{q-i}$. Wielomian wyznacza dalsze wyrazy przez redukcję modulo $Q_q^{2q}$. Kod korzysta z tego opisu bez wyznaczania wartości własnych. Wynik przy $q=32$ daje błąd wartości w zerze poniżej $9{,}04\cdot10^{-23}$, podczas gdy maksimum dla stopni od 0 do 8 jest między $0{,}672$ i $0{,}673$. Obliczenie nie ustala progu asymptotycznego ani wartości $m_{\rm Sra}(r)$.

Do ponownego złożenia PDF potrzeba XeLaTeX, fontów Liberation Serif i Lato oraz standardowych pakietów LaTeX wymienionych w źródle.

~~~sh
xelatex -interaction=nonstopmode -halt-on-error Sra_etap67.tex
xelatex -interaction=nonstopmode -halt-on-error Sra_etap67.tex
~~~

