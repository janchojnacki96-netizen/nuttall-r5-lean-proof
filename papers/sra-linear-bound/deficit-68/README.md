# Etap 68. Rząd deficytu Sry

[PDF, 20 stron](Sra_etap68.pdf) · [Pełny tekst](Sra_etap68.md) · [Źródło XeLaTeX](Sra_etap68.tex) · [Algebra](check68.py) · [Pełne jądro](kernel68.py)

**Projekt dowodu warunkowego do niezależnego audytu.** Niech $\Delta(r)=2r-m_{\rm Sra}(r)$. Przy założeniu H w §3 tej pracy nowy argument daje dla wszystkich dostatecznie dużych rzędów

$$
\Delta(r)\le C\frac{r}{\log r\,\log\log r}.
$$

W [etapie 67](../deficit-67/Sra_etap67.pdf) po prawej stronie występowało $Cr/\log r$. Przy poprawności nowego argumentu i H usunięcie dodatkowego logarytmu w gwarantowanej oszczędności jest niemożliwe, gdyż $\Delta(r)\log r/r\to0$.

## Który wynik od czego zależy

| Wniosek | Potrzebny argument |
|---|---|
| Górna granica deficytu w tym suplemencie | Oszacowania H dotyczące rzędów do połowy poziomu na krótkim odcinku. Paragraf 4 podaje przejście z [części III etapu 65](../upper-bound/Sra_dowod.pdf). |
| Dodatnia stała dolna i w konsekwencji rząd $r/(\log r\,\log\log r)$ | Potrzebny jest dodatkowo [wynik etapu 65 dla całej półosi](../upper-bound/README.md). |
| Stała $0{,}44$ w dolnej granicy dla dostatecznie dużych rzędów | Osobne [wzmocnienie z etapu 66](../audit-66/Sra_etap66.pdf). |
| Granica znormalizowanego deficytu lub jej dokładna wartość | Pozostają otwarte. |

Nowa górna granica nie wymaga wyniku o minorach z etapu 35. Z etapu 67 wykorzystano pomysł porównywania przybliżeń wymiernych. Potrzebne przejścia są wyprowadzone ponownie w §§9–11. Nie używamy hipotezy Riemanna. Brak formalizacji w Lean i niezależnej recenzji.

## Jak sprawdzić nowy krok

1. **Paragrafy 5–8.** Obie tożsamości zmiany poziomu są używane w tym samym punkcie $X=-1$. Jedna ogranicza iloraz normy i wartości wielomianu. Druga pozwala sumować moduły współczynników zmiany bazy bez straty. Przy różniczkowaniu funkcji $g$ wielomian jest ustalony w zerze.
2. **Paragrafy 9–12.** Wzór (14) identyfikuje dokładną poprawkę zależną od całek w zerze. Odwrócenie operatora całkowania w szeregu kosztuje co najwyżej $\exp(C_R\nu)$ na ustalonym dysku. W oszacowaniu (15) pozostaje zysk $h\log A$ w wykładniku.
3. **Paragrafy 13–16.** Interpolacja przenosi mały błąd z odcinka na dysk. Transformacja theta i Parseval wykluczają zbyt długi przedział małych współczynników. Argument działa nawet na rzadkim podciągu rzędów.
4. **Paragraf 17.** Wniosek dotyczy całego rzędu wzrostu. Nie wyznacza progu liczbowego ani optymalnej stałej.

## Odtwarzanie

Należy zachować sąsiedni katalog [deficit-67](../deficit-67/README.md). Skrypt kernel68.py importuje z niego [kernel67.py](../deficit-67/kernel67.py) w celu obliczenia całek wraz z oszacowaniami ogonów z §18 poprzedniego suplementu. W katalogu niniejszego suplementu, w środowisku z Pythonem 3, można wykonać poniższe polecenia.

~~~sh
sha256sum --quiet -c SHA256SUMS
(cd ../deficit-67 && sha256sum --quiet -c SHA256SUMS)
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install python-flint==0.9.0
python3 check68.py
python3 kernel68.py
~~~

[Kontrola na dokładnych ułamkach](checks68.log) obejmuje osiem modeli, 640 par przesunięć, 488 wierszy zmian bazy i 184 pary tożsamości przy całkowaniu od zera oraz jego odwróceniu. Do tego testu wystarcza standardowa biblioteka Pythona.

[Obliczenia przedziałowe](kernel68.log) wykorzystują Arb. Dla $n=8,12,\ldots,32$ sprawdzono 1323 wyznaczniki ze znakiem w zerze i zgodność przedziałów dla dziewięciu pochodnych włącznie z wartością funkcji. Sprawdzono także sześć bloków współczynników $S(-\rho z)$, gdzie $\rho=(\pi/8)^2$. Nie jest to weryfikacja całego odcinka w (2) ani dowód asymptotyki.

Ponowne złożenie tekstu wymaga XeLaTeX oraz fontów Liberation Serif i Lato.

~~~sh
xelatex -interaction=nonstopmode -halt-on-error Sra_etap68.tex
xelatex -interaction=nonstopmode -halt-on-error Sra_etap68.tex
~~~

