# Etap 66. Deficyt Sry i granica metody konturowej

[Suplement w PDF, 11 stron](Sra_etap66.pdf) · [Pełny tekst](Sra_etap66.md) · [Źródło XeLaTeX](Sra_etap66.tex) · [Skrypt](check66.py) · [Dziennik](checks66.log)

**Wewnętrzny audyt i projekt wzmocnienia.** Odniesieniem jest [50-stronicowy tekst etapu 65](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/5bf5d90fb7bfea35ced2b1c0dd3fe1299811a1bf/papers/sra-linear-bound/upper-bound/Sra_dowod.pdf). W jego oznaczeniach deficyt $\Delta(r)=2r-m_{\rm Sra}(r)$ mierzy liczbę całkowań zaoszczędzonych względem $2r$.

## Dwa różne wyniki

**A. Deficyt.** Przy poprawności lematów z pracy bazowej nowa droga w dziedzinie theta daje

$$
\liminf_{r\to\infty}\frac{\Delta(r)\log r\,\log\log r}{r}\ge \sqrt2\,\pi-4.
$$

Dla wszystkich dostatecznie dużych rzędów można wtedy przyjąć współczynnik $0{,}44$ zamiast $1/16$ przed wyrażeniem $r/(\log r\,\log\log r)$ pod znakiem części całkowitej. Zmienia się współczynnik, a skala oszacowania pozostaje ta sama. Próg może być bardzo duży. W §10 jest przykład, w którym pomocnicza nierówność dla tych parametrów zawodzi.

**B. Granica określonej metody.** Paragrafy 8–9 zawierają osobny dowód dla dowolnego holomorficznego końca całki spełniającego trzy warunki z §8. Przy tej samej rodzinie dysków i tej samej cenie przenoszenia błędu nie można w ten sposób uzyskać większej granicznej stałej przez zmianę samego końca całki. Dowód wykorzystuje lemat Schwarza dla funkcji $\cosh\sqrt{Q}$. Nie otrzymujemy stąd górnego ograniczenia rzeczywistego deficytu.

| Fragment | Przedmiot kontroli |
|---|---|
| §§1–3 | Jeden wiersz rekurencji, jednostajny ogon, ilorazy i zmiana liczby rzędów |
| §§4–6 | Zmiana drogi dla małych kątów, dwa łączniki i dziedzina theta |
| §§7–8 | Porównanie fazy z kosztem rekurencji oraz wniosek A |
| §§8–9 | Dokładne założenia i dowód B |
| §10 | Stałe, testy punktowe i przypadki z niewłaściwym znakiem |

## Odtwarzanie

W katalogu tego suplementu uruchom poniższe polecenia. Potrzebny jest Python 3 z python-flint 0.9.0 i SymPy 1.14.0. Program nie wyznacza wartości $m_{\rm Sra}(r)$.

~~~sh
sha256sum --quiet -c SHA256SUMS
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 check66.py
~~~

Pełna kontrola [wcześniejszych programów](../upper-bound/README.md) wymaga dodatkowo g++ z C++17 i UBSan. Po pobraniu obu katalogów można ją powtórzyć w tym samym środowisku.

~~~sh
(cd ../upper-bound && sha256sum --quiet -c SHA256SUMS && bash check_all.sh)
~~~

PDF składa się dwoma wywołaniami XeLaTeX dla Sra_etap66.tex z fontami Lato i Liberation Serif. Kontrole kodu i audyt wybranych przejść pozostawiają otwartą niezależną recenzję całości. Praca nie jest sformalizowana w Lean.
