# Etap 71. Drugi wyraz deficytu Sry

[PDF, 22 strony](Sra_etap71.pdf) · [Tekst na GitHubie](Sra_etap71.md) · [Źródło XeLaTeX](Sra_etap71.tex) · [Sprawdzenia](check71.py) · [Dziennik](checks71.log)

**Projekt dowodu warunkowego do niezależnego audytu.** Dla jądra $S(t)=\Phi(\sqrt t)$ niech $m(r)$ oznacza najmniejszą liczbę całkowań dającą wymagane znaki wszystkich minorów do rzędu $r$, zgodnie z §1. Przy wynikach wcześniejszych prac wskazanych w tym paragrafie, dla $L_r=\log\log r$, otrzymujemy

$$
\frac{(2r-m(r))\log r\,L_r}{r}
= C_0+\frac{C_1}{L_r}+o(1/L_r),
\qquad C_0=\sqrt{2}\,\pi-4,\quad C_1=C_0\log\frac{\pi}{2\sqrt{2}}.
$$

Błąd po odjęciu $C_0$ ma więc dodatni wyraz główny $0{,}046506745388\ldots/L_r$. To usuwa z oszacowania etapu 70 dodatkowy czynnik $\log L_r$. Znak oznacza zbliżanie się do granicy od góry dla dostatecznie dużych rzędów. Wzór nie określa progu liczbowego, monotoniczności ani trzeciego wyrazu.

## Jak czytać dowód

| Fragment | Co wymaga kontroli |
|---|---|
| §§1–6 | Zmiana promieni w zależności od stopnia, zapas w nierówności parabolicznej i miejsce zmiany kierunku konturu. Stąd wynika dolna granica deficytu. |
| §§7–10 | Przejście do poziomu $m_0=2n-h_0$ daje w oszacowaniu normy czynnik $2^{-h_0}$. Obszar znaków ma dodatkowy poziom wymagany na brzegu. |
| §§11–13 | Przy stałym $m_0$ zmienia się stopień wielomianu. Tożsamość (10) odtwarza wszystkie $h_0$ początkowych całkowań. |
| §§14–18 | Uśrednienie w częstotliwości znosi potęgi w całce Laplace’a. Na brzegu pasa trzeba jednocześnie przesunąć punkt stacjonarny o wpływ średniej okna. |
| §§19–21 | Oba ograniczenia dają ten sam współczynnik w skali siodła. Po zmianie skali z ujemnej poprawki powstaje dodatnie $C_1$. Dalej podano zakres kontroli. |

## Zależności

Wersją odniesienia jest [86afd30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/86afd30a533a41671b38edef9c658d2c839d3427/papers/sra-linear-bound).

- [Etap 65](../upper-bound/Sra_dowod.pdf) obejmuje certyfikaty części I–II, rozwiązanie pomocnicze, operator i kontury w części III oraz kryterium wrońskianowe w części IV.
- [Etap 66](../audit-66/Sra_etap66.pdf) i [etap 70](../audit-70/Sra_etap70.pdf) dostarczają konstrukcji dla dużego parametru siodła. Używamy w szczególności (3) etapu 70 wraz z pierwszą pochodną oraz jego §§13–18.
- [Etap 69](../deficit-69/Sra_etap69.pdf) zawiera rachunek wielomianów i znaków, tożsamości operatorowe, transformację theta oraz osłony całkowe.

Dowód nie zakłada hipotezy Riemanna. Wcześniejsze wyniki analityczne i wspomagane komputerowo oraz ich wykorzystanie tutaj wymagają niezależnej recenzji. Etap 71 nie jest sformalizowany w Lean.

## Jak odtworzyć sprawdzenia

Użyto Pythona 3.12 na Linuksie. W katalogu tego suplementu należy uruchomić poniższe polecenia bez optymalizacji Pythona.

~~~sh
python3 -m pip install sympy==1.14.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 check71.py > /tmp/sra-check71.log
cmp /tmp/sra-check71.log checks71.log
~~~

Program sprawdza indeksy, dokładne tożsamości dla modelu wielomianowego, okno i wybrane nierówności dla parametrów. [SHA256SUMS](SHA256SUMS) obejmuje wszystkie pozostałe pliki tego katalogu. Log dokumentuje kontrole skończone. Nie potwierdza samodzielnie wniosku asymptotycznego.

Pełne odtworzenie kontroli wcześniejszych etapów wymaga sąsiednich katalogów i narzędzi opisanych w [instrukcji etapu 70](../audit-70/README.md). Użyto polecenia

~~~sh
bash ../audit-70/verify70.sh --full
~~~

Do składu PDF potrzebne są XeLaTeX, Liberation Serif i Lato. Źródło zawiera całą treść suplementu.

~~~sh
xelatex -halt-on-error Sra_etap71.tex
xelatex -halt-on-error Sra_etap71.tex
~~~
