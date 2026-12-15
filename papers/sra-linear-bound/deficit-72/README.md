# Etap 72. Pełne rozwinięcie deficytu Sry w potęgach odwrotności podwójnego logarytmu

[PDF, 25 stron](Sra_etap72.pdf) · [Tekst na GitHubie](Sra_etap72.md) · [Źródło XeLaTeX](Sra_etap72.tex) · [Tabela współczynników](coefficients72.csv) · [Kod](check72.py) · [Dziennik](checks72.log)

**Projekt dowodu warunkowego.** Przesunięcie w mianowniku z etapu 71 poprawnie odtwarza dwa pierwsze wyrazy. Przy trzecim daje błędny znak. Położenie minimum na konturze zmienia się z rzędem. Ten sam dodatkowy składnik pojawia się po stronie górnego ograniczenia dzięki uśrednieniu w zmiennej kwadratowej.

## Wynik

Niech $m(r)$ będzie minimalną liczbą całkowań jądra $S(t)=\Phi(\sqrt t)$ wymaganą dla znaków wszystkich minorów do rzędu $r$ zgodnie z §1. Kładziemy $\Delta(r)=2r-m(r)$, $y_0=\pi/(2\sqrt{2})$, $d=y_0-1$, $L_r=\log\log r$, $X_r=L_r-\log y_0$. Przy wynikach wcześniejszych prac wymienionych w §1 otrzymujemy

$$
\frac{\Delta(r)\log r}{4r}
=z(X_r)+O\left(\frac{1}{(\log r)^{1/40}L_r}\right).
$$

Dla $X>0$ funkcję $z(X)$ określa jedyne dodatnie rozwiązanie równania

$$
Xz=\sqrt{y_0^2+z^2}-1-z\operatorname{arsinh}(z/y_0).
$$

Reszta jest mniejszego rzędu od każdej ustalonej potęgi $1/L_r$. To wystarcza do wyznaczenia wszystkich współczynników w tej skali. Dla $D_r=\Delta(r)\log r\,L_r/r$ otrzymujemy

$$
D_r=C_0+\frac{C_1}{L_r}+\frac{C_2}{L_r^2}+O(L_r^{-3}).
$$

| Współczynnik | Samo przesunięcie | Równanie etapu 72 |
|---|---:|---:|
| $C_0$ | 0,4428829382 | 0,4428829382 |
| $C_1$ | 0,0465067454 | 0,0465067454 |
| $C_2$ | +0,0048836322 | **−0,0171904692** |

Dokładnie $C_2=4d(\log y_0)^2-2d^2/y_0$. Ujemna poprawka występuje o jeden rząd niżej od dodatniego $C_1$. Pozostaje więc w mocy wniosek etapu 71 o dochodzeniu do granicy od góry dla dostatecznie dużych rzędów.

## Jak sprawdzić argument

| Fragment | Kluczowy krok |
|---|---|
| §§1–3 | Jedno równanie i minimum przy $y=\sqrt{y_0^2+v^2}-v$. |
| §§4–8 | Zmienny koniec całki. Nierówność paraboliczna daje zapas na całej drodze. Oszacowanie obejmuje także pierwszą pochodną w zerze. |
| §§9–13 | Bliskie poziomy całkowania. Powiększenie przedziału wymaga ponownego oszacowania strat, w tym kosztu przesunięcia norm. |
| §§14–18 | Podstawienie $Y=x+x^2/(2\xi_0)$ zachowuje poprawkę w normalizacji i pozwala użyć jednego okna w całym paśmie. |
| §§19–21 | Średnia i wariancja przesuniętej wagi kontrolują sygnał theta. Sprzeczność ze zbyt długim zakresem znaków daje drugą stronę oszacowania. |
| §§22–24 | Wzór na dowolny współczynnik, promień zbieżności modelu i ograniczenie ogona. |

Wersją odniesienia jest [0f55e47](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/0f55e4720037db72175f46deb522adf7104f99f8/papers/sra-linear-bound). Suplement korzysta z [etapu 65](../upper-bound/Sra_dowod.pdf), [66](../audit-66/Sra_etap66.pdf), [69](../deficit-69/Sra_etap69.pdf), [70](../audit-70/Sra_etap70.pdf) i [71](../deficit-71/Sra_etap71.pdf). Nie zakłada RH. Te zależności oraz nowe oszacowania wymagają niezależnej recenzji. Etap 72 nie jest sformalizowany w Lean.

**Granice wniosku.** Szereg z §23 zbiega do funkcji modelowej. Dokładne $m(r)$ ma dodatkowy błąd z (1). Brak progu liczbowego dla $r$ i jawnej stałej w tym błędzie. Nie można z tej pracy odczytać dokładnego minimum dla zadanego skończonego rzędu. Wykładnik $1/40$ nie był optymalizowany.

## Kod, tabela i odtwarzanie obliczeń

Tabela zawiera w każdym wierszu współczynnik $C_m$ przy $L_r^{-m}$ w rozwinięciu $D_r$. Dla parzystych $m=2j$ podaje także wykładnik $2j+1$, współczynnik $c_j$ przy $X^{-2j-1}$ w funkcji $z$ i dokładny wielomian $c_j/y_0$ w zmiennej $x=d/y_0$. Nawiasy w kolumnach Arb opisują przedziały z błędem bezwzględnym.

Użyto Pythona 3.12 na Linuksie bez optymalizacji. W katalogu suplementu można odtworzyć wszystkie nowe kontrole bez zmiany zapisanej tabeli.

~~~sh
python3 -m pip install sympy==1.14.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 check72.py | cmp - checks72.log
~~~

Skrypt sprawdza rachunek symboliczny, oba wykładniki w 30 punktach, podstawienie szeregu do potęgi 33, osłonę ogona modelu dla pięciu argumentów i zgodność całej tabeli. Opcja --write-table odtwarza plik CSV. Skończone testy nie dowodzą oszacowań asymptotycznych.

Powtórzenie wcześniejszych sprawdzeń wymaga także narzędzi z [instrukcji etapu 70](../audit-70/README.md). Użyto tych samych wersji plików co w repozytorium.

~~~sh
(cd ../deficit-71 && sha256sum -c SHA256SUMS && python3 check71.py | cmp - checks71.log)
bash ../audit-70/verify70.sh --full
~~~

PDF można złożyć przez dwukrotne uruchomienie XeLaTeX na Sra_etap72.tex z zainstalowanymi fontami Liberation Serif i Lato.
