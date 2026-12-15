# Etap 73. Pierwsza poprawka poza szeregiem etapu 72

[PDF, 26 stron](Sra_etap73.pdf) · [Tekst na GitHubie](Sra_etap73.md) · [Źródło XeLaTeX](Sra_etap73.tex) · [Kod](check73.py) · [Dziennik](checks73.log)

**Projekt dowodu warunkowego.** Dla dostatecznie dużych rzędów pełny model etapu 72 zaniża liczbę zaoszczędzonych całkowań. Wyznaczamy pierwszy wyraz tej różnicy. Wniosek opiera się na przesłankach z §1 i wymaga niezależnego audytu analitycznego. W argumentacji nie przyjmujemy hipotezy Riemanna.

## Wynik

Niech $m(r)$ będzie minimalną liczbą całkowań jądra $S(t)=\Phi(\sqrt t)$ zapewniającą znaki wszystkich minorów do rzędu $r$ według §1. Liczbę całkowań zaoszczędzonych względem $2r$ oznaczamy przez $\Delta(r)=2r-m(r)$. Niech $R=\log r$, $L_r=\log R$, $y_0=\pi/(2\sqrt{2})$, $X_r=L_r-\log y_0$. W modelu etapu 72 mamy $\Delta_{72}(r)=4r z(X_r)/R$, gdzie dla $X>0$ funkcję $z$ określa jedyne dodatnie rozwiązanie równania

$$
Xz=\sqrt{y_0^2+z^2}-1-z\operatorname{arsinh}(z/y_0).
$$

Przy założeniach z §1, dla całkowitych $r\to\infty$,

$$
\frac{R^2}{r}\left(\Delta(r)-\Delta_{72}(r)\right)
=\sqrt{2}\,\pi-4+O\left(\frac{1}{L_r}\right).
$$

Stała po prawej wynosi około **0,442882938158**. Błąd w etapie 72 był zbyt duży do rozpoznania tej różnicy. Kluczowym krokiem jest uzyskanie z obu stron dokładności $O(U/\ell)$ we wzorze (2) w skali pomocniczej. Po jej uzyskaniu główny współczynnik wynika z przeliczenia zmiennej w §22.

W normalizacji $D_r=\Delta(r)R L_r/r$ nowa poprawka ma postać $(\sqrt{2}\,\pi-4)L_r/R$. Współczynnik następnego składnika przy samym $1/R$ pozostaje otwarty. Brakuje też jawnego progu dla $r$ oraz stałej w reszcie. Wynik nie wyznacza dokładnego minimum dla zadanego skończonego rzędu.

## Mapa argumentu

| Fragment | Co warto sprawdzić |
|---|---|
| §§1–6 | Zapas na blokach i w pasie, rozdzielenie małych kątów oraz dolna granica oszczędności. |
| §§7–10 | Kontrola pochodnych zależna od punktu. Waga w całce Laplace’a ogranicza koszt wydłużenia przedziału. |
| §§11–13 | Trzy rodzaje różnic przy zmianie stopnia i poziomu. W kroku zmiany poziomu występuje minus. |
| §§14–18 | Wspólne okno, pełny czynnik Gaussa i okrąg z §17. Tłumienie dla niższych stopni przewyższa wzrost pozostałych czynników. |
| §§19–21 | Ogony, kolejność wyboru stałych i sprzeczność z sygnałem theta w wąskim paśmie częstotliwości. |
| §22 | Zmiana skali i pierwszy wyraz różnicy względem pełnego modelu. |
| §§23–24 | Asymptotyka współczynników i reguła obcięcia zachowująca rząd błędu. Każda stała liczba wyrazów z czasem przestaje wystarczać. |
| §25 | Zakres obliczeń oraz rozdzielenie testów modelu od twierdzenia o wyznacznikach. |

Wersją odniesienia jest [f5eb15c](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/f5eb15c6de66b70d23bab79ad8348f6fedf7d246/papers/sra-linear-bound). Suplement korzysta z [etapu 65](../upper-bound/Sra_dowod.pdf), [66](../audit-66/Sra_etap66.pdf), [69](../deficit-69/Sra_etap69.pdf), [70](../audit-70/Sra_etap70.pdf), [71](../deficit-71/Sra_etap71.pdf) i [72](../deficit-72/Sra_etap72.pdf). Etap 73 nie ma formalizacji w Lean.

## Odtworzenie kontroli

Użyto Pythona 3.12 na Linuksie bez optymalizacji. W katalogu tego suplementu należy uruchomić

~~~sh
python3 -m pip install sympy==1.14.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 check73.py | cmp - checks73.log
~~~

Skrypt sprawdza na ułamkach 114 przejść dla pomocniczego jądra wielomianowego, w tym 48 zmian poziomu całkowania. Osobno kontroluje zaokrąglenia w 65 988 parach modelowych stopni, tożsamości okręgu, zmianę skali oraz 65 współczynników. Sześć obliczeń przedziałowych dla dużych wartości $\log r$ dotyczy samego przeliczenia skali. Nie obliczano w nich rzeczywistych minimów $m(r)$.

Odtworzono też wcześniejsze dzienniki. Do pełnej kontroli potrzebne są dodatkowe narzędzia z [instrukcji etapu 70](../audit-70/README.md).

~~~sh
bash ../audit-70/verify70.sh --full
(cd ../deficit-71 && sha256sum -c SHA256SUMS && python3 check71.py | cmp - checks71.log)
(cd ../deficit-72 && sha256sum -c SHA256SUMS && python3 check72.py | cmp - checks72.log)
~~~

PDF można złożyć przez dwukrotne uruchomienie XeLaTeX na Sra_etap73.tex z zainstalowanymi fontami Liberation Serif i Lato.
