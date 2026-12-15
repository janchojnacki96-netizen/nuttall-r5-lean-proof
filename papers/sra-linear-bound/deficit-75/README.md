# Etap 75. Próg znaków dla jądra Sry

[Dowód, 25 stron PDF](Sra_etap75.pdf) · [Tekst na GitHubie](Sra_etap75.md) · [Źródło XeLaTeX](Sra_etap75.tex)

**Wynik warunkowy.** W [etapie 74](../deficit-74/README.md) stała 1,36565198348689… pochodziła z modelu porównawczego. Tu przedstawiamy argument, że ten sam współczynnik obowiązuje dla minimalnej liczby całkowań $m(r)$ jądra $S(t)=\Phi(\sqrt{t})$. Minimum obejmuje wszystkie rzędy do $r$ i wszystkie pary ściśle rosnących ciągów węzłów nieujemnych. Dokładna definicja jest w §1.

Dla $R=\log r$, $L=\log R$, $D_r=(2r-m(r))RL/r$, $y_0=\pi/\sqrt{8}$ i $d=y_0-1$ otrzymujemy

$$\lim_{r\to\infty}\left(R[D_r-4Lz(L-\log y_0)]-4dL\right)=1{,}36565198348689\ldots$$

Funkcję $z$ wyznacza równanie na pierwszej stronie. Należy zachować pełną funkcję, ponieważ skończona liczba wyrazów jej rozwinięcia nie wystarcza do wyznaczenia tej granicy.

## Jak sprawdzić argument

| Miejsce | Co wymaga kontroli |
|---|---|
| §§1–5 | Zakres wcześniejszych znaków i przejście do norm oraz śladów |
| §§6–8 | Obrót promienia całki gamma przed oszacowaniem modułu |
| §§9–12 | Położenie minimum na brzegu i zachowanie wszystkich znaków |
| §§13–17 | Porównanie norm w jednym punkcie i dokładna tożsamość (14) dla zmiennych wielomianów |
| §§18–20 | Przejście od małych stopni do dużych oraz oszacowanie wyznacznika przez średnią na półsferze |
| §§21–24 | Sprzeczność z dolną granicą energii transformaty w tym samym paśmie |

Korzystamy z [wersji odniesienia](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/e80820d0cb28a0e44429f9adde8f2e5ee0f9f69b/papers/sra-linear-bound). Kluczowe wejścia to [65](../upper-bound/Sra_dowod.pdf), [66](../audit-66/Sra_etap66.pdf), [69](../deficit-69/Sra_etap69.pdf), [70](../audit-70/Sra_etap70.pdf), [72](../deficit-72/Sra_etap72.pdf), [73](../deficit-73/Sra_etap73.pdf) i [74](../deficit-74/Sra_etap74.pdf) wraz z ich zależnościami. Argument nie wymaga RH. Pozostaje projektem do niezależnego audytu analitycznego. Brakuje formalizacji w Lean oraz jawnego progu liczbowego.

## Kontrole odtwarzalne

[Dolne oszacowanie](lower75.py) · [Wynik](lower75.log) · [Ruchoma baza](moving75.py) · [Wynik](moving75.log) · [Sumy kontrolne](SHA256SUMS)

Użyto Pythona 3.12 na Linuksie bez optymalizacji. W katalogu etapu można wykonać

~~~sh
python3 -m pip install sympy==1.14.0 python-flint==0.9.0
sha256sum -c SHA256SUMS
python3 lower75.py | cmp - lower75.log
python3 moving75.py | cmp - moving75.log
~~~

Pierwszy skrypt porównuje 36 par wielomianów, sprawdza rachunek symboliczny i 640 próbek położenia końca w arytmetyce przedziałowej przy zerowym argumencie jądra. Drugi sprawdza 225 przykładów wymiernych oraz 1350 przypadków obcięcia szeregu. Są to kontrole skończone. Nie potwierdzają jednostajności oszacowań ani wartości $m(r)$ dla zadanego $r$.

PDF można zbudować przez dwukrotne uruchomienie XeLaTeX na źródle z fontami Lato i Liberation Serif.
