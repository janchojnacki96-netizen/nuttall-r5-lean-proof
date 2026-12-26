# Lambda XIV b. Dwie fazy w wadze arytmetycznej i dodatkowe pełne wiersze DNR

26 grudnia 2026 · projekt do niezależnego audytu · [certyfikat](check_lambda_XIV.py) · [pierwsze wyrównanie](LAMBDA_XIV.md)

**Wynik.** W normalizacji [VI §1](LAMBDA_VI.md), dla całkowitych indeksów,

$$
 \boxed{D(n,r)>0\quad\text{dla }n\ge0,\quad 1\le r\le9\,575\,083\,084\,445.}
$$

To o 3 306 111 759 pełnych wierszy więcej niż w [XIII c](LAMBDA_XIIIc.md). Dowód zachowuje dwa podstawowe wejścia zewnętrzne, [weryfikację Platta i Trudgiana, twierdzenie 1](https://arxiv.org/pdf/2004.09765#page=2) do $H=3\,000\,175\,332\,800$ oraz [bezwarunkowy wzór Guinand–Weila, Carneiro i Chirre, lemat 4](https://arxiv.org/pdf/1702.04099#page=9). Nie używa ArithmeticBound, GainLowerBound, RH ani żadnego wniosku z nowego kryterium w XIV.

## 1. Dwie niezależne fazy

Przyjmujemy autokorelację $G_L$ z XIII c (1) i parametr $d=1/2-e$. W XIII c wszystkie współczynniki przy $\cos(jTu)$ korzystały z jednej wagi. Wprowadzamy powolną drugą fazę $x=\omega u$, $\omega=24/(5L)$. Współczynniki otrzymane przez poszukiwanie numeryczne traktujemy odtąd jako następujące **dokładne** liczby wymierne. Tabela zawiera $10^8 A_{jh}$.

| $j$ | $h=0$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 23346113 | 39736187 | 24224323 | 10021380 | 2436815 | 237182 | 0 |
| 1 | 39644744 | 67268823 | 40500150 | 16258710 | 3665862 | 282889 | 16543 |
| 2 | 23848794 | 39974249 | 22999149 | 8259467 | 1346018 | 0 | 49293 |
| 3 | 9446054 | 15355720 | 7889399 | 2059185 | 0 | 0 | 83021 |
| 4 | 1967189 | 2926234 | 1045469 | 0 | 0 | 165121 | 77280 |
| 5 | 31442 | 0 | 0 | 170160 | 291739 | 191706 | 35335 |
| 6 | 0 | 88638 | 253039 | 324308 | 231440 | 76070 | 2865 |
| 7 | 30153 | 101406 | 141343 | 118153 | 50003 | 2084 | 0 |

Definiujemy

$$
 P_j(x)=\sum_{h=0}^6 A_{jh}\cos(hx),\qquad
 P(y,x)=\sum_{j=0}^7P_j(x)\cos(jy),\qquad
 g(u)=\frac{G_L(u)}{\cosh(du)}P(Tu,\omega u).
$$

Potrzebujemy trzech różnych własności.

1. Każde $A_{jh}\ge0$. Przesunięcia transformaty Fouriera mają nieujemne wagi, bo iloczyn cosinusów jest średnią dwóch cosinusów.
2. Dla każdej rzeczywistej pary $y,x$ zachodzi $P(y,x)>0$. Stąd w sumie po liczbach pierwszych można opuszczać wyrazy. Ponadto $P_0(x)>0$ jako średnia po $y$.
3. Dla każdego $x$ zachodzi $P_1(x)>0$. Dzięki temu wolno obniżyć iloraz funkcji hiperbolicznych przy wybranej czwórce zer już po zsumowaniu powolnych przesunięć.

Dwie ostatnie nierówności sprawdza certyfikat z §5. Nie zakładamy dodatniości wszystkich funkcji $P_j$. W szczególności permutowanie pomiędzy trzema powyższymi zastosowaniami bez dowodu ich przesłanek mogłoby zmienić znak.

## 2. Dwa kroki po pierwszym kroku XIII c

Piszemy $\rho=1/2+\mu+i\gamma$. Z pierwszego wiersza tabeli w XIII c wiemy, że $|\mu|<1/2-0.00581$ dla $|\gamma|\le226\,000\,000\,000\,000$. W każdym z poniższych wierszy zakładamy $|\mu|\le1/2-e$ do wysokości $U$ i wykażemy $|\mu|<1/2-\delta$ do wysokości $Y$. Dla uproszczenia wysokości w tabeli są w jednostkach $10^{12}$.

| $U/10^{12}$ | $Y/10^{12}$ | $e$ | $\delta$ | $L$ | dolna granica zapasu w (4) |
|---:|---:|---:|---:|---:|---:|
| 226 | 22 | 0.00581 | 0.00715 | 400 | 0.1797 |
| 22 | 3.05 | 0.00715 | 0.00782 | 363 | 0.0401 |

Wystarczy rozważyć hipotetyczne zero o $\gamma=T\in(H,Y]$ i $\mu\ge1/2-\delta$. Dla $\widehat g(t)=\int g(u)e^{itu}du$ każdy składnik $\Re\widehat g(\gamma-i\mu)$ do wysokości $U$ jest nieujemny, nawet po rozdzieleniu na przesunięcia. Istotnie transformatę $G_L(u)\cosh(\mu u)/\cosh(du)$ przesuwamy o częstości $\pm jT\pm h\omega$, a przy $|\mu|\le d$ jest ona nieujemna przez XIII c §1. Suma wag przesunięć jest mniejsza niż 5.

**Ogon.** Dla $|\gamma|>U$ mamy $|\gamma\pm jT\pm h\omega|\ge|\gamma|/40$, gdyż $U/(U-7Y-0.1)<40$. W dowodzie XIII c (3) wystarczy zastąpić 10 przez 42, ponieważ $2\exp(eL)<42$. W rekurencji $C_0=42$, $C_j=42+\sum_{s=1}^j {j\choose s}2^{-s}C_{j-s}$ wszystkie $C_j<5000$ dla $j\le4$. Granica 30 dla jednostronnych pochodnych $G_L$ pozostaje ważna. Po czterech całkowaniach przez części, łącznie z trzema możliwymi skokami pochodnej trzeciej, dostajemy dla częstości $t\ne0$ majorantę $10^{11}|t|^{-4}$, gdyż $(2\cdot400\cdot16+6\cdot8)30\cdot5000<10^{11}$. Z $\sum_{|\gamma|\ge2}\gamma^{-2}<3$ z XIII c §3 koszt ogona wynosi najwyżej $3\cdot5\cdot10^{11}40^4/U^2<10^{-7}$.

**Wybrana czwórka.** W każdym z czterech odbić wybieramy z $j=1$ przesunięcie kasujące szybką częstość. Pozostawiamy wszystkie powolne przesunięcia $h\omega$. W sumie po zerach dostajemy dolną granicę

$$
 4\int_0^L G_L(u)P_1(\omega u)\frac{\cosh(\mu u)}{\cosh(du)}du-10^{-7}
 \ \ge\ 4\int_0^L G_L(u)P_1(\omega u)\exp((e-\delta)u)\,du-10^{-7}.
 \tag{1}
$$

Ostatnia nierówność wynika z $\mu\in[1/2-\delta,d]$ i §1 pkt 3.

**Bieguny.** W części biegunowej wzoru jawnego odpowiedni wyraz $j=0$ ma czynnik $P_0(\omega u)$. Iloraz $\cosh(u/2)/\cosh(du)$ jest niemalejący i nie przekracza $\exp(eu)<21$ na $[0,L]$. Iloczyn z $G_L$ ma wahanie całkowite najwyżej 42. Po rozpisaniu pozostałych harmonik na częstości $jT\pm h\omega$ i całkowaniu przez części ich koszt jest najwyżej $4\cdot5\cdot84/(H-0.1)<10^{-7}$. Zatem wkład obu biegunów nie przekracza

$$
 4\int_0^L G_L(u)P_0(\omega u)\exp(eu)\,du+10^{-7}.
 \tag{2}
$$

## 3. Składowa gamma i wspólna faza kolejnych potęg

Niech $J$ będzie funkcją z XIII c §4, dotyczącą wagi $G_L(u)/\cosh(du)$ bez obu przesunięć. W części gamma mamy sumę średnich $J(jT+h\omega)$ i $J(jT-h\omega)$ z wagami $A_{jh}$. Dla $j\ge1$ z (5) w XIII c otrzymujemy

$$
 J(jT\pm h\omega)\le\log(jY/(2\pi))+2\cdot10^{-6}.
$$

Wystarczy dodać $0.1/H$ do oszacowania poprawki przy logarytmie i korzystać z $|jT\pm h\omega|\ge H-0.1$ (w oszacowaniu od góry przez $jY+0.1$ mianownik jest przynajmniej $H$). Dla $j=0$ nie wystarcza już samo $J(0)$. Z reprezentacji całkowej digammy

$$
 J(t)-J(0)=2\int_0^\infty
 \frac{e^{-u/2}G_L(u)(1-\cos(tu))}
 {(1-e^{-2u})\cosh(du)}du\le18t^2.
$$

Istotnie $1-\cos(tu)\le t^2u^2/2$ i $(1-e^{-2u})^{-1}\le1+1/(2u)$, a całka z $(u^2+u/2)e^{-u/2}$ wynosi 18. Stąd na mocy XIII c §5 całą część gamma ogranicza z góry

$$
 \Gamma_+=\sum_h A_{0h}(-4.10+18h^2\omega^2)
  +\sum_{j=1}^7\sum_h A_{jh}\left(\log(jY/(2\pi))+2\cdot10^{-6}\right).
 \tag{3}
$$

Z nieujemnej sumy po potęgach liczb pierwszych zatrzymujemy $p=2,3,5,7$ oraz wykładniki $1\le l\le8$. Dla każdej z tych podstaw i każdego $y=T\log p$ wkład wynosi co najmniej

$$
 \sum_{l=1}^8\frac{4\log p}{p^l+1}
 \left(1-5(l\log p/L)^2\right)P(ly,l\omega\log p).
$$

Użyliśmy $d\le1/2$, dolnego ograniczenia $G_L$ z XIII c §1 i dodatniości całego $P$. Dla obu wartości $L$ powyższe sumy przekraczają odpowiednio $0.750,0.290,0.090,0.045$. Zysk łączny przekracza 1.175. Kontrola uwzględnia, że kolejne potęgi mają tę samą fazę bazową mnożoną przez $l$.

## 4. Sprzeczność i przejście do DNR

Z (1)–(3) i wzoru Guinand–Weila, w konwencji XIII c (4), wynikałoby

$$
 4\int_0^L G_L(u)
  \left(P_1(\omega u)\exp((e-\delta)u)-P_0(\omega u)\exp(eu)\right)du
 \le \Gamma_+-1.175+10^{-5}.
 \tag{4}
$$

W obu etapach lewa strona przekracza prawą, jak podaje dokładny rachunek w §5. Zatem w ostatnim zakresie $H<|\gamma|\le 3\,050\,000\,000\,000$ mamy $2|\mu|<b_0=0.98436$. Powyżej tej wysokości wystarcza $2|\mu|<1$ i $b_0Y>H$. Łącznie

$$
 2\arctan\frac{|\mu|}{|\gamma|}<\frac{b_0}{H},\qquad
 \frac{2|\mu|}{\gamma^2+\mu^2}<\frac{b_0}{H^2}.
$$

Dla $R=9\,575\,083\,084\,445$ zachodzi $(R+1)b_0<\pi H<(R+2)b_0$. Jak w XIII c §7, każda para liter sprzężonych ma teraz dodatnie kolejne wyznaczniki trójdiagonalne aż do $R$, ponieważ $\sin((r+1)\theta)>0$ przy $r\le R$ i $0<\theta<b_0/H$. Wszystkie minory tych rzędów są nieujemne przez rozcięcie w pierwszym miejscu, w którym listy wierszy i kolumn się różnią. Cauchy–Binet i przesunięcie indeksów w pierwszych $n$ czynnikach daje ściśle dodatni wkład utrzymujący się w granicy. Otrzymujemy zadeklarowany wynik dla każdego całkowitego $n\ge0$. Nie przesuwamy w ten sposób liczby pełnych kolumn z VII c.

## 5. Co dokładnie sprawdza certyfikat

[Skrypt](check_lambda_XIV.py) wymaga tylko standardowej biblioteki Pythona i sąsiedniego [skryptu XIII](check_lambda_XIII.py). Wykonuje najpierw certyfikat XIII c, z którego wykorzystujemy pierwszy etap. Nowe oszacowania opierają się na liczbach całkowitych i ułamkach. Wypisywane liczby dziesiętne tylko prezentują zaokrąglone granice.

- Podstawiamy $X=(1+\cos y)/2$, $Z=(1+\cos x)/2$ i rozwijamy wielomiany Czebyszewa $T_j(2X-1),T_h(2Z-1)$ w bazie Bernsteina odpowiednio stopnia 7 i 6. Obie macierze zmiany bazy mnożymy przez wspólne dodatnie mianowniki. Z dodatniości każdego współczynnika na prostokącie wynika dodatniość wielomianu. Podziały przez połowienie w obu kierunkach kończą się na 196 prostokątach, do głębokości 6. Dla $P_1$ wystarcza 6 odcinków.
- Dla każdej małej liczby pierwszej ograniczamy $\cos(hl\omega\log p)$ przez wielomiany Taylora stopnia 22 i 24 w końcach wymiernego przedziału. Argument jest w $[0,1.5]$. Do sumowania przy $\cos(jly)$ używamy osobnych przedziałów dla rzeczywistych współczynników i odejmujemy od wyrazu stałego sumę błędów. To ważne, ponieważ $\cos(jly)$ może być ujemny. Po zmianie na bazę Bernsteina stopnia 56 otrzymujemy odpowiednio 6, 5, 4 i 4 odcinki dla obu $L$.
- W (4) po zmianie $z=u/L$ całkujemy dokładnie wielomian (1) z XIII c razy część rzeczywistą szeregu wykładniczego do stopnia 124 z argumentem $(x+24hi/5)z$. Dla $x=(e-\delta)L$ lub $eL$ moduł współczynnika jest poniżej 30, a część rzeczywista poniżej 3. Całkowa reszta Taylora na odcinku jest co najwyżej $21\cdot30^{125}/125!$ w module. Po scałkowaniu ta sama granica wystarcza, bo $0\le G_L\le1$. W pierwszym etapie otrzymujemy lewą stronę większą niż 84.83877 i prawą mniejszą niż 84.65902. W drugim granice wynoszą odpowiednio 78.62930 i 78.58919.

Dobór współczynników wykonano numerycznie przez maksymalizację zapasu w (4) przy skończonych ograniczeniach na obu fazach. Nie przyjmujemy optymalności znalezionej tabeli. Do sprawdzenia wyniku wystarczają powyższe rachunki dla wpisanych ułamków.
