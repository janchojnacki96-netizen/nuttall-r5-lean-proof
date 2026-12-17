# Alfa CLXXXIV · wybór miejsca z kontrolą względną sumy faz

17 grudnia 2026 · B · [Pierwsza wersja](ALFA_CLXIX.md) · [Wspólna całka](ALFA_CLXXXV.md)

**Lemat holomorficzny.** Niech $P_r$ będzie holomorficzna i ograniczona w prawej półpłaszczyźnie. Dla $0\le\gamma<1/2$ załóżmy
$$
 \log^+\|P_r\|_\infty+\log^+(1/|P_r(1)|)\le r^{\gamma+o(1)} .
$$
Niech $w_r(h)$ spełnia założenia o łuku i siatce z CLXIX, z $\Re w_r\ge T^{-A}$, $T=\log r$. Można wybrać punkt **po zaokrągleniu** $w=w_r(h)$ oraz stałe $B,C$ tak, że
$$
 |\log|P_r(w)||\le r^{\gamma+o(1)},\qquad
 \left|\frac{P_r(w+\Delta)}{P_r(w)}-1\right|
 \le\exp(r^{\gamma+o(1)}|\Delta|)-1
 \quad (|\Delta|\le T^{-B}/C).\tag{184.1}
$$
Wykładnik $o(1)$ jest jednostajny w tym dysku. Można ograniczyć wybór do dowolnego krótkiego przedziału, na którym graniczna pochodna części urojonej ma moduł oddzielony od zera.

## 1. Mały dysk z kontrolą liczby zer

Dzielimy przez $\max(1,\|P_r\|_\infty)$. Dla unormowanej $P$ mamy $|P|\le1$. Argument z prostokątem CLXIX na środkowej połowie łuku daje $w_0$ z $-\log|P(w_0)|\le H$, $1\le H=r^{\gamma+o(1)}$ w sensie osłony górnej. Wprowadzamy zmienną $\zeta=(w-w_0)/R$, gdzie $R=T^{-A}/8$. Dysk $|\zeta|\le4$ jest w dziedzinie. Liczba zer z krotnościami w $|\zeta|\le2$ nie przewyższa $H/\log(3/2)$. Rzeczywiście dzielimy przez czynniki
$$
 b_a(\zeta)=\frac{3(\zeta-a)}{9-\bar a\zeta}
$$
dla wszystkich tych zer. Ich moduł jest 1 na okręgu promienia 3 i $\le2/3$ w zerze, a iloraz $G$ ma moduł $\le1$ przez zasadę maksimum. Zarazem $|G(0)|\ge e^{-H}$ i $G$ nie ma zer na dysku promienia 2. Stąd na $|\zeta|\le1$ mamy
$$
 -\log|G|\le 3H,\qquad |G'/G|\le C_0 H .
$$
Pierwsze oszacowanie wynika z jądra Poissona na dysku promienia 2, drugie z różniczkowania tego samego wzoru i równań Cauchy'ego–Riemanna.

## 2. Wybór z małą sumą odwrotności odległości

W $|\zeta|\le1/4$ łuk obejmuje wykres nad przedziałem części urojonej $I$ długości oddzielonej od zera. Wynika to ze wspólnej osłony pochodnej i dolnej osłony pochodnej urojonej po przeskalowaniu obu osi przez $R$. Dla $N$ zer z §1 usuwamy z $I$ przedziały o promieniu $|I|/(8(N+1))$ wokół ich rzutów. Pozostaje co najmniej połowa długości. Całka z $1/|y-\Im a|$ na pozostałym zbiorze jest $O(1+\log(N+1))$, także dla rzutów spoza $I$. Przez uśrednienie wybieramy $\zeta_*$ na łuku z
$$
 \sum_a|\zeta_*-a|^{-1}\le C_1 N(1+\log(N+1)).
$$
Każda odległość jest $\gtrsim 1/(N+1)$. Przy zaokrągleniu ruch w skali $\zeta$ wynosi $r^{-1+o(1)}$, więc obie osłony utrzymują się z czynnikiem 2. Stąd $-\log|P(\zeta_*)|\le 3H+O(N\log(2+N))$, w zapisie z przeskalowanym argumentem.

## 3. Cały dysk, również przez zera

Przy $|\delta|\le1/4$ dla każdego czynnika iloraz $b_a(\zeta_*+\delta)/b_a(\zeta_*)$ różni się od 1 o co najwyżej $C_2|\delta|(1+|\zeta_*-a|^{-1})$ przez dokładny wzór ułamkowy. Dla $G$ używamy całki z $G'/G$. Z nierówności
$$
 \left|\prod(1+z_i)-1\right|\le\exp\left(\sum|z_i|\right)-1
$$
oraz $\delta=\Delta/R$ otrzymujemy (184.1). Dzielimy tylko przez wartości w wybranym punkcie. Dowód działa również wtedy, gdy w większej części dysku występują zera. To ważne dla porównania błędu z gaussowskim spadkiem poza najwęższym oknem.
