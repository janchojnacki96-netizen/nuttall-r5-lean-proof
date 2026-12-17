# Alfa CXXI · granica po wszystkich rzędach przy granicznej gęstości

17 grudnia 2026 · [Punkty 2, 5 i 7](STATUS.md#kolejnosc) · [Dane](ALFA_CIX.md) · [Wcześniejszy wynik](ALFA_CXVI.md) · [Dowód końcowy](ALFA_CXXVI.md)

**Twierdzenie CXXI.1, projekt do niezależnego audytu.** Niech $0<k<1/2$, $0<s<\sigma_k$ i $c=R_k(s)>0$, przy oznaczeniach (77.3)–(77.4). Przyjmujemy $b,\ell$ z (109.1), $Y=e^{t^k}$ oraz
$$
 f(t)=e^{-Y}+\sum_{n\ge n_0}d_n
       \exp\big(-n\ell(\log n)-e^{b(\log n)}Y\big),\qquad -1\le d_n\le1 .
$$
Wybieramy $n_0$ jak w CIX dla dodatniości. Zamiast warunków na mnożniki w CIX przyjmujemy tylko
$$
 \forall\,b_1>1\qquad \liminf_{X\to\infty}
        \max_{X<n\le b_1X}|d_n|>0 .\tag{121.1}
$$
Na podstawie założeń analitycznych LXXIX, w tym XX.2, XXIII i lokalnych deformacji LIII, otrzymujemy
$$
 \boxed{\lim_{r\to\infty}E_r=c,\qquad
 E_r=\frac{k\log r}{2r}\big(m_f(r)-2r\big).}\tag{121.2}
$$
W szczególności (116.1) wystarcza **bez** (116.3), ponieważ średnia kwadratów na każdym takim przedziale jest ograniczona przez kwadrat największego modułu. Dopuszczamy dowolne znaki i dowolne moduły ograniczone z góry i oddzielone od zera. Mogą też wystąpić zera. Na przykład przy $|d_n|=1$ tylko na kwadratach i $d_n=0$ poza nimi zachodzi (121.1), choć (116.1) nie zachodzi. Warunki dotyczą konkretnej siatki i kosztu z (109.1). Nie jest to twierdzenie o każdej siatce z $\tau/\Gamma=1$.

**Zmiana metody.** [CXVII](ALFA_CXVII.md) wyklucza w ogólności stałą dolną granicę sumy z (107.5) na wybranym zakresie. Tutaj wystarczy strata $O(q/\log^2 q)$ w logarytmie po usunięciu działania centralnego. Zmienimy pomocniczy rozmiar o więcej niż ta strata, wciąż o $o(q/\log q)$. Dokładny znak odczytamy dopiero przy parametrach całkowitych.

## 1. Jeden indeks ze znaczącym współczynnikiem

Górna granica jest z CIX §1. Ustalmy $0<6\eta<c-B_k$ i dla każdego dużego $r$ połóżmy
$$
 q=\left\lfloor r+\frac{(c-3\eta)r}{k\log r}\right\rfloor,\quad
 T=\log q,\quad R=q/T,\quad X=q/T^2,\quad \delta=T^{-1/2}.
$$
Tu $R$ oznacza skalę, $X$ skalę indeksu. Zmienną położenia wagi nazywamy $x_n=b(\log n)/T$. Używamy $\lambda=p/q$, $C=kL(1-\lambda)$, $e=\varepsilon=1/(kL(1-\theta))$, $e^L=q\varepsilon$ z (36.1). Przy $x$ blisko $s$ oznaczamy przez $F_*(x,C,\theta)$ działanie LII z argumentem $\sigma=xT/L$, z gałęzią ustaloną na górnej karcie. Zależność od $q$ jest domyślna. Dla rzeczywistego indeksu $n$ piszemy
$$
 h_n=qF_*(x_n,C,\theta)-n\ell(\log n),\qquad H(n)=\Re h_n .
$$

Bierzemy mały stały przedział dodatnich czasów $I$ z CXV §1. Mamy na nim $C_b(\theta)=B(s,0,\theta)>c-\eta$, ścisłe zapasy $S>0$, $1+S>P(1-k)(1-\theta)$ z (44.2) w sensie LIII §1, $g(\theta)=G_x(s,C_b(\theta),\theta)>0$ i $g'$ oddzielone od zera. Na mniejszym przedziale nadal dodatniej długości rozwiązujemy (109.5), czyli $H(N_*)=H'(N_*)=0$. Dostajemy
$$
 N_*=X\left(\frac{2s g(\theta)}{k\ell(T-2\log T)}+o(1)\right),
 \qquad C=C_b(\theta)+o(1).
$$
Przez (109.1) oraz $g'\ne0$ obraz $N_*$ zawiera przedział $[A_q X,B_q X]$ z $A_q,B_q$ w stałym dodatnim przedziale zwartym i $B_q/A_q\ge1+\xi$ dla pewnego $\xi>0$. Z (121.1) i ciągłości wybieramy $\theta_0,C_0$ z dokładnym $N_*=N\in\mathbb N$, $|d_N|\ge d_*>0$. Mamy $N\asymp X$. Stała $d_*$ może zależeć od $\eta$.

## 2. Parametry pomocnicze

Niech $B$ będzie dużą stałą, którą dobierzemy w CXXIII. Wprowadzamy rzeczywiste $a\in[-1,1]$ i parametr $z$,
$$
 \theta(z)=\theta_0+z/T,\qquad
 \lambda_a(z)=\lambda_0+\frac{\delta}{T}\left(a-\frac{4z^2}{B^2}\right),
 \qquad \lambda_0=1-\frac{C_0}{kL(q,\theta_0)} .\tag{121.3}
$$
Przy $|z|\le B$ rzeczywistym $p=q\lambda_a(z)$ pozostaje poniżej $r$ z zapasem $\gtrsim\eta R$ i $1-\lambda_a(z)\asymp1/T$. Zmieniając $a$ podnosimy rozmiar, a na obu końcach w $z$ obniżamy go względem środka. W dalszej analizie nie wprowadzamy wyznacznika niecałkowitego rozmiaru. Używamy lokalnych całek z parametrami rzeczywistymi, a do ich kontroli także zespolonymi.

Niech
$$
 Z_0=(1-s)^{1/k},\qquad
 \tanh v_0=\frac{1-Z_0}{1-\theta_0},\qquad w_0=2i\cosh v_0 .
$$
W szczególności $v_0$ jest w stałym dodatnim przedziale zwartym. Wszystkie granice z parametrami zależnymi od $q$ są jednostajne na wybranym przedziale, równoważnie można je sprawdzać po wyjęciu podciągu z granicą $\theta_0$.

Przy parametrach (121.3) piszemy $h_n(z,a)$. Dla $z$ rzeczywistego mamy z (52.6), $\partial_C G=-v$ i $H(N)=0$ w punkcie bazowym
$$
 \Re h_N(z,a)=2v_0\delta R\left(a-\frac{4z^2}{B^2}\right)+o(\delta R).
 \tag{121.4}
$$
Pochodna $\partial_\lambda \Re F_*=2v_0+o(1)$ wynika ze zmiany $C$ przy stałym czasie. Przy stałym $\lambda$ rzeczywista zmiana z przesunięcia czasu o $O(1/T)$ jest $O(1/T^2)$ w $F_*$ z (79.2), więc kosztuje $O(X)$ w wykładniku. Ponieważ $X=o(\delta R)$, można ponieść nawet taką stratę w logarytmie sumy.

## 3. Zależności

1. [CXXII](ALFA_CXXII.md) definiuje jedną dokładną całkę na ustalonym wycinku i oddziela resztę. [CXXIII](ALFA_CXXIII.md) odzyskuje współczynnik $d_N$ przez zespoloną zmianę parametru.
2. [CXXIV](ALFA_CXXIV.md) dobiera rzeczywiste maksimum i stosuje lemat [CXX](ALFA_CXX.md) do całek z czynnikami analitycznymi.
3. [CXXV](ALFA_CXXV.md) używa parzystych i nieparzystych poziomów do zaokrąglenia. [CXXVI](ALFA_CXXVI.md) wraca do rzeczywistych wyznaczników i kończy (121.2).

Nie ustalamy efektywnego początku ani szybkości zbieżności w (121.2). Niezależnego sprawdzenia wymaga zwłaszcza zgodność lokalnej całki ze zmiennymi momentami w CXXII oraz przejście przez błąd w normie funkcjonałów.
