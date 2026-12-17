# Alfa XCVII · dobór rezonansu przy gęstości granicznej

17 grudnia 2026 · [Punkty 2 i 5](STATUS.md#kolejnosc) · [Ograniczenie metody średniej](ALFA_XCVI.md) · [Suma i znak](ALFA_XCVIII.md)

**Projekt dla konkretnej rodziny.** Niech $0<k<1/2$, $\Gamma>0$, $s=1/\Gamma<\sigma_k$ i $c=R_k(s)>0$. Weźmy dowolny ustalony rzeczywisty ciąg okresowy $(d_n)$ o okresie $m_0\ge1$ z $|d_n|\le1$, niezerowy na co najmniej jednej klasie reszt. Niech
$$
 Y=\exp(t^k),\qquad f(t)=e^{-Y}+\sum_{n\ge2} d_n e^{-n}\exp(-n^{1/\Gamma} Y).
\tag{97.1}
$$
Szereg jest dodatni na półosi, ponieważ $\sum_{n\ge2}e^{-n}<1$ i $n^{1/\Gamma}>1$. Po pominięciu zer mamy $u_n=\log n/\Gamma$, $D_n=n+O(1)$ i (85.1) z $\tau=\Gamma$. Wśród przykładów są dodatnie oraz naprzemienne znaki. Przy założeniach analitycznych [LXXIX](ALFA_LXXIX.md), w tym XX.2 i XXIII, proponujemy
$$
 \boxed{E_r\to R_k(1/\Gamma).}
\tag{97.2}
$$
Górna granica jest z (77.7), (79.1). Dla dolnej granicy wybierzemy czas przy stałym $q$ i wykorzystamy strukturę indeksu $n$.

## 1. Ciągłe maksimum

Ustalamy $0<6\eta<c-B_k$ i $q=\lfloor r+(c-3\eta)r/(k\log r)\rfloor$, $T=\log q$. Bierzemy mały stały przedział czasów $I$ z XCV §1 przy maksimum obciętym. Mamy $C_b(\theta)=B(s,0,\theta)>c-\eta$, $G_x(s,C_b,\theta)>0$ i (95.2) z zapasem. Pierwszą pochodną po $x$ liczymy przy stałym $C$. Dodatniość wynika przy $\theta=0$ z $R_k'(s)>0$ i $G_x=v R_k'$ w zerze działania. Przedział wybieramy tak blisko 0, by zachować również (44.2).

Dla rzeczywistego indeksu $n$ wprowadzamy $x(n)=\log n/(\Gamma T)$, $J=(T/L)G_q(xT/L,C,\theta)$, $P_0=\Im F_*$ z XCV przy $Q=q$, $\lambda=0$. Pomijamy czasowo mnożnik $d_n$ i definiujemy
$$
 H(n)=\frac{2q}{kT}J(x(n),C,\theta)-n,\qquad
 \psi(n)=q P_0(x(n),C,\theta).
$$
Szukamy $n_*=q a/T^2$ oraz $C$ spełniających $H(n_*)=H'(n_*)=0$. Równoważnie
$$
 x_*=s+\frac{\log a-2\log T}{\Gamma T},\qquad
 J(x_*,C,\theta)=\frac{k a}{2T},\qquad
 a=\frac{2}{k\Gamma}J_x(x_*,C,\theta).
\tag{97.3}
$$
Dla $T\to\infty$ mamy $C\to C_b(\theta)$ oraz $a\to a_b=2G_x(s,C_b,\theta)/(k\Gamma)>0$. Graniczna macierz pochodnych równań względem $(C,a)$ jest trójkątna z przekątną $-v,1$ przy zapisie drugiego równania jako $a-2J_x/(k\Gamma)=0$. Dostajemy dokładne rozwiązanie na $I$ z jednostajną zbieżnością także po ustalonej liczbie pochodnych po czasie. Tutaj $J_x$ oznacza pochodną przy stałych $C,\theta$. Nie wstawiamy $C=C_b$ przed różniczkowaniem po $x$.

Dla $x$ w małym stałym otoczeniu $s$ mamy $J_x$ ograniczone od dołu i z góry przez dodatnie stałe. Zachodzi
$$
 H'(n)=\frac{2q J_x}{k\Gamma T^2 n}-1,\qquad
 H''(n)=\frac{2q}{k\Gamma T^2 n^2}
       \left(\frac{J_{xx}}{\Gamma T}-J_x\right)<0 .
\tag{97.4}
$$
W $[n_*/2,2n_*]$ mamy więc $H(n)\le-c_1(n-n_*)^2/n_*$. Dalej w tej samej karcie strata wynosi co najmniej $c_2 n_*$ przez monotoniczność. Poza otoczeniem $s$ w pozostałych kartach mamy albo stały zapas w skali $q/T$ z LXXXV §1, albo koszt $n$ przekracza tę skalę o rosnący czynnik. W szczególności nie wykorzystujemy jednostajnej gęstości logarytmów do zastąpienia sumy całką na całym przedziale.

## 2. Pochodna fazy na poruszającym się maksimum

Z (97.3)
$$
 \frac{\psi'(n_*)}{T}=\frac{P_{0,x}(x_*,C,\theta)}{\Gamma a}
 \ \longrightarrow\ R(\theta)=\frac{k\Phi_x(s,\theta)}{2G_x(s,C_b(\theta),\theta)} .
\tag{97.5}
$$
W tej notatce $R$ oznacza nachylenie fazy, nie $R_k$. Pochodna po $\theta$ prawej strony wynosi
$$
 R'(\theta)=\frac{k\Phi_x}{2G_x^2}\left(G_x l^2/h-vH_x^{\rm prog}\right),
$$
gdzie $H^{\rm prog}=G_\theta/v$ z (85.3). Jest oddzielona od zera przez (95.2). Wykorzystano $C_b'=H^{\rm prog}$ oraz (95.1). Zbieżność w (97.5) jest w $C^1$, więc zakres $\psi'(n_*)$ na środkowej połowie $I$ ma długość co najmniej $c_3 T$.

Wybieramy $j\in\{0,\dots,m_0-1\}$ z
$$
 D_j=\frac1{m_0}\sum_{a=0}^{m_0-1} d_a e^{2\pi i j a/m_0}\ne0
$$
przez odwracalność skończonej transformaty Fouriera. Tutaj $D_j$ to współczynnik Fouriera, koszty wag zostały już uwzględnione w $H(n)$. Dla każdego dużego $q$ istnieją zatem $\theta_*\in I$ i $b\in\mathbb Z$ takie, że
$$
 \psi'(n_*)=2\pi(b+j/m_0).
\tag{97.6}
$$
Nie zaokrąglamy $n_*$. Dla całkowitych $n$ czynnik liniowy w rozwinięciu fazy daje dokładnie $e^{-i\psi'(n_*)n_*}e^{2\pi i j n/m_0}$. Nie można jeszcze pominąć drugiej pochodnej, która na rzeczywistej szerokości Gaussa daje zmianę rzędu $T$. [XCVIII](ALFA_XCVIII.md) oblicza wynikową utratę modułu.
