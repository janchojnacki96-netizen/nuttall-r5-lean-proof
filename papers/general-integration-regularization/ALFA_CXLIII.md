# Alfa CXLIII · odcięcie ogona w skali r/log r

17 grudnia 2026 · B i D · [Stary warunek](ALFA_CXVIII.md) · [Tempo](ALFA_CXIX.md) · [Test](check_alfa_cxliii.py)

**Projekt rozszerzenia (119.1).** W obu klasach XCIX przy $k_c\le k<1/2$ zachowujemy przesłanki CXVIII–CXIX i $T=\log r$. Na badanym ciągu rzędów wystarczy dla pewnych stałych $d<1$, $\nu>0$, $0<\delta_0<1/4$
$$
 dT<u_i\le(1+\delta_0)T
 \quad\Longrightarrow\quad D_i\ge(2/k+\nu)r/T .\tag{143.1}
$$
Wtedy
$$
 E_r=\max(M(r),J(r))+O(\log T/T).\tag{143.2}
$$
Osłona $D_i\ge c e^{u_i}$ na $u_i$ tuż powyżej $dT$ daje tylko $c r^d$. Sama taka osłona nie zapewnia (143.1) dla wszystkich rzędów. Poniżej podajemy przykład podciągu przy $\Gamma=1$.

## 1. Którą część osi trzeba oszacować

Możemy podnieść $d$ dowolnie blisko 1. Dla $x\uparrow1$ mamy $v_x R_k(x)\to1$, gdyż $l\alpha\to1$ oraz $l(1-x)^{(1-k)/k}\to0$ przy $k<1/2$. Zatem dla $x>d$ w (77.5) dodatni kandydat jest wykluczony po wyborze $d$, bo $kTD_i/(2r)\ge1+k\nu/2$. Odcinamy całe grupy o $u_i>dT$.

Na osi dodatniej przed deformacją używamy $q=r+O(r/T)$, $s=1-p/q\ge0$, $s=O(1/T)$, $qs\to\infty$ w zakresie CXIX. Dla $\theta\le\theta_c<1$ i $Y$ z CXVIII §1, przy $A_iY>r^{1+\delta_0/2}$ wystarcza tamten argument z pierwotnymi składnikami. Na pozostałym zakresie $u_i\le(1+\delta_0)T$ dla dużych $r$. Z (78.4) po zsumowaniu, z $\delta_i=\max(w_i,e^{-u_i^2})$, dostajemy
$$
 \log|e^{-A_iY}B_i(A_iY)|
 \le-D_i+o(r/T)-(1-4\delta_i)A_iY .
$$
Istotnie $N_i(1+\log(N_i+1)+u_i^2)=o(r/T)$ przez (78.2), w (78.3) liczba danych jest stała. Kluczowe jest pozostawienie $\delta_i$ w osłonie. Wielomianowa liczba grup i normalizacja kosztują $O(T)$ w logarytmie.

Ustalmy dowolnie małe $\zeta>0$. Gdy $\theta\ge\zeta$ lub $x\ge\zeta$ na dodatniej osi, $\theta+(1-\theta)x\ge\zeta$ dla $\zeta<1$. Po wyborze $d>1-\zeta^k/2$ mamy $A_iY\ge r^{1+\zeta^k/3}$, co dla ograniczonego $Y\le r^2$ pochłania $\exp(O(q))$ za drogę. Dla $Y>r^2$ działa CXVIII §1. Zostają $0\le x,\theta\le\zeta$.

## 2. Koszt przesuniętej drogi

Na $K+\varepsilon^5$ z pionami, $w=u+iv$, rozpatrujemy $D(w)+ux$ w oznaczeniach XXXVI, gdzie $D(w)$ to faza, a $D_i$ koszt. Dla każdego $\eta>0$ przy dostatecznie małym $\zeta$ mamy
$$
 D(w)+ux\le(2+\eta)\varepsilon,\qquad
 \varepsilon=(kL(1-\theta))^{-1}.\tag{143.3}
$$
Na pionach dla $1\le l\le V$ używamy (36.2), $u=2(\varepsilon+s)+O(\varepsilon^2)$, $A_3\ge0$ oraz $U(l)\le1$. Ostatnia nierówność wynika po podstawieniu $z=1/l$ z $\arcsin z\le z(2-\sqrt{1-z^2})$, bo różnica prawej i lewej strony ma pochodną $2-2\sqrt{1-z^2}$. Dla dużego $|v|$ wybieramy najpierw $V$ w (36.4), zachowując $-s\log|w|$ dla całkowalności, a wyraz $2s x$ pochłaniamy pozostałym $-s\log|w|$. Na samym łuku $D=-u-\varepsilon\Re F_0$. Przesunięcie o $\varepsilon^5$ daje $o(\varepsilon)$ przez ograniczoność pochodnej po prawej z karty końca i regularność na reszcie. Gdy $u/\varepsilon\to\infty$, wygrywa $-u(1-x)$. Przy ograniczonym ilorazie jesteśmy przy końcu $w\to\pm2i$, gdzie $\Re F_0\to-\pi$ z (36.1)–(36.2), $u\ge 2(\varepsilon+s)+O(\varepsilon^2)$. Zatem współczynnik to najwyżej $\pi-2(1-\zeta)+o(1)<2$.

Wybieramy $\eta,\zeta$ tak, by $(2+\eta)/(k(1-\zeta))<2/k+\nu/2$, a dopiero później $d$. Z $L/T\to1$ i (143.1) otrzymujemy po scałkowaniu błąd w wariacji $O(e^{-c r/T})$. Wystarcza on wobec (23.3) i wszystkich zapasów CXIX.

## 3. Skok i przykład

Przy przywracaniu pełnego skoku do $z-\rho\le q^{-1/2}$ mamy na małym dysku w zmiennej potęgi $\Re Y\ge1/2$, $|Y|\le2$. Ta sama suma (78.4) z $4\delta_i|A_iY|$ daje błąd $\le\exp(-(2/k+\nu)r/T+o(r/T))$ dla obciętych grup w zakresie (143.1), powyżej niego działa bezpośredni zanik. Tutaj $\theta=O(T^{-2})$. Na osi $u\ge w_0$ maksimum $D_\theta$ wynosi co najwyżej $(2+o(1))\varepsilon$ przez (38.2) i ujemny zapas na zwartym początku. Całkę po nieograniczonym końcu ograniczamy do $2u_*$ kosztem długości $O(1/s)$, dalej używamy $uD_\theta'\le-cs$ z XXXVIII §1. Błąd pozostaje wykładniczo mały. Na dalszym skoku używa się już tylko sumy zatrzymanej z $a_j\le C r^d$, jak w CXVIII §2. Reszta CXVIII §3 i CXIX nie wymaga silniejszego odcięcia. To daje (143.2).

Dla $u_{j+1}=u_j^2$, $u_1=4$, $D_j=e^{u_j}$, wag $e^{u_j}$ i dodatnich współczynników $e^{-D_j}$ przy pierwszej wadze 1 mamy (91.5), $\Gamma=1$. Na $r_j=\lfloor e^{u_j}\rfloor$ warunek (118.1) zawodzi dla dowolnych stałych, a (143.1) działa. Przy $k>k_c$ mamy $M(r_j)=0$ od pewnego miejsca, przy $k=k_c$ zaś $M(r_j)=O(T^{-1/2})$ z (89.5). W obu przypadkach $E_{r_j}\sim1/\log T$ przez (105.1) dla samego $J$. Nie obejmujemy dowolnego taniego składnika z $u_i/T\to1$.
