# Alfa CCXXVI · koszt odzyskania i zakończenie testu potęgowego

17 grudnia 2026 · [A6](ARCHIWUM_A.md) · [Deformacja](ALFA_CCXXV.md) · [Interpolacja](ALFA_CXXXII.md) · [Porównanie](ALFA_CCXXVII.md)

**Twierdzenie warunkowe w zakresie A6.** Dla $0<k<1/2$, $0<s<1$ i $f_s(t)=\sum_{j\ge1}\exp(-j^s e^{t^k})$ przy wejściach analitycznych A otrzymujemy
$$
 \lim_{r\to\infty} \frac{k\log r}{2r}\big(m_{f_s}(r)-2r\big)
 =\mathcal M_k(s)=\max\{0,R_k(\min(s,\sigma_k))\} .\tag{226.1}
$$
Tutaj $s$ jest wykładnikiem $\delta$ z (216.1). Wejścia obejmują redukcję do pasa XXXIV–XXXVI i XLIV, skalarne osłony odniesienia, odwracalność i jądro z CCXVII, drogi pojedynczych wag LIII i LXXIX, analityczne karty LII, (131.1)–(131.2), przejście CXXV–CXXVI od dwóch mas do znaków oraz lemat brzegowy XXXIII. Przy $s\ge\sigma_k$ stosujemy [CCXIV §1](ALFA_CCXIV.md) i CXXXV–CXXXVI. Poniżej sprawdzamy brakujące przejścia przy $s<\sigma_k$ bez postulowania braku kasowania w ogonie.

## 1. Górna osłona i przypadek zerowy

Piszemy $c_*=\mathcal M_k(s)$, $T=\log q$, $R=q/T$, $W=\log T$ oraz $P=\pi/2$. Przy każdym stałym zapasie $C=kL(1-p/q)\ge c_*+\eta$ w ograniczonym zakresie, $\theta\to\theta_0<1$, rozdzielamy szereg na wejściu $P-\delta_0$ na $j<J$ i ogon $H_J$ z CCXV. Na tym wejściu rzeczywista część argumentu wykładniczego jest dodatnia. Rozdzielamy tylko część środkową po odjęciu pełnej macierzy odniesienia. Fizyczny logarytm $Z$ to $L+u$, więc (215.1)–(215.2) dają holomorficzne przedłużenie w całym obszarze deformacji, również gdy wysokość przekracza $\pi$. Dla każdego ustalonego $q$ wewnętrzny odcinek jest zwarty. Deformujemy wpisy macierzy przed normalizacją jak w LIII. Przy zmianach wysokości $\Im y\gtrsim\varepsilon$ w środku, więc po stronie nieograniczonego pionu wystarcza zanik od $\exp(qwy)$. Nie wymagamy zbieżności pierwotnego szeregu w całym obszarze.

Na zwartych kartach wszystkie graniczne położenia $j<J$ i zastępcze położenie $x_J$ leżą w $[0,s]$. Z (77.2)–(77.4) ich wysokości są ujemne ze stałym zapasem w jednostkach $R$ na możliwym obszarze siodeł. Przy $x\to0$ działają osłony końcowe z LXXIX §2 przez $C>B_k$ z zapasem. Dla $H_J$ na drodze właściwej dla $J^s$ sprawdzamy osobno cztery zakresy z CCXVI §1.

| Fragment | Używana osłona |
|---|---|
| Ograniczony poziomy zakres wokół siodła, również krótkie piony przy $\Im u=P$ | (215.4) zachowuje $e^{-\Re Z}$ z dopłatą $O(T)$ w logarytmie. Najpierw zmniejszamy $\delta_0$ i prostokąt. |
| Daleko po prawej | Przy $\Im u\le P-\delta_0/2$ i dużej $\Re u$ suma pierwotna daje połowę zaniku. Próg po prawej można zwiększyć po wyborze $\delta_0$. |
| Na wysokości $P+H$ i pionie przy $t=-M$ z CCXVI | Wybieramy $H$ jak w LXXIX, potem $M$ duże. Koszt (215.5) jest $\le C_1 e^{-M}R+O(T)$. Przy starcie pionu wysokość bez ostatniego składnika w (53.2) jest $\le-c_1\delta_0$ w jednostkach $\varepsilon$ przez $U=X_J+O_M(1/T)$ i $J(U)\le o(1)$ w notacji LXXIX. Powyżej spada z nachyleniem ograniczonym od zera. |
| Przy końcach środkowego odcinka i poza kartą | Na końcach mamy ścisły zapas LXXIX, na dolnych częściach łączników koszt w (53.2) przy dodatnim cosinusie jest niedodatni. Powyżej pasa (215.4) występuje tylko mały iloczyn. Gdy $X_J$ jest poza $I_1$, w całym środku działa albo (215.5) z dowolnie małą stałą, albo zanik pierwotny. |

Ubytek $\gtrsim R$ pochłania $O(T)$ w logarytmie od sumowania i długości. Przejście z LXXIX §3 po wszystkich $p$ daje $\limsup E_r\le c_*$. Ten sam rachunek w pasie daje wersję dla rozmiaru pomocniczego w zerze bez warunku $p\le r$. Jeśli $c_*=0$, mamy (35.2) przez $F'(0)=-\sum_j j^s e^{-j^s}<0$ dla $F(v)=f_s(v^{1/k})$. Z LXXXI §4, przy $q=\lfloor r-4\eta r/(k\log r)\rfloor$ i $s_0=\lfloor q-3\eta q/(k\log q)\rfloor$, otrzymujemy ujemny test dla pewnego $p\le2q-s_0+4\le r$. Stąd $\liminf E_r\ge-4\eta$. To kończy przypadek zerowy po wysłaniu $\eta$ do 0.

## 2. Dolna osłona przy $c_*>0$ z jawnym kosztem pośrednim

Z (77.4) przy $0<s<\sigma_k$ i dodatnim $c_*$ mamy $c_*>B_k$. Ustalamy $0<6\eta<c_*-B_k$ i
$$
 q=\left\lfloor r+\frac{r(c_*-3\eta)}{k\log r}\right\rfloor .
$$
Na małym przedziale $I=[\theta_b-d,\theta_b+d]$ dodatnich czasów mamy $C_b(\theta)=B(s,0,\theta)>c_*-\eta$ oraz $G_x(s,C_b(\theta),\theta)>0$ przez $G_x(s,c_*,0)=v_s R_k'(s)>0$. Używamy
$$
 P_I(\theta)=4(\theta-\theta_b)^2/d^2,\qquad
 C_a=C_b+\Delta(P_I-a),\qquad -1\le a\le1 .
$$
Wybieramy małe stałe dyski testów w $x,w$ i prostokąty CCXXV. Ustalamy ich długości, następnie $\gamma$ z (225.1), szerokość $h$ karty i ewentualnie zmniejszamy zakres czasów. Poza kartą po lewej obowiązuje jednostajny ubytek przez ścisły wzrost $R_k$ do $s$. Przy dodatnim czasie dobieramy go przez ciągłość po ustaleniu $h$. Przy wysokości środkowej $\le o(R)$ argument §1 zostawia tylko prostokąty CCXXV, a poza nimi daje stratę $\gtrsim R$ z obu kierunków LIII. Dla pozostałych $x>s$ niczego nie dodajemy do listy, cały ogon zawiera już $H_J$.

### 2.1. Koszt sumowania po przedłużeniu

Niech $\Lambda$ będzie sumą ewaluacji w $x_j=s\log j/T$ dla $j<J$, $x_j\ge s-h$, oraz (215.6). Dla $a=1$, $\theta=\theta_b+z/T$ i $z$ w małym stałym zespolonym dysku definiujemy
$$
 I_z(g)=e^{-\mathcal P(s,\theta)}\Lambda\big(W_1(\cdot,\theta)g\big)
$$
z testem w **położeniu** $x$. Przy $0\le\Delta\le\Delta_1$ z małym stałym $\Delta_1$, (131.1) i (95.1) dają na rzeczywistym odcinku
$$
 cR\le\Re\mathcal P_x\le C R .
$$
Na krótkiej zespolonej karcie mamy też $\Im\mathcal P_x\le-cq$ przez $\Phi_x<0$, a $|\mathcal P_x|\le Cq$. Zatem przy $v\le\gamma J$ przez przesunięcie najpierw po osi, potem w pionie, z $x_\pm$ z (215.6)
$$
 \begin{split}
 \Re(\mathcal P(x_-)-\mathcal P(s))&\le C-c'R v/J,\\
 \Re(\mathcal P(x_+)-\mathcal P(s))&\le C+C'R v/J .
 \end{split}
$$
Ruch poziomy kosztuje $O(1+R(v/J)^2)$ lub mniej. W pierwszej linii zmniejszamy $\gamma$, w drugiej korzystamy z $d(v)\le e^{-2\pi v}$ i $R/J\to0$. Czynnik po wyjęciu działania w (131.2) i jego odwrotność kosztują najwyżej $e^{O(T)}$. Stąd
$$
 \sup_z\|I_z\|\le e^{C_2 T}.\tag{226.2}
$$
Jest to również osłona sumy z modułami na obciętych promieniach i na rzeczywistych punktach listy, przed wstawieniem testu. Obowiązuje także dla rzeczywistych $\theta\in I$, $|a|\le1$. W tym kroku porównanie dróg (225.1) nie jest potrzebne, więc osłony działają już przed wyborem $\Delta\to0$.

### 2.2. Koszt interpolacji i odzyskanej wartości

Na dysku o stałym promieniu $\rho>2h$ wybieramy stałe $0<\beta<1/4$, $K>0$ tak, by $K\log(1/(2\beta))>2C+2$, gdzie $C$ ogranicza $\Re\mathcal P_x/R$ z góry. Bierzemy $A>0$ tak duże, by $A\beta/s>4$, oraz
$$
 \xi=A W/T,\qquad n=\lceil K\xi R\rceil,\qquad L_q=R W^2/T .
$$
Dla dużych $q$ mamy $\xi<h/4$. Istnieje $s-2\xi<x_*<s-\xi$ z listy rzeczywistej, bo można wziąć całkowite $j_*$ bliskie $q\exp(-3T\xi/(2s))$, które rośnie do nieskończoności. Tworzymy
$$
 P_q(x)=\left(\frac{x-s}{x_*-s}\right)^n
 \prod_{\substack{j\ne j_*,\ x_j\ge s-h\\ x_j\le s-\beta\xi}}
 \frac{x-x_j}{x_*-x_j}.
$$
Część iloczynowa ma co najwyżej $q/T^{A\beta/s}$ czynników, każdy mianownik jest co najmniej $c/(qT)$ przez odstępy logarytmów. Zatem jej koszt w logarytmie na dysku jest $O(q/T^3)=o(\xi R)$. Pierwsza potęga kosztuje najwyżej $n\log(\rho/\xi)=O(L_q)$. Na $|x-s|\le2\beta\xi$ koszt tej potęgi jest ujemny i wynosi co najwyżej $n\log(2\beta)$. Zbiór ten zawiera wszystkie pozostałe punkty rzeczywiste poza $x_*$ i zerami oraz całe obcięte promienie, gdyż $|x_\pm-s|\le C_\gamma/T=o(\xi)$.

Wartość wybranego wyrazu przy $z=0$ ma moduł $\ge\exp(-2C\xi R-O(T))$ przez (131.2) i $P_q(x_*)=1$. Moduł reszty jest z (226.2) co najwyżej $\exp(-(2C+2)\xi R+o(\xi R))$. Nie potrzeba dolnej granicy na sam ogon. Normalizacja przez normę wielomianu daje
$$
 \|I_0\|\ge\exp(-C_3 L_q),\qquad L_q=o(R).\tag{226.3}
$$
Różnica wobec (205.3) polega na liczbie narzuconych dokładnych zer. Nawet przy więcej niż $q$ fizycznych wagach na karcie po prawej od $s$ kontrolujemy ich sumę jednym funkcjonałem. W (226.3) nie interpolujemy dowolnych wartości na tej rodzinie.

### 2.3. Od normy do zwykłej masy

Niech $a_0>0$ będzie stałym małym promieniem. Dla dokładnej fazy
$$
 \phi(z,x)=R^{-1}(\mathcal P(x,\theta)-\mathcal P(s,\theta)+\log V_1(x,\theta)),\qquad
 V_1=e^{-\mathcal P}W_1
$$
działa (120.3) w zmiennej $x$. Istotnie przez (131.2) można wybrać holomorficzny logarytm, $\partial_z\phi(z,s)=o(1)$, a $\partial_x\partial_z\phi$ jest jednostajnie blisko niezerowej wartości $i\Phi_{x\theta}(s,\theta_b)$ po zmniejszeniu dysków, przez (95.1) i (131.1). Zatem iloraz różnicowy po $x$ jest oddzielony od zera. Bierzemy dostatecznie duże stałe $A_0$ i krok $A_0/R$ w (120.3) tak, by czynnik przy normie był $\le1/3$. Przy $N_q=\max_{[-a_0,a_0]}|I_z(1)|$ miara harmoniczna średnicy obu półdysków jest $\ge\omega>0$ na $|z|\le a_0/2$. Z (226.2) dostajemy tam osłonę $e^{C_2T}N_q^\omega$ dla $N_q\le1$. Iterując przez $\lfloor a_0R/(3A_0)\rfloor$ kroków, mamy
$$
 \|I_0\|\le2e^{C_2T}N_q^\omega+e^{-c_6R+C_2 T}.
$$
Z (226.3) wynika $N_q\ge e^{-C_4 L_q}$, również gdy $N_q>1$. To oszacowanie jest jednostajne dla $\Delta\in[0,\Delta_1]$. Daje jawny rząd straty na tym etapie.

### 2.4. Wybór poziomu i znaki

Na rzeczywistej osi z (79.2) mamy
$$
 R^{-1}\Re\mathcal P(s,\theta)=
 2v(s,\theta)\Delta(a-P_I(\theta))/k+O(W/T).
$$
Bierzemy $\Delta=D_0 W^2/T$ z dostatecznie dużą **stałą** $D_0$ po ustaleniu $I$ i $C_4$. Wybór ten zastępuje techniczny warunek $\Delta\ge T^{-1/2}$ w CCXVI §4. Wystarcza, bo $W/T=o(\Delta)$, $T=o(L_q)$ i koszt odzyskania jest już ograniczony przez $C_4 L_q$. Przy $a=1$ w otrzymanym punkcie $\theta_b+z/T$ mamy $P_I=O(T^{-2})$. Wybieramy $D_0$ tak, by przyrost wykładnika przekroczył $(C_4+1)L_q$. Przy $a=-1$ w całym $I$ oraz przy $|\theta-\theta_b|\ge3d/4$ dla każdego $a$ działa przeciwny zapas $\gtrsim L_q$, pochłaniający $O(T)$ z (226.2). Ciągłość $\Lambda(W_1)$ daje (129.1). Działa teraz (225.1), bo $\Delta=o(1)$, a wybrany rozmiar $p_*=q(1-C_{a_*}/(kL))$ spełnia $p_*\le r-c\eta R$.

Zamrażamy miarę $\nu$ jak w CCXXV §3. Dla rzeczywistego $|z|\le z_0$ jej masa z mnożnikiem (122.4) różni się od $\Lambda(W_1)$ przy nowym czasie o $O(e^{-cR})$ przez **obie** oceny (225.4) i (225.1). Ma zatem moduł ograniczony stałą z (129.1). Przy $z=0$ mamy moduł $\cosh(v)/|K_0|+o(1)$. Na zespolonym dysku obowiązuje (225.5), a w (124.2) $b_0'(w_0)=-\coth(v)/(1-\widehat\theta)\ne0$. Lemat CXX stosujemy teraz w zmiennej **$w$**, po usunięciu obrotu i podzieleniu przez stałą z osłony rzeczywistej. Otrzymujemy $\nu(g)=g(w_0)\nu(1)+o(1)\|g\|$.

Dla najbliższego $p_*$ punktu z $\tfrac12\mathbb Z$ bierzemy parę z CXXV §3. W (225.4) podstawiamy test $g$. Po stronie zamrożonej otrzymujemy iloczyn $B(z,w)g(\sigma q w/q')$, gdzie przy zaokrągleniu mnożnik względem punktu bazowego to dokładnie $J(w)$ z (125.2). Iloczyn ma normę $O(\|g\|)$ na nieco mniejszym dysku. Ponieważ $\sigma q w_0/q'=w_0+O(1/q)$, osłona Cauchy’ego dla $g$ daje (125.4). Przy $q'=q+1/2$ pozostaje stary $J$ z $x_J'=s+O(1/(qT))$. Poza pozostawioną listą zapasy z §1 nie zmieniają się. Dla obu wybranych czasów w (125.5) mamy
$$
 \left|\log\frac{|Z|}{\cosh v}\right|\le v/2+o(1).
$$
Ujemny i dodatni kierunek dają w (126.2) przeciwne znaki z jednostajnym zapasem, gdyż $v$ jest na zwartym podprzedziale $(0,\infty)$. Iloraz dotyczy jednej pary $p',2q'$ i ciągłej, odwracalnej macierzy odniesienia. Stąd $m_{f_s}(r)>2q$, $\liminf E_r\ge c_*-3\eta$. Wysyłamy $\eta$ do 0 po granicy po rzędach. Razem z §1 i CCXIV §1 dowodzi to (226.1) w zadeklarowanym zakresie.

**Granice wniosku.** Strata $O(R W^2/T)$ dotyczy odzyskania lokalnej masy przy ustalonym $\eta$. Nie jest błędem asymptotyki $E_r$ z efektywnym początkiem. Stałe, dyski i długość przedziału czasu mogą zależeć od $\eta$. Wynik nie zakłada od początku wzoru (216.2) ani hipotez o znakach wyznaczników dla fizycznego ogona.
