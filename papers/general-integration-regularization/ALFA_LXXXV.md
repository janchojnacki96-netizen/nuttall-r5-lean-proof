# Alfa LXXXV · gęstsze środki przy regularnym tempie kasowania

17 grudnia 2026 · [Punkty 2 i 5](STATUS.md#kolejnosc) · [Grupy](ALFA_LXXXIV.md) · [Wybór](ALFA_LXXX.md) · [Testy](check_alfa_lxxxi_lxxxv.py)

**Projekt rozszerzenia.** W (80.1) odstępy mogą być dużo większe od rzeczywistych odstępów w szeregach potęgowych. W tym kroku pozwalamy na wykładniczo małe odstępy między środkami $u_n$, kosztem bardziej regularnych amplitud. Przyjmujemy XXXV, LXXVIII i przesłanki konturowe LXXIX. Dla każdej grupy dopuszczamy pojedynczy jednomian lub różnicę dzieloną z LXXXIV §3 pomnożoną przez niezerową rzeczywistą stałą zależną od grupy, przy **jednostajnie ograniczonym** rzędzie różnicy lub stopniu jednomianu. Zakładamy $-\log w_n/u_n\to+\infty$ z konwencją jak w LXXXII. W (78.2) stosujemy $d_0=0$ dla grup samych stałych, także gdy gdzie indziej występują jednomiany wyższego stopnia. Lemat (78.4) działa z lokalnym ograniczeniem stopnia. Załóżmy
$$
 \frac{u_{n+1}}{u_n}\to1,\qquad
 \frac{\log(1+D_n)}{u_n}\to\Gamma<\infty,\qquad
 u_{n+1}-u_n\ge \exp(-(\tau+o(1))u_n),\quad \tau\ge0 .
\tag{85.1}
$$
Kładziemy $s_*=\min(\sigma_k,1/\Gamma)$ i $C_*=\max(0,R_k(s_*))$. Wówczas $E_r\to C_*$ w następujących przypadkach.

- Gdy $\Gamma\sigma_k\le1$, wystarczy $\tau\sigma_k\le1/2$.
- Gdy $\Gamma\sigma_k>1$ i $C_*>0$, wystarczy $\tau/\Gamma<1/2$.
- Gdy $C_*=0$ i zachodzi (35.2), nie wymagamy osłony odstępów.

Ostatni wniosek jest z (77.7) i LXXXI §4, a górna granica we wszystkich przypadkach z LXXIX. Dla dodatniej wartości mamy $C_*>B_k$. Dowodzimy dolnej granicy bez sumowania po zbyt wielu prawie jednakowych progach.

## 1. Które środki mogą wygrać

Niech $q$ będzie jak w LXXXI z $M_*=C_*$. Na małym przedziale czasów $I$ przy zerze maksymalna wartość (80.2) po kandydatach z LXXX §1 zbiega jednostajnie do
$$
 C(\theta)=\max_{0<x\le \min(1,1/\Gamma),\ \theta<(1-x)^{1/k}} B(x,0,\theta).
\tag{85.2}
$$
Wystarczy rozważać zwarty zakres wokół $s_*$. Dla parametru $x$ używamy tu skali $\sigma$, jak w (80.2). Dla ustalonych $x<1/\Gamma$ osiągamy w granicy koszt zerowy przez warunek ilorazów i (85.1). Dla granic $x>1/\Gamma$ koszt dąży do nieskończoności. Przy samym brzegu dochodzimy od lewej. Dowód działa na każdym ciągu $\theta\to\theta_\infty$ w małym zwartym $I$ przez ciągłość i zwartość dla wartości dodatnio oddzielonych od $B_k$. To daje jednostajność.

W pierwszym przypadku maksymalizatorem dla dostatecznie małych $\theta>0$ jest $x(\theta)=\sigma(\theta)<\sigma_k$ z (60.3), także przy $\Gamma\sigma_k=1$. W drugim jest nim $x(\theta)=1/\Gamma$, ponieważ przy $\theta=0$ pochodna po $x$ jest tam ściśle dodatnia, a z dala od brzegu jest luka. W obu przypadkach każdy ciąg kandydatów w odległości $o(1)$ od maksimum ma $x_n-x(\theta)\to0$ oraz $b_n\to0$, w oznaczeniach LXXX. Po wyborze małego przedziału można więc ograniczyć uwagę do małego prostokąta wokół $(x(\theta_0),0)$, gdzie $\theta_0$ jest środkiem przedziału. Poza nim mamy stałą stratę.

## 2. Nachylenie przy zrównaniu progów

Przy $B(x,0,\theta)=C$ rozważmy
$$
 H(x,C,\theta)=G_\theta(x,C,\theta)/v .
$$
Jest to pochodna progu przy stałej karze $b$ w punkcie $G=b$, z $C$ wstawionym po różniczkowaniu. Pokażemy, że można wybrać dowolnie małe $\theta_0>0$ z
$$
 H_x(x(\theta_0),C(\theta_0),\theta_0)\ne0
\tag{85.3}
$$
przy pochodnej po $x$ z **ustalonym** $C$.

Dla maksimum wewnętrznego $B_x=0$. Zatem $H_x=B_{x\theta}=-B_{xx}\sigma'(\theta)$ w maksimum, co jest niezerowe przez LX. Dla maksimum brzegowego oznaczmy $x_b=1/\Gamma$, $Z_b=(1-x_b)^{1/k}$. Funkcja $\theta\mapsto H_x(x_b,B(x_b,0,\theta),\theta)$ jest analityczna na $(0,Z_b)$. Nie jest tożsamościowo zerowa. Istotnie przy $\theta\uparrow Z_b$ mamy
$$
 H=\frac{l^3(\alpha-PZ^d)-l^2 y(1+h C)}{h^2 v}.
$$
Dla $\delta=Z_b-\theta$ i przy stałym $C$ w pochodnej główny wkład ma postać
$$
 H_x\sim\frac{3P Z_b^d Z'(x_b)}{2h^2}\frac{l^3}{v\delta}.
$$
Pochodzi on od $l_x/l\sim-Z'(x_b)/(2\delta)$. Pochodna $\alpha$ kosztuje $O(\delta^{-1/2})$, $v_x/v=O(1/(\delta v))$ i po podstawieniu $C=B(x_b,0,\theta)=O(l/v)$ pochodna drugiego składnika licznika jest $O(l^3/(\delta v))$. Współczynnik główny jest niezerowy. Zatem (85.3) jest możliwe w każdym dostatecznie małym przedziale otwartym. Zawężamy $I$ i prostokąt tak, by znak był stały, a moduł oddzielony od zera.

Przy skończonym $q$ dokładna pochodna progu $C_i(\theta)=C_q(x_i,b_i,\theta)$ jest postaci $H_q(x_i,C_i,\theta)$, z $H_q\to H$ wraz z pierwszymi pochodnymi na tym otoczeniu. Aby to zobaczyć, zapiszmy (80.2) jako $J_q(x,C,\theta)=b$ z $J_q=(\log q/L)G_q(x\log q/L,C,\theta)$. Wtedy $H_q=-J_{q,\theta}/J_{q,C}$. Przy $|C_i-C_j|\le t$ otrzymujemy więc
$$
 C_i'-C_j'=\partial_x H_q(\widetilde x,C_i,\theta)(x_i-x_j)+O(t).
\tag{85.4}
$$
Przy $t=o(\min |x_i-x_j|)$ pochodna różnicy ma w pasie stały znak i moduł co najmniej $c|x_i-x_j|$. Zbiór czasów w pasie jest jednym przedziałem lub jest pusty. Ponowne wejście wymagałoby odwrotnego przekroczenia granicy pasa. Jego długość to $O(t/|x_i-x_j|)$.

## 3. Suma po sąsiadach

W pierwszym przypadku $\tau x(\theta_0)<1/2$ dzięki dodatniemu czasowi, w drugim przez ścisłe założenie w tezie. Po zmniejszeniu prostokąta z (85.1) odstęp między kolejnymi $x_i$ w nim jest $\ge q^{-\rho}$ dla pewnego $\rho<1/2$. Liczba indeksów jest $O(q^\rho)$. Z porządku na prostej
$$
 \sum_{i<j}\frac1{|x_i-x_j|}
 \le C q^{2\rho}\log q .
\tag{85.5}
$$
Istotnie odległość do $l$-tego następnego punktu jest co najmniej $l q^{-\rho}$. Bierzemy $t=q^{-\zeta}$ z $2\rho<\zeta<1$. Łączna długość wyjątków w (85.4) wynosi $o(1)$. Pozostaje najwyższy próg z luką co najmniej $q^{-\zeta}$. W $H_n$ z (79.2) daje to stratę co najmniej $c q^{1-\zeta}/L$ dla wszystkich jego konkurentów.

Dla jednomianu amplituda bez kosztu jest między dwiema ustalonymi potęgami $q$ w karcie siodła. Dla różnicy dzielonej rzędu $j$ z LXXXIV §3 po wyłączeniu pierwszego niezerowego współczynnika pozostaje $z^j(1+O(qw_n))$ dla $|z|\le Kq$, z analogiczną osłoną pochodnych w zmiennej lokalnej. Wynika to przez całkowanie po sympleksie, którego współrzędna jest między 0 i $w_n$. W ten sposób przy konkurentach w prostokącie (79.4) ma koszt $O(\log q)$, nie potrzebujemy (80.6). Wystarcza zmiana czasu $A\log^2 q/q$ jak w LXI §4. Po zaokrągleniu i zmianie czasu koszt $O_A(\log q)$ jest zdominowany przez stratę z (85.5), nawet po zsumowaniu wielomianowo wielu indeksów. Stosujemy LXXXI §§1–3 z tym oknem. Daje to dolną granicę po zmniejszeniu $\eta$.

**Przykład.** Dla $u_n=\beta\log(n+1)$ i jednego wyrazu o współczynniku $\exp(-\exp(\Gamma u_n))$ w każdej grupie mamy $\tau=1/\beta$. Wystarcza $\beta\ge2\sigma_k$ w pierwszym przypadku, a w drugim $\beta>2/\Gamma$. W drugim dopuszczamy więc niektóre gęstości, przy których (61.1) nie jest dostępne. Nadal nie rozstrzygamy krytycznego odstępu $\beta=2/\Gamma$ przy maksimum brzegowym. Argument z dodatnim czasem przesuwa maksimum wewnętrzne, lecz w przypadku brzegowym graniczny indeks pozostaje w miejscu.
