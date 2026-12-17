# Alfa LXXXIX · przedłużenie progu do zerowego położenia wagi

17 grudnia 2026 · [Punkty 2 i 4](STATUS.md#kolejnosc) · [Problem](ALFA_LXXXI.md) · [Kontur](ALFA_XC.md)

**Problem.** Gdy $0<k<k_c=1-2/\pi$ i $M(r)\to B_k=P(1-k)-1>0$, nie wolno w LXXXI po prostu wstawić $M_*=B_k$. Siodło może zbliżyć się do końca łuku, a w (44.2) zniknąć ścisła nierówność. Poniżej usuwamy osobliwość w równaniu skalarnym. W [XC](ALFA_XC.md) oddzielamy od tego kwestię drogi, w [XCIII](ALFA_XCIII.md) kwestię znaku.

## 1. Dwie karty opisują to samo działanie

Przyjmijmy (36.1), $h=1-\theta$, $d=1-k$, $P=\pi/2$, $C=kL(1-p/q)$, $u=\log(A_n/a_1)>0$, $\sigma=u/L$ i $Z=(1-\sigma)^{1/k}$. Dla stałych $k$ i małych $\theta\ge0$ pracujemy przy $C$ w ustalonym ograniczonym przedziale. W tej notatce $A=a+ib$ jest końcem, $V[u]$ potencjałem z XVIII, $D$ w równaniu pierwiastka to funkcja z XVIII §1. Nie mylimy ich z kosztem grupy $D_n$ ani z częścią rzeczywistą w (36.2).

Ustawmy $t=z_u+u$, $z_u$ z XVIII. Wtedy
$$
 t=\log w+(d/k)\log(1-\sigma+t/L),\qquad
 x=\frac{(1-\sigma+t/L)^{1/k}-\theta}{h}.
$$
Stąd $V[u]=2\log w-wx+\varepsilon e^t$ oraz $e^t=w H'(z_u)$. Są to funkcje analityczne w $\sigma,1/L$ blisko zera, także dla $u\to\infty$ z $\sigma\to0$. Różniczkując po $w$ przy ustalonym $u$ otrzymujemy $V[u]'=2/w-x$. Zatem
$$
 C_u=V[u]-V[0],\qquad
 \xi D(\xi^2)=C_u'(A+i\xi^2),\quad w_*=A+i\xi^2,\quad
 F_*=(\varphi-C_u)(w_*).
\tag{89.1}
$$
Równanie w $\xi$ ma przy $\sigma=0$ rozwiązanie 0 z niezerową pochodną po $\xi$. Dla $1/L=0$ prawa strona wynosi $y=(1-Z)/h$ i rozwiązanie po stronie dodatniej daje $w_*=2i(1-y^2)^{-1/2}$ przez $A_0'$ z LII. Dokładniej, $\xi=y(1+O(y^2+1/L))$ i $\Im \xi=O(y/L)$, bo przy $\sigma=0$ rozwiązanie znika tożsamościowo. Z (89.1) wynikają oba równania stacjonarności LII §2. W obszarze wspólnym są to te same gałęzie przez jednoznaczność i kontynuację od prawej. Stała urojona w fazie pochodzi z tej samej normalizacji $G,\ell$ co w XVIII. W wykładniku używamy jej z okresem $2\pi i p$ po pomnożeniu przez $q$.

Przy $\sigma=0$ mamy $F_*=0$ w karcie końca, a przy $1/L=0$ działanie jest czysto urojone na całym małym przedziale $\sigma$. W konsekwencji
$$
 G_q=\frac{kL}2\Re F_*=\sigma\,g(\sigma,C,\theta,1/L),\qquad
 \Im F_*=-2\sigma/(kh)+O(\sigma^2+\sigma/L)
\tag{89.2}
$$
z rzeczywiście analitycznymi ilorazami po wyłączeniu odpowiednich czynników. Drugie rozwinięcie wynika z $C_u(w)=yw+O(\sigma/L)$ i $\varphi(w_*)=O(\sigma^3)$. Granicą $g$ jest $G/\sigma$ z (77.1), najpierw dla małych dodatnich $\sigma$ przez (52.6), następnie przez ciągłość. Mamy
$$
 g(0,C,\theta,0)=(Pd-1/h-C)/(kh),\qquad g_C(0,C,\theta,0)=-1/(kh).
$$
Wzory dotyczą lokalnych faz skalarnych i nie wymagają jeszcze odwracalności macierzy.

## 2. Koszt podzielony przez położenie

Niech $T=\log q$, $x=u/T$ i $b'=kT D_n/(2qx)$. Oznaczenie $x$ odtąd jest parametrem indeksu. Dokładne równanie progu otrzymuje postać
$$
 (T/L)^2\,g(xT/L,C,\theta,1/L)=b',
 \qquad C=C_q(x,b',\theta).
\tag{89.3}
$$
Istotnie wynik mnożymy przez $xL/T$ i dostajemy (80.2) z $b=xb'$. Ponieważ $L/T\to1$ z pochodnymi po $\theta$ (pochodne dodatnich rzędów dążą do zera), na każdym prostokącie $0\le x\le x_{\max}<1$, $0\le b'\le b_{\max}$ dostajemy dla małych czasów zbieżność w każdym ustalonym $C^m$ do
$$
 \mathcal B(x,b',\theta)=B(x,xb',\theta),\qquad
 \mathcal B(0,b',\theta)=Pd-1/h-kh b'.
\tag{89.4}
$$
Dla $x$ oddalonych od 0 używamy LII. Prostokąt wybieramy tak, by $\theta<(1-x_{\max})^{1/k}$ z zapasem. Duże $b'$ poza nim dają ścisły ubytek w (89.3), rzędu co najmniej $q x/T$ w wykładniku. Ponieważ $u\ge u_{\min}>0$, jest to co najmniej $c q/T^2$. Dopuszczenie pomocniczych ujemnych $C$ dotyczy tylko analitycznych funkcji lokalnych.

Z $l=(1-y^2)^{-1/2}$, $v=\operatorname{arctanh}y$ i (77.1)
$$
 \mathcal B(x,0,\theta)=Pd-1/h+\tfrac12 Pd\,x+O(x^2),
 \qquad x/v=kh+O(x).
\tag{89.5}
$$
Istotnie $\alpha-PZ^d=(Pdh-1)y+Pdkh^2 y^2/2+O(y^3)$ i $y=x/(kh)+O(x^2)$. Liniowy współczynnik w (89.5) jest dodatni i niezależny od czasu.

## 3. Jednostajność wyboru

Dowód (80.4) działa także na tym domkniętym prostokącie z parametrami $(x,b')$. Przy różnych $x$ większe z nich jest dodatnie i jego osobliwość przy $\theta=Z$ odróżnia funkcje. Przy równych $x$ współczynnik $b'$ nigdzie nie znika. Dla $x>0$ zmiana współrzędnych $(x,b')\mapsto(x,xb')$ ma odwracalną pochodną. Przy $x=0$ mamy
$$
 \mathcal B_{b'}=-kh,\qquad
 \mathcal B_x=Pd/2-b'\,\partial_x(x/v)|_{x=0}.
$$
Ostatnia pochodna jest stałą razy $h$, ponieważ $v=y+O(y^3)$ i $1-Z$ jest niezależne od $h$. Dwie funkcje pochodne są więc liniowo niezależne również przy $x=0$. Argument zwartości z LXXX stosujemy na stałym odcinku obejmującym 0. Dla $q^{o(1)}$ punktów i dowolnego ustalonego $e>0$ poza zbiorem czasów miary $O(q^{-e/m+o(1)})$ zachodzi jednocześnie
$$
 |C_q(x_i,b'_i,\theta)-C_q(x_j,b'_j,\theta)|>
 q^{-e}|x_i-x_j|\qquad(i\ne j).
\tag{89.6}
$$
W szczególności nie wymagamy odstępu między wszystkimi $x_i$.

Przy stałych $q,p,u$ i $\theta\to0$, $\sigma\to0$, $C\to B_k>0$, przez (89.2) i $L_\theta=L/((1+L)h)$ mamy
$$
 \partial_\theta\Re F_*\sim -2\sigma/(k^2 L),\qquad
 \partial_\theta\Im F_*\sim -2\sigma/k,\qquad
 \beta=\frac{2\sqrt{|w_*-A|\,|w_*-\bar A|}}{|w_*-A|+|w_*-\bar A|}
 \sim\sigma/k.
\tag{89.7}
$$
Na pełny obrót przypada zmiana logarytmu modułu $O(1/L)$. Jest ona $o(\beta)$ dokładnie w potrzebnym tu przypadku $u\to\infty$. [XCIII](ALFA_XCIII.md) uzasadnia to ostatnie przejście dla szeregu nieskończonego.
