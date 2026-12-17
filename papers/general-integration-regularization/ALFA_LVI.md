# Alfa LVI · dokładna poprawka od ruchomego końca przy k = 2

17 grudnia 2026 · [Punkt 1](STATUS.md) · [Osłona XLV](ALFA_XLV.md) · [Siodła](ALFA_LVII.md) · [Znak](ALFA_LVIII.md)

**Projekt argumentu do audytu.** Dla $f(t)=\exp(-\exp(t^2))$ chcemy zastąpić osłonę Taylora z (45.7) całką z dokładnej funkcji po dodatkowej zmiennej. W tej notatce podajemy tożsamość i analizę części oddalonej od dodatniej półosi. W LVII–LVIII badamy największy wkład i jego znak. Cały argument asymptotyczny korzysta z geometrii XXXIX, XLV oraz analizy macierzowej XX.2, XXIII i XL §3.

## 1. Dane i wybór konturu

Jak w [XL §1](ALFA_XL.md) i [XLV](ALFA_XLV.md) niech $m=2q$, $\lambda=p/q$, $e^L=q\varepsilon$, $\varepsilon=1/(2L(1-\theta))$, $t=\theta\sqrt L$, $\mathfrak h(x)=\exp(-\exp(L(\theta+(1-\theta)x)^2))$. Zakładamy
$$
B=\log(1/\varepsilon),\quad h=2+2\varepsilon-\lambda,\quad
h B/\varepsilon\longrightarrow H\in(0,\infty),\quad
\theta\to0,\quad\varepsilon\to0.
\tag{56.1}
$$
Korzystamy z $A=a+ib$, $R=|A|$, $K$, $G$, $\ell$, $V$, $D$ z XXXIX. Piszemy
$$
\mathcal P(w)=2G(w)-\ell-2\log w,\qquad
\Re\mathcal P(w)=D(w),\qquad H_c=8\log 2 .
$$
Na dodatniej półosi na prawo od $K$ bierzemy $\Im\mathcal P=-\pi\lambda$ (z dokładnością do okresu $2\pi\lambda$). Oznaczenia $H_c$ i $H_*$ z XLV dotyczą dwóch różnych oszacowań.

Łuk $K$ jest w tej skali wykresem radialnym dla $-\alpha\le\psi\le\alpha$, $\alpha=\arg A$. Wyjaśniamy potrzebną transwersalność. Na zewnętrznej części to pochodna radialna $\log\rho+1+\rho\cos\psi$ przy $\rho<1$. Na skali pośredniej wynika z kierunku $\pi/4$ dla $w-a$ i (39.5). W skali końca $w=a+b(x+iy)$ gałąź graniczna (39.4) ma dla $y>1$ postać $x=x(y)>0$, z pochodną $\Im\sqrt{1+(x+iy)^2}/\Re\sqrt{1+(x+iy)^2}$. Pochodna jest ograniczona na każdym rozważanym zwartym zakresie również przy $1$ przez kierunek $\pi/6$. Promień jest tu prawie poziomy. Karty z XXXIX §§2–3 i XLV §1 dają więc kąt oddzielony od zera na całym łuku, z odbiciem na dole. W szczególności wykres ma ograniczoną pochodną po kącie. Oznaczamy go $r_K(\psi)e^{i\psi}$.

Przesuwamy łuk do $K'$ o promieniu $r(\psi)=(1+b^9)r_K(\psi)$. Na obu końcach pozostawiamy radialne wyjścia od nowych końców do nieskończoności. Używamy też drogi odniesienia $\Sigma$ z pierwotnym $K$ i wyjściami długości $b^4$. Przesunięty łuk mieści się w rurze $b^6$. Każdy punkt na promieniu o kącie $\psi$ od $r(\psi)$ na zewnątrz ma odległość $\gtrsim b^9$ od $K$ przez ograniczoną pochodną i $r_K\asymp1$ (również przez szczelinę kątową przy końcach).

Niech $r_0=1+\varepsilon\log 2-\varepsilon^2$ jak w XLV i
$$
x_b(\psi)=-r_b(\psi)e^{-i\psi}.
$$
Na początek bierzemy $r_b=r_0$. Dopuszczamy też, przy $\theta=O(\varepsilon)$, gładką parzystą zmianę na $|\psi|<2\delta$ z małym stałym $\delta$, z $r_b=1+O(\varepsilon)$ i $r_b'=O(\varepsilon)$. Tylko w tym przedziale $|\mathfrak h|$ na drodze zmiany może kosztować $\exp(Cq\varepsilon)$ zamiast $\exp((2+o(1))q\varepsilon)$.

## 2. Tożsamość bez reszty Taylora

Weźmy wielomian z (31.8) o stopniu $N-1$, $N>2p-2-m$, i jego transformatę wraz z częścią dodatnią $\mathcal L$ z (31.1). Właściwe momenty na zmienionej drodze są te same przez XXXI §4. Dla $w$ na tej drodze odejmijmy
$$
L_b(w)=\int_{x_b(\arg w)}^\infty \mathfrak h(x)e^{qwx}\,dx
$$
przez 0 i dodatnią półoś. Zapis $M_b$ oznacza macierz, w której zastąpiono $\mathcal L$ przez $L_b$ na całej zmienionej drodze. Wtedy dokładnie
$$
\begin{aligned}
 M-M_b&=\int v_p(w)v_p(w)^{\mathsf T}
    e^{-q(2G(w)-\ell)}d\mu,\\
d\mu&=\sqrt{\frac{q}{2\pi\varepsilon}}\,
 \frac{e^{i\psi} x_b'(\psi)}{2\pi i}
 \exp\{q(\mathcal P(w)+wx_b)\}\,\mathfrak h(x_b)\,dR'\,d\psi,\qquad
 w=R'e^{i\psi},\quad R'\ge r(\psi).
\end{aligned}
\tag{56.2}
$$

**Dowód.** Dla jednomianu stopnia $j\le2p-2$ piszemy $E(w,x)=w^{j-m}(\mathcal L(w)-\int_x^\infty\mathfrak h(z)e^{qwz}dz)$. Przy ustalonym $x$ jest to funkcja holomorficzna dla $w\ne0$, bo po skróceniu zostają skończona całka i skończony szereg Laurenta. W zmiennych $R',\psi$ mamy
$$
\partial_\psi(E w_{R'})-\partial_{R'}(E w_\psi)=
 w^{j-m}\mathfrak h(x_b)e^{qwx_b}x_b' w_{R'} .
$$
Całkujemy od $r(\psi)$ do stałego $V_1$, następnie od $-\alpha$ do $\alpha$. Pochodna dolnej granicy daje składnik $r' w_{R'}$ wzdłuż $K'$. Wartości przy $\pm\alpha$ dają oba wyjścia z kierunkiem od dolnego do górnego. Na zewnętrznym łuku przy stałym $q$ reszta po całkowaniu przez części jest $O_q(V_1^{j-m-N-1})$ plus wykładniczy zanik z $wx_b=-r_b V_1$. Użyliśmy zgodności $N$ współczynników w zerze, na promieniach od 0 do $x_b$ z $r_b$ oddzielonym od zera. Po pomnożeniu przez długość łuku pozostaje $o(1)$. Przejście $V_1\to\infty$ i włączenie normalizacji daje (56.2). W szczególności lewy wielomian nie występuje w mierze. Zniknięcie na łuku w nieskończoności ma tu charakter dokładny dla każdego ustalonego $q$.

## 3. Zastąpienie nieholomorficznej amplitudy na części krótkiej

Potrzebujemy na $\Sigma$ amplitudy holomorficznej do zastosowania XX.2. Na $K$ i wyjściach zachodzi
$$
D(w)-r_b(\arg w)|w|+q^{-1}\log|\mathfrak h(x_b)|\le -c h
\tag{56.3}
$$
dla dużych $q$. Na $K$ poza okolicą końców wystarcza $D=-\Re w+O(\varepsilon)$ i stały zapas $|w|+\Re w$. Na wyjściach z dala od końca działa granica $2+2\log(|w|/2)-|w|<0$ oraz logarytmiczna osłona ogona. Blisko końca używamy rachunku §4 poniżej przy $r_0$. W rurze szerokości $O(b^6)$ wokół $\Sigma$ zachowujemy osłonę z $-\Re(w+\varepsilon F_0)$ zamiast $D$ i mniejszym $c$, przez porównanie z $K$ na odległości $O(b^4)=o(h)$ i ograniczone pochodne fazy. Symbol $F_0$ jest z (31.2), a na całej części końcowej wystarcza osłona (40.3).

W tej rurze definiujemy $f_b=\sqrt{q/(2\pi\varepsilon)}w^{-m}e^{qV}L_b$. Ma ona przybliżenie $f_0+O_{\log}(q^{-1/5})$ z (31.2). Istotnie w XL §2 i XLV §4 używamy tylko całki od $x_b$, bez błędu (40.4). Przy $\pi-\arg w\to0$ warunki na pion i prawy koniec łącznika są takie same, a na lewym końcu wystarcza (56.3) z osłoną (40.3). Z dala od ujemnego cięcia działa ta sama stała strata na łączniku z (31.4), także po zmianie $r_b$ w małym kącie, gdzie cały dysk o promieniu $1+O(\varepsilon)$ kosztuje $\exp(O(q\varepsilon))$. Z tych samych argumentów z (39.6) wynika wykładniczo mała znormalizowana wariacja na wyjściach za $\Sigma$, z wykładnikiem $\le -q/(\log q)^C$.

Jedyna pochodna $\bar\partial f_b$ pochodzi od dolnej granicy, więc ma moduł $\le\exp(-c qh/2)$ przez (56.3). W mniejszej rurze odejmujemy całkę Cauchy'ego–Greena z tej pochodnej po większej rurze, z jądrem $1/(\pi(w-z))$ względem pola w $z$. Jej moduł jest $O(\exp(-c qh/2))$, bo całka z odwrotności odległości jest jednostajnie ograniczona na ograniczonym obszarze. Otrzymujemy holomorficzne $f^\circ$ z tą samą dokładnością. Rury i poprawkę symetryzujemy przez sprzężenie. Dla ciągłości po parametrach można użyć ciągłego odcięcia równego 1 na mniejszej rurze i 0 poza większą.

Stosujemy XL §3 i XLV §4 do macierzy $M^\circ$ dla $f^\circ e^{-qV}$ na $\Sigma$, z dodatnią amplitudą w punkcie rzeczywistym. Zdeformowanie tej całki na $K'$ z pozostałymi odcinkami do końców $\Sigma$ nic nie zmienia. Na nowej drodze $\Re(2G-\ell-V)\le O(b^9)$ przez przesunięcie z $K$ i (39.6). Stąd $M_b-M^\circ$ w normalizacji (56.2) odpowiada mierze o wariacji $\le\exp(-q/(\log q)^{C'})$. Wszystkie poprawki są teraz poza rurą o promieniu $c b^9$ wokół $K$. W (23.3) z modyfikacjami XL §3 wolno wziąć odległość $c b^9$, większą od szerokości soczewek $O(b^{12-1/3})$. Daje to $K_q=q^{o(1)}$ w sensie górnej osłony. W stałym dysku wokół 2 dostajemy dokładniej $K_q=K_*+O(q^{-1/5+o(1)})$ z pochodnymi, przez wzór pierwszej kolumny z XX §3 i koszt $q^{o(1)}$ w XL §3. W szczególności nie przykładamy osłony zewnętrznej do punktów na samym $K$.

## 4. Koszt na promieniach od K na zewnątrz

Najpierw $r_b=r_0$. Na całym zewnętrznym sektorze z (56.2) logarytm modułu wykładnika z $\mathfrak h$ włącznie, podzielony przez $q$, jest co najwyżej
$$
 D(w)-r_0|w|+2\varepsilon+O(\varepsilon^2).
\tag{56.4}
$$
Na stałym pierścieniu prawą stronę ogranicza $E_0$ z XLV §2 z błędem $O(\varepsilon^2)$, przez $\log u\le u-1$. Dokładna dodatkowa strata wynosi $\gamma(y-1-\log y)$, $y=r_0|w|/\gamma$, z dokładnością do $O(\varepsilon^2)$ na pierścieniu, gdzie $\gamma=2(\lambda-1)+\varepsilon^2$. W szczególności poza $|w|\to2$ występuje stała strata na zwartych przedziałach. Przy dużych promieniach działa $D\le 2(\lambda-1)\log |w|+O(1)$ z XXXIX §4.

Potrzebne jest rozszerzenie (45.3)–(45.6) z łuku na zewnętrzną część sektora. W (39.8) i (45.4) można użyć szerszego obwodu jak w XXXIX §2 dla wszystkich $r_K(\psi)\le |w|\le V$ przy dowolnym stałym $V$. Argumenty są oddzielone od cięcia logarytmu o co najmniej $c b$, pierwiastek kontynuujemy z nieskończoności po promieniach. Całkę od $A$ prowadzimy po prawej stronie $K$, potem promieniowo. Gdy punkt końcowy jest blisko $-2$, ale dużo dalej od $a$ niż $b$, można też iść po wyjściu od $A$, a potem po okręgu względem $a$ do punktu. Na górze w tym otoczeniu zewnętrzny sektor w pierścieniu leży pomiędzy wyjściem i wykresem $K$ z XXXIX §3. Daje to długości $O(t)$ w pierścieniach o promieniu $t$ względem $a$. Dla punktów odległych od $-2$ stosujemy tę samą drogę do stałego promienia oraz dalszą drogę o ograniczonej długości z dala od $-2$. Odbijamy na dole.

Pozostaje uzasadnić znak w skali $b$. Przy $w=a+b\xi$, $\xi=x+iy$ graniczny obszar u góry ma $y\ge1$ przez położenie zewnętrzne względem łuku i promienia wyjścia. Z (45.4) i $b^2\sim8h$ wynika
$$
\frac{\Re(J(w)-J(A))}{b^2}
\longrightarrow -\frac12\Re\int_i^\xi
 (\sqrt{1+z^2}-z)\,dz .
$$
Pierwiastek na $iy$, $y>1$, to $i\sqrt{y^2-1}$. Całka na osi przed mnożnikiem $-1/2$ ma część rzeczywistą $\int_1^y(t-\sqrt{t^2-1})dt\ge0$. Na poziomym odcinku $\Re\sqrt{1+(x+iy)^2}$ ma znak $x$ i moduł co najmniej $|x|$, jak widać po podniesieniu do kwadratu. Dalsza część rzeczywista całki jest zatem również nieujemna. Działa to w granicy na brzegu i w punkcie rozgałęzienia przez ciągłość. Dostajemy $E_0\le-2h+o(h)$.

Na skali pośredniej $|w-a|/b\to\infty$, $w\to-2$, obowiązuje (45.5) z ujemnym wyrazem dominującym przez te same osłony długości. To uzasadnia (56.3) również w pobliżu końca. Na pozostałej części dla $w\to2z$, $|z|=1$, $z\ne-1$, mamy
$$
 E_0(w)/\varepsilon\longrightarrow F(z)-H,\qquad
 F(z)=4\Re((1+z)\log(1+1/z)).
\tag{56.5}
$$
Jest to (45.6) z tym samym wyborem gałęzi. Dla $z=e^{i\psi}$ maksimum jest równe $H_c$ i występuje tylko w $\psi=0$. Istotnie, pisząc $u=|\psi|/2$,
$$
 F/8=\cos^2u\log(2\cos u)+u\sin u\cos u .
$$
Pochodna wynosi $u\cos(2u)-\sin(2u)\log(2\cos u)$. Dla $0<u<\pi/4$ mamy $\log(2\cos u)> u\cot(2u)$, bo różnica startuje od $\log 2-1/2>0$ i ma pochodną $(2u-\sin(2u))/\sin^2(2u)>0$. Ten sam rachunek z różnicą działa aż do $\pi/2$.

W konsekwencji dla $H>H_c$ miara (56.2) ma wykładniczo małą wariację, wystarcza $\exp(-c q h)$ z ewentualnym zmniejszeniem $c$. Dla ustalonego $\delta>0$ ma ona taką osłonę poza $|\psi|<\delta$ również przy $H$ nieco poniżej $H_c$. Gdy $r_b$ zmienia się tylko przy $|\psi|<2\delta$, z $r_b\ge r_0-O(\varepsilon^2)$ i $r_b=1+O(\varepsilon)$, w części $\delta\le|\psi|\le2\delta$ koszt $\mathfrak h$ jest $o(\varepsilon)$ po podzieleniu logarytmu przez $q$, bo $\Re(\theta+(1-\theta)x_b)^2\le 1-c_\delta$ dla małego stałego $\delta$. To pozwala na interpolację promieni w LVII.

## 5. Granica wystarczalności

Przez odwracalność $M^\circ$, rozwinięcie XX §4 i osłony jądra nie ma zer przy (56.1) z $H>H_c$. Zatem w (45.1) **dla tej jednej funkcji przy $k=2$** można przyjąć dowolne $H_0>8\log2$. Istotnie w ostatnim kroku XLV §4 podciągi z $h\gtrsim\varepsilon$ obsługuje XL, z $h=o(\varepsilon)$ i $hB/\varepsilon\to\infty$ sama XLV, a pozostałe mają (56.1) z $H\ge H_0$. To jeszcze nie daje dopasowanej dolnej granicy. [LVII](ALFA_LVII.md) bada pominięty mały kąt.

**Do audytu.** Istotne są znak brzegowy w (56.2), przejście od $L_b$ do amplitudy holomorficznej, kąt wyjścia przy zlewaniu końców i użycie (45.4) poza samym łukiem.
