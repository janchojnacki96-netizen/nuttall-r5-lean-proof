# Alfa XVIII · audyt H1 i wspólny krok dla H2–H3

16 grudnia 2026 · [Stan G07](STATUS.md) · [Plan](README.md#g07) · [Testy](check_alfa_xviii.py)

**Wniosek.** H1 można wyprowadzić dla jawnego modelu skalarnego bez zakładania czegokolwiek o rzeczywistym minimum. Dla H2 dowodzimy dodatniości w dwóch zakresach. Dla H3 redukujemy sprawę do tych samych typów oszacowań konturowych co przy H2, z jawnym zakresem parametrów. Nadal trzeba je wykazać dla pełnego jądra. Tekst jest dowodem do audytu, bez formalizacji w Lean.

Dla ustalonego $k=3/2,5/2,\ldots$ rozważamy

$$
f(t)=\Phi(t^k),\quad
\Phi(v)=\sum_{n\ge1}e^v x_n(2x_n-3)e^{-x_n},\quad
x_n=\pi n^2 e^{4v}.
$$

Piszemy $Ih(t)=\int_t^\infty h(v)\,dv$, $g_m=I^mf$ oraz
$T_{p,m}=(-1)^{p(p-1)/2}\det[g_m^{(i+j)}]_{i,j=0}^{p-1}$.
W XVII $p$ oznacza rozmiar testu, $r$ największy sprawdzany rozmiar, $m=2q$ całkowity poziom. Pochodne w zerze są prawostronne. Stałe mogą zależeć od ustalonego $k$.

## 1. H1 od równań końców do dwóch pochodnych reszty

Poniżej odtwarzamy i sprawdzamy rachunek VIII (rozdziały o siodłach i gęstości). Podajemy także definicję modelu bez odwołania do odwracalności macierzy momentów.

### Końce

Niech $B=\log4$, $Y=\pi/B$, $\lambda=p/q=1+\delta$, $0\le\theta\le\theta_0<1$,

$$
\pi e^L=q\varepsilon,\qquad
\varepsilon=\frac1{kL(1-\theta)},\qquad
d=(k-1)(1-\theta),\qquad
H(z)=kL((1+z/L)^{1/k}-1).
$$

Używamy gałęzi od dodatniej półosi. Na stałym otoczeniu łuku od $-2i$ do $2i$ biegnącego po prawej stronie zera definiujemy

$$
z_v+v=\log w+\log H'(z_v),\qquad
V[v]=2\log w-w-\varepsilon(wH(z_v)-e^{z_v+v}),\qquad
C=V[B]-V[0].
$$

Dla $0\le v\le\log 9$ rozwiązanie jest analityczne w małym $\varepsilon$ przez twierdzenie o funkcji uwikłanej, gdyż pochodna lewej strony po przeniesieniu wszystkiego na lewo wynosi w granicy 1. Rozwinięcia są jednostajne na zwartych otoczeniach po zmniejszeniu ich promienia. Niech $A=a+ib$, $b>0$, $T(w)=\sqrt{(w-A)(w-\bar A)}\sim w$ z cięciem po takim łuku. Dla dodatnio zorientowanego obwodu otoczenia łuku piszemy

$$
\langle h\rangle=\oint \frac{h(w)}{T(w)}\frac{dw}{2\pi i},\quad
J_j=\langle w^j V[0]'(w)\rangle,\qquad J_0=0,\quad J_1=2(1+\delta).
$$

Obwód można ustalić raz, z zerem na zewnątrz. Przy $a>0$ przez ściągnięcie do odcinka średnia jest całką z $h(a+ib\cos u)$ po $0<u<\pi$ podzieloną przez $\pi$. Dla $R=\sqrt{a^2+b^2}$ otrzymujemy

$$
\langle 1/w\rangle=1/R,\quad
\langle\log w\rangle=\log((a+R)/2),\quad
\langle w\log w\rangle=a\log((a+R)/2)+a-R.
$$

Pierwszy wzór wynika z podstawienia tangensa połowy kąta. Drugi dostajemy całkując pierwszy po $a$ i porównując w nieskończoności. Trzeci wynika przez części z całki z $\cos u\log(a+ib\cos u)$. Analityczność na ustalonym obwodzie przedłuża je przez $a=0$. Dla $\varepsilon=\delta=0$ mamy $J_0=2/R-1$, $J_1=2-a$, więc w $(a,b)=(0,2)$ wyznacznik jakobianu po $(a,b)$ wynosi $-1/2$. Istnieje jedno lokalne rozwiązanie analityczne.

Stacjonarność usuwa przyrost $z_0$ w pierwszej wariacji i daje

$$
V[0]=2\log w-w-\varepsilon w(\log w-1)
+\tfrac12 d\varepsilon^2w\log^2 w+O(\varepsilon^3).
$$

Bez ostatniej poprawki układ jest równoważny $2/R=1+\varepsilon\log((a+R)/2)$ i $a=R(1-2\lambda/(2+\varepsilon R))$. Przy $\delta=O(\varepsilon)$ stąd $R=2+O(\varepsilon^2)$. Ponieważ pochodna $J_1$ po $b$ znika w punkcie bazowym, wpływ poprawki na $a$ jest wyznaczony przez jedną całkę. Łącząc wartości przy $iv,-iv$ i podstawiając $v=2\sin u$, dostajemy

$$
\langle w(\log^2w+2\log w)\rangle_{0,2}
=-2\int_0^2\frac{v(\log v+1)}{\sqrt{4-v^2}}\,dv=-8\log2.
$$

Przejście $a\downarrow0$ jest dozwolone przez ograniczoność $w\log^2 w$ przy zerze. Zatem

$$
a=2(\varepsilon-\delta)(1-\varepsilon)-4d\log2\,\varepsilon^2+O(\varepsilon^3),
\qquad b=2+O(\varepsilon^2).
$$

### Siodło i amplituda

Dla $w$ wewnątrz obwodu niech $J(w)=\langle V[0]'(\xi)/(\xi-w)\rangle$ (średnia w $\xi$). Przy zerowych parametrach $J(w)=-1/w$ przez residua. Wprowadzamy

$$
D(t)=-i\sqrt{2b+t}\,J(A+it),\quad
\varphi(A+i\xi^2)=2i\int_0^\xi u^2D(u^2)\,du,\quad S=\varphi-C.
$$

Mamy $D(0)\to1$. Stąd $\xi_*D(\xi_*^2)=C'(A+i\xi_*^2)$ daje analityczne $\xi_*=B\varepsilon+O(\varepsilon^2)$, bo $C=\varepsilon w\int_0^B H'(z_v)dv$. Niech $w_*=A+i\xi_*^2$, $U+iV_*=S(w_*)$. Przez całkowanie i różniczkowanie w tej karcie

$$
S(w_*)+C(A)=-iB^3\varepsilon^3/3+O(\varepsilon^4),\qquad
S''(w_*)\sim-i/(2B\varepsilon).
$$

Dla $h_v=\log A-v$ zachodzi

$$
H'(z_v)=1-d\varepsilon h_v+\varepsilon^2
\left(d^2 h_v+\tfrac12 d(2k-1)(1-\theta) h_v^2\right)+O(\varepsilon^3).
$$

Średnia $\log2-v$ na $[0,B]$ znika. Ponieważ $\arg A=\pi/2-a/2+O(\varepsilon^2)$, średnia $Ah_v$ ma część rzeczywistą $-\pi+a+O(\varepsilon^2)$ i urojoną $O(\varepsilon)$, a średnia $Ah_v^2$ ma część rzeczywistą $O(\varepsilon)$. Dostajemy

$$
U=-B\varepsilon(1-d\varepsilon)(a+\pi d\varepsilon)+O(\varepsilon^4),
\qquad V_*=-2B\varepsilon+O(\varepsilon^3).
$$

Wszystkie powyższe reszty po wstawieniu $\delta=\varepsilon h$ i wyjęciu wskazanej potęgi są analityczne dla ograniczonego $h$.

Dla jasności definiujemy także prefaktor. Niech
$\mathfrak f_j(w)=j^4 e^{9z_v/4}H'(z_v)/\sqrt{w(H'(z_v)-H''(z_v))}$ przy $v=\log j^2$. Niech $F=\log\mathfrak f_1$. Lokalnie definiujemy

$$
\log\mathcal D(w)=\tfrac12F(w)-\tfrac12T(w)
\left\langle\frac{F(\xi)-F(w)}{\xi-w}\right\rangle .
$$

Jest to formuła z VIII po odjęciu wartości w punkcie. Przy orientacji łuku w górę dodatni obwód biegnie w dół po lewym brzegu, a $\langle1/(\xi-w)\rangle=-1/T(w)$ dla $w$ między cięciem a obwodem. Na górnej karcie $T(A+i\xi^2)=i\xi\sqrt{2b+\xi^2}$. Iloraz różnicowy ma usuwalną osobliwość. Zatem $\mathcal D(w_*)^2=\mathfrak f_1(A)(1+O(\varepsilon))$ z analitycznym błędem.

Dla $g'(w)=((w-A)^{-1}-(w-\bar A)^{-1})/4$ i małego stałego $\kappa>0$ definiujemy

$$
\mathcal Z=\varepsilon^{3/2}
\frac{(1+i\kappa)\mathfrak f_2(w_*)\,i g'(w_*)}
{\mathcal D(w_*)^2\sqrt{2\pi(1+i\kappa)^2S''(w_*)}} .
$$

Pierwiastek ma dodatnią część rzeczywistą. Po wyłączeniu potęg $\varepsilon$ mamy czynniki analityczne bez zer, ponieważ $\varepsilon^2 i g'(w_*)\to1/(4B^2)$, $\mathfrak f_2/\mathfrak f_1\to1/\sqrt2$. W szczególności $\mathcal Z\to e^{i\pi/4}/(4\sqrt{2\pi}B^{3/2})$. Ustalamy ciągły logarytm z tym argumentem w granicy.

### Pochodne rzeczywistego progu modelu

Definiujemy $\mathcal H=qU-\tfrac12\log q-\tfrac32\log\varepsilon+\log|\mathcal Z|$, $\Theta=qV_*+\Im\log\mathcal Z$. Przy $\theta=0$ piszemy $e=e(q)=1/(kL)$, $q=\pi\exp(1/(ke))/e$. Dla $p=r$ rozwiązujemy $\mathcal H=0$ względem $q=q_0(r)$.

W równaniu podzielonym przez $q e^2$ składniki logarytmiczne są płaskie jako funkcje $e$ przy $0^+$ wraz ze wszystkimi pochodnymi po $e,h$. Po przedłużeniu ich zerem na lewo otrzymujemy równanie gładkie. Pochodna $U/e^2$ po $h$ wynosi w granicy $2B$. Równanie $a=-\pi d e+O(e^3)$ daje więc

$$
\delta(e)=c_* e+b_k e^2+O(e^3),\quad c_*=1+\pi(k-1)/2,\quad
b_k=(k-1)(\pi/2-2\log2)>0.
$$

Funkcja $r(q)=q(1+\delta(e))$ ma pochodną $1+c_*e+O(e^2)>0$, bo $q\,de/dq=-ke^2/(1+ke)$. To uzasadnia odwrócenie na całym końcowym przedziale. Dalej $e=e(q_0(r))$, $X=2q_0$, $x=X-2r$, $s=\Theta(q_0,r,0)/(2\pi)$. Wtedy

$$
(x,s)=q_0 W(e),\quad W(e)=v_1e+u_2e^2+O(e^3),\qquad
v_1=(-2c_*,-1/Y),\quad u_2=(-2b_k,0).
$$

Oznaczając $D_e=-ke^2/(1+ke)$ otrzymujemy bez różniczkowania nieokreślonej reszty

$$
(x',s')=\frac{W+D_e W'}{1+\delta+D_e\delta'}
=v_1 e+[u_2-(k+c_*)v_1]e^2+O(e^3).
$$

Po prawej kreski w ułamku oznaczają pochodne po $e$. Iloraz jest gładki do zera, więc reszta po $j=0,1,2$ różniczkowaniach ma rząd $O(e^{3-j})$ przez twierdzenie Taylora. Wyznacznik obu wektorów wynosi $-2b_k/Y\ne0$. Ponadto $de/dr\sim-ke^2/r$, $X=2r-(2c_*/k)r/\log r+O(r\log\log r/\log^2r)$. **To dowodzi H1 dla tego modelu.** Związek modelu ze znakiem $T_{p,m}$ jest zadaniem H2.

## 2. Część H2 bez założeń o konturach macierzowych

**Twierdzenie.** Istnieją $\eta>0$, $C_0<\infty$ zależne od $k$ takie, że dla wszystkich dostatecznie dużych $m$, wszystkich $t\ge0$ i $1\le p\le\eta m$ mamy $T_{p,m}(t)>0$. Ponadto dla dowolnego poziomu $m\ge0$ i $p\le r$ wystarcza $\pi\exp(4t^k)\ge C_0 r$.

To wersja G06.1 dla pełnej sumy. Pokazujemy skrócony dowód, używając w jednym z zakresów od razu osłony ogona. Stałe nie są zoptymalizowane.

### Kryterium Tody

Dla dodatniego $h$ w lokalnej zmiennej $z$ niech $N=-(\log h)''(0)>0$, $a_1=-(\log h)''/N$. Jeśli współczynniki $a_1-1$ do stopnia $2p-4$ mają moduły najwyżej $K R^{-j}$ w stopniu $j\ge1$, wystarczy

$$
4\sqrt{p/N}< R/(2(1+2K)).
$$

Istotnie dla podpisanych wrońskianów $\tau_j$ funkcji $h$ mamy $\tau_{j+1}\tau_{j-1}=\tau_j'^2-\tau_j\tau_j''$ z tożsamości Desnanota i Jacobiego. Przy $a_j=-(\log\tau_j)''/(jN)$, $b_j=-(jN)^{-1/2}\sum_{i<j}(\log a_i)'$, $d_j=((j+1)N)^{-1/2}$ wynika stąd

$$
b_{j+1}=\sqrt{j/(j+1)}\,b_j-d_j(\log a_j)',\qquad
a_{j+1}=(j a_j+a_1)/(j+1)+d_j b_{j+1}'.
$$

Majoranta $P=P_0(z+s/(1-P))$, $P_0(z)=Kz/(R-z)$ ma nieujemne współczynniki przez iterację od zera. Dla $s<R/(2(1+2K))$ iteracje przy małym dodatnim $z$ są ograniczone przez $1/2$, bo $P_0(z+2s)\le1/2$. Zatem szereg jest zbieżny także w otoczeniu $(s,0)$ i $P_s=P_z/(1-P)$. Jeśli $P(s,\cdot)$ majoryzuje $a_j-1,b_j$, to $P_s$ majoryzuje $(\log a_j)'$. Dwa kolejne kroki kosztują po $d_j$ przyrostu $s$ przez nieujemność współczynników. Startujemy od $b_1=0$. Do $a_{p-1}$ zużywamy najwyżej $2\sum_{j=1}^{p-2}d_j<4\sqrt{p/N}$ i po dwa stopnie na krok. Stąd $a_j(0)\ge1/2$, co indukcyjnie daje $\tau_{j+1}(0)>0$ i legalność kolejnych logarytmów lokalnych. Dla $p=1$ wniosek jest bezpośredni.

### Ogon i jego całki

Niech $A(v)=\pi\exp(4v^k)$ oraz $\kappa_v=4kv^{k-1}$. W skali $v=t+z/\kappa_t$ dla dużego $t$ iloraz $A(v)/A(t)$ dąży lokalnie jednostajnie do $\exp z$. Na małym stałym dysku jego część rzeczywista jest większa od $1/2$. Wtedy

$$
f(v)=2\pi^2\exp(9v^k-A(v))(1+O(1/A(t))),
$$

bo szereg względnego ogona jest ograniczony przez stałą razy $\sum_{n\ge2} n^4\exp(-(n^2-1)A(t)/2)$. Z nierówności Cauchy'ego na mniejszym dysku mamy $-(\log f)''/A(t)\to\exp z$ w tej skali. Kryterium Tody stosuje się z $N\sim A(t)$ i stałymi $R,K$. Zwiększamy $C_0$ tak, by obejmowało także próg na $t$.

Ścisłe znaki na końcowej półosi przechodzą na całki. Dla pełności, jeśli $h$ ma tam ścisłe początkowe wrońskiany do $p$, to wyznacznik z wierszami pochodnych rzędów $0,\ldots,j-2$ układu $h,\ldots,h^{(j-1)}$ w $t$ i ostatnim wierszem wartości w $v>t$ ma znak $(-1)^{j(j-1)/2}$. Nie może znikać, bo kombinacja z zerem krotności $j-1$ w $t$ i zerem w $v$ przeczyłaby wielokrotnemu twierdzeniu Rolle’a po dzieleniu przez pierwszą funkcję i różniczkowaniu. Początkowe wrońskiany skróconego układu są dawnymi podzielonymi przez potęgi pierwszej funkcji. Znak wynika z granicy $v\downarrow t$. Całkowanie ostatniego wiersza daje wrońskian $Ih$ po przeniesieniu tego wiersza na początek i zmianie znaków pozostałych. Oba czynniki znakowe się znoszą.


### Pozostały zakres i punkt zero

Niech $n=m-1$ oraz $s>t$ będzie jedynym rozwiązaniem $n=(s-t)A'(s)$, co wynika z monotoniczności i nieograniczoności prawej strony. Piszemy

$$
u=s-t,\qquad b=\kappa_s u,\qquad M=A(s)=n/b.
$$

Tutaj $s\to\infty$ jednostajnie po $t$, bo $n\le sA'(s)$. Jeśli $b<1$, to $A(t)\ge M\exp(-b)>n/\exp(1)$ przez wypukłość $4v^k$. Wystarczy poprzedni przypadek po zmniejszeniu $\eta$.

Dla $b\ge1$ mamy $b\le k\log(M/\pi)$, stąd $M\to\infty$ jednostajnie. Zamiast przesuwać dolny koniec, tworzymy wielomian

$$
P(z)=\int_t^\infty (v-t-uz)^n f(v)\,dv .
$$

Jego pochodne w zerze do rzędu $n$ są dokładnie $n!u^j g_m^{(j)}(t)$, także przy $t=0$. Połóżmy $y=\kappa_s(v-s)$, $\psi(y)=4(v^k-s^k)$ oraz

$$
F(y,z)=b\log\left(1+\frac{y}{b(1-z)}\right)-\exp(\psi(y))+1.
$$

Wyłączamy czynnik $2\pi^2u^n(1-z)^n\exp(9s^k-M)/\kappa_s$. Na małym stałym dysku w $y$ pozostaje całka z $\exp(MF)$ razy amplituda $\exp(9\psi/4)(1+O(1/M))$, analityczna, ograniczona i oddzielona od zera jak w dowodzie dla ogona. Mamy $\psi(y)=y+O(y^2/s^k)$, $F_y(0,0)=0$ i $-F_{yy}(0,0)=1/b+\beta$, gdzie $\beta=1+\psi''(0)\to1$. Wszystkie potrzebne pochodne są jednostajnie ograniczone, także gdy $b\to\infty$.

**Odrzucenie poza małym odcinkiem.** Dla rzeczywistego $y\ge-b$ używamy modułu potęgi, co nie wymaga gałęzi logarytmu przy lewym końcu. Dla dowolnego dostatecznie małego $\epsilon>0$ i dostatecznie małego $|z|$,

$$
b\log\left|1+\frac{y}{b(1-z)}\right|\le y+\epsilon |y|.
$$

Istotnie zapisujemy wyrażenie pod modułem jako $1+y/b+(y/b)z/(1-z)$ i stosujemy $\log(1+x)\le x$. Dla ustalonego małego $a>0$ mamy $\exp y-1-y\ge c_a |y|$ przy $|y|\ge a$. Ponieważ $\psi(y)\ge y$, wybór $\epsilon<c_a/2$ daje spadek co najmniej $c_a|y|/2$. Na całej osi rzeczywistej $f(v)\le C\exp(9v^k-A(v))$ przez zbieżność szeregu przy $A\ge\pi$. Dla $y>0$ czynnik $\exp(9\psi/4)$ pochłania połowa spadku przy dużym $M$, bo $\psi/(\exp\psi-1-\psi)$ jest ograniczone dla $\psi\ge a$. Dla $y<0$ czynnik jest najwyżej 1. Obie odrzucone całki są więc $O(\exp(-cM))$.

**Siodło.** Dla małych $|z|$ istnieje analityczny punkt $y_*(z)=O(z)$ z $F_y=0$. Promień można wybrać wspólny przez dolną granicę modułu drugiej pochodnej i jednostajne osłony trzecich pochodnych. Przesuwamy $[-a,a]$ o $y_*(z)$, łącząc końce krótkimi odcinkami. Po zmniejszeniu dysku w $z$ łączniki zachowują stały spadek przez ciągłość jednostajną, a $|\Re F(y_*,z)|<c/2$ dla stałej z osłony ogonów. Na odcinku przesuniętym spadek względem siodła jest co najmniej $c'|y-y_*|^2$ przez rozwinięcie Taylora. Przy $|y-y_*|\le M^{-2/5}$ błąd wykładnika jest $O(M^{-1/5})$, a reszta odcinka ma względny spadek wykładniczy w $M^{1/5}$. Całka Gaussa daje, z dokładnością do dodatniego czynnika niezależnego od $z$,

$$
P(z)=(1-z)^n\exp(MF(y_*,z))\,M^{-1/2}
\left(\frac{\sqrt{2\pi}\exp(9\psi(y_*)/4)}{\sqrt{-F_{yy}(y_*,z)}}+O(M^{-1/5})\right).
$$

Nawias jest analityczny i oddzielony od zera. W zerze $F_{zz}=0$, $F_{yz}=1$ i $y_*'=1/(1/b+\beta)$. Zatem

$$
-(\log P)''(0)=n-\frac{M}{1/b+\beta}+O(1)
=n\frac{b\beta}{1+b\beta}+O(1)\asymp n.
$$

Ponadto $(\log P)''=O(n)$ na mniejszym stałym dysku przez nierówność Cauchy'ego. To daje stałe $R,K$ w kryterium Tody. Wybieramy $\eta>0$ tak małe, by spełnić to kryterium i $2p-2\le n$. Dodatnie skale w pochodnych $P$ nie zmieniają znaków. Dowód obejmuje całą półoś i nie zakłada istnienia asymptotyki $m_f(r)$.

**Skutek.** W zastosowaniu do XVII przy $m=X(r)+O(1)$ można w dalszej części audytu ograniczyć się do $p/q\ge 2\eta$ i $A(t)<C_0 r$. Odpada przypadek $p/q\to0$ z IX. Przy $t=\theta(L/4)^{1/k}$ pozostały zakres ma $\varepsilon\le E$ dla pewnego stałego $E$, bo

$$
q/A(t)=D\exp(L(1-\theta^k))\le D\exp D,\qquad D=kL(1-\theta).
$$

Lewa strona jest oddzielona od zera. Nie wyklucza to $\theta\to1$.


## 3. Wspólne oszacowanie wyznacznika dla H2 i H3

W XVII oszacowaliśmy składniki od rzędu trzeciego przez odejmowanie wierszy. Tu odejmujemy również kolumny. Dzięki temu dla dwóch wąskich odcinków koszt kolejnego wymiaru jest proporcjonalny do **kwadratu** szerokości. Dowód działa także dla rosnących mas.

### Lemat

Niech $Q$ będzie sumą Fredholma o wyrazie rzędu $n$ równym
$\int\det[K(x_i,x_j)]\prod_i d\mu(x_i)/n!$, z wyrazem stałym 1.
Niech $D_+,D_-$ będą dwoma odcinkami o średnicach do $h\le1$ i środkach $w_\pm$. Oznaczmy przez $F$ pozostałą część przestrzeni. Przyjmijmy

- na czterech iloczynach odcinków moduły $K,\partial_1K,\partial_2K,\partial_1\partial_2K$ są najwyżej $L\ge1$,
- na parach z choć jednym punktem w $F$ moduł jądra jest najwyżej $P\ge1$,
- wariacje wynoszą najwyżej $M\ge1$ na sumie odcinków i $\rho$ na $F$.

Niech $u=P^2\rho/h^2\le1$ i $LMh^2\le1/2$. Przy $k_{ij}=K(w_i,w_j)$, $\mu_i=\mu(D_i)$ zachodzi

$$
Q=(1+k_{++}\mu_+)(1+k_{--}\mu_-)-k_{+-}k_{-+}\mu_+\mu_-
+O\left((LM)^2[h+LMh^2+u]\right).
$$

**Dowód.** W każdej z dwóch grup punktów na odcinkach zostawiamy jednego reprezentanta. Odejmujemy jego wiersz od pozostałych wierszy danej grupy i tak samo postępujemy z kolumnami. Przez całkowanie po prostokącie podwójna różnica jest ograniczona przez $Lh^2$, pojedyncza przez $Lh$. Dzielimy każdy zmieniony wiersz i kolumnę przez $h$. Dla każdego punktu z $F$ mnożymy wiersz i kolumnę przez $h/P$, więc nawet bez osłon pochodnych mieszanych z $F$ wszystkie wpisy są najwyżej $2L$ w module.

Jeśli jest $b$ punktów z $F$ i $l=n-b$ z odcinków, po cofnięciu operacji, całkowaniu i użyciu nierówności Hadamarda ograniczenie wynosi

$$
\frac{n^{n/2}(2L)^n}{l!\,b!} M^l h^{2(l-2)_+} u^b .
$$

Dla sumy z $b>0$ można całkowicie uniknąć dodatkowego czynnika $L$ przy jednym punkcie z $F$. Po normalizacji każdy jej wiersz z $F$ ma wpisy najwyżej 2. Stąd zamiast $(2L)^n$ bierzemy $2^n L^l$. Ponieważ $n^{n/2}/(l!b!)\le 2^n n^{n/2}/n!$, suma z $b>0$ wynosi $O((LM)^2u)$, a przy $b=0,l\ge3$ jest $O((LM)^3 h^2)$. Obie stałe są absolutne przez zbieżność szeregu $\sum 4^n n^{n/2}/n!$. W rzędach 1 i 2 bez $F$ zastąpienie punktów środkami kosztuje $O((LM)^2 h)$ przez osłony pierwszych pochodnych. Dwa identyczne wiersze z jednej grupy dają zero. Pozostaje wskazany wzór.

### Dokładne wejścia potrzebne z analizy konturu

Niech $O_{\log}$ dopuszcza czynnik $(\log q)^C$. Poniżej podajemy **warunki wystarczające**, nie przyjmujemy tezy o znaku ani o położeniu minimum. Oznaczmy $z=\exp(\mathcal H+i\Theta)$, $W=1+|z|$. Ustalmy $0<\sigma<1$ i $|z|\le q^{1-\sigma}$. Dla $0\le\theta\le\theta_0$, $|\delta|\le C\varepsilon$ potrzebujemy na rozważanym zakresie następujących danych.

1. **Macierz odniesienia.** Po podzieleniu $T_{p,m}$ przez rzeczywisty niezerowy czynnik odniesienia mamy dokładnie powyższy szereg. Czynnik jest ciągły w $\theta$ przy ustalonych $p,q$. Dla połówek trzeba użyć transformaty pełnej sumy przedłużonej w zerze, a dwóch pomocniczych transformat przedłużonych w $x=1/10$ jak w VIII. Błędy obcięcia wpisów należą do $F$. Tożsamość szeregu dla odwracalnej macierzy $M_0$ i zmiany $\int v(x)w(x)^{\mathsf T}d\mu(x)$ wynika przez rozwinięcie $\det(I+M_0^{-1}\int vw^{\mathsf T}d\mu)$ po minorach i permutacjach z jądrem $w(x)^{\mathsf T}M_0^{-1}v(y)$. Nie wymaga odwracalności macierzy zmienionej.
2. **Jądro.** W dyskach o promieniu $\varepsilon^C$ wokół obu siodeł jądro po normalizacji wykładnika jest holomorficzne i ograniczone przez potęgę logarytmu. W czterech parach środków różni się od $K_*$ z VIII o $O_{\log}(q^{-1/5})$. Na pozostałych parach wystarczy $P\le q^A$ dla stałego $A$.
3. **Miara.** Na górnym odcinku $w=w_*+i(1+i\kappa)v$, $|v|\le q^{-1/2}\log^2 q$, miara wynosi $(\mathfrak f_2(w)+O_{\log}(q^{-1/5}))\exp(qS(w))dw/(2\pi i)$. Na dolnym mamy sprzężenie z odpowiednią orientacją. Poza nimi wystarczy $\rho\le q^{-2A-3}$ dla całej odrzuconej miary po normalizacji. Geometria odcinków leży wewnątrz dysków dla dużego $q$.

W punkcie 2 model ma postać

$$
K_*(w,z')=\frac{i\sinh(g(z')-g(w))}{(z'-w)\mathcal D(w)\mathcal D(z')},\qquad
g(w)=\tfrac14\log\frac{w-A}{w-\bar A}
$$

z gałęzią od nieskończoności i symetrią względem sprzężenia. Na przekątnej bierzemy granicę. Z wzoru Cauchy'ego otrzymujemy wymagane cztery osłony pochodnych z $L=O_{\log}(1)$, także dla pochodnej mieszanej. Nie potrzeba aproksymacji jądra modelem na całej drodze.

### Wniosek z tych wejść

W skali odcinka $\Re C_*\sim\kappa/(B\varepsilon)$ dla $C_*=(1+i\kappa)^2 S''(w_*)$. Z karty w §1 mamy $S'''=O(\varepsilon^{-3})$ w odległości $o(\varepsilon^2)$ od siodła. Stąd $qS=qS_*-\tfrac12 q C_*v^2+O_{\log}(q^{-1/2})$. Po wydzieleniu $\exp(qU)$ całka modułu Gaussa jest $O(\sqrt{\varepsilon/q})$ i porównywalna z modułem jego całki zespolonej. Rozszerzenie Gaussa na całą prostą daje względny błąd mniejszy od każdej potęgi $1/q$. Wynik to

$$
\mu_+=\frac{(1+i\kappa)\mathfrak f_2(w_*)e^{qS_*}}{\sqrt{2\pi q C_*}}
(1+O_{\log}(q^{-1/5})),\qquad M=O(1+\varepsilon^2 |z|).
$$

W szczególności $k_{++}\mu_+=z(1+O_{\log}(q^{-1/5}))$ i analogicznie dla sprzężenia. Dla $d_+=|w_*-A|$, $d_-=|w_*-\bar A|$ stosunek modułu iloczynu mieszanych wartości modelowych do modułu iloczynu wartości diagonalnych wynosi

$$
\beta^2=\frac{4d_+d_-}{(d_++d_-)^2}=B^2\varepsilon^2(1+O(\varepsilon)).
$$

Istotnie $g(\bar w_*)=-\overline{g(w_*)}$ na odpowiadających sobie gałęziach i $d_-^2-d_+^2=4b\Im w_*$. Jądro modelowe w dolnej parze jest sprzężeniem górnego. Stosując lemat z $h=2|1+i\kappa|q^{-1/2}\log^2 q$ otrzymujemy

$$
Q=|1+z|^2-\beta^2|z|^2+
O_{\log}\big(W^2(q^{-1/5}+W/q)\big). \tag{1}
$$

Błąd po podzieleniu przez $W^2$ jest mniejszy od każdej ustalonej potęgi $\varepsilon$. W szczególności samo przekroczenie wartości 2 przez $|z|$ nie stanowi bariery w rachunku wyznacznika.


## 4. Przejście od (1) do H2 i H3

Wybieramy $\theta_0<1$ z $c_*(1-\theta_0)<1/4$. Piszemy $e=e(q_0(r))$. Oprócz wejść §3 potrzebna jest **kontrola zewnętrzna**. Dla $m=X(r)+O(1)$ po odjęciu zakresów §2 wystarczy wykluczyć zera przy $p\le q$ na całej półosi i dla $q<p\le r$ przy $\theta\ge\theta_0$. Wtedy znak jest dodatni przez ciągłość od dalekiego ogona. Dla H3 przy $r=p$ potrzebujemy także znaku w $\theta_0$ dla podanych poniżej niższych poziomów albo bezpośrednio dodatniego czynnika odniesienia w zerze.

### Wspólny zakres

Rozważmy $q<p\le r$, $0\le\theta\le\theta_0$, $m=X(r)+a_0$, $|a_0|=O(\log^2 r)$. Wtedy
$\delta/\varepsilon\le c_*(1-\theta)+O(\varepsilon)$, gdyż $L(q,\theta)-L(q,0)=O(1)$. Z §1 po różniczkowaniu przy stałych pozostałych zmiennych otrzymujemy

$$
\partial_p\mathcal H=2B\varepsilon+O(\varepsilon^2),\qquad
\partial_\theta\mathcal H=
\frac{2Bq\varepsilon}{1-\theta}
\left(\delta-2\varepsilon-\pi d\varepsilon/2\right)+O(q\varepsilon^3).
$$

Użyliśmy $(1-\theta)\varepsilon_\theta=\varepsilon L/(1+L)$ i $(1-\theta)d_\theta=-d$. W nawiasie po podzieleniu przez $\varepsilon$ mamy najwyżej $-1-\theta+O(\varepsilon)$. Ponadto przy $p=r,\theta=0$ zachodzi $\partial_q\mathcal H=-2Be+O(e^2)$ w całym przedziale, bo $q\partial_q\delta=-(1+\delta)$, a $q\partial_q e(q)=O(e^2)$. Zatem maksimum wynosi

$$
\mathcal H(q,r,0)=-Be\,a_0+O(e^2 |a_0|),\qquad
\mathcal H(q,p,\theta)\le\mathcal H(q,r,0)-c e(r-p)-c q e^2\theta . \tag{2}
$$

W szczególności przy $\theta_0$ amplituda jest wykładniczo mała w $q e^2$. Jeżeli obowiązują wejścia §3 na odcinku i mamy dodatni znak rzeczywistego testu przy $\theta_0$, to (1) daje tam $Q=1+o(1)$. Ciągły niezerowy czynnik odniesienia jest więc dodatni aż do zera. Nie wymagamy ciągłości znaku samego licznika przez obszar krytyczny.

### H2

Dla ograniczonego $a_0$ wzór (2) daje $|z|\le 2$. Jeżeli test jest niedodatni, z (1) mamy $|1+z|=O(e)$, zatem $|\mathcal H|=O(e)$ i $|\Theta-\omega|=O(e)$ dla pewnej nieparzystej wielokrotności $\omega$ liczby $\pi$. Z (2) wynika $l=r-p=O(1)$ i $y=q e(q)\theta=O(1)$. W tym obszarze

$$
\mathcal H=-Be(a_0+2l+2y)+O(e^2),\qquad
\partial_y\Theta=-2B+O(e),\qquad
\Theta(q,p,0)=\Theta(q_0,r,0)-Bea_0+O(e^2).
$$

Pierwszy wzór wynika przez całkowanie pochodnych powyżej, bo w tym zakresie $\delta=c_*e+O(e^2)$, $\varepsilon=e+o(e^2)$. Dla dwóch ostatnich różniczkujemy $V_*=-2B\varepsilon+\varepsilon^3 R(\varepsilon,\delta/\varepsilon,\theta)$ z analitycznym $R$. Daje to $\partial_p\Theta=O(e^2)$ oraz w zerze $\partial_q\Theta=-2Be+O(e^2)$. Przy ograniczonym $\nu=(\Theta-\omega)/(Be)$ rozwinięcie (1) daje

$$
Q/(Be)^2=(a_0+2l+2y)^2+\nu^2-1+O(e).
$$

Jest to dokładnie lokalny test H2, w obu kierunkach znakowych. Wniosek pozostaje zależny od wejść §3 i kontroli zewnętrznej.

### H3 i szerszy przedział

Teraz $p=r$, $\theta=0$, $D=X(p)-m>0$. Przy ustalonym $0<\sigma<1/2$ i

$$
K<D\le\frac{(1-2\sigma)\log p}{Be}
$$

z (2) mamy $(B/2)e D\le\mathcal H\le(1-\sigma)\log q$ dla dużych $p$. Korzystając z (1) otrzymujemy jednostajnie

$$
Q/|z|^2\ge(1-\exp(-BeK/2))^2-C e^2-o(e^2)>0
$$

po ustaleniu odpowiednio dużego $K$. Stała błędu pochodzi z całego przedziału od $D=0$, przed wyborem $K$. Przy dodatnim czynniku odniesienia daje to ścisły znak w zerze, a przez ciągłość także na prawym otoczeniu. Otrzymaliśmy **warunkowo** zakres rzędu $\log^2 p$. Do H3 z XVII wystarczy znacznie mniej, mianowicie $D\le (2Y+0.01)/e$. Na tym ostatnim zakresie $|z|\le\exp(2\pi+0.01B+O(e))<550$. Do H3 wystarczy zatem wersja wejść dla stałej amplitudy 550. Nie jest konieczny ich dowód dla amplitud rosnących.

### Co już można sprawdzić dla trzeciego składnika

Niech $B_3=\log 9$, $\mu=1-1/k$, $Q_v=\exp(z_v+v)$ w $w=A$. Mamy dokładnie $\partial_v Q_v=\mu Q_v/(L+z_v+\mu)$. W obu rozważanych zakresach $qU\le O(\log q)$ od góry, więc z §1

$$
\frac1B\int_0^B\Re Q_v\,dv\ge -O(\varepsilon^3),\qquad
\Re Q_v=a+\pi d\varepsilon+O(\varepsilon^2).
$$

Jeżeli $a+\pi d\varepsilon$ przewyższa dostatecznie dużą stałą razy $\varepsilon^2$, wszystkie wartości mają dodatni zapas rzędu $\varepsilon^2$. W przeciwnym przypadku z obu wzorów $\Re Q_v=O(\varepsilon^2)$, a $\Im Q_v=2+O(\varepsilon)$ i $\Im z_v=\pi/2+O(\varepsilon)$. Biorąc część rzeczywistą dokładnej pochodnej dostajemy

$$
\partial_v\Re Q_v=\mu\pi/L^2+O(\varepsilon^3)\ge c\varepsilon^2 .
$$

Średnia na $[0,B_3]$ przewyższa średnią na $[0,B]$ o co najmniej $c\varepsilon^2(B_3-B)/2$ w tym drugim przypadku. W obu przypadkach $\Re Q_{B_3}\ge c'\varepsilon^2$ i $\Re(V[B_3]-V[0])(A)\ge c''\varepsilon^3$. Zapas ten obowiązuje także przy przesunięciu $A$ o $\varepsilon^5$, przez ograniczone pochodne. Jest to lokalna kontrola końca, a oszacowanie całej miary na drodze dla ogona wymaga dalszej pracy.

## 5. Co dokładnie pozostaje

| Krok | Stan po XVIII | Brakujące uzasadnienie |
|---|---|---|
| H1 | Wyprowadzenie dla modelu w §1 | Niezależny audyt wyborów gałęzi i normalizacji przy porównaniu z macierzą |
| H2, małe rozmiary i daleki ogon | Dowód w §2 | Stałe są egzystencjalne |
| H2, pozostały obszar zewnętrzny | Otwarte | Dla $p/q\ge2\eta$ wykluczyć zera w zakresach z początku §4, również gdy $\theta\to1$ |
| H2, obszar dwóch siodeł | Redukcja w §§3–4 | Udowodnić odwracalność macierzy pomocniczej, osłony jądra i miary z §3 dla pełnej sumy |
| H3 | Ta sama redukcja przy szerszym zakresie poziomów | Wystarczą wejścia do amplitudy 550 i dodatniość czynnika w zerze. Nie wystarczy wersja do 2 |

W §6 kontrolujemy pierwszy pion. Najbliższy niezależny krok to oszacowanie całej reszty po odjęciu dwóch pomocniczych transformat, z uwzględnieniem pionu przy zerze i obu końców obcięcia. W VIII odpowiadają temu rozdziały o ogonie i pełnej sumie dla połówek, w IX fragment o przywróceniu pionu. Równolegle trzeba sprawdzić w IX konstrukcję jądra w dyskach wokół siodeł. Wyniki skończone z XVII nie są tu przesłanką. Nie wykorzystujemy RH ani silnej hipotezy.

## 6. Dodatkowy krok przy zerze · rzeczywista transformata i pion początkowy

W tej części podajemy ścisłe przejście od pochodnych do macierzy oraz osłonę jednej z części miary odrzuconej w §3. W szczególności dla H3 można uniknąć precyzyjnego oszacowania pochodnej fazy na odcinku wychodzącym z końca łuku, gdy szacujemy samą resztę Taylora przy zerze.

### Dokładna normalizacja

Przy $0\le\theta\le\theta_0$ ustalmy $T_0=(L/4)^{1/k}$, $t=\theta T_0$, $b_0=T_0-t$, $N_0=2\exp(L/4)(q\varepsilon)^2$ i $H_F(x)=f(t+b_0x)/N_0$. Przedłużmy tę funkcję na $x<0$ wielomianem Taylora stopnia $J-1$ w zerze, gdzie $J\ge1$ i $J>2p-2-m$. Dla $\Re w=c>0$ mamy

$$
L_F(w)=\int_0^\infty e^{qwx}H_F(x)\,dx
+\sum_{j=0}^{J-1}\frac{(-1)^j H_F^{(j)}(0)}{(qw)^{j+1}}.
$$

Jest to dokładna dwustronna transformata przedłużenia. Po $J+1$ całkowaniach przez części na dodatnim odcinku otrzymujemy $O_{q,c}((1+|\Im w|)^{-J-1})$. Wszystkie potrzebne pochodne na dodatnim ogonie są całkowalne z wagą wykładniczą przez zanik składników theta. W zerze wystarcza parzystość $\Phi$, wynikająca z tożsamości Jacobiego. Dokładniej dla $P(v)=\sum_{n\ge1}\exp(-\pi n^2\exp(4v))$ mamy $\Phi=e^v(P''+2P')/8$ i $e^v(1+2P(v))$ jest parzyste. Zastosowanie $\partial_v^2-1$ daje parzystość $\Phi$. Szereg jest holomorficzny przy $v=0$, a $2k$ całkowite.

Niech $M_{ij}=\sqrt{q/(2\pi\varepsilon)}\int_{\Re w=c} w^{i+j-m}L_F(w)dw/(2\pi i)$, $0\le i,j<p$, z orientacją w górę. Odwrócenie Fouriera dla przedłużenia po $m$ całkowaniach od prawej daje

$$
g_m^{(i+j)}(t)= N_0 b_0^m q^{1-m}\sqrt{2\pi\varepsilon/q}
(-q/b_0)^{i+j}M_{ij}.
$$

Istotnie całkowanie mnoży transformatę przez $1/(qw)$, a miara odwrotna ma dodatkowy czynnik $q$. Warunek na $J$ zapewnia całkowalność także przy $i+j=2p-2$ i ciągłość wymaganych pochodnych. W wyznaczniku pozostaje zatem wyłącznie dodatni mnożnik przed podpisanym $\det M$. Nie zastosowaliśmy parzystości do pojedynczych składników.

### Większy dysk dla pełnej sumy

Załóżmy teraz $0\le\theta\le C L^{-1/k}$ dla stałej $C$, co obejmuje $t=0$ i całe okno ograniczonego $y$. Funkcja $\mathcal F(z)=\Phi(z^k)$ jest holomorficzna i ograniczona na pewnym stałym otoczeniu każdego zwartego odcinka dodatniej półosi z zerem. Przy zerze wynika to z szeregu w potęgach $z^{2k}$, a dalej z lokalnie jednostajnej zbieżności dla $\Re(\exp(4z^k))>0$. Ponieważ $t$ pozostaje w zbiorze zwartym, $H_F$ jest ograniczona na $|x|\le c_1 L^{-1/k}=r_0$ przez stałą niezależną od $q$. Stąd $r_0/\varepsilon\to\infty$.

Ustalmy $R=\pi(1+d)/2+\xi$ z małym stałym $\xi>0$, $J=\lfloor 2Rq\varepsilon\rfloor$. Dla $\delta\le (1+\pi d/2)\varepsilon+O(\varepsilon^2)$ mamy $J-2q\delta\ge c q\varepsilon$, więc normalizacja powyżej jest dozwolona. Oznaczmy przez $P_J$ wielomian przedłużenia. Na pionie $x=i\varepsilon s$, $0\le s\le R$, zachodzi

$$
|H_F(x)-P_J(x)|\le C_1(\varepsilon s/r_0)^J .
$$

Po dodaniu dolnej sumy z $L_F$ całka z wielomianu zostawia tylko wyrazy w górnym końcu. Dla $w=u+iv$, $v\ge0$, $|w|\ge c_0>0$ ich suma ma osłonę $C_2 e^{-q\varepsilon vR}/(q|w|)$. Rzeczywiście na połowie dysku $P_J$ jest jednostajnie ograniczony przez szereg geometryczny. Osłony Cauchy'ego dla pochodnych na pionie dają iloraz majorant kolejnych składników najwyżej $4J/(r_0 q c_0)=o(1)$.

Dla samej reszty mamy silniejszą osłonę. Z oszacowania przez długość i niezależnie przez całkę gamma po rozszerzeniu do nieskończoności otrzymujemy

$$
\left|\int_0^{i\varepsilon R} e^{qwx}(H_F-P_J)(x)\,dx\right|
\le C_3\varepsilon\left(\frac{C_4\varepsilon}{r_0(1+v)}\right)^J.
$$

Dla $v\le1$ wystarcza długość. Dla $v\ge1$ używamy $J!\le J^J$ i $J/(q\varepsilon)\le2R$. Przypuśćmy jedynie, że logarytm modułu normalizacji podzielony przez $q$ jest ograniczony z góry przez $C_5\varepsilon+2\delta_+\log(1+v)$, gdzie $\delta_+=\max(\delta,0)$. Wtedy po normalizacji prawa strona jest co najwyżej

$$
\exp(-c_2 q\varepsilon\log L)(1+v)^{-c_3 q\varepsilon}.
$$

Wynika to z $\log(r_0/\varepsilon)=(1-1/k)\log L+O(1)$ i zapasu w $J-2q\delta_+$. Nawet mnożenie przez ustaloną potęgę $q$ zachowuje zanik szybszy niż dowolna potęga odwrotna. Na ograniczonej części drogi wystarcza zatem górna osłona $O(\varepsilon)$ dla wykładnika normalizacji, bez obliczania jego współczynnika. Ta poprawa dotyczy **reszty na pierwszym pionie**. Wyraz w górnym końcu, łącznik, pionowe części pomocnicze i pozostałe fragmenty miary nadal wymagają osobnej kontroli. Nie stosujemy większego dysku do oddzielnych składników.

### Sprawdzenie osłony normalizacji dla modelu

Dla kompletności rozważmy wykładnik $D(w)=\Re(2G-\ell-2\log w)$ z VIII. Bierzemy $G'$ poza obwodem równe $-T(w)J_{\rm out}(w)/2$, gdzie $J_{\rm out}$ jest tą samą całką co $J$ z §1 dla punktu zewnętrznego. Wewnątrz używamy $(V[0]'-TJ)/2$. Oba wzory sklejają się przez residuum. Z równań $J_0,J_1$ wynika $G'=\lambda/w+O(w^{-2})$, więc całkujemy z $G=\lambda\log w+O(1/w)$ w nieskończoności. Wybieramy $\ell=2G(A)-V[0](A)$ na prawym arkuszu. Okresy nie zmieniają części rzeczywistej.

Poniższa osłona dotyczy drogi o geometrii VIII. Na głównym łuku $\Re\varphi=0$, a po przesunięciu w prawo o $\varepsilon^5$ mamy $\Re\varphi=O(\varepsilon^5)$ przez ograniczoność pochodnej. Ponieważ $\Re w\ge-O(\varepsilon)$ i droga omija zero, dostajemy $D=\Re\varphi+\Re(V[0]-2\log w)\le O(\varepsilon)$.

Na odcinku wychodzącym z górnego końca do ustalonej wysokości $V$ przy $|\Re w|=O_V(\varepsilon)$, $\Im w\ge b$, porównujemy z punktem $i\max(2,\Im w)$ przy zerowych parametrach. Tam
$2G'-2/w=-1+\sqrt{1+4/w^2}$ jest rzeczywiste i $D(2i)=0$, więc $D=0$ na całej górnej półprostej. Błąd porównania jest $O_V(\varepsilon)$ przez analityczność poza końcem, a w jego otoczeniu przez postać $\varphi=(w-A)^{3/2}$ razy ograniczona funkcja analityczna. Dokładniej zmiana parametrów i przesunięcie argumentu o $O(\varepsilon)$ kosztują $O(\varepsilon)$ na jednej karcie przez ograniczoną pierwszą pochodną. Gdy odległość od końca jest sama $O(\varepsilon)$, obie wartości $\varphi$ są $O(\varepsilon^{3/2})$. Używamy wyjścia leżącego na gałęzi kontynuowanej znad końca, jak w VIII.

Dla $v\ge V$ przy ustalonym $V$ dostatecznie dużym i $|\Re w|\le C_V\varepsilon$ rozwinięcie $G-\lambda\log w$ w $1/w$ jest analityczne w parametrach na wspólnym dysku. Zatem po odjęciu $2\delta\log|w|$ koszt porównania z osią urojoną przy zerowych parametrach wynosi $O_V(\varepsilon)$, również dla stałej $\Re\ell$ przez całkowanie do końca w tej samej karcie. Sprzężenie daje dolną drogę. To uzasadnia osłonę potrzebną dla samej reszty pionu, pod warunkiem realizacji podanej geometrii.

## Kontrole rachunkowe

Uruchomienie `python check_alfa_xviii.py` wymaga SymPy i mpmath. Skrypt sprawdza numerycznie siedem całek na zakrzywionym cięciu, symbolicznie rozwinięcie progu i krzywiznę, a na skończonym przykładzie zespolonym rozwinięcie Fredholma i skalowanie różnic. Są to kontrole rachunków, nie certyfikat przesłanek konturowych.
