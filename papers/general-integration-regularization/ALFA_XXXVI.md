# Alfa XXXVI · macierz odniesienia przy niecałkowitej potędze

16 grudnia 2026 · [G07](STATUS.md) · [Założenia](ALFA_XXXV.md) · [Rozkład całki](ALFA_XXXVII.md) · [Wniosek](ALFA_XXXVIII.md)

Celem jest znak i skala $2r-m_f(r)$ w (34.1) i (35.1). W tym ciągu argumentów rozpatrujemy ustalone $k\ge1/2$ dla szeregów oraz $k>1-2/\pi$ dla sum skończonych. Odcięcie w dodatnim punkcie pozwala przeprowadzić analizę siodła bez przedłużania funkcji przez zero. W XXXVII zwracamy dokładnie usuniętą część. W XXXVIII z jej skoku wyprowadzamy próg. Całość jest projektem dowodu do audytu.

## 1. Dane i potrzebny zakres

Niech $f(t)=F(t^k)$ dla sumy skończonej lub szeregu z [XXXV §1](ALFA_XXXV.md). Przyjmujemy tamte założenia wzrostu i dodatniości, $P_1\ne0$, oraz

$$
F(y)=e^{cy}\sum_j P_j(e^{b_0 y})e^{-a_j e^{b_0y}},\qquad
\mu=k j_0,\qquad \beta=[y^{j_0}]F(y),
$$

gdzie $j_0$ jest pierwszym indeksem spełniającym (35.2). Do końca tej notatki istnienie $j_0$ nie jest potrzebne. Niech $c_1>0$ oznacza współczynnik wiodący $P_1$, $\nu=c/b_0+\deg P_1$. Używamy

$$
\begin{gathered}
m=2q\in\mathbb N,\qquad \lambda=p/q=1-s,\qquad
\frac{c_-}{\log q\,\log\log q}\le s\le \frac{c_+}{\log q},\\
a_1 e^L=q\varepsilon,\quad \varepsilon=\frac1{kL(1-\theta)},\quad
T_0=(L/b_0)^{1/k},\quad t=\theta T_0,\quad N_0=c_1 e^{\nu L},\\
h(x)=f(t+(T_0-t)x)/N_0,\qquad
z=L((\theta+(1-\theta)x)^k-1),\\
x=1+\varepsilon H(z),\qquad H(z)=kL((1+z/L)^{1/k}-1).
\end{gathered} \tag{36.1}
$$

Stałe $c_-,c_+>0$ są dowolne ustalone. Parametr $0\le\theta<1$ przebiega z $t$ całą półoś. Tutaj i w XXXVII ustalamy $\theta_c<1$ i bierzemy $\theta\le\theta_c$. Mamy $\varepsilon\asymp1/\log q$, $s=O(\varepsilon)$, $L=\log q+O(\log\log q)$. Inne zakresy rozmiaru oraz $\theta\to1$ rozpatrujemy w XXXVIII.

Dla $v_p=(1,w,\ldots,w^{p-1})^{\mathsf T}$ piszemy

$$
\mathcal L(w)=\int_0^\infty e^{qwx}h(x)\,dx,\quad
W[J](w)=\sqrt{\frac{q}{2\pi\varepsilon}}w^{-m}J(w),\quad
M_\Gamma[J]=\int_\Gamma v_p v_p^{\mathsf T} W[J](w)\frac{dw}{2\pi i}.
$$

Niech $M=M_{\Re w=c_0}[\mathcal L]$ na pionie w górę, $c_0>0$. Przez [XXXI (31.1)](ALFA_XXXI.md) i [XXXIV §2](ALFA_XXXIV.md) znak $T_{p,m}(t)$ jest znakiem $(-1)^{p(p-1)/2}\det M$. Tu $m>2p$, więc wystarcza przedłużenie zerowe.

## 2. Część rzeczywista fazy

Przypominamy dokładny model [XVIII §§1,6](ALFA_XVIII.md) z $\delta=-s$ i z parametrami (36.1). Przy $w=u+iv$ bierzemy

$$
\begin{aligned}
z_0&=\log w+\log H'(z_0),& F_0&=wH(z_0)-e^{z_0},\\
V&=2\log w-w-\varepsilon F_0,& E&=\Re(w+\varepsilon F_0),\\
T&=\sqrt{(w-A)(w-\bar A)}\sim w,& A&=a+ib .
\end{aligned}
$$

Gałęzie wychodzą z dodatniej półosi. Średnia $\langle g\rangle$ to całka z $g(\xi)/T(\xi)$ względem $d\xi/(2\pi i)$ po dodatnim obwodzie łuku omijającym zero, które zostaje na zewnątrz. Warunki $\langle V'\rangle=0$, $\langle wV'\rangle=2\lambda$ wyznaczają końce. Poza obwodem

$$
G'(w)=-\frac{T(w)}{2}\left\langle \frac{V'(\xi)}{\xi-w}\right\rangle,\qquad
G=\lambda\log w+O(1/w),\quad \ell=2G(A)-V(A),\quad
D(w)=\Re(2G(w)-\ell)-2\log|w|.
$$

Kontynuujemy od prawej z cięciem po łuku $K$ z [XIX §2](ALFA_XIX.md). Mamy $\Im\ell=\pi\lambda$ oraz $D=-E$ na $K$. Z XVIII §1 i XIX §2

$$
a=2(\varepsilon+s)+O(\varepsilon^2),\qquad
b=2+O(\varepsilon^2),\qquad
x_K(b-\tau)=a+(\sqrt3+O(\varepsilon))\tau+O(\tau^2),
$$

gdzie $K$ jest wykresem $x_K(v)+iv$. Poza końcami $u$ jest oddzielone od zera na zwartych podłukach. Karty, ich dokładność i zanik fazy na krótkich pionach $a+iv$ są z XIX §2 i [XXIV §1](ALFA_XXIV.md), z zapasem kąta $\gtrsim a$. Rachunek działa też przy $1-2/\pi<k<1$. Zależy od $H\to z$ na zwartych zbiorach oraz od rozwinięcia do pierwszego rzędu w $\varepsilon$ dla $V$, wspólnego dla wszystkich tych $k$.

Kładziemy $P=\pi/2$, $l=v/b\ge1$ i

$$
X_l=1-\sqrt{1-l^{-2}},\quad U(l)=l\arcsin(1/l)-X_l,\qquad
A_3(l)=\operatorname{arcosh} l-\sqrt{1-l^{-2}}.
$$

Z (24.1) przy $a>0$, jednostajnie do dowolnej ustalonej wysokości,

$$
D(a+i b l)=2\varepsilon U(l)-2s(1+A_3(l))+O_V(\varepsilon^2),\qquad
\partial_uD(a+i b l)=-X_l+o_V(1).
\tag{36.2}
$$

W drugiej równości bierzemy granicę z prawej. Wynika ona z granicznej pochodnej $2G'-2/w=\sqrt{1+4/w^2}-1$ oraz z ciągłości aż do końca dzięki karcie pierwiastkowej. To samo przy przesunięciu w prawo o $O(\varepsilon)$ dla pochodnej, a o $O(\varepsilon^5)$ dla pierwszej równości.

**Rozwinięcie na zewnątrz.** W ustalonym otoczeniu nieskończoności piszemy $R=2G-2\lambda\log w$. Wtedy

$$
-\Re\ell=2\varepsilon+O(\varepsilon^2),\qquad
R(w)=-\frac{2+O(\varepsilon)}w+O(|w|^{-2}),\qquad
D(w)=-\Re\ell-2s\log|w|+\Re R(w).
\tag{36.3}
$$

Istotne jest zniknięcie wyrazu liniowego w $s$ w $-\Re\ell$. Współczynniki $R$ są rzeczywiste, analityczne w $(s,\varepsilon)$ z $1/L=k(1-\theta)\varepsilon$, przez stały obwód i równania końców. Tak samo $\Re\ell$ przez całkowanie do końca w karcie lokalnej. Porównujemy współczynniki liniowe w (36.2) z ostatnią tożsamością w (36.3) przy każdym dużym **ustalonym** $l$, po czym przechodzimy w tych współczynnikach z $l$ do nieskończoności. Pochodne $R(a+i b l)$ po parametrach są $O(1/l)$, $U(l)\to1$, $1+A_3(l)-\log(2l)\to0$. W zerowych parametrach całkujemy podaną wyżej pochodną od nieskończoności. Stąd $R_0(w)=-2/w+O(w^{-3})$ z samymi nieparzystymi potęgami, a $\Re\ell_0=0$.

Dla dużego $v$, $0\le u\le 2v$, dostajemy w szczególności

$$
D(u+iv)\le 2\varepsilon+C\varepsilon^2-2s\log|w|-c u/v^2+C\varepsilon/v .
\tag{36.4}
$$

Część rzeczywista ogona $R_0+2/w$ znika na osi urojonej i ma pochodną $O(v^{-4})$. Różnicę $R-R_0$ ograniczamy przez $C\varepsilon/v$. W (36.3) oraz w rozwinięciach na osi rzeczywistej można różniczkować zbieżne szeregi na mniejszym otoczeniu.

## 3. Odcięcie w punkcie dodatnim

Niech $\Sigma$ składa się z $K$ oraz obu pionowych wyjść do $|v|=b+\eta_1$, od dołu do góry. Długość $\eta_1$ ustalimy na końcu. Najpierw ustalamy małe $\eta>0$ tak, by $(2+2\eta)P\max(1-k,0)<2$. Potem bierzemy małe stałe $h_0>0$, $X_c=1-h_0$ oraz

$$
Y_c=P-d_0 h_0,\quad P\max(1/2,1-k)<d_0<1,\quad
c_*=\frac{Y_c}{\sqrt{X_c}},\qquad Y_c<R_c<P X_c^{\max(1/2,1-k)}.
$$

Wybór jest możliwy przez $P(1-k)<1$ i rozwinięcie w $h_0$. Po zmniejszeniu $h_0$ mamy $c_*<P$ oraz

$$
\arccos(1-X_c)<Y_c,\qquad
U(l)+X_c<Y_c(1+\log l)\quad(l\ge1).
\tag{36.5}
$$

Pierwsza luka ma wyraz $(1-d_0)h_0$. W drugiej $U(1)=P-1$, $dU/d\log l=l\arcsin(1/l)-\sqrt{1-l^{-2}}\le P$, ściśle poniżej $P$ dla $l>1$. Dla $\log l\le(1-d_0)/(2d_0)$ pozostaje luka co najmniej $(1-d_0)h_0/2$. Dalej pochodna jest oddzielona od $P$, więc luka rośnie po zmniejszeniu $h_0$.

Na dysku $|x-X_c|\le\varepsilon R_c$ mamy $|h(x)|\le q^C$. Istotnie dla $\zeta_c=\theta+(1-\theta)X_c$ zachodzi $|\Im z|\le R_c\zeta_c^{k-1}+o(1)<P$ z zapasem, gdyż $\zeta_c^{k-1}\le X_c^{-\max(1/2,1-k)}$. Stosujemy (35.3). Niech $n=\lfloor2q\varepsilon Y_c\rfloor$ i

$$
J_n(w)=e^{qwX_c}\sum_{j=0}^{n-1}\frac{(-1)^j h^{(j)}(X_c)}{(qw)^{j+1}},
\qquad
\mathcal L_c(w)=\int_{X_c}^\infty e^{qwx}h(x)\,dx+J_n(w).
\tag{36.6}
$$

Dla ciągłości po $\theta$ zastępujemy $J_n$ interpolacją liniową między $J_n$ a $J_{n+1}$ z wagą równą części ułamkowej $2q\varepsilon Y_c$. Wszędzie, łącznie z XXXVII, używamy tej samej interpolacji. Wszystkie osłony działają dla obu zaokrągleń.

**Pion w $X_c$.** Dla $v\ge0$ przesuwamy początek całki do $X_c+i\varepsilon Y_c$, dodając skierowany w górę pion. Jego część dolna kasuje $J_n$ przez całkowanie wielomianu Taylora przez części. Po wyłączeniu $e^{quX_c}$ z osłony modułu resztę i część górną ogranicza jak w [XIX (19.6)](ALFA_XIX.md)

$$
q^C\left[\int_0^{Y_c}e^{-q\varepsilon vy}(y/R_c)^n\,dy+
e^{-q\varepsilon vY_c}\sum_{j<n}(Y_c/R_c)^j
\sum_{d=0}^j (j/(q\varepsilon Y_c|w|))^d\right].
\tag{36.7}
$$

Na $K$ przy $u\to0$ mamy $v\to2$ i $|w|\to2$, więc suma kosztuje $\exp(o(q\varepsilon))$. Całka dla $v$ oddzielonego od zera jest najwyżej $n!/(R_c^n(q\varepsilon v)^{n+1})$. Przy ograniczonym $v$ i $v\ge 2-o(1)$ oba składniki mają po podzieleniu logarytmu przez $q$ koszt co najwyżej $-2\varepsilon Y_c(1+\log(v/2))+o(\varepsilon)$, gdyż $R_c>Y_c$. Po włączeniu $uX_c+D$ daje to na $K$ przy $u\to0$ co najwyżej

$$
-u(1-X_c)+2\varepsilon(P-Y_c)+o(\varepsilon)\le -c\varepsilon
$$

przez $D=-E$ i $u\ge a$. Przy $u$ oddzielonym od zera działa $-u(1-X_c)+O(\varepsilon)$, używamy wtedy wprost (36.7). Na pionach do ustalonej wysokości wystarcza (36.2), (36.5) i $X_c<1\le 1+A_3$. Dla dużego $v$ przez (36.4) i silnię w (36.7) otrzymujemy wykładnik $\le-c\varepsilon(1+\log v)$, zachowując dokładne $n$ przy $\log v$. Te osłony obowiązują też po przesunięciu całej drogi w prawo o $\varepsilon^5$.

## 4. Siodło pierwszej wagi i piony do nieskończoności

**Teza.** Dla dostatecznie małego stałego $\eta_1\in(0,\eta)$ w rurze szerokości $c_2\varepsilon$ wokół $\Sigma$ mamy

$$
W[\mathcal L_c](w)=e^{-qV(w)}
\left(f_0(w)+O_{\log}(q^{-1/5})\right),\qquad
f_0(w)=\frac{e^{\nu z_0}H'(z_0)}{\sqrt{w(H'(z_0)-H''(z_0))}} .
\tag{36.8}
$$

Pierwiastek jest dodatni na osi dodatniej, $O_{\log}$ dopuszcza stałą potęgę $\log q$. Na pionach $u=a$, $|v|\ge b+\eta_1$, całka z modułu $e^{q(2G-\ell)}W[\mathcal L_c]$ jest $\le e^{-c q\varepsilon}$.

**Siodło do wysokości $b+\eta$.** W górnej połowie piszemy $z_0=\sigma+i\psi$, $\psi\ge0$. Jak w XXXIV §2 znak $\psi$ wynika z równania uwikłanego. Na łuku i krótkich pionach, także w rurze po zmniejszeniu $c_2$,

$$
e^\sigma\cos\psi=\Re(wH'(z_0))
=u(1+O(\varepsilon))-v(1-k)(1-\theta)\psi\varepsilon+O(\varepsilon^2)\ge c u.
$$

Korzystamy z $u\ge (2-c_2)\varepsilon+O(\varepsilon^2)$, $\psi\le P+O(\varepsilon)$ i wyboru $\eta$. W szczególności nie używamy tu $aL\to\infty$.

Od wierzchołka pionu z §3 idziemy wzdłuż $\Re x=X_c$ do wysokości, na której $\Im z=\psi$, a następnie wzdłuż $z=\sigma'+i\psi$ do nieskończoności. Początek odcinka poziomego w zmiennej $z$ ma część rzeczywistą $L(\zeta_c^k-1)+O(1/L)\ge-C h_0 L$. Łącznik w $x$ istnieje przez $\partial_x z=\zeta^{k-1}/\varepsilon$, $\zeta=\theta+(1-\theta)x$. Przy $u\to0$ docelowa wysokość wynosi $\varepsilon(P\zeta_c^{1-k}+o(1))>\varepsilon Y_c$ z zapasem w nawiasie. Koszt łącznika po normalizacji jest więc najwyżej $D+uX_c-v\varepsilon Y_c$ z pominięciem czynników wielomianowych, co wystarcza przez §3. Dla $u$ oddzielonego od zera wystarcza strata $u h_0$. Wzdłuż deformacji $\Re e^{L+z}\ge1$ dla dużego $q$ przez $\cos(\Im z)\gtrsim\varepsilon$ oraz dolną granicę $\Re z$. Działa (34.5) również dla szeregu. Przy powrocie do nieskończoności zanik uzasadnia zamknięcie drogi.

Na części poziomej stosujemy rachunek XXXIV §2. Dokładniej dla $-C h_0 L\le\sigma'\le L$ mamy $|\Re(wH''(\sigma'+i\psi))|\le C'(u/L+1/L^2)\le C''u/L$. Dla $\tau=\sigma'-\sigma$ strata w części rzeczywistej $wH-e^z$ względem siodła jest więc

$$
e^\sigma\cos\psi\,(e^\tau-1-\tau)+O(u\tau^2/L)
\ \ge\ c u\min(\tau^2,|\tau|).
$$

Dla ujemnych $\tau$ potrzebne jest dostatecznie małe $h_0$. Powyżej $L$ dominuje $e^{\sigma'}\cos\psi$. W oknie $|\tau|\le q^{-2/5}$ składniki od drugiego są mniejsze wykładniczo przez $(a_2-a_1)e^{L+\sigma'}\cos\psi\gtrsim q\varepsilon u$, gdy istnieją. Niższe stopnie pierwszego wielomianu kosztują $O(e^{-L})$. Całkowanie Gaussa z jakobianem $\varepsilon H'$ i krzywizną $w(H'-H'')$ daje (36.8) dla części poziomej. Błąd Taylora w wykładniku to $O(q^{-1/5})$, strata przy całkowaniu modułu to $O(u^{-1/2})$, poza oknem mamy spadek $c q^{1/5}\varepsilon u$.

W (36.7) i na łączniku normalizację $D$ można zastąpić przez $-E$ na $K$ i w rurze szerokości $c_2\varepsilon$ dzięki ścisłemu zapasowi oraz ograniczonym pochodnym. Na pionie przy $b$ te same nierówności obowiązują ze stratą najwyżej $O(\varepsilon |v-b|+c_2\varepsilon)$, gdyż $E=u-Pv\varepsilon+O(\varepsilon^2)$ dla $u=O(\varepsilon)$. Dlatego **po** wyborze $h_0$ wybieramy $\eta_1,c_2$ dostatecznie małe. Na $b+\eta_1\le v\le b+\eta$ pozostajemy przy $D$ i stosujemy $D+E\le-c\varepsilon(v-b)^{3/2}$ z XIX §2. To kończy dowód dla tej części.

**Dalszy pion.** Dla $b+\eta\le v\le V_*$ ze stałym dużym $V_*$ używamy poziomu $\psi_A=\Im z_0(A)$, niezależnego od $v$. Łącznik nadal ma osłonę z §3. Na poziomej części w $z$ porównujemy całkę modułu z tą dla $A$. Czynnik dodatkowy wynosi $e^{-q(v-b)\Im x}$. Dla $-C h_0 L\le\sigma'\le \xi L$,

$$
\Im x\ge\varepsilon(P-C'(h_0+\xi)-o(1)).
$$

To wynika z całkowania $\Re H'$ po wysokości. Za $\xi L$ dla ustalonego $\xi>0$ mamy zanik silniejszy od dowolnego $e^{-Cq\varepsilon}$ przez $e^{\sigma'}\cos\psi_A$. Z (36.2) oraz $A_3\ge0$

$$
D(a+i v)-D(A)\le 2\varepsilon(U(l)-U(1))+O_{V_*}(\varepsilon^2).
$$

Mamy $\sup_{l\ge1+\eta/3}(U(l)-U(1))/(l-1)<P$ przez (36.5) i dowód tamtej nierówności. Wybieramy $h_0,\xi$ odpowiednio małe po $\eta$. Ponieważ $D(A)=-E(A)$, pozostaje spadek $c_\eta\varepsilon$.

Dla $v\ge V_*$ przechodzimy w ten sam sposób na małą ustaloną wysokość $\omega>0$ w $z$. Na łączniku $\Im x\ge c\varepsilon$. Na poziomej części $\Im x\ge c\varepsilon(1+\sigma'_+)^{-D_1}$ i $\Re x\le1+C\varepsilon(1+\sigma'_+)^{D_1}$ z pewnym $D_1>0$. Z (34.5) i (36.4), po zachowaniu połowy zaniku $e^{\sigma'}\cos\omega$ na całkowalność, koszt jest najwyżej $C\varepsilon-c\varepsilon\sqrt v$. Wystarczy użyć $v/(1+\sigma'_+)^{D_1}+e^{\sigma'}\gtrsim\sqrt v$ dla $\sigma'\ge0$, a dla $\sigma'<0$ pierwszego składnika. Bierzemy $V_*$ odpowiednio duże. Dół wynika przez sprzężenie.

## 5. Wniosek macierzowy

Z (36.8), geometrii §2, [XX.2](ALFA_XX.md) i [XXIII (23.3)](ALFA_XXIII.md) macierz $M^\circ=M_\Sigma[\mathcal L_c]$ jest odwracalna. Amplituda na przecięciu z osią jest dodatnia przez (36.8) i rzeczywistość. Przy odległościach obu argumentów od $K$ co najmniej $(\log q)^{-8}$ znormalizowane jądro

$$
K_q(w,z)=e^{-q(G(w)+G(z)-\ell)}
 v_p(w)^{\mathsf T}(M^\circ)^{-1}v_p(z)
$$

i jego ustalona liczba pochodnych mają osłonę wielomianową w $\log q$, także na przedłużeniach pionów. Dla rzeczywistego $u\to+\infty$ rosnącego najwyżej jak stała potęga $\log q$ mamy

$$
K_q(u,u)=-\frac{b}{2((u-a)^2+b^2)\mathcal D(u)^2}
 +O_{\log}(q^{-1/5})=-\frac{1+o(1)}{u^2}. \tag{36.9}
$$

Pierwszy wyraz to $ig'(u)/\mathcal D(u)^2$ z XX §3. Czynnik $\mathcal D$ używa $f_0$ z (36.8). Mamy $\log \mathcal D(\infty)=\langle \log f_0\rangle/2\to0$ przez $f_0\to w^{\nu-1/2}$ i $\langle\log w\rangle\to0$ z XVIII §1. Błąd w przejściu od $\infty$ do $u$ jest $O(1/u)$ przez stały obwód. W (36.9) nie ma czynnika parzystości.

Macierz odniesienia zależy ciągle od $\theta$ przy ustalonych $p,q$ dzięki interpolacji w (36.6). Jej znak ustalimy przez porównanie z $M$ w punkcie, w którym skok z XXXVII znika.
