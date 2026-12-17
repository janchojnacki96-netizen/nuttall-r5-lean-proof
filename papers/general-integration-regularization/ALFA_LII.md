# Alfa LII · wybór jednego składnika pełnej theta poniżej połowy

17 grudnia 2026 · [Punkt 2](STATUS.md) · [Górna granica](ALFA_XLIV.md) · [Kontur](ALFA_LIII.md) · [Znak](ALFA_LIV.md)

**Projekt dowodu do niezależnego audytu.** Dla $f_k(t)=\Phi(t^k)$ w normalizacji [XXXV](ALFA_XXXV.md), przy każdym **ustalonym** $0<k<1/2$, celem LII–LIV jest uzupełnienie (44.1) do

$$
\boxed{\displaystyle \lim_{r\to\infty}
\frac{k\log r}{2r}\big(m_{f_k}(r)-2r\big)=\mathcal C(k)>0.}
\tag{52.1}
$$

Nowa dolna granica zależy od wcześniejszej analizy macierzy odniesienia, w szczególności XX.2, XXIII, XXXVI i XLIV §2. W LII wykonujemy część skalarną. W LIII uzasadniamy redukcję całek do dwóch sprzężonych otoczeń. W LIV dobieramy rozmiar, poziom i dwa punkty czasu. Nie przenosimy tego wyniku na dowolny szereg z XXXV.

## 1. Przesunięcie obserwacji w czasie

Używamy (36.1) z $a_1=\pi$, $b_0=4$, $q=m/2$, $s=1-p/q$. W rachunku ciągłym dopuszczamy rzeczywiste $q,p$, a wyznaczniki bierzemy dopiero po wyborze liczb całkowitych $p,m$. Niech

$$
P=\pi/2,\quad d=1-k,\quad C=kLs,\quad S=s/\varepsilon=(1-\theta)C,\qquad
\pi e^L=q\varepsilon,\quad\varepsilon=\frac1{kL(1-\theta)}.
$$

Dla $v>0$ połóżmy

$$
l=\cosh v,\quad X=1-\tanh v,\quad Z=\theta+(1-\theta)X,\quad
\alpha=\arccos(1-X),\qquad
R(v,\theta)=\frac{l(\alpha-P Z^d)}{(1-\theta)v}.
\tag{52.2}
$$

Przy $\theta=0$ jest to iloraz z (41.7), o maksimum $\mathcal C(k)>\max(0,Pd-1)$ z (41.8). Dla dodatnich $\theta$ bliskich zeru maksimum $C_\theta$ dąży do $\mathcal C(k)$. Istotnie $R(v,\theta)\le R(v,0)$ przez wklęsłość potęgi i $\alpha<P$, a dla każdego stałego $v$ mamy zbieżność. Wszystkie maksima są w jednym zwartym przedziale $I\subset(0,\infty)$, z zapasem na obu końcach, gdyż granice dla $\theta=0$ wynoszą $Pd-1$ i 0.

**Lemat LII.1.** Można ustalić dowolnie małe $\theta_0>0$, dla których maksimum jest jedyne i ma ściśle ujemną drugą pochodną. Przy takich parametrach
$C_{\theta_0}>0$ oraz $1+(1-\theta_0)C_{\theta_0}>Pd(1-\theta_0)$.

**Dowód.** Mamy

$$
-\partial_\theta R=
\frac{\cosh v}{(1-\theta)^2v}
\left[P-\alpha+P(kZ^d+dZ^{-k}-1)\right].
$$

Wyrażenie jest dodatnie i przy $\theta=0$ ma ściśle dodatnią pochodną po $v$ na $I$. Pierwszy składnik po pomnożeniu przez $\cosh v/v$ jest całką z $\cosh v/\cosh(uv)$ po $0<u<1$. Iloraz ten ma dodatnią pochodną. Dla $B=kZ^d+dZ^{-k}-1$ mamy $B(0,0)=0$ oraz

$$
\cosh v\,\partial_v B(v,0)
=kd\,\tanh v\,e^v(1-\tanh v)^{-k},
$$

co jest dodatnie i rosnące. Stosujemy ten sam argument do całki z $(\cosh v/\cosh(uv))\cosh(uv)\partial_v B(uv,0)$, gdzie pochodna oznacza pochodną po pierwszym argumencie. Zwartość daje $\partial_{v\theta}R<0$ na całym $I$ dla małych $\theta$.

Funkcja $\theta\mapsto C_\theta$ jest lokalnie lipschitzowska jako maksimum na $I$ z ograniczonymi pochodnymi. W punkcie różniczkowalności wszystkie maksymalizatory mają tę samą pochodną po $\theta$ przez porównanie z ich wykresami z obu stron. Ścisła monotoniczność daje jedyność. Ponadto równanie $R_v=0$ ma lokalnie postać $\theta=\psi(v)$ z funkcją analityczną. Degeneracja wymaga $\psi'=0$. W każdej karcie wartości krytyczne są co najwyżej przeliczalne, również przy stałej $\psi$. Wystarczy przeliczalne pokrycie. Pomijamy oba zbiory wyjątkowe. Ostatnie nierówności wynikają z (41.8) i ciągłości. To kończy dowód.

Ustalamy taką $\theta_0$, piszemy $v_0$ dla maksymalizatora, $X_0=1-\tanh v_0$. Od tej chwili wszystkie otoczenia i stałe mogą zależeć od $k,\theta_0$. Położenie $X_0$ jest oddzielone od 0 i 1. Nie potrzebujemy oszacowań jednostajnych przy $k\uparrow1/2$.

## 2. Stacjonarność w dwóch zmiennych

Piszmy $A(w)=2G(w)-\ell-2\log w$ z [XXXVI §2](ALFA_XXXVI.md), tak że $\Re A=D$. Symbol $A$ w tej notatce oznacza funkcję, a koniec łuku oznaczamy $a+ib$. Gałąź w górze jest kontynuowana od prawej. Na zwartym zakresie $0<X<1$ mamy w granicy parametrów zerowych

$$
A'_0(w)=\sqrt{1+4/w^2}-1,\quad
w_0(X)=2il,\quad A'_0(w_0)=-X,\quad A''_0(w_0)=-i c(X),
\quad c(X)=\frac4{(2l)^3(1-X)}>0.
$$

Zatem $A'(w(x))+x=0$ ma jedno bliskie rozwiązanie holomorficzne w $x$ przy $x=X$, także przy małych parametrach. Kładziemy $B(x)=A(w(x))+xw(x)$, $B'(x)=w(x)$. Analityczność w $1/L,C,\theta$ lokalnie wynika z obwodu i kart XXXVI §2. Wykorzystamy

$$
\Re B(X)=2\varepsilon(l\alpha-Sv)+O(\varepsilon^2).
\tag{52.3}
$$

Istotnie można wstawić $a+ibl$ zamiast $w(X)$ z błędem $O(\varepsilon^2)$ przez stacjonarność. W (36.2) stosujemy $U(l)+X=l\alpha$, $1+A_3(l)-X=v$. Rozwinięcie na każdym zwartym podprzedziale zachowuje ustaloną liczbę pochodnych po $X,C,\theta$ przy ustalonym $L$ przez analityczność.

Dla indeksu $j$ szeregu wprowadzamy rzeczywisty parametr $X$ równaniem

$$
2\log j=L(1-Z^k),\qquad
u=L((\theta+(1-\theta)x)^k-1)+2\log j,\qquad
x(u)=\frac{(Z^k+u/L)^{1/k}-\theta}{1-\theta}.
\tag{52.4}
$$

Na razie pozwalamy na ciągłe $X$ w otoczeniu $X_0$. Mamy $x(u)=X+\varepsilon Z^d u+O(\varepsilon^2)$ dla ograniczonych $u$. Po wyłączeniu wykładnika pierwszej wagi w macierzy odniesienia rzeczywista całka perturbacji ma w górnej połowie fazę zespoloną $A(w)+wx-\varepsilon e^u$. Znormalizowana funkcja $h_j$ z (36.1) jest dokładnie

$$
h_j(x)=j^{-1/2} e^{9u/4}\left(1-\frac3{2q\varepsilon e^u}\right)e^{-q\varepsilon e^u}.
\tag{52.5}
$$

Dla $F(u)=B(x(u))-\varepsilon e^u$ równanie $F'/\varepsilon=0$ ma rozwiązanie

$$
u_*=\log(2lZ^d)+iP+O(\varepsilon),\qquad
F''(u_*)/\varepsilon=-2il Z^d+O(\varepsilon).
$$

To twierdzenie o funkcji uwikłanej po usunięciu czynnika $\varepsilon$. Oznaczamy $F_*=F(u_*)$, $w_*=w(x(u_*))$. Z (52.3) otrzymujemy

$$
T(X,C,\theta,1/L):=\Re F_* /(2\varepsilon)
=(1-\theta)v\left(R(v,\theta)-C\right)+O(1/L).
\tag{52.6}
$$

Wiodący koszt wysokości pochodzi od $2il Z^d iP$. Składnik $-e^{u_*}$ ma w granicy zerową część rzeczywistą. Ponownie reszta jest analityczna rzeczywiście z pochodnymi, bo licznik znika tożsamościowo przy $1/L=0$.

## 3. Dokładne maksimum i ruch indeksu

Z lematu LII.1 oraz $T_C=-(1-\theta)v+O(1/L)$ otrzymujemy analityczne funkcje $\widehat X(\theta,1/L)$, $\widehat C(\theta,1/L)$, spełniające

$$
T=0,\qquad T_X=0,\qquad T_{XX}<-c_0<0.
\tag{52.7}
$$

Przy $(\theta_0,0)$ są równe $X_0,C_{\theta_0}$. W małym stałym otoczeniu $X_0$ ta sama ścisła wklęsłość działa również dla bliskich $C,\theta$. Poza tym otoczeniem na każdym rozważanym zwartym zakresie mamy ścisły ujemny zapas w wyrazie głównym (52.6) przy $C=C_{\theta_0}$ i $\theta=\theta_0$.

Przy ustalonym $q$ i **ustalonych** $p,j$ różniczkujemy po $\theta$, uwzględniając $L'=L/((1+L)(1-\theta))$, $C'=O(1/L)$, $X'=-(1-X)/(1-\theta)+O(1/L)$ z (52.4). Gdy $(X,C,\theta)\to(X_0,C_{\theta_0},\theta_0)$, dostajemy

$$
\frac{\partial_\theta\Re F_*}{2\varepsilon}
\longrightarrow (1-\theta_0)v_0 R_\theta(v_0,\theta_0)<0,\qquad
\partial_\theta\Im F_*\longrightarrow
-\frac{2\cosh v_0(1-X_0)}{1-\theta_0}<0 .
\tag{52.8}
$$

W pierwszej granicy znikają wyrazy z $T$ i $T_X$. W drugiej $B'=w$ i graniczna faza $A_0$ nie zależy od $\theta$. Na skali zmiany fazy o pełny obrót logarytm modułu zmienia się o $O(\varepsilon)$.

Przy $\theta=\theta_0$ oznaczmy przez $J(q)$ indeks z (52.4) dla $\widehat X$. Wtedy

$$
J(q)=q^{\gamma+o(1)},\qquad
\frac{d\log J}{d\log q}\to\gamma=\frac{1-Z_0^k}{2}\in(0,1/2),
\qquad Z_0=\theta_0+(1-\theta_0)X_0.
\tag{52.9}
$$

Istotnie $dL/d\log q=L/(1+L)$ i $d\widehat X/dL=O(L^{-2})$. Najbliższe indeksy są odległe w $X$ o wielkość porównywalną z $1/(LJ)$. **Rozdzielenie rośnie w wykładniku**, gdyż $q\varepsilon/(LJ)^2=q^{1-2\gamma+o(1)}\to\infty$. W LIV wykorzystamy ten fakt, dobierając $q$ przed zaokrągleniem. Sam wzór na odstęp nie wyklucza dwóch indeksów jednakowo bliskich maksimum.

[Kontrole skalarne i modelowe](check_alfa_lii_liv.py) · [Dalszy krok](ALFA_LIII.md)
