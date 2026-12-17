# Alfa CCXXX · położenie progów dla dowolnego skoku minimum

17 grudnia 2026 · [C7](PLAN_ABC_PO_CXCVIII.md) · [Rodzina i monotoniczność](ALFA_CXCVII.md) · [Przedziały wymierne](ALFA_CXCVIII.md) · [Test](check_alfa_c_228_232.js)

**Twierdzenie.** Ustalamy $r\ge2$ i bierzemy dokładnie rodzinę (197.1),
$$
 N=r,\quad x=r-\tfrac32,\quad h(s)=(x+s)e^{-s},\quad
 f_a(t)=e^{-Nt}h(ae^t),\quad \lambda=N-x=\tfrac32 .
$$
Dla $U=\log(1/a)\to\infty$ i $\psi=\Gamma'/\Gamma$ niech
$$
 C_r=1+\lambda\left(\psi(1/2)-\sum_{d=2}^r\frac{1}{d-\lambda}\right).
$$
Istnieją obliczalne $K_r,U_r$ takie, że dla $U\ge U_r$
$$
 \boxed{\quad\left\lceil\lambda U+C_r-K_r/U\right\rceil
 \le m_{f_a}(r)\le
 \left\lceil\lambda U+C_r+K_r/U\right\rceil .\quad} \tag{230.1}
$$
W szczególności dla progów z (197.2)
$$
 \log(1/s_m)=\frac{m-C_r}{\lambda}+O_r(1/m),\qquad
 s_{m+1}/s_m\longrightarrow e^{-2/3}. \tag{230.2}
$$
Jest to granica przy zmiennej wadze i ustalonym rzędzie. Współczynnik $3/2$ nie zależy od ustalonego $r$. Zależność od $r$ pozostaje w przesunięciu i w błędzie. Nie używamy aproksymacji macierzowych XX.2 ani XXIII.

## 1. Odjęcie pierwszych wykładniczych

Niech $n=m-1=\lambda U+b$, gdzie $|b|\le B$ i $B$ jest stałe. Używamy $f_1(z)=e^{-Nz}h(e^z)$ na całej osi rzeczywistej. Zapisujemy
$$
 f_1(z)=\sum_{d=2}^r c_d e^{-dz}+H(z),\qquad
 c_d=\frac{(-1)^{r-d}(x-r+d)}{(r-d)!}.
$$
Dla $0\le j\le 2r-2$ mamy $|H^{(j)}(z)|\le A_r e^{-z}$ przy $z\le0$ oraz $\le A_r e^{-2z}$ przy $z\ge0$. Na lewo stosujemy szereg od $l=r-1$, na prawo wyłączamy odjęte funkcje oraz korzystamy z zaniku $e^{-e^z}$ szybszego niż każda wykładnicza.

Dla $D=\partial_z$ pochodne $I^m f_1$ w $-U$ po podzieleniu przez $U^n/n!$ mają więc postać
$$
 \sum_{d=2}^r L_d(-d)^j+J_U(D^j),\quad
 L_d=c_d e^{dU}\frac{n!}{d^{n+1}U^n},\quad
 J_U(P)=\int_{-U}^{\infty}(1+z/U)^n P(D)H(z)\,dz .\tag{230.3}
$$
Wynika to z dokładnego całkowania wykładniczych i różniczkowania przy stałej zmiennej przesunięcia. Czynnik $a^N$ w $f_a(t)=a^N f_1(t-U)$ nie zmienia znaku.

Wszystkie $|L_d|$ rosną wykładniczo. Wystarczy $n!\ge(n/\exp(1))^n$, gdyż przy $\rho=n/U$ dostajemy
$$
 |L_d|\ge |c_d|d^{-1}\exp\{U[d-\rho+\rho\log(\rho/d)]\}.
$$
Dla $\rho\in[5/4,7/4]$ wyrażenie w nawiasie jest co najmniej $2-7/4+(7/4)\log(7/8)>0$.

## 2. Ostatni kierunek macierzy

Zmieniamy bazę jednomianów do stopnia $r-1$ na wielomiany Lagrange’a w $-2,\ldots,-r$ i ostatni wektor
$$
 P(X)=\prod_{d=2}^r(X+d).
$$
Kongruencja zmienia wyznacznik przez dodatni kwadrat. W nowej bazie wkład sumy w (230.3) jest diagonalny z ostatnim zerem. Wpisy drugiej części $J_U(P_iP_j)$ są ograniczone jednostajnie, bo $(1+z/U)^n\le e^{\rho z}$ i mamy osłony z §1. Po podzieleniu pierwszych $r-1$ wierszy przez $L_d$ wyznacznik wynosi
$$
 J_U(P^2)+O_{r,B}(e^{-c U}).
$$
Rzeczywiście zastąpienie tych wierszy jednostkowymi kosztuje tyle przez wieloliniowość. Znak $\epsilon_r\prod_{d=2}^r\operatorname{sgn}c_d=(-1)^{r-1}$. Poszukiwany znak jest więc znakiem $(-1)^{r-1}$ razy cały ostatni wzór, z uwzględnieniem błędu bezwzględnego również przy zerze.

## 3. Miejsce zniesienia wyrazu głównego

Dla $1<\rho<2$ kładziemy
$$
 F(\rho)=\int_{\mathbb R} e^{\rho z}P(D)^2 H(z)\,dz
 = P(-\rho)^2\Gamma(\rho-N)(\rho-\lambda). \tag{230.4}
$$
Pierwszy czynnik pochodzi z całkowania przez części, bez wyrazów na końcach. Po podstawieniu $y=e^z$ do transformaty $H$ całkujemy $y^{\rho-N-1}$ razy $h(y)$ po odjęciu wielomianu Taylora do stopnia $r-2$. Na $(0,1)$ jest to zwykłe odejmowanie w przedłużeniu całki Mellina. Na $(1,\infty)$ odjęte jednomiany o stopniu $l$ dają dokładnie poprawki $1/(\rho-N+l)$ razy ich współczynniki. Zatem wynik jest przedłużeniem $x\Gamma(\rho-N)+\Gamma(\rho-N+1)$. Stosujemy [definicję i przedłużenie gamma](https://dlmf.nist.gov/5.2) oraz [rekurencje gamma i psi](https://dlmf.nist.gov/5.5).

Rozwijając wagę całkową, dostajemy
$$
 J_U(P^2)=F(\lambda)
   +\frac{b F'(\lambda)-(\lambda/2)F''(\lambda)}U
   +O_{r,B}(U^{-2}).\tag{230.5}
$$
Dla $|z|\le U/2$ piszemy $w=n\log(1+z/U)-\lambda z$. Wtedy
$$
 w\le B|z|/U,\quad
 |w|\le(B|z|+2 z^2)/U,\quad
 |w-(bz-\lambda z^2/2)/U|\le (Bz^2+4|z|^3)/U^2
$$
dla $\rho\in[5/4,7/4]$. Używamy $|e^w-1-w|\le w^2 e^{\max(0,w)}/2$. Z $U\ge4B$ po pomnożeniu przez $e^{\lambda z}|P(D)^2 H|$ wystarcza wielomian razy $e^{-|z|/4}/U^2$. Dla $|z|>U/2$ przedłużamy wagę zerem w lewo od $-U$. Całość po przemnożeniu przez $U^2$ ogranicza wielomian razy $e^{-|z|/4}$, używając $U\le 2|z|$. Uzasadnia to całkowanie z podaną resztą.

Teraz $F(\lambda)=0$, $(-1)^{r-1}F'(\lambda)>0$, bo $\Gamma(3/2-r)$ ma znak $(-1)^{r-1}$. Ponadto
$$
 \frac{F''(\lambda)}{2F'(\lambda)}
 =\psi(\lambda-r)-2\sum_{d=2}^r(d-\lambda)^{-1}
 =\psi(1/2)-\sum_{d=2}^r(d-\lambda)^{-1}.
$$
W ostatnim kroku użyliśmy $\psi(y+1)=\psi(y)+1/y$. Po powrocie do $m=n+1$ znak jest znakiem
$$
 m-\lambda U-C_r+\mathcal E,\qquad |\mathcal E|\le K_r/U.\tag{230.6}
$$
Przesunięcie o 1 w $C_r$ pochodzi od potęgi $m-1$ w jądrze całkowania.

## 4. Efektywne stałe, zaokrąglenie i równość

Podajemy algorytm doboru stałych bez optymalizacji ich rozmiaru.

1. Wybieramy całkowite $B>|C_r|+6$. W §1 po lewej dla każdego $j$ wystarczy suma $\sum_{l\ge r-1}|x-l||l-N|^j/l!$, ograniczana np. przez sumę $(r+l+1)^{j+1}/l!$ z geometrycznym ogonem. Po prawej piszemy $D^j f_1=y^{-N}e^{-y}Q_j(y)$ z rekurencją CXCVIII. Do osłony po przemnożeniu przez $y^2$ wystarczy suma modułów współczynników razy silnie stopni, bo $N\ge2$, $y\ge1$ i $y^i e^{-y}\le i!$. Dodajemy $\sum |c_d|d^j$. Wybieramy wspólną wymierną majorantę $A_r$.
2. Przyjmijmy $C=A_r\max_{i,j}\|P_iP_j\|_1$ z normą sumy modułów współczynników w bazie §2. Wpisy całkowe mają moduł $\le8C$. W (230.5) stałą przy $U^{-2}$ ogranicza
$$
 2 C\int_0^\infty e^{-y/4}\left(
 By^2+4y^3+(By+2y^2)^2/2+8y^2+2y(By+\lambda y^2/2)\right)dy.
$$
W dwóch ostatnich składnikach wykorzystano część $|z|>U/2$. Całka jest wymierna. Niech $c$ będzie dodatnią wymierną liczbą poniżej minimum z §1, $D_0=\max_d d/|c_d|$. W wyznaczniku po podzieleniu wierszy teleskopowanie po permutacjach daje błąd najwyżej $r!\,r\,8CD_0(1+8C(1+D_0))^{r-1}e^{-cU}$. Zastępujemy $e^{-cU}$ przez $2/(c^2U^2)$.
3. Sumę obu stałych przy $U^{-2}$ dzielimy przez dodatnią wymierną dolną granicę $|F'(\lambda)|$ i zaokrąglamy w górę do $K_r$. Wystarczy $\Gamma(1/2)=\sqrt\pi$ i rekurencja, a $\psi(1/2)$ można obliczać z całki i jej pochodnej lub [wartości specjalnej](https://dlmf.nist.gov/5.4). Wybieramy $U_r>\max(4B,4K_r,2)$.

Przy $W=\lambda U+C_r$ badamy $m_-=\lceil W-K_r/U\rceil-1$ i $m_+=\lceil W+K_r/U\rceil$. Oba mają $|b|<B$. Pierwszy daje ściśle ujemny znak, drugi daje nieujemny znak. Przez (197.2) to wystarcza do (230.1). W implementacji można zaokrąglić **na zewnątrz** z dokładnością $<1/8$ po każdej stronie, a następnie wziąć sufity racjonalnych końców. Nadal zostają co najwyżej dwie liczby. Obliczenie sufitu nierozpoznanej liczby rzeczywistej nie jest potrzebne.

Dla każdego dużego $m$ bierzemy $U=(m-C_r\pm1)/\lambda$. Z (230.6) mamy przeciwne znaki, więc jedyny próg leży pomiędzy nimi. W samym progu obowiązuje teraz (230.6), bo $|b|<B$. To dowodzi (230.2). W szczególności
$$
 C_2=1+\tfrac32(-\gamma-2\log 2-2)=-4.94526\ldots
$$
z $\gamma$ Eulera. Dla małych przykładów CXCVIII znaczenie ma również reszta z (230.6).
