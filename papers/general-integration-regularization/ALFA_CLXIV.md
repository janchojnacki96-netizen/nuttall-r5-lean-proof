# Alfa CLXIV · rzeczywiste siodło w warstwie końcowej

17 grudnia 2026 · B · [Optymalizacja](ALFA_CLXIII.md) · [Jądro](ALFA_CI.md) · [Wniosek](ALFA_CLXV.md)

Bierzemy szereg z CLVIII §2 na **dowolnym** ciągu $r=r_i$ z $Z_i/s_J^2\to\lambda\in(0,\infty)$ i $u_i<T$. Niech $p$ będzie największą liczbą parzystą $\le r$, $q$ całkowite najbliższe
$$
 r+\frac r{kT}(J+h/W^2)
$$
dla ustalonego rzeczywistego $h$, $\theta=z s_J^2$, $z>0$. Oznaczamy $b=s_J$, $N=qb$, $x=b^2 X$, $w=v/b$. W tej notatce $b$ nie jest współrzędną końca łuku. Piszemy $\mu=\lambda-z$ i wymagamy, aby $\mu$ przebiegało zwarty podprzedział $(0,1/2)$, przy $z$ oddzielonym od zera.

**Cel.** Dla pojedynczego składnika $e^{-A_iY}$, $A_i=e^{u_i}$, wyprowadzamy dodatnią masę modelową $L_i(z)$, której wpływ na iloraz wyznaczników przy parzystym $p$ ma znak ujemny. Korzystamy z (36.3), (36.9), (101.2). Nie zastępujemy fazy przybliżeniem w samym wykładniku całki.

## 1. Pion zależny od punktu osi

Niech $F(v,X)$ będzie dokładną fazą
$$
 F(v,X)=\frac{2G(v/b)-\Re\ell-2\log(v/b)}b+vX .
$$
Gałąź wybieramy od dodatniej osi przy nieskończoności. Wykładnik po normalizacji to $NF$ oraz czynnik $(-1)^p$ przez $\Im\ell=\pi p/q$. Na zwartych otoczeniach dodatnich $v$ oddzielonych od zera z (36.3) mamy z trzema pochodnymi po $v$
$$
 F(v,X)=2(1-h)-2\log v-2/v+vX+o(1).\tag{164.1}
$$
Rzeczywiście $s/b=1+h/W+o(1/W)$, $\log(1/b)\sim W$, a reszta $O(T^{-2}/b)=o(1)$. Pochodne wynikają ze zbieżnego rozwinięcia w $b/v$. Wybieramy małe stałe $\rho>0$ tak, by $[\mu-2\rho,\mu+2\rho]\subset(0,1/2)$ jednostajnie. Dla $|X-\mu|\le\rho$ równanie $F_v=0$ ma rzeczywiste rozwiązanie $v_*(X)=a(X)+o(1)$, gdzie
$$
 a(X)=(1+\sqrt{1-2X})/X>2,\qquad
 F_{vv}(v_*,X)=2(a(X)-2)/a(X)^3+o(1)>c>0 .
$$
Przez jednoznaczność lokalną wybór jest ciągły w parametrach. Stosujemy pion $\Re v=v_*(X)$ osobno dla każdego $X$, jak w XXXVII §3. Przenosimy wpisy przed normalizacją. Dla ustalonego $q$ przesunięcia są ograniczone na tym przedziale i znikają poziome łączniki przez potęgę $w^{2p-2-m}$. Otrzymane całki są bezwzględnie zbieżne.

Przy $v=v_*(1+it)$ ubytek w $\Re F$ względem środka wynosi co najmniej $c\log(1+t^2)$ jednostajnie. Dla małych $t$ działa dodatnia krzywizna i ograniczona trzecia pochodna. Poza stałym otoczeniem zera z (36.3) różnica od środka to
$$
 -(s/b)\log(1+t^2)+(2/v_*)t^2/(1+t^2)+o(1).
$$
Wystarcza $2/v_*<1$ z zapasem. Na lewo od okna, $0\le X<\mu-\rho$, stosujemy pion dla $\mu-\rho$, tracąc dodatkowo $v_*(\mu-\rho)(\mu-\rho-X)$ w fazie. Na prawo od okna mamy $A_iY>rT^4$ dla dużych $r$, bo
$$
 \log(A_iY/r)=T b^{2k}\left[(L/T)(z+(1-\theta)X)^k
                    -(Z_i/b^2)^k\right] .\tag{164.2}
$$
Tu $T b^{2k}/W\to\infty$. Używamy CLVI §3 na pionie z $v$ o stałej dodatniej części rzeczywistej.

## 2. Koncentracja w drugiej zmiennej

Na oknie definiujemy
$$
 H(X)=F(v_*(X),X)-A_iY/N .
$$
Pierwsza pochodna pierwszego składnika to $v_*$, druga to $-1/F_{vv}\le-c$. Dla $g=\log Y=L b^{2k}(z+(1-\theta)X)^k$ mamy $g'\asymp T b^{2k}\to\infty$ i $|g''|=O(T b^{2k})$. Stąd $Y''>0$ na oknie. Z (164.2) przy $X=\mu-\gamma$ z dowolnym stałym $0<\gamma<\rho$ mamy $A_iY/N\to0$ wraz z pierwszą pochodną, a przy $\mu+\gamma$ obie wielkości dążą do nieskończoności. Zatem istnieje dokładnie jedno maksimum $X_0=\mu+o(1)$ z $H''\le-c$ na całym oknie. Ponadto w maksimum $A_iY/N=v_*/g'=o(1)$, więc
$$
 H(X_0)=2(\Psi(\mu)-h)+o(1).
$$
Zapas w stosunku do lewej części jest stały przez wklęsłość. Na $|X-X_0|\le N^{-2/5}$ trzecia pochodna $H$ kosztuje najwyżej potęgę $T$, gdyż $g$ zmienia się o $o(1)$, a w środku $A_iY/N=O(1)$. Zatem błąd sześcienny w wykładniku jest $O_{\log}(N^{-1/5})$. Podobnie w zmiennej $\Im v$ przy $|\Im v|\le N^{-2/5}$, trzymając $X$ stałe. Poza prostokątem w tych współrzędnych tracimy co najmniej $c N^{1/5}$ w wykładniku po uwzględnieniu całkowalnych ogonów. Stałe we wszystkich tych stwierdzeniach są jednostajne na wskazanym zakresie $z$.

## 3. Znak po normalizacji

Niech $v_0=v_*(X_0)$, $w_0=v_0/b$ oraz $\kappa$ jak w (38.4), przy bieżących parametrach. W tym szeregu $N_0=1$. Kładziemy
$$
 L_i(z)=\kappa(w_0)\sqrt{\frac{q}{2\pi\varepsilon}}\,
 \frac{b\,\exp(N H(X_0))}
 {N\sqrt{F_{vv}(v_0,X_0)(-H''(X_0))}}.\tag{164.3}
$$
To dodatnia ciągła funkcja. Rzeczywiście $dx\,dw/(2\pi i)=b\,dX\,d\Im v/(2\pi)$ przy iterowanym całkowaniu po pionie w górę. Dwa czynniki Gaussa dają $2\pi/N$ podzielone przez pierwiastek w (164.3). Z §2 i powyższych osłon masa miary to $(-1)^p(1+o(1))L_i/\kappa(w_0)$, a wariacja jest $\le(1+o(1))L_i/\kappa(w_0)$ plus zaniedbywalny ogon. W szczególności
$$
 N^{-1}\log L_i(z)=2(\Psi(\lambda-z)-h)+o(1).\tag{164.4}
$$
Przy $L_i=O(1)$ mamy wariację wielomianową w $T$ przez $\kappa(w_0)\asymp b^2$. Argumenty $w$ w oknie są w odległości $O(N^{-2/5}/b)$ od $w_0$, bo $v_*'$ jest ograniczona. Przy pozostałych perturbacjach mniejszych od każdej potęgi $q^{-1}$ w wariacji stosujemy CI §3 w wersji jednego okna. W każdym wyrazie stopnia co najmniej dwa z samych punktów okna odejmujemy pierwszy wiersz od pozostałych, uzyskując czynnik $O_{\log}(N^{-2/5})$ na każdy z nich przez (101.2). Przy punktach zewnętrznych odejmujemy tylko wiersze z okna od jednego z nich, koszty wielomianowe w $T$ punktów zewnętrznych pochłania ich wariacja. Oszacowanie Hadamarda z $1/j!$ daje zbieżną sumę błędów jak w CI. Z (36.9) wyraz liniowy ma znak przeciwny do masy, zatem
$$
 \det M/\det M^\circ=1-(-1)^p L_i(z)+o(1).\tag{164.5}
$$
Przy wykładniczo dużej masie nie używamy (164.5). Taka wartość służy wyłącznie do wyboru czasu przez ciągłość.
