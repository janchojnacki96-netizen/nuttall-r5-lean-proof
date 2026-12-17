# Alfa CCXXV · wspólny błąd na prostokącie ogona

17 grudnia 2026 · [A6](ARCHIWUM_A.md) · [Ogon](ALFA_CCXV.md) · [Wzór (216.2)](ALFA_CCXVI.md) · [Odzyskanie](ALFA_CCXXVI.md) · [Test](check_alfa_ccxxv.py)

**Cel i wejścia.** Uzupełniamy krok pomiędzy reprezentacją ogona a wyborem znaku wyznacznika. Używamy lokalnej analityczności działania $A(w)$ z XXXVI i LII, geometrii LIII i LXXIX dla pojedynczej wagi oraz (131.1). Weryfikujemy oddzielnie zmianę położenia wagi i zmianę parametrów fizycznych. Pierwszą można wykonać w jednej zmiennej. W drugiej zachowujemy dokładną wartość argumentu ogona. W szczególności nie zakładamy (216.2).

## 1. Dwie operacje na jednej całce

Niech $0<k<1/2$, $s=\delta\in(0,\sigma_k)$, $c_*=R_k(s)>B_k$. Używamy $q,T=\log q,R=q/T$, przedziału $I$, rodziny $C_a$ oraz $\Delta=o(1)$ z CCXVI §2. Niech $J=\lfloor q\rfloor+1/2$, $x_J=s\log J/T$, $x_j=s\log j/T$. Parametr położenia wagi oznaczamy $x$, a zmienną całkowania $y$. Na górnej karcie
$$
 u=L((\theta+(1-\theta)y)^k-1)+Tx,\qquad
 y_x(u)=\frac{(1+(u-Tx)/L)^{1/k}-\theta}{1-\theta}.
$$
Dla $a_1=1$ mamy $e^L=q\varepsilon$ i $e^{Tx}Y(y)=q\varepsilon e^u$, gdzie $Y(y)=\exp(L(\theta+(1-\theta)y)^k)$. Oznaczamy $d_1=1-i\kappa$, $d_2=-1+i$ oraz $A'(w_c(y))+y=0$. Na ruchomym prostokącie $\mathcal R_x$ stosujemy
$$
 u=u_*(x)+d_1 t_1,\qquad
 y=y_x(u),\qquad w=w_c(y)+d_2 t_2,\qquad |t_i|\le h_i .
$$
Dla testu $g$ holomorficznego i ograniczonego w stałym dysku $D_w$ z zapasem wokół wszystkich tych dróg określamy
$$
 W_g(x)=\sqrt{\frac q{2\pi\varepsilon}}\int_{\mathcal R_x}
 g(w)\exp(q[A(w)+wy-\varepsilon e^u])\,\frac{dw\,dy}{2\pi i}.
$$
To jest (131.2) z testem, w szczególności $W_1=W$. Po parametryzacji rzeczywistymi $t_1,t_2$ jakobian w kolejności całkowania po $w$ i po $y$ wynosi $d_2d_1y_x'(u)$. Pochodna $w_c$ nie wchodzi. Niech $\mathcal H(g)$ będzie tą samą całką na $\mathcal R_{x_J}$ z $H_J(q\varepsilon e^u)$ zamiast $\exp(-q\varepsilon e^u)$.

**Lemat.** Istnieją stałe $\gamma,c>0$ niezależne od $q,\theta\in I,|a|\le1$ i $g$ takie, że dla wszystkich dużych $q$
$$
 |\mathcal H(g)-\Lambda_J(W_g)|\le e^{-cR}\|g\|_{\infty,D_w} . \tag{225.1}
$$
Tutaj $\Lambda_J$ to dokładnie (215.6). W szczególności po dodaniu niezmienionych rzeczywistych prostokątów $s-h\le x_j$, $j<J$, dostajemy (216.2) w normie na testach. Znak i orientacja dolnej drogi wynikają przez sprzężenie całego wzoru.

## 2. Dowód (225.1)

Na stałym małym otoczeniu mamy rozkład dokładny
$$
 q(A(w)+wy-\varepsilon e^u)
 =\mathcal P(x)+R t_1^2 U(x,t_1)+q t_2^2 V(x,t_1,t_2). \tag{225.2}
$$
W istocie odejmujemy najpierw wartość dla $w=w_c(y)$ i całkujemy drugą pochodną po odcinku w $w$. Następnie dla $B(y_x(u))-\varepsilon e^u$ powtarzamy to w $u$ wokół $u_*(x)$. Druga pochodna po $u$ jest $O(1/T)$ na całym otoczeniu, gdyż $y_x'=O(1/T)$, $y_x''=O(1/T^2)$, $\varepsilon\asymp 1/T$. Z kierunków LIII §§3–4 wynika $\Re U,\Re V\le-c_0<0$, a moduły i pierwsze pochodne są ograniczone jednostajnie po zmniejszeniu stałego otoczenia. Działa to również dla małych zespolonych przesunięć zmiennych i parametrów. Przyjmujemy najpierw stałe dyski i $h_1,h_2>0$. Zmniejszamy $h_1$ tak, by na całym prostokącie i z niewielkim zapasem mieć $|\Im u-\pi/2|<\eta$ z CCXV oraz $c_1R\le |q\varepsilon e^u|\le C_1R$.

Na $\mathcal R_{x_J}$ wstawiamy **dokładnie** (215.3). Dla ustalonego $q$ wolno zamienić kolejność, bo (215.4) ogranicza także całkę z modułów. Dla $t=v/J$ ubytek na promieniu dolnym wynosi co najmniej $c_2 R\min(t,t^s)$ po wyłączeniu $e^{-\Re Z}$, na górnym z czynnikiem $d(v)$ co najmniej $\pi v$. Zatem dla $v>\gamma J$, $0<\gamma<1$, reszta po scałkowaniu wynosi najwyżej
$$
 \|g\|\exp\{\Re\mathcal P(x_J)-c_3\gamma R+O(T)\}.
$$
Zachowaliśmy połowę obu spadków dla całkowalności, a dla pozostałej części użyliśmy (225.2) przy rzeczywistych $t_i$. Przez (79.2), $C_b(\theta)=B(s,0,\theta)$ i $x_J-s=O(1/(qT))$ mamy $\Re\mathcal P(x_J)=O((\Delta+\log T/T)R)=o(R)$ jednostajnie. Ustalimy dodatnie $\gamma$ przed granicą po $q$.

Dla pozostałych $v$ piszemy $\lambda_\pm=s\log(1\pm iv/J)$ i $x=x_J+\lambda_\pm/T$. W fizycznym punkcie $(w,y)$ na starym prostokącie nowa zmienna to $u'=u+\lambda_\pm$. Mamy dokładnie
$$
 y_x(u')=y_{x_J}(u),\qquad
 t_1'=t_1+\alpha,\quad
 \alpha=\frac{\lambda_\pm+u_*(x_J)-u_*(x)}{d_1},
 \qquad t_2'=t_2 . \tag{225.3}
$$
Ostatnia równość wynika z tego, że przy stałych $q,p,\theta$ funkcja $w_c(y)$ nie zależy od położenia wagi. W tych współrzędnych zmienia się wyłącznie odcinek pierwszej zmiennej. Również $y'_x(u')=y'_{x_J}(u)$. Nie ma reszty od zmiany jakobianu. Na karcie $\partial_x u_*=O(1)$ przez równanie siodła po podzieleniu przez $\varepsilon$, więc $|\alpha|\le C\gamma$.

Przy każdym rzeczywistym $t_2$ łączymy końce przesuniętego odcinka z końcami $[-h_1,h_1]$. Na dwóch łącznikach $t_1'=\pm h_1+\tau\alpha$, $0\le\tau\le1$, mamy
$$
 \Re((t_1')^2 U)\le -c_0 h_1^2+C(h_1\gamma+\gamma^2),
 \qquad \Re(t_2^2 V)\le-c_0t_2^2.
$$
Równocześnie $|\mathcal P(x)-\mathcal P(x_J)|\le C\gamma R$ przez $\mathcal P_x=O(q)$. Bierzemy $\gamma$ dostatecznie małe, by suma trzech kosztów $C(h_1\gamma+\gamma^2+\gamma)$ była mniejsza niż $c_0 h_1^2/2$. Funkcja podcałkowa z $g$ jest holomorficzna w $t_1'$ na całym łączonym obszarze. Z twierdzenia Cauchy'ego różnica jest ograniczona przez sumę całek na tych dwóch łącznikach. Włączenie całego przedziału $0\le v\le\gamma J$ kosztuje w logarytmie $O(T)$. To wraz z poprzednim ogonem dowodzi (225.1). Stała $c$ może zależeć od ustalonego $\gamma$. Nie wysyłamy go do zera.

## 3. Zmiana czasu po wyborze maksimum

Teraz mamy inny problem. Zamrażamy **fizyczną** sumę na rzeczywistych prostokątach $\mathcal R_{x_j},\mathcal R_{x_J}$ w punkcie $(\widehat\theta,a_*)$ z (129.1). Nie zamrażamy zespolonych położeń z (215.6) jako oddzielnych miar. Oznaczmy tę sumę miar przez $\nu$. Warunki wyboru maksimum sprawdza CCXXVI §2. Dla $\theta'=\widehat\theta+z/T$ z $|z|\le z_0$ używamy tej samej krzywej $C_{a_*}$. Oddzielnie dopuszczamy faktyczne zaokrąglenie z CXXV z $|q'-q|\le1/2$, $|p'-p_*|\le1$, $|\theta'-\widehat\theta|\le C/q$. Listę i $J$ trzymamy stałe. Położenie każdej wagi w nowej normalizacji określamy przez $T'x'_j=Tx_j$ z $T'=\log q'$, także dla $J$.

Przy $\sigma,\tau$ z CXXII §2 oraz $y'=(y-\tau)/\sigma$, $w'=\sigma q w/q'$ zachodzi
$$
 t'+(T'_0-t')y'=t_b+(T_{0,b}-t_b)y,\qquad
 L'+u'=L_b+u,\qquad q'\varepsilon'e^{u'}=q\varepsilon_b e^u.
$$
Ostatnia równość zachodzi z identycznym logarytmem po obu stronach, więc zachowuje także gałąź przedłużonego $H_J$. Pozostaje jeden wspólny mnożnik $B(z,w)$ z (122.4). Dla całki po nowych ruchomych prostokątach $\nu'$ i testu $g$ na nieco większym dysku mamy
$$
 \left|\nu'(g)-\int B(z,w)\,g(\sigma q w/q')\,d\nu\right|
 \le e^{-c_4R}\|g\| .\tag{225.4}
$$
Dla zespolonych parametrów $\nu'$ oznacza tylko lokalne całki po ustalonych zakresach rzeczywistych parametrów $t_i$, z analitycznie przedłużonymi środkami.

**Kontrola błędu.** W nowych współrzędnych $t_i'=t_i+O(1/T)$ z ograniczonymi pochodnymi przez (122.4) i analityczność kart. Różnica położeń przy zmianie $T$ wynosi $O(1/(qT))$. Łączymy prostokąty liniowo w $t_i'$ jak w CXXII §3. Cała forma stopnia dwa jest holomorficzna i zamknięta. Zarówno na przesuniętym prostokącie, jak i na jego bokach zostaje stały zapas do brzegu pasa (215.4). W szczególności dla ogona moduł gęstości jest ograniczony przez moduł gęstości pojedynczej wagi $J^s$ razy $e^{O(T)}$. W (225.2) dla $t_i'=t_i+e_i$ z $|e_i|\le C/T$ mamy dla obu mnożników $U_i$ i skal $L_i=R',q'$
$$
 \Re(L_i(t_i')^2 U_i)\le -c_0 L_i t_i^2/2+C' L_i/T^2 .
$$
Łączna strata w osłonie to $O(q/T^2)=o(R)$. Na każdym boku jedno $|t_i|=h_i$, więc zysk jest $\gtrsim R$. Dla rzeczywistych parametrów centralne wysokości są $\le o(R)$ przez (131.1) i osłonę w §2. Dla zespolonego $z$ koszt zmiany centralnej wysokości jest co najwyżej $C|z|R$ przez stacjonarność i ograniczenie pochodnych działania po czasie. Zmniejszamy $z_0$ po wyborze $h_1,h_2$. Przy zaokrągleniu koszt jest $O(1)$ z (125.2). Sumowanie po $O(q)$ rzeczywistych prostokątach i jednym ogonie dodaje $O(T)$ w logarytmie. To dowodzi (225.4) w obu zastosowaniach.

## 4. Wariacja na zespolonym dysku

Dla $q'=q$ niech $w_0=2i\cosh v(s,\widehat\theta)$, $b_0(w)=-\sqrt{w^2+4}/(1-\widehat\theta)$ jak w (124.2). Potrzebna jest dodatkowo osłona
$$
 \sup_{|z|\le z_0}\int \left|e^{-R b_0(w_0)z}B(z,w)\right|\,d|\nu|
 \le e^{o(R)}. \tag{225.5}
$$
Rachunek (225.4) na całym przesuniętym prostokącie ogranicza lewą stronę przez sumę wykładników o logarytmach
$$
 \Re(\mathcal P(x,\widehat\theta+z/T)-R b_0(w_0)z)
       +O(T+q/T^2),\qquad x=x_j,\ x_J .
$$
W $x=s$ pochodna nawiasu po $z$ jest $o(R)$. Istotnie (122.4) w punkcie stacjonarnym daje pochodną wykładnika po zmianie parametrów przy zachowaniu argumentu wagi, a pochodne po zmiennych całkowania znikają. W (124.2) argument zmierza do $w_0$ jednostajnie. Wartość początkowa części rzeczywistej to $o(R)$ z §2. Dla rzeczywistych $x$ na karcie mamy $\Re\mathcal P_x\ge c_5R$ także na tym małym zespolonym dysku przez (131.1), po ewentualnym zmniejszeniu $z_0$. Ponieważ $x_j\le s$ i $x_J-s=O(1/(qT))$, żaden logarytm nie przekracza $o(R)$ z góry. Liczność kosztuje $O(T)$. To dowodzi (225.5).

Różnica w (225.1) i (225.4) dotyczy normy na testach holomorficznych. Osłona (225.5) dotyczy wariacji jednej zamrożonej miary. W dowodzie nie trzeba porównywać w wariacji dwóch miar na rozłącznych krzywych.
