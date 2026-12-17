# Alfa LXXXVIII · obliczenie stałej z drugiej wariacji działania

17 grudnia 2026 · [Punkt 2](STATUS.md#kolejnosc) · [Poprawka okresowa](ALFA_LXXXVII.md) · [Dwie kwadratury](check_alfa_lxxxviii.py)

**Cel.** Usuwamy pochodną niejawną w (87.1). Wystarczą całki jednowymiarowe w geometrii granicznej i uwzględnienie ruchu siodła. Rachunek jest skalarny. Przeniesienie na rzeczywiste minimum wykorzystuje osobno (86.1).

## 1. Dane i wynik

Niech $s\in(0,1)$, $X=(1-s)^{1/k}$, $v=v_s$, $l=\cosh v$, $c=R_k(s)$ jak w LXXVII, $d=1-k$, $P=\pi/2$. Przyjmijmy
$$
 w=2il,\quad T=2i\sinh v,\quad u=\log(2lX^d)+iP,\quad
 a_1'=\frac{2(1+c)}k,\qquad
 V_1(\xi)=-\frac{\xi(\log\xi-1)}k,\quad
 V_2(\xi)=-\frac{d\,\xi\log^2\xi}{k^2}.
$$
Tutaj $a_1'$ oznacza pochodną części rzeczywistej końca łuku, nie parametr zaniku wagi. W otoczeniu $w$ niech $T(W)^2=W^2+4$, $T(w)=T$. Wprowadzamy
$$
 \mathcal S[f](W)=\frac{T(W)}{\pi}
       \int_0^\pi\frac{f(2i\cos t)}{W-2i\cos t}\,dt .
$$
Logarytm jest główny z granicami od prawej. Punkt $\pi/2$ traktujemy jako granicę dwóch całek niewłaściwych. Potrzebne osobliwości są co najwyżej logarytmiczne. Piszmy
$$
 \begin{aligned}
 P_1'&=(\mathcal S[V_1])'(w)-2c/(kT),\\
 P_2&=\mathcal S[V_2+a_1'V_1'](w)-a_1'P_1',\\
 x_1&=X^d u/k,\qquad x_2=d X^{1-2k}u^2/k^2,\qquad
 H=-4/(w^3\tanh v).
 \end{aligned}
$$
W pierwszym wierszu pochodna pod całką zastępuje $T/(w-\xi)$ przez $w/(T(w-\xi))-T/(w-\xi)^2$. Otrzymujemy
$$
 \boxed{A_k(s)=\frac{k}{4v}\Re\left[
    P_2+w x_2-\frac{(P_1'+x_1)^2}{H}\right].}
\tag{88.1}
$$
Występuje kwadrat zespolony. Wstawienie kwadratu modułu zmieniłoby działanie.

## 2. Pochodna przy ruchu końców

Parametrem jest $z=1/L$, przy $\theta=0$ i stałym $C=c$. W (36.1) mamy $\varepsilon=z/k$, $\lambda=p/q=1-cz/k$. Dla potencjału z XXXVI §2 zachodzi
$$
 V(\xi,z)=2\log\xi-\xi+z V_1(\xi)+\tfrac12 z^2 V_2(\xi)+O(z^3)
$$
na stałym obwodzie. Istotnie $H_L(t)=t+dzt^2/(2k)+O(z^2)$, a pochodna położenia $z_0$ w pierwszej wariacji $F_0$ kasuje się przez jej stacjonarność. Z (36.2) oraz równań końców $a'(0)=a_1'$, $b'(0)=0$.

Dla ogólnego $z$ bliskiego 0 niech $\mathcal S_z[f](W)=T_z(W)\langle f(\xi)/(W-\xi)\rangle_z$ na zewnątrz stałego obwodu z XVIII §1. Używamy gałęzi od nieskończoności. Przy $z=0$ można ściągnąć obwód do pionowego odcinka omijając zero od prawej. Zanik wkładu małego półkola wynika z osłony $O(1+|\log\xi|^2)$ przy $T_0(0)\ne0$. Różnica brzegów i podstawienie $\xi=2i\cos t$ dają dokładnie $\mathcal S$ z §1.

Oznaczmy przez $A(W,z)=2G(W,z)-\ell(z)-2\log W$ działanie z LII §2. Z dokładnością do stałych czysto urojonych, niezależnych od $W$, mamy
$$
 A_z(W,z)=\mathcal S_z[\partial_z V](W)+
 2\lambda'(z)\log\frac{W-a(z)+T_z(W)}{b(z)} .
\tag{88.2}
$$
Aby to sprawdzić, w tożsamości sumy brzegów dla $2G-\ell$ różniczkujemy przy stałym argumencie w lokalnych przedłużeniach po obu stronach łuku. Suma wynosi $2V$ z ewentualną wielokrotnością $2\pi i\lambda$ zależną od gałęzi. Pierwszy składnik po prawej ma sumę brzegów $2\partial_z V$ przez wzór Cauchy'ego, drugi sumę stałą czysto urojoną przez iloczyn $-1$. Dobieramy urojoną stałą na jednej karcie i kontynuujemy wzdłuż łuku. Przy nieskończoności drugi składnik usuwa $2\lambda'\log W$ wraz z monodromią. Przy końcach pochodna jest ograniczona, bo część rozgałęziona przed różniczkowaniem ma rząd $3/2$ z równań końców. Różnica po podzieleniu przez $T_z$ ma zgodne brzegi, usuwalne osobliwości w końcach i znika w nieskończoności. Wzór ten można też ustalić najpierw po pochodnej w $W$ i dobrać część rzeczywistą stałej z równania sumy. W szczególności stała nie wnosi wkładu do (88.1).

Po zróżniczkowaniu (88.2) po $W$ w zerowym parametrze dostajemy $P_1'$. Przy drugiej pochodnej po $z$ liczy się translacja końców, bo $b'(0)=0$. Na stałym obwodzie po zmianie $\xi\mapsto \xi+a(z)$ dostajemy przy nieruchomym $f$
$$
 \left.\partial_z \mathcal S_z[f](W)\right|_0
 =a_1'\big(\mathcal S[f'](W)-\partial_W\mathcal S[f](W)\big).
$$
Przesuwamy obwód przed ściągnięciem go do odcinka. Ten sam ruch w logarytmie daje $-a_1'/T(W)$. Zatem $\Re A_{zz}(w,0)=\Re P_2$.

## 3. Ruch siodła

Funkcja stacjonarna w zmiennych $W,U$ ma postać
$$
 A(W,z)+W(X^k+zU)^{1/k}-(z/k)e^U .
$$
W zerze $W=w$, a równanie po $U$ dzielimy najpierw przez $z$ jak w LII. Dostajemy $e^u=wX^d$. Zatem pochodna mieszana po $z,U$ znika w zerze, podobnie obie drugie pochodne po zmiennych stacjonarnych z indeksem $U$. Pochodna po $W,W$ to $H$ z LII §2, a po $z,W$ to $P_1'+x_1$. Wobec tego $W'(0)=-(P_1'+x_1)/H$. Różniczkując wartość stacjonarną dwukrotnie, otrzymujemy część rzeczywistą w nawiasie (88.1). Współczynnik $k/(4v)$ pochodzi z (87.1) i dzielenia drugiej pochodnej przez 2. Wartość zerowa działania ma zerową część rzeczywistą.

## 4. Kontrola liczbowa

W [skrypcie](check_alfa_lxxxviii.py) pierwsze obliczenie wykorzystuje pionowy odcinek. Drugie używa obwodu ściągniętego do prawego półokręgu i różnicy centralnej przy $z=\pm10^{-5},\pm10^{-7}$. W nim stosujemy wzór dla $A$ z $\mathcal S_z[V]+2\lambda\log((W-a+T_z)/b)-2\log W$ z dokładnością do stałej urojonej, z tego samego argumentu sumy brzegów. Wystarczają liniowe położenia końców. Istotnie przy ustalonych $V,\lambda$ pochodna tego wyrażenia po $a$ wynosi $\mathcal S_z[V']-2G'=0$ przez XXXVI §2. Jednoczesne skalowanie obu końców daje pochodną po logarytmie skali $\mathcal S_z[\xi V']-2W G'+2\lambda=0$ przez $\langle\xi V'\rangle=2\lambda$. Ponieważ $b>0$, znika też pochodna po $b$. Kwadratowe błędy położeń nie wpływają na drugą pochodną. Liniowy ruch $W$ i stałe $u$ wystarczają przez §3.

| $k$ | $s$ | $A_k(s)$ numerycznie |
|---|---|---|
| $1/4$ | $1/3$ | $0.1698406861$ |
| $1/4$ | $0.43816429475261$ | $0.1929377839$ |
| $2/5$ | $1/2$ | $-0.0673678668$ |
| $2/5$ | $3/10$ | $-0.1495170226$ |

Obie metody korzystają z tych samych równań skalarnych. Różnice przy mniejszym kroku były poniżej $2\cdot10^{-12}$. Nie są to przedziały certyfikowane. Do recenzji pozostają przede wszystkim normalizacja w (88.2), stacjonarność względem obu końców oraz niezależnie osłony z (86.1).
