# Alfa CXXV · połówka kroku przy wyborze liczby całkowań

17 grudnia 2026 · [Masa](ALFA_CXXIV.md) · [Dwa punkty](ALFA_LIV.md) · [Znak](ALFA_CXXVI.md) · [Test](check_alfa_cxxv.py)

**Cel.** Przy $m=2q$ zmiana rozmiaru $p$ o 1 może kosztować w logarytmie modułu tyle samo, ile wynosi cała szerokość przedziału ujemnego znaku. Wykorzystamy obie parzystości $m$.

## 1. Przedział modułu

Dla $w_0=2i\cosh v_0$ granica parametru z (54.5) wynosi $\beta_0=\tanh v_0\in(0,1)$. Przy ujemnym rzeczywistym $Z=-u$ mamy
$$
 |1+Z|^2-\beta_0^2 |Z|^2<0
 \quad\Longleftrightarrow\quad
 \cosh v_0\, e^{-v_0}<u<\cosh v_0\,e^{v_0} .
 \tag{125.1}
$$
Na dyskach z LIII §1 model $K_*$ z (20.3) jest ograniczony. Jego graniczną wartość diagonalną w $w_0$ nazywamy $K_0$, z możliwością zależności od $\theta_0$. Jest oddzielona od 0, gdyż pochodna $g'(w_0)$ w (20.3) ma tę własność, zaś czynnik Szegő i odwrotność mają stałe osłony. Można równoważnie użyć wartości dokładnego modelu skalarnego (20.3) przy parametrach bazowych, przed zaokrągleniem, z błędem $o(1)$ we wszystkich późniejszych formułach. Ciągłość wynika ze stałego obwodu dla $\mathcal D$ i dodatnich odległości od końców. W (124.1) wybieramy zatem
$$
 M_q=\cosh v_0/|K_0|.
$$
Dzięki temu dążymy do środka przedziału logarytmów z (125.1).

## 2. Przeniesienie dokładnego funkcjonału

Niech $\theta_*=\theta(z_*)$, $p_*=q\lambda_{a_*}(z_*)$. Wybieramy $q'=q+\Delta q$ z $\Delta q=0$ lub $1/2$ i $p'=p_*+\Delta p$ całkowite z $|\Delta p|\le1$. Dopuśćmy równocześnie
$$
 \theta'=\theta_*+y/q,\qquad |y|\le A
$$
z dowolnym ustalonym $A$. Iloraz mnożnika z (122.4) dla tych danych i $B_{a_*}(z_*,w)$ oznaczamy $J(w)$. Jest holomorficzny i ograniczony wraz z odwrotnością na $D$. Precyzyjniej
$$
 \log J(w)=(\Delta p-\Delta q)A_\lambda^0(w)
       +\Delta q\big(A_0(w)-w A_0'(w)\big)+y b_0(w)+o(1).
 \tag{125.2}
$$
Logarytm oznacza różnicę wykładników i logarytm prefaktora. Piszemy $A_\lambda^0=\partial_\lambda A$ przy $\lambda=1,1/L=0$ przy tej samej gałęzi od góry. Osłona obowiązuje na nieco większym dysku, po ewentualnym zmniejszeniu $D$ w konstrukcji.

Istotnie w $q'A_{\rm new}(\sigma q w/q')$ zmiana czynnika przed działaniem wnosi $\Delta q A_0$, a zmiana argumentu przez $q/q'$ daje $-\Delta q\,wA_0'$. Mamy $q(\lambda'-p_*/q)=\Delta p-\Delta q+o(1)$. Dla stałego czasu $\theta_*$ przesunięcie $q$ zmienia $L$ o $O(1/q)$, a względna zmiana $T_0$ jest $O(1/(qT))$. Zmiany $\sigma,\tau$ od tej części kosztują więc $o(1)$ w wykładniku. Przesunięcie czasu przy stałej $\lambda$ wnosi $y b_0$ z obliczenia (124.2). Wszystkie pozostałe wyrazy są $o(1)$ przez lokalną analityczność i ograniczenie zmian, także gdy $a_*,z_*$ nie mają granicy. Prefaktor zmienia się o $1+o(1)$.

W $w_0$ funkcje $A_0$ i $w A_0'$ mają zerową część rzeczywistą przez (52.3) i $A_0'=-X_0$ z $X_0=1-\tanh v_0$. Ponadto
$$
 \Re A_\lambda^0(w_0)=2v_0 .
$$
Aby to sprawdzić, różniczkujemy $\Re B(X_0)=2\varepsilon(l\alpha-Sv_0)+O(\varepsilon^2)$ z (52.3) po $C$ przy stałym $\theta_0,L$. Tu $B(X_0)$ to wyeliminowane działanie z LII i $S=(1-\theta_0)C$. Błąd ma tę samą osłonę z pochodną przez analityczność. Mnożymy przez $-kL$ i korzystamy ze stacjonarności po $w$. W granicy otrzymujemy żądaną wartość. Zatem
$$
 \log|J(w_0)|=2v_0(\Delta p-\Delta q)+o(1).
 \tag{125.3}
$$

## 3. Wybór całkowity i dwa czasy

Bierzemy najbliższy $p_*$ punkt $h$ z $\frac12\mathbb Z$. Gdy $h$ jest całkowite, ustawiamy $p'=h$, $q'=q$. W drugim przypadku $p'=h+1/2$ i $q'=q+1/2$. Wtedy
$$
 |\Delta p-\Delta q|\le1/4,\qquad
 1\le p'\le r,\qquad m'=2q'\in\{2q,2q+1\} .
$$
Zapas w $p'$ pochodzi z CXXI §2. Wzór (124.3) zastosowany do $J(w)g(\sigma q w/q')$ oraz (122.4) daje dla rzeczywistej górnej miary w aktualnej współrzędnej
$$
 \int g(w')d\mu_+(w')=I_* J(w_0)g(w_0)+o(1)\|g\|_\infty .
 \tag{125.4}
$$
Bierzemy supremum na nieco większym dysku. Ponieważ $\sigma q/q'=1+o(1)$, wolno zastąpić argument przy $w_0$ przez $w_0$ kosztem pochodnej Cauchy'ego. Zmiana drogi kosztuje wykładniczo mało w tej normie przez CXXII §3. Wzór jest jednostajny po ograniczonych $y$.

Niech $Z(y)=K_0 I_*J(w_0)$. Z (125.2) i (125.3)
$$
 \left|\log\frac{|Z(y)|}{\cosh v_0}\right|\le v_0/2+o(1),\qquad
 Z(y)=Z(0)\exp\left(-\frac{2i\sinh v_0}{1-\theta_0}y\right)(1+o(1)).
 \tag{125.5}
$$
Prędkość obrotu jest oddzielona od 0. Ustalamy $A$ dostatecznie duże, by dla dwóch $y$ główny wyraz był dodatni i ujemny rzeczywisty. W (125.1) pozostaje stały zapas w obu nierównościach, bo $v_0$ przebiega dodatni przedział zwarty. Otrzymujemy dwa przeciwne znaki modelu przy tym samym $p',m'$. Rzeczywiste czasy są dodatnie. Argument nie wymaga pochodnej błędu w (125.5).
