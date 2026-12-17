# Alfa CXXXII · wyodrębnienie grupy przy granicznej liczbie wag

17 grudnia 2026 · [Założenia](ALFA_CXXX.md) · [Funkcjonał](ALFA_CXXXI.md) · [Znak](ALFA_CXXXIII.md) · [Test](check_alfa_cxxxii.py)

**Cel.** Przy $a=1$ w CXXXI pokażemy jednostajnie po $0\le\delta\le\delta_1$, że
$$
 \log\|I_0\|=o(R),\qquad
 \log\max_{|z|\le a_0,\,z\in\mathbb R}|I_z(1)|=o(R)
 \tag{132.1}
$$
dla małego stałego $a_0>0$. Drugi wniosek wynika z pierwszego przez (130.4), stosowane na ewentualnym podciągu z wykładniczym spadkiem. Górna osłona jest w CXXXI §3. W całym dowodzie $W,\mathcal P$ liczymy przy rzeczywistym $\theta_b$, a $x$ może być zespolone.

## 1. Indeks na lewo od brzegu

Ustalmy małe $0<\xi<h/4$. Przez (130.2) przy każdym dużym $q$ możemy wybrać grupę $*$ z tego podciągu z
$$
 s-2\xi<x_*<s-\xi,\qquad D_*=o(R).
$$
Istotnie stosunek końców odpowiedniego przedziału w $u$ jest stały większy od 1, a $1+D_*\le q^{(\Gamma+o(1))(s-\xi)}$. Niech $l<N_*$ realizuje $E_*^*$ w (78.2), gdzie $N_*$ oznacza teraz liczbę danych tej grupy. W szczególności $|b_{*,l}|\ge e^{-D_*}$. Z (131.1) mamy
$$
 \Re(\mathcal P(x_*)-\mathcal P(s))\ge-2C_1 \xi R.
 \tag{132.2}
$$

Wybieramy stałe $K>0$ i $0<\beta<1/4$ tak, by $K\log(1/(2\beta))>2C_1+2$. Nie zależą od $\xi$. Kładziemy $m=\lceil K\xi R\rceil$. Na liście z CXXXI bierzemy wszystkie grupy $i\ne *$ o $x_i\le s-\beta\xi$. Tworzymy
$$
 P(x)=\left(\frac{x-s}{x_*-s}\right)^m
       \prod_{i}\prod_{j\in i}
       \left(\frac{x-y_j}{x_*-y_j}\right)^{d_0+1},
 \qquad y_j=\frac{\log(a_j/a_1)}{T} .
 \tag{132.3}
$$
Produkt po $i$ dotyczy wyłącznie powyższej listy. Przez (130.1) jego stopień bez pierwszej potęgi jest $\le q^{1-\Gamma\beta\xi+o(1)}$. Każdy mianownik w produkcie ma moduł $\ge e^{-A u_*}/T$ przez (130.2). Dlatego na całym $D$ iloczyn bez pierwszej potęgi kosztuje $\exp(o(R))$. Dla każdego ustalonego $\xi$ mamy
$$
 \log\|P\|_{\infty,D}\le m\log(\rho/\xi)+o(R).
 \tag{132.4}
$$
Na $|x-s|\le2\beta\xi$ prawa strona zmienia się na $m\log(2\beta)+o(R)$. Ta potęga umożliwia kontrolę dowolnej liczby pozostałych punktów dopuszczonej przez XXXV, mimo że nie mamy dla nich indywidualnych zer.

## 2. Interpolacja wewnątrz wybranej grupy

Chcemy uzyskać dokładnie $b_{*,l}$ po zastosowaniu $\Lambda_*$ i wyłączeniu wspólnego wykładnika. Oznaczmy $y(x)=e^{T(x-x_*)}-1$. Wokół rzeczywistego odcinka od $x_*$ do $x_*+\log(1+w_*)/T$ prowadzimy prostokąt $\mathcal B$ z odległością boków od odcinka $q^{-B}$, gdzie $B$ jest stałe dostatecznie duże. Z (130.2) odległość od jakiegokolwiek zewnętrznego węzła jest co najmniej $2q^{-B}$ na całym prostokącie, a jego średnica jest $o(1/T)$. Funkcja
$$
 H_0(x)=
 \frac{(-y(x))^l}{l!}\,
 \frac{e^{\mathcal P(x_*)}}{W(x)P(x)}
$$
jest holomorficzna na tym prostokącie i ma tam moduł $\le\exp(o(R))$. Rzeczywiście $|y(x)|=o(1)$, zmiana $\mathcal P$ kosztuje $o(R)$, a $1/V$ kosztuje $e^{O(T)}$. W $1/P$ każdy z czynników produktu kosztuje $e^{O(T)}$ i jest ich $o(R/T)$. Koszt pierwszej potęgi w logarytmie wynosi $O(m\,\operatorname{diam}(\mathcal B)/\xi)=o(R)$.

Niech $H$ będzie wielomianem interpolującym $H_0$ na węzłach grupy $*$ ze wszystkimi pochodnymi do rzędu $d_0$. Mamy
$$
 \log^+\|H\|_{\infty,D}=o(R).
 \tag{132.5}
$$
Dla dowodu wstawiamy każdy węzeł $d_0+1$ razy na listę $z_1,\ldots,z_{N_*}$. Współczynnik przy $\prod_{j=1}^{n-1}(x-z_j)$ w postaci Newtona to
$$
 \frac{1}{2\pi i}\int_{\partial\mathcal B}
       \frac{H_0(v)\,dv}{\prod_{j=1}^n(v-z_j)} .
$$
Formułę otrzymujemy przez kolejne dzielenie jądra $1/(v-x)$ w całce Cauchy'ego. Reszta zawiera pełny iloczyn, zatem interpolacja uwzględnia krotności. Osłona mianowników kosztuje najwyżej $q^{BN_*}$, a iloczynów w $D$ najwyżej $C^{N_*}$. Mamy $N_*T=o(R)$ z LXXVIII. Nie płacimy odwrotności odstępów wewnątrz grupy.

## 3. Wartość testu

Bierzemy $g=PH$. Na wybranej grupie wynika z (131.3), z uwzględnieniem zmiany zmiennej $x=x_*+\log(1+y)/T$,
$$
 e^{-\mathcal P(s)}\Lambda_*(Wg)=
      e^{\mathcal P(x_*)-\mathcal P(s)} b_{*,l}.
$$
Moduł ma dolną granicę $\exp(-2C_1\xi R-o(R))$ przez (132.2). Na wszystkich pozostałych grupach z $x_i\le s-\beta\xi$ wynik jest dokładnie zerowy. Przy $s-\beta\xi<x_i\le s+\beta\xi$ stosujemy dowód (131.5) z lokalną osłoną $g$ na $|x-s|\le2\beta\xi$, bo okręgi pomocnicze leżą tam dla dużego $q$. Z CXXXI §3, (132.3) i (132.5) ich sumaryczny koszt po normalizacji to co najwyżej
$$
 \exp\big(-K\xi R\log(1/(2\beta))+o(R)\big).
$$
Dla $x_i>s+\beta\xi$ mamy $D_i\ge q^{1+\Gamma\beta\xi/2}$ dla dużych $q$ przez definicję granicy dolnej. To pochłania (132.4) i wszystkie wykładniki na karcie. Tym samym pozostałe grupy łącznie dają mniej niż połowę modułu wybranego wyrazu przy ustalonym $\xi$. Dostajemy
$$
 \liminf_{q\to\infty}\frac{\log\|I_0\|}{R}
 \ge-2C_1\xi-K\xi\log(\rho/\xi).
$$
Najpierw przechodzimy do granicy dolnej dla ustalonego $\xi$, potem wysyłamy $\xi$ do 0. Dowodzi to (132.1). Wszystkie osłony działają na dowolnych ciągach $\delta\in[0,\delta_1]$. W szczególności nie trzeba znać tempa zbieżności w (130.1) ani (130.2).
