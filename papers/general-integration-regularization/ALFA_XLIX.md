# Alfa XLIX · ustalony wielomian dowolnego stopnia przy k = 1

17 grudnia 2026 · [Punkty 3–5](STATUS.md) · [Jeden czynnik](ALFA_XLII.md) · [Testy](check_alfa_xlix.py)

**Twierdzenie XLIX.1 · projekt dowodu do niezależnego audytu.** Niech $x=ae^t$, $a>0$, $g(t)=\exp(ct-x)$, $c\in\mathbb R$, $A=-d/dt$. Ustalmy rzeczywisty wielomian $P$ ściśle dodatni na $[a,\infty)$. Dla $f(t)=P(x)g(t)$ można po podzieleniu przez dodatni współczynnik wiodący jednoznacznie napisać

$$
f=R(A)g,\qquad R(y)=\prod_i(y-v_i)^{h_i},\qquad \beta_i=c+v_i .
$$

Istotnie $\mathcal A p=(x-c)p-xp'$ po wyłączeniu $g$ podnosi stopień monicznego wielomianu o jeden. Węzły $v_i$ są różnymi pierwiastkami **wielomianu operatora** $R$. Mogą być zespolone, wielokrotne lub mieć różne znaki. Wyznacza się je z $R(y)=\sum_b [x^b]P(x)\,(c+y)^{\overline b}$, gdzie kreska oznacza silnię rosnącą. Sprawdzamy to na jednomianach przez $\lambda_\beta$ z [XLII §5](ALFA_XLII.md).

Dla każdego $i$ usuńmy **jedną** kopię węzła, jeżeli $\beta_i$ jest niedodatnią liczbą całkowitą. Niech

$$
\eta_i=\mathbf1_{\beta_i\in\{0,-1,-2,\ldots\}},\qquad n_i=h_i-\eta_i,\qquad
V=\max\big(\{0\}\cup\{|v_i|:n_i>0\}\big).
$$

1. Dla $V=0$ minimum wynosi od pewnego rzędu $\sum_i n_i$. Jeśli suma ta jest zerowa, koszt wynosi 0 we wszystkich rzędach.
2. Dla $V>0$ niech $\mu$ będzie rozwiązaniem w $[0,0.55r]$ równania $H(r,\mu)=0$, gdzie
   $H(j,m)=d(\log(d/a)-1)+m\log(V/d)$, $d=j-m>0$. Wtedy

$$
\boxed{m_f(r)=\mu+O_F(1)
=\frac r2+\frac14\log\frac{V}{\exp(1)a}\frac r{\log r}
 +O_F(r/\log^2 r).}\tag{49.1}
$$

W szczególności liczba węzłów o największym module nie zmienia współczynnika w (49.1). Jeden wybrany poziom może mieć skasowanie faz. W dowodzie dolnym będziemy zmieniać zarówno poziom, jak i rozmiar w ograniczonym zakresie. Parametry wielomianu są stałe. Wynik nie podaje dokładnej reguły zaokrąglenia.

**Zależności.** Dla małych różnic $j-m$ korzystamy z argumentu XLII §7 opartego na XL, dla dużych z dodatnich całek i (42.6). Nie używamy jako przesłanki twierdzenia XV.1 dla wielu węzłów. Poniżej sprawdzamy osobno węzły zespolone i kolizje.

## 1. Dokładna macierz o rozmiarze stopnia wielomianu

Niech $s=\deg R>0$, $j=m+d$, $d>0$, $w(z)=(z-x)^d z^{c-1}e^{-z}$ dla $z>x$. Używamy $Z_m$ i średnich $E_{m,w}$ z [XLII §2](ALFA_XLII.md) z wyznacznikami Vandermonde'a w $z$ i $\log z$. Dla $0\le b<s$ kładziemy

$$
Q_b(t)=E_{m,z^b w}\prod_{i=1}^m(t-z_i),\quad
q_b=\frac{Z_m(z^{b+1}w)}{Z_m(z^b w)},\quad
P_b(t)=(t-x)^d t^b Q_b(t).
$$

Wiersze odpowiadają parom $(i,l)$ z $0\le l<h_i$, w porządku kolejnych pochodnych w każdym węźle. Zapis $[U]$ oznacza macierz o elementach $\partial_\beta^l U_b(\beta_i)/l!$, zaś $V_c=\prod_{i<j'}(\beta_{j'}-\beta_i)^{h_i h_{j'}}$. Wtedy

$$
\frac{T_{j,m}[f]}{T_{j,m}[g]}
 =\left(\prod_b q_b\right)\frac{\det [U]}{V_c},
\qquad U_b(\beta)=\frac{(-1)^j}{q_b}\lambda_\beta(P_b),\quad
\lambda_\beta(t^h)=(\beta)^{\overline h}.
\tag{49.2}
$$

**Dowód.** Po redukcji z XLII §2 pierwsze $d$ warunków to znikanie pochodnych do rzędu $d-1$ w $x$, a następne $m$ to całki przeciw potęgom $\log(z/x)$ od 0 do $m-1$ z wagą $z^{c-1}e^{-z}$ na prawo od $x$. Wszystkie $P_b$ są w jądrze tych warunków przez ortogonalność $Q_b$. Nad tymi $j$ wierszami dopisujemy $s$ wierszy $\lambda_\beta$ z pochodnymi. Z $\lambda_\beta\mathcal A=(\beta-c)\lambda_\beta$ nowe wiersze zerują kolejne obrazy $P$ przez $\mathcal A$. W pierwszej bazie bierzemy $1,\ldots,t^{s-1}$ i te $j$ obrazów od zerowego. W drugiej $1,\ldots,t^{j-1}$ i $P_0,\ldots,P_{s-1}$. Obie bazy są moniczne w kolejnych stopniach. Górny lewy blok pierwszej bazy ma wyznacznik $V_c$ przez zlewanie węzłów. Zamiana bloków w drugiej daje znak $(-1)^{js}$. To dowodzi (49.2), przy $T_{j,m}[g]>0$ przez XLII.

Dla $\Re\beta>0$ dzielimy całkę gamma w $x$ i piszemy $U_b=x^d(L_b+R_b)$. Stąd

$$
\begin{aligned}
L_b(\beta)&=\frac1{\Gamma(\beta)}\int_0^x t^{\beta+b-1}e^{-t}(1-t/x)^d
 E_{m,z^{b+1}w}\prod_i(1-t/z_i)\,dt,\\
R_b(\beta)&=\frac{(-1)^j x^{-d}}{\Gamma(\beta)}\,
 \frac{Z_{m+1}(z^b w)}{Z_m(z^{b+1} w)}
 \frac{v^m}{m!}\,E\exp(vY_b),\quad v=\beta-c,\\
Y_b&=\sum_{i=1}^{m+1}\lambda_i\log z_i .
\end{aligned}\tag{49.3}
$$

W ostatnim wierszu węzły mają rozkład licznika, a $\lambda$ jest niezależnie jednostajna na sympleksie sumy 1. Przy $m=0$ przyjmujemy $v^0=1$. Dla prawej części powtarzamy rozwinięcie ostatniego wiersza z (42.4) dla wagi $z^b w$. Dzielona różnica dotyczy $x^v e^{vy}$, bo dodatkowe $t^b$ weszło do wagi. Całkowanie po sympleksie daje ostatni czynnik. Prawa strona jest całkowita względem $\beta$. Lewa przedłuża się jak w §2.

## 2. Dlaczego część lewa ma właściwy znak również przy zespolonych węzłach

Dla ustalonej listy $z_i>x$ oznaczmy

$$
h(t)=e^{-t}(1-t/x)^d\prod_i(1-t/z_i),\qquad
\tau=1+d/x+\sum_i1/z_i .
$$

Niech $M_b(\beta;h)$ oznacza całkę z pierwszego wiersza (49.3) z jednym takim $h$, bez średniej. Dla $d$ dostatecznie dużego, jednostajnie po $m,x,z_i$ i $\beta$ z ustalonego zwartego zbioru, mamy

$$
\tau^{\beta+b} M_b(\beta;h)=(\beta)^{\overline b}+O_F(1/d).
\tag{49.4}
$$

To samo zachodzi po ustalonej liczbie pochodnych **całej znormalizowanej strony** po $\beta$.

W zmiennej $u=\tau t$ funkcja $h(u/\tau)$ to $e^{-\lambda_0 u}\prod(1-\lambda_i u)$ z $d$ kopiami $1/(x\tau)$ i pozostałymi $1/(z_i\tau)$, przy $\lambda_0=1/\tau$ i sumie wszystkich współczynników 1. Największy współczynnik liniowy jest $\le1/d$. W przedziale $[0,x\tau]$ iloczyn jest ograniczony przez $e^{-u}$. Dla każdej ustalonej pochodnej rzędu $l$ po $u$ jej moduł jest $\le e^{-u(1-l/d)}$. W regule Leibniza usuwamy co najwyżej $l$ czynników liniowych i suma wag uporządkowanych wyborów jest najwyżej 1. Na $[0,d^{1/4}]$ po usunięciu tych czynników logarytm pozostałej funkcji wynosi $-u+O_l((u+u^2)/d)$. Brakujące wybory z powtórzeniem któregoś czynnika liniowego mają wagę $\le\binom l2\sum_{i>0}\lambda_i^2=O_l(1/d)$. Zatem pochodna różni się od $(-1)^l e^{-u}$ o $O_l((1+u^2)e^{-u}/d)$.

Dla $\alpha=\beta+b$ całkę Mellina dzieloną przez $\Gamma(\alpha)$ zapisujemy po $l$ całkowaniach przez części jako całkę z $(-1)^l h(u/\tau)^{(l)}u^{\alpha+l-1}/\Gamma(\alpha+l)$, gdzie różniczkujemy względem $u$. Wybieramy $l$ z $\Re\alpha+l>0$ na nieco większym zbiorze, $d>l$. Koniec górny znika, a tożsamość z $\Re\alpha>0$ daje przedłużenie. Osłony powyżej, $x\tau\ge d$ oraz $\Gamma(\beta+b)/\Gamma(\beta)=(\beta)^{\overline b}$ dają (49.4). Pochodne wynikają ze wzoru Cauchy'ego.

**Wspólna lista punktów.** W całym wyznaczniku zachodzi dokładnie

$$
\det[L]= E_{m,z^s w}\det[M(\cdot;h)] .
\tag{49.5}
$$

Istotnie

$$
\det\left[t_l^b E_{m,z^{b+1}w}\prod_i(1-t_l/z_i)\right]_{l,b}
 =V(t) E_{m,z^s w}\prod_{l,i}(1-t_l/z_i).
$$

Aby to sprawdzić, do $m$ wierszy całkowych z wagą $w$ dopisujemy $s$ wierszy wartości w $t_l$ na końcu. W bazie monicznej $1,\ldots,t^{m-1}, t^bQ_b(t)$ dolny prawy blok daje lewą stronę po wyłączeniu $(-1)^{ms}\prod q_b$. W bazie jednomianów rozwijamy pierwsze $m$ wierszy pod całką i używamy $V(z,t)=V(z)V(t)\prod(t_l-z_i)$. Normalizacje skracają się przez $\prod q_b=Z_m(z^s w)/Z_m(w)$. Całkowanie po $t_l$ w każdym wierszu, przedłużenie i różniczkowanie dają (49.5).

W każdym wyznaczniku po prawej stronie (49.5) wolno pomnożyć kolumnę $b$ przez $\tau^b$ i wziąć pochodne po pomnożeniu funkcji wiersza przez $\tau^\beta$. Druga operacja działa trójkątnie z przekątną $\tau^{\beta_i}$. Przez (49.4) dostajemy, dla $D_*=\sum h_i\beta_i+s(s-1)/2\in\mathbb R$,

$$
\det[L]/V_c=E_{m,z^s w}\left[\tau^{-D_*}(1+O_F(1/d))\right].
\tag{49.6}
$$

Współczynnik główny to wyznacznik monicznych silni rosnących. Iloraz jest rzeczywisty przez sprzężenie. Zatem przy $d\ge D_0(F)$ jest dodatni i od dołu ograniczony przez odwrotność wielomianu w $r$, bo $1\le\tau\le1+r/a$ dla $j\le r$. Poszczególne elementy $[L]$ mają osłonę wielomianową w $r$ przez (49.4) i cofnięcie mnożników, łącznie z potęgami $\log\tau$.

## 3. Górna granica przy V dodatnim

Niech $V>0$, $m=\lceil\mu+C_1\rceil$ dla dużej ustalonej stałej $C_1$. Jak w XLII §4 mamy $\mu/r\to1/2$ i $\partial_m H(r,m)=-2\log r+O_F(1)$ w otoczeniu $\mu$ o stałej szerokości. Dla $j\le m+D_0$ stosujemy **argument małych różnic z XLII §7**. Jego zastosowanie do tego $P$ wymaga tylko ustalonego stopnia, dodatniości na $[a,\infty)$ i dodatniego współczynnika wiodącego. Istotnie w (40.3) stopień kosztuje $O_F(L)$ w logarytmie, w (31.2) wszystkie niższe potęgi mają względną osłonę $O_F(e^{-L})$ w oknie siodła. Przy $k=1$ droga i wypukłość z XLII §7 pozostają te same. Na dalekim ogonie z XXXIV §1 znowu wystarcza dominacja najwyższej potęgi, a przy małych rozmiarach ścisła dodatniość na półosi. Ta część zachowuje zależność od analitycznego dowodu XL.

Dla $d\ge D_0$ bierzemy $D_b=d+c+b$. Z (42.6) dla $c+b$ mamy

$$
Z_b:=Z_{m+1}(z^b w)/Z_m(z^{b+1}w)\le\Gamma(D_b)m!/D_b^m.
$$

Pochodne $\exp(vY_b)$ po $v$ do potrzebnego rzędu mają średnie ograniczone przez stałą potęgę $r+x$ z oszacowania sumy punktów w XLII §7. Przy $v_i=0$ prawa część znika dla $m\ge h_i$, przy prostym biegunie gamma i $h_i=1$ znika również. Dla pozostałych węzłów pochodne $v^m$ kosztują najwyżej czynnik wielomianowy razy $V^m$. Zwiększając $D_0$ tak, by $D_b>2V$ i $x^{-d}$ pochłaniało wzrost wielomianowy w $x$, otrzymujemy

$$
|[R]_{il,b}|\le r^{C_2}\Gamma(D_b)a^{-d}(V/D_b)^m .
$$

Logarytm wyrażenia po potędze $r$ jest wypukły w $d$. W $D_0$ prawa strona maleje wykładniczo w $m$. Przy $d=r-m$ ma rozmiar $\le r^{C_3}\exp H(r,m)$ przez Stirlinga. Wybieramy $C_1$ tak duże, by rozwinięcie wyznacznika ze wszystkimi wyrazami zawierającymi $[R]$ było mniejsze od połowy osłony dolnej z (49.6). Ponieważ $\det [U]=x^{ds}\det([L]+[R])$, mamy dodatni znak we wszystkich rozmiarach. Stosujemy [XXI §1](ALFA_XXI.md).

## 4. Dolna granica. Wspólny kierunek kolumn po prawej

Ustalamy $x=a$, $m=\mu+O_F(1)$, $j=r+O_F(1)$, gdzie ograniczenia obu odchyleń dobierzemy na końcu. Niech $\delta_0=1/8$. W tym zakresie $m,d\sim r/2$. Z XLII §3 dla przesunięć $c+b$ mamy, jednostajnie w skończonym zbiorze $b$,

$$
Z_b\asymp_F \Gamma(D_b)m!/D_b^m,\qquad
E\exp(vY_b)=d^v(1+O_F(r^{-\delta_0})).
\tag{49.7}
$$

Druga osłona obowiązuje na ustalonych zwartych zbiorach $v$ również dla pochodnych ilorazu przez $d^v$. Uzasadniamy ją, bo samo porównanie modułów nie wystarczy do znaku.

**Średnia logarytmów.** Przy $x=0$ dla $N=m+1$ funkcja tworząca momenty $\sum\log z_i$ to $(\Gamma(D_b+t)/\Gamma(D_b))^N$ przez wzór XLII §3. Dla $|t|\le d/2$ logarytm po odjęciu $Nt\log d$ wynosi $O_F(N(|t|+t^2)/d)$ z rozwinięcia Stirlinga (przy $|t|\ge1$ wystarcza też dodatkowy błąd $O(N/d)$). Dla $t=\pm c_0 d r^{-1/4}$ i małego stałego $c_0>0$ nierówność wykładnicza daje

$$
\Pr\left(\left|N^{-1}\sum\log z_i-\log d\right|>r^{-1/4}\right)
 \le 2\exp(-c_1 r^{3/2}).
$$

Przejście do $x=a$ kosztuje co najwyżej $\exp(O_F(r))$ przez mnożnik $\prod(1-a/z_i)_+^d$ i dolną granicę normalizacji na $z_1\ge\kappa r$ z XLII §3. Poza zdarzeniem o wykładniczo małym prawdopodobieństwie wszystkie punkty należą do $[\kappa r,C r]$ z tej samej osłony ogonów. Warunkowa średnia $Y_b$ względem sympleksu to średnia logarytmów. Wariancja jest równa empirycznej wariancji z dzielnikiem $N$ podzielonej przez $N+1$, zatem jest $O_F(1/r)$ na tym zbiorze. Na nim funkcja $\exp(v(Y_b-\log d))$ jest jednostajnie lipschitzowska w $Y_b-\log d$ na zwartym zakresie. Na wyjątku wystarcza Cauchy–Schwarz i wielomianowy moment z §3, bo $z_i\ge a$. To daje nawet błąd $O_F(r^{-1/4})$ i przez Cauchy'ego pochodne na mniejszych zbiorach.

**Normalizacja wierszy i kolumn.** Przed wzięciem pochodnych mnożymy wiersze przez $(d/a)^\beta$, kolumny przez $(d/a)^b$. Mnożnik wyznacznika $(d/a)^{D_*}$ jest rzeczywisty i dodatni. Znak po podzieleniu przez $V_c$ zostaje. Oznaczmy nowe macierze przez $\widehat L,\widehat R$. Na zbiorze typowym w średniej każdej kolumny $a\tau/d=1+O_F(1/r)$, bo $\sum 1/z_i=O_F(1)$. Na wyjątku iloraz jest nadal ograniczony od góry i od dołu przez dodatnie stałe. Z (49.4)

$$
\widehat L=L_0+O_F(1/r),\qquad (L_0)_{il,b}=
 \left.\frac1{l!}\partial_\beta^l(\beta)^{\overline b}\right|_{\beta_i},\qquad
\det L_0=V_c .
\tag{49.8}
$$

Dla $i$ z $v_i\ne0$, $l\ge\eta_i$, połóżmy $g_i=[u^{\eta_i}]\,1/\Gamma(\beta_i+u)\ne0$ i
$\omega_i=v_i/|v_i|$. Z (49.3), (49.7) przed wzięciem pochodnych czynnik zależny od $\beta$ w $\widehat R$ to

$$
\frac{d^{2\beta-c} a^{-\beta}v^m}{\Gamma(\beta)}
 (1+O_F(r^{-\delta_0})).
$$

Wspólny mnożnik kolumny wynosi $(-1)^j a^{-d}Z_b (d/a)^b/m!$. W wierszu pochodnej $l$ dostajemy zatem, poza mnożnikiem kolumny,

$$
d^{2\beta_i-c}a^{-\beta_i}v_i^m
 \frac{g_i}{(l-\eta_i)!}\left(\frac{m}{v_i}\right)^{l-\eta_i}
 (1+O_F(r^{-\delta_0})).
\tag{49.9}
$$

Pozostałe rozdziały pochodnych kosztują względnie $O_F((1+\log r)^s/r)$. Przy $l<\eta_i$ lub $v_i=0$ cały wiersz po prawej jest zerowy dla dużego $m$.

Niech

$$
\begin{aligned}
\rho&=\max_{|v_i|=V,\ n_i>0}
 \{2\Re\beta_i+2(s-1)-1/2+h_i-1-\eta_i\},\\
\Lambda&=\exp H(j,m)\,r^\rho,\qquad
C_b=\frac{a^{-d} Z_b(d/a)^b V^m}
 {m!\exp H(j,m)\,d^{c+2b-1/2}} .
\end{aligned}
$$

Mamy $0<c_2\le C_b\le C_3$ przez (49.7) i Stirlinga. Z (49.9) wynika

$$
\widehat R_{il,b}=(-1)^j \Lambda C_b d^{-2(s-1-b)}
 \big(W_{il}+O_F(r^{-\delta_0})\big),
\tag{49.10}
$$

gdzie $W_{il}=0$ dla wierszy zerowych, a w pozostałych

$$
W_{il}=r^{-\rho}d^{2\beta_i+2(s-1)-1/2}a^{-\beta_i}
 (v_i/V)^m \frac{g_i}{(l-\eta_i)!}\left(\frac m{v_i}\right)^{l-\eta_i}.
$$

Wektor $W$ jest ograniczony. **Ten sam wektor** występuje w każdej kolumnie, włącznie z wierszami o mniejszej potędze. To ważne przy więcej niż jednym maksymalnym węźle.

## 5. Wybór poziomu i znaku

Niech $\mathcal I$ oznacza indeksy realizujące maksimum w $\rho$. W rozwinięciu wyznacznika z (49.8) i ostatnią kolumną zastąpioną przez $W$ mamy

$$
\frac{\det[L_0^{(0)},\ldots,L_0^{(s-2)},W]}{V_c}
 =\sum_{i\in\mathcal I} b_i\,r^{2i_{\rm im}\Im\beta_i}\,\omega_i^m+o_F(1)
 =:D_m(r)+o_F(1),
\tag{49.11}
$$

gdzie $i_{\rm im}=\sqrt{-1}$, a $L_0^{(b)}$ oznacza kolumnę. Stałe $b_i$ są niezerowe. Istotnie tylko najwyższy wiersz $l=h_i-1$ każdego z tych węzłów ma maksymalny rząd. Po skreśleniu go i ostatniej kolumny minor jest ponownie zlewającym się wyznacznikiem Vandermonde'a z krotnością tego węzła zmniejszoną o jeden, z umową, że pusty wyznacznik to 1. Pozostałe czynniki stałe odczytujemy z $W_{il}$ po zastąpieniu $d/r,m/r$ przez $1/2$. Wiersze o mniejszym module są wykładniczo małe, przy tym samym module i mniejszej potędze mamy $o_F(1)$. Wyrażenie $D_m(r)$ jest rzeczywiste przez sprzężenie.

Ponieważ różne węzły na okręgu o promieniu $V$ mają różne argumenty, dla $h=|\mathcal I|$ macierz $[\omega_i^l]_{0\le l<h,i\in\mathcal I}$ jest odwracalna. W dowolnym bloku $h$ kolejnych całkowitych $m$ istnieje zatem $|D_m(r)|\ge c_F>0$, jednostajnie po $r$. Wystarczy ograniczyć normę odwrotnej macierzy i zauważyć, że moduły współczynników po przesunięciu początku bloku są równe $|b_i|$.

Ustalmy $\epsilon=1/40$ i wybierzmy taki poziom w bloku kończącym się w $\lfloor\mu-C_4\rfloor$ z dostatecznie dużą stałą $C_4$. Dobierzmy parzystość $j$ tak, by $(-1)^jD_m(r)<0$. Można wybrać $j\le r$, $r-j=O_F(1)$, tej parzystości z

$$
r^\epsilon\le\Lambda\le r^{2+2\epsilon}.
\tag{49.12}
$$

Rzeczywiście startujemy od $r$ lub $r-1$. Przy $\partial_m H=-2\log r+O_F(1)$ wartość początkowa $\log\Lambda$ przekracza $(2+2\epsilon)\log r$ dla odpowiedniego $C_4$ i jest $O_F(\log r)$. Każdy krok o dwa w dół zmniejsza ją o $2\log r+O_F(1)$ przez $\partial_j H=\log(d/a)-m/d$. Pierwsze zejście poniżej górnej granicy daje (49.12).

Rozwijamy $\det(\widehat L+\widehat R)/V_c$. Wyraz bez $\widehat R$ jest $O_F(1)$. Wyraz z jedną ostatnią kolumną z $\widehat R$ wynosi $(-1)^j\Lambda C_{s-1}(D_m(r)+o_F(1))$. Wyrazy z jedną inną kolumną kosztują $O_F(\Lambda r^{-2})$. W wyrazie z $l\ge2$ takimi kolumnami po wyłączeniu czynników z (49.10) co najmniej $l-1$ razy trzeba wziąć błąd, bo dwie kolumny $W$ dają zero. Łączna osłona to

$$
O_F\left(\Lambda^l r^{-l(l-1)}r^{-(l-1)\delta_0}\right)=o_F(\Lambda),
$$

ponieważ $2\epsilon<\delta_0$. Tym samym podpisany wyznacznik w zerze jest ujemny. Z XXI §1 mamy $m_f(r)>m=\mu-O_F(1)$. Razem z §3 daje to pierwszy wzór w (49.1), a drugi wynika z rozwinięcia równania jak w (42.3).

## 6. Pozostały tylko węzły zerowe i usunięte kopie

Przy $V=0$ mamy $R(A)=A^h R_0(A)$, gdzie $h=\sum_i n_i$ i $R_0$ zawiera tylko usunięte pojedyncze kopie. Przez całkowanie $I^h f=R_0(A)g$ i (42.8) koszt jest co najwyżej $h$. Przy $h=0$ to kończy dowód, również dla stałej $P$.

Gdy $h>0$, wystarczy zbadać $I^{h-1}f=A R_0(A)g$ przy poziomie 0. Stosujemy §§1–2 do tego krótszego wielomianu, z jego stopniem $s$, $m=0,d=j,x=a$. W prawej macierzy jest dokładnie jeden niezerowy wiersz. Pochodzi od $v=0$, o krotności 1 gdy $c$ nie jest biegunem gamma i 2 w przeciwnym razie. W drugim przypadku używamy pierwszej pochodnej. Mamy $v^0=1$ w (49.3). Po normalizacji jak w §4 w obu przypadkach w tym wierszu pozostaje

$$
(-1)^j a^{-j}(j/a)^{c+b} g_i
 \int_a^\infty(z-a)^j z^{c+b-1}e^{-z}\,dz .
$$

Ostatnia całka jest równoważna $e^{-a}\Gamma(j+c+b)$ przez podstawienie $z=a+t$ i koncentrację gęstości $t^j e^{-t}/j!$ przy $t/j=1$. Dla stałej potęgi dodatniej lub ujemnej jednostajna całkowalność wynika z momentów gamma obu znaków przy dużym $j$. Kolumna ostatnia dominuje nad każdą wcześniejszą co najmniej o czynnik rzędu $j^2$ i rośnie szybciej od każdej potęgi $j$. Macierz po lewej ma granicę (49.8) bez losowych punktów. Odpowiedni minor jest niezerowy przez ten sam argument co w (49.11). Znak zmienia się z parzystością $j$, zatem dla pewnego skończonego $j$ poziom $h-1$ zawodzi. To kończy dowód.

## 7. Przykłady i granice argumentu

- Przy $c=2$ i $R(y)=(y+1)(y-1)$ mamy $P(x)=x^2-5x+3$. Można wybrać $a=5$. Oba węzły pozostają, $V=1$.
- Przy $c=2$ i $R(y)=y^2+1$ mamy $P(x)=x^2-5x+5$. Dla $a=5$ mamy parę sprzężoną i to samo $V=1$. W (49.11) do wyboru poziomu wystarczą dwa kolejne $m$.
- Przy $c=2$ i $R(y)=(y+3)^2$ mamy $\beta=-1$. Usuwamy jedną kopię. Pozostaje $V=3$. Dla $R(y)=y+3$ wszystkie koszty wynoszą zero. W obu przypadkach $a=5$ jest dopuszczalne.

[Testy](check_alfa_xlix.py) obejmują dokładne porównania baz dla węzłów rzeczywistych, powtórzonych i sprzężonych oraz (49.5) na skończonych miarach. Nie dowodzą granic. Najważniejsze do niezależnego audytu są małe różnice z XLII §7, jednostajność (42.6), pochodne w (49.4), wspólny kierunek w (49.10) i rozdzielenie kroków parzystości w (49.12). Zmieniające się z $r$ węzły lub stopień wymagają odrębnych osłon.
