# Alfa XXI · znak zewnętrzny, H2–H3 i całkowite minimum

16 grudnia 2026 · [G07](STATUS.md) · [XVIII](ALFA_XVIII.md) · [XIX](ALFA_XIX.md) · [XX](ALFA_XX.md) · [Testy](check_alfa_xix_xxii.py)

**Twierdzenie XXI.1. Wersja dowodu do audytu.** Niech $k=3/2,5/2,\ldots$ będzie ustalone, $f(t)=\Phi(t^k)$ z pełną sumą theta z XVIII, a $m_f(r)$ oznacza minimum dla słabego warunku $SR_r$ z [G00](README.md#g00). Przy $B=\log4$, $Y=\pi/B$, $X=2q_0(r)$ i $e=e(q_0(r))$ z XVIII §1 istnieje stała $C_k>0$ taka, że dla wszystkich dostatecznie dużych całkowitych $r$

$$
\boxed{X+1-2Y-C_k e < m_f(r) \le \lceil X+1+C_k e\rceil.} \tag{21.1}
$$

W szczególności $m_f(r)/r\to2$ i

$$
2r-m_f(r)=\frac{2+\pi(k-1)}{k}\frac{r}{\log r}
 +O_k\left(\frac{r\log\log r}{\log^2 r}\right). \tag{21.2}
$$

Otrzymujemy również test lokalny H2 i dodatniość brzegową H3 z Alfy XVII. Dokładność $O(1)$ w (21.1) odnosi się do **niejawnego** $X$. Zastąpienie go rozwinięciem z jednym wyrazem poprawki daje większy błąd z (21.2). Dowód opiera się na XVIII–XX, w szczególności na lemacie macierzowym XX.2. Nie ma jeszcze niezależnej weryfikacji tego ciągu dowodów, efektywnego progu $r_0(k)$ ani formalizacji Lean. Nie przenosimy wyniku na $k=1$ czy na samą parę składników.

## 1. Które znaki trzeba ustalić

Standardowe przejścia podajemy dla jasności kwantyfikatorów. Ścisłe znaki $T_{p,m}(t)>0$ dla wszystkich $p\le r$, $t\ge0$ wystarczają do $SR_r$. Dla ustalonego $x$ stosujemy kryterium wrońskianowe do funkcji $g_m^{(i)}(x+y)$ zmiennej $y$, $0\le i<p$. Każdy ich początkowy wrońskian ma znak $(-1)^{j(j-1)/2}$ przez założenie. Dla dowolnych uporządkowanych $y_i$ wyznaczniki wartości mają te same znaki. Wynika to przez wielokrotne dzielenie przez pierwszą funkcję, różniczkowanie i twierdzenie Rolle'a jak w XVIII §2, a znak wyznacza zlanie węzłów. Teraz są to początkowe wrońskiany funkcji $g_m(x+y_i)$ zmiennej $x$. Drugie zastosowanie daje żądane znaki. Odwrotnie $T_{p,m}(t)<0$ wyklucza $SR_r$ przez zlanie obu list węzłów i podzielenie przez dodatnie wyznaczniki Vandermonde'a z czynnikami silniowymi. Całkowanie zachowuje $SR_r$ przez kompozycję z $\mathbf1_{v\ge x}$ z G00. Rozwinięcia po permutacjach są bezwzględnie całkowalne przez skończoność wszystkich momentów. Stąd jeden ujemny punkt na poziomie $m$ daje $m_f(r)\ge m+1$.

Ustalmy $m=X(r)+O(\log^2 r)$ całkowite, $q=m/2$, $\lambda=p/q$, $\delta=\lambda-1$. Bierzemy $t=\theta(L/4)^{1/k}$, $\pi e^L=q\varepsilon$, $\varepsilon^{-1}=kL(1-\theta)$. Parametr $\theta\in[0,1)$ przebiega całą półoś $t$ ściśle rosnąco przez równanie na $L$. Niech $\theta_0<1$ będzie tak bliskie jedności, by $c_*(1-\theta_0)<1/4$. Pokażemy

$$
T_{p,m}(t)>0\quad
\begin{cases}
1\le p\le q &\text{dla każdego }t\ge0,\\
q<p\le r &\text{dla }\theta\ge\theta_0 .
\end{cases} \tag{21.3}
$$

Z XVIII §2 wystarczy wykluczyć zera przy $\lambda\ge2\eta>0$ i $\pi e^{4t^k}<C_0r$, bo daleki ogon ma już znak dodatni, a test jest ciągły. W tym obszarze

$$
c/\log q\le\varepsilon\le E,\qquad L=\log q+O(\log\log q),\qquad
\delta\le r/q-1=\frac{c_*}{k\log q}+O(\log\log q/\log^2 q).
$$

Górna granica $\varepsilon$ wynika z końca XVIII §2. Dolna i osłona $L$ wynikają z $\varepsilon\ge1/(kL)$ i równania wykładniczego. Gdyby zera występowały dla dowolnie dużych rzędów, wybieramy ciąg i podciąg z granicami $\lambda,\theta,\varepsilon$, a także $\delta/\varepsilon$ w rozszerzonej prostej. Wystarczy wykluczyć każdy taki podciąg.

Przy $\theta_\infty<1$ i $|\delta|=O(\varepsilon)$ stosujemy XIX–XX z $\theta_c$ większym od granicy i mniejszym od 1. W pierwszej części (21.3) mamy $\delta\le0$, w drugiej $\delta/\varepsilon\le c_*(1-\theta_0)+o(1)<1/3$. Stąd w obu z XVIII §1

$$
U=2B\varepsilon(\delta-\varepsilon-\pi d\varepsilon/2)+O(\varepsilon^3)
\le-c\varepsilon^2 .
$$

Zatem $|Z|=o(1)$, a przez (20.1) iloraz wynosi $1+o(1)$ i macierz jest nieosobliwa. Na tym etapie wystarczy niezerowość mianownika.

Pozostają dwa przypadki. W pierwszym $\theta_\infty<1$ i $-\delta/\varepsilon\to\infty$. W drugim $\theta\to1$ oraz $\delta_+=o(\varepsilon)$, gdyż $\varepsilon\log q\to\infty$. Dopuszczamy w nim dodatnią granicę $\varepsilon$ i dowolne ujemne $\delta$ zgodne z dolną granicą $\lambda$. W obu użyjemy **jednej pełnej transformaty**. W §§2–4 odtwarzamy w potrzebnym zakresie argument z IX, saddle.tex.

## 2. Łuk z końcami po prawej stronie osi urojonej

Na stałych zbiorach oddzielonych od zera i ujemnej półosi mamy w normie analitycznej

$$
V_1=V[0]=V^{(0)}+O(\varepsilon/L),\qquad
V^{(0)}=2\log w-w-\varepsilon w(\log w-1),
$$

bo $H(z)=z+O(1/L)$ i $z_0=\log w+O(1/L)$. Na tym etapie indeks zero oznacza pierwsze siodło w zmiennej $z$. Dla $V^{(0)}$ równania $J_0=0$, $J_1=2\lambda$ z XVIII §1 dają

$$
h_0=\frac{\lambda R}{2+\varepsilon R},\quad u_0=R-h_0,\quad
2/R=1+\varepsilon\log u_0,\quad
a_0=R-2h_0,\quad b_0=\sqrt{R^2-a_0^2}.
$$

Lewa strona równania dla $R$ maleje, prawa jest niemalejąca, bo $du_0/dR=1-2\lambda/(2+\varepsilon R)^2>0$ dla dużych $q$. Istnieje jeden dodatni pierwiastek. Przez zwartość $\varepsilon\in[0,E]$, $\lambda$ oddzielonego od zera z granicą do 1, wszystkie $R,h_0,u_0,b_0$ są ograniczone z góry i oddzielone od zera. W szczególności

$$
a_0=\frac{R(\varepsilon R-2\delta)}{2+\varepsilon R}\asymp\varepsilon+|\delta|>0.
$$

Dla dokładnych końców $a\pm ib$ zmiana wynosi $O(\varepsilon/L)$. Uzasadniamy to wraz z geometrią. Dla granicznych parametrów i $V^{(0)}$ wzór (19.2) jest dokładny. Gdy $a_0\ge0$, na prawo od pionowego cięcia w górze $T$ leży w pierwszej ćwiartce, a $M$ w czwartej. Na cięciu przy $0<y<b_0$ mamy $-\Im M>0$, więc część rzeczywista fazy na prawym brzegu rośnie z wysokością do zera. W prawo rośnie do nieskończoności, gdyż $\Re(TM)>0$ i już składnik $2T/(Rw)$ ma dodatnią granicę w tym kierunku. W przypadku $a_0=0$ granica ma $\varepsilon=0,\lambda=1$ i obowiązuje XIX §2. Otrzymujemy jednoznaczny wykres na prawo od cięcia. W górnym końcu nachylenie w kierunku malejącej wysokości to $\tan(-2\arg M(A)/3)>0$, z rozwinięcia $\varphi'=TM$ i wyboru gałęzi poziomicy od prawego dołu.

Na stałym obwodzie tego łuku kolumny jakobianu $(J_0,J_1)$ po końcach to $J_{\rm in}(A)(1,A)^{\mathsf T}/2$ i sprzężenie. Wynika to przez różniczkowanie $1/T$ i użycie $J_0=0$. Są niezależne, bo $b>0$ i $-J_{\rm in}(A)=M(A)\ne0$ dla danych granicznych przez (19.2). Twierdzenie o funkcji uwikłanej daje deklarowaną zmianę końców i czynnika $M$ w ustalonych kartach. Na pozostałych stałych odcinkach wyjść tę samą osłonę dostajemy z $TM=2G'-V_1'$ poza końcami. Wykres utrzymuje się przez dodatnią pochodną poziomą na środkowej części i regularność kart końcowych jak w XIX §2. Ma $x_K(y)\ge a$, a w pierwszym z dwóch pozostałych przypadków $a/\varepsilon\to\infty$.

Prowadzimy teraz wyjścia pionowo od $a\pm ib$ do wysokości $\pm V$. Na górnym wyjściu $T=i\sqrt{v^2-b^2}$ oraz $\Re M(a+iv)\ge c_V a$ przez pierwszy składnik (19.2), nieujemność drugiego i błąd $O_V(\varepsilon/L)$. Zatem

$$
a\asymp\varepsilon+|\delta|,\qquad
\Re\varphi(a+iv)\le-c_V a(v-b)^{3/2}\quad(b\le v\le V).
$$

Kąt pionu w karcie końca wynosi $2\arg M(A)/3$ i ma zapas co najmniej $c_V a$ do granicy $\pi/3$ w module. Są to dane XX.2 z $\chi=c_V a$. Nie potrzebujemy oszacowań jednostajnych przy $\lambda\to0$, bo ten zakres obejmuje XVIII §2.

## 3. Jedna waga na skończonej drodze

Stosujemy $\mathcal L$ z XIX §1 dla $h_F$ z $J=\lfloor q\varepsilon\rfloor$. Przy $\theta_\infty<1$ początek to $s_0=0$, przy $\theta\to1$ bierzemy $s_0=-M_0$ z dużą ustaloną stałą wybraną **po** wysokości $V$. W tym drugim przypadku $\zeta(s_0)>1/2$ od pewnego miejsca. W obu przypadkach $J-2q\delta\ge c q\varepsilon$. Przedłużenie zgadza się z funkcją na $x\ge0$ i zachowuje potrzebne pochodne w zerze, więc odwrócenie z XVIII §6 pozostaje dokładne. Pion deformujemy na łuk i pionowe wyjścia z §2 z dalszymi pionami ponad wysokością $V$.

Na skończonej drodze i w jej otoczeniu o grubości $c_V a$, przy $u=\Re w\ge a/2$, $|w|\ge c>0$, wykażemy

$$
\sqrt{q/(2\pi\varepsilon)}w^{-m}\mathcal L(h_F;s_0,J)
=e^{-qV_1(w)}\left(\mathfrak f_1(w)+O_{\log}(q^{-1/5})\right). \tag{21.4}
$$

Rozważmy górną połowę. Niech $\sigma+i\psi=z_0(w)$, wtedy $0\le\psi\le\arg w$ i $\cos\psi\ge c_V a$ z równania siodła. Idziemy poziomo w $z=s+i\psi$, zaczynając przy $s=-\xi L$ z małym ustalonym $\xi$ w pierwszym przypadku i $s=-M_0/(2\varepsilon)$ w drugim. Odpowiednia część rzeczywista początku w $x$ leży w $[c,1-c]$ w pierwszym przypadku. W drugim wynosi $1-M_0/2+o(1)$ przez $1/(\varepsilon L)=o(1)$. Wybieramy $M_0$ tak, by zaczynać przy $s\le\sigma-1$ i by $M_0 a/8$ przewyższało $\varepsilon(1+\sup|\Re F_0|)$ na całym zwartym zakresie. Do początku dochodzimy po osi rzeczywistej i pionowo w $x$. Na pionie $\Im z$ rośnie do $\psi$ przez dodatnią część rzeczywistą pochodnej. W pasie deformacji obowiązuje (19.5) ze stratą potęgi $q$ z racji $q\varepsilon e^{\Re z}\ge c>0$ i $\cos(\Im z)\ge c_V a$. Na dojściu $\Re(wx)\le u\Re x$ i względem $\Re(w+\varepsilon F_0)$ mamy spadek $c_V a$ przez $a/\varepsilon\to\infty$ lub wybór $M_0$.

Na dysku $|x-s_0|\le c_0\varepsilon$ z małym $c_0$ mamy $|h_F|\le q^C$. Wynika to z $|\partial_x z|=|\zeta|^{k-1}/\varepsilon$ i parzystości w pobliżu $\zeta=0$ jak w XIX. Stała $c_0$ może być wybrana niezależnie od ustalonego $M_0$ dla dużych $q$. Z Cauchy'ego $|h_F^{(j)}(s_0)|\le q^C j!/(c_0\varepsilon)^j$. Koszt sumy brzegowej jest najwyżej $q^{C'}\exp(qu s_0+C''q\varepsilon)$ z $C''$ zależnym od $c_0$ i dolnej granicy $|w|$. Pochłaniamy go przez $a/\varepsilon\to\infty$ lub zwiększając $M_0$.

Na poziomej drodze rozważamy $W(s)=\Re(wH(s+i\psi))-e^s\cos\psi$. Wzór na $R_w$ z XIX §5 z $1+s/L\ge c$ daje jedyne maksimum w $\sigma$. Dla $\arg w\le\pi/4$ mamy $|R'_w/R_w|=O(1/L)$, dla pozostałych argumentów oba czynniki w $R_w$ maleją i są dodatnie. Ponieważ $R_w(\sigma)=e^\sigma\cos\psi\ge c_V a$, przez całkowanie $W'=R_w-e^s\cos\psi$ mamy

$$
W(\sigma)-W(s)\ge c_V a\min((s-\sigma)^2,1).
$$

W szczególności dla $|s-\sigma|\le1$ składniki od drugiego mają dodatkową stratę $3e^s\cos\psi\ge c'_V a$ z (19.5) dla sumy od 2, udowodnionej identycznie. Dla $s>L$ dominuje $e^s\cos\psi$. Poza $|s-\sigma|\le q^{-2/5}$ spadek w wykładniku to co najmniej $c_V q^{1/5}\varepsilon a$. W tym małym oknie pierwszego składnika stosujemy Gaussa. Błąd wykładnika jest $O(q^{-1/5}\varepsilon)$, a przejście od całki modułu do modułu całki kosztuje $O_V(a^{-1/2})$, ponieważ krzywizna zespolona ma moduł oddzielony od zera i część rzeczywistą co najmniej $c_Va$ po zmianie znaku. Z $dx=\varepsilon H'(z)\,dz$ wynika (21.4). Odbicie daje dolną połowę. Tym samym XX.2 daje odwracalność macierzy na części skończonej i osłonę jądra na przedłużeniach obu pionów.

## 4. Przywrócenie pionów i znak odniesienia

Dla $w=a+iv$ przy dużym $v$ mamy ze stałą niezależną od późniejszego $V,M_0$

$$
D(w)\le 2\delta\log v+C(\varepsilon+|\delta|).
$$

Gdy $\varepsilon+|\delta|$ jest oddzielone od zera, wystarcza ograniczoność części regularnej $G-\lambda\log w$ i $\Re\ell$. Gdy dąży do zera, porównujemy z punktem bazowym jak w (19.7), z kosztem $O(\varepsilon+|\delta|)$ w parametrach i w przesunięciu poziomym.

Stosujemy wykres z XIX §6 od $X=s_0$, poprzedzony pionem do wysokości $\varepsilon\eta_1$. Przy $\varepsilon\le E$ wybieramy $\eta_1$ małe w zależności od $E,k,c_0$. Dla $X\le0$ w drugim przypadku $\zeta(X)$ jest między $1/2$ i 1 dla dużego $q$. Na całej drodze i pod nią $|\Im z|\le\pi/4$, $|\Re z-z(X)|\le1$ z tym samym zastrzeżeniem o parzystości przy zerze. Rachunek (19.6) z $J$ z §3 daje dla górnych wyrazów i reszty pionu, przed normalizacją, odpowiednio

$$
q^C e^{qa s_0-q\varepsilon v\eta_1},\qquad
q^C e^{qa s_0}(C'/v)^{J+1}.
$$

Wykres kosztuje co najwyżej $q^{C'}(1+|s_0|)\exp(C_4qa-c_4q\varepsilon\sqrt v)$. Dla $X\le2$ wystarczy $aX\le2a$. Dla $X\ge2$ mamy $z(X)\ge(X-1)/\varepsilon$. Poza stałym przedziałem część $\varepsilon e^{z(X)}$ pochłania $aX$ jednostajnie przy $\varepsilon\le E$ i ograniczonym $a$, bo $\inf_{0<e'\le E} e'\exp((X-1)/e')=E\exp((X-1)/E)$ dla $X>1+E$. Na stałym przedziale wystarcza $C_4a$. Dalej stosujemy nierówność między średnimi i pozostawiamy całkowalną część jak w XIX §6.

Po dodaniu $D$ w logarytmie na jednostkę $q$ otrzymujemy majorantę $v^{-c q\varepsilon}$ dla wszystkich trzech wkładów. Gdy $|\delta|/\varepsilon$ jest ograniczone, używamy $\delta_+=o(\varepsilon)$, zapasu $J-2q\delta$ i $\sqrt v/\log v\to\infty$. Gdy $-\delta/\varepsilon\to\infty$, człon $2\delta\log v$ pochłania koszt $O(|\delta|)$, w tym $O(a)$. W obu przypadkach wysokość $V$ wybieramy przed $M_0$. Mnożnik $1+|s_0|$ jest potem stały. Sprzężenie daje drugi pion.

Wariacja obu miar po normalizacji jest zatem mniejsza od dowolnej potęgi $1/q$. Szereg aktualizacji z XX §4 i osłona $O_{\log}(1)$ jądra na obu pionach dają iloraz $1+o(1)$ przez nierówność Hadamarda i zbieżność $\sum_{n\ge1} n^{n/2}/n!$. Wykluczyliśmy ostatni podciąg zer. To kończy dowód (21.3).

Dla $q<p\le r$ wracamy do $0\le\theta\le\theta_0$. Mamy $|\delta|\le C\varepsilon$ w całym przedziale. W $\theta_0$ zachodzi (21.3) i (20.1) z ilorazem $1+o(1)$, więc **podpisany** wyznacznik odniesienia jest dodatni. Z XX §§3–4 wynika, że jest ciągły i niezerowy aż do $\theta=0$. Odwracalność z XX.2 dla pierwszej wagi nie zależy od amplitudy drugiej. Dobieramy te same stałe na całym przedziale dla ustalonych $p,q$. Zatem gdy stosujemy (20.1), znak rzeczywistego testu jest znakiem jego prawej strony wraz z błędem. Nie trzeba prowadzić dodatniości licznika przez obszar dwóch siodeł.

## 5. H2 i H3

Dla $q<p\le r$, $m=X(r)+a_0$, $|a_0|=O(\log^2 r)$, stosujemy (2) z XVIII §4, które dotyczy wyłącznie modelu. Mamy

$$
\mathcal H(q,p,\theta)\le -Be a_0+O(e^2|a_0|)-c e(r-p)-cqe^2\theta .
$$

Dla $a_0$ ograniczonego $|Z|\le2$, zatem (20.1) działa wszędzie w tym obszarze. Test niedodatni wymusza $|1+Z|=O(e)$, więc $l=r-p=O(1)$, $y=q e(q)\theta=O(1)$ i $\Theta-\omega=O(e)$ dla pewnej $\omega\in\pi+2\pi\mathbb Z$. Z (21.3) nie ma innych miejsc porażki. Na zbiorach ograniczonych $a_0,l,y$, pisząc $\Theta_0=\Theta(q_0,r,0)$, mamy z XVIII §4

$$
\Theta=\Theta_0-2By+O(e),\qquad
\partial_y\Theta=-2B+O(e),\qquad
\Theta(q,p,0)=\Theta_0-Bea_0+O(e^2).
$$

Przy wspólnym $t$ dla dwóch ograniczonych przesunięć poziomu i $y=O(e)$ zmiana $y$ jest $O(e/q)=o(e^2)$. Istotnie przy ustalonym $t$ mamy $q\,dL/dq=(1+1/L+\theta/(kL(1-\theta)))^{-1}$ z równania na $L$, więc logarytmiczna pochodna $qe(q)/(L/4)^{1/k}$ po $q$ jest $O(1/q)$. W zerze oba czasy są zerowe.

Dla ograniczonego $\nu=(\Theta-\omega)/(Be)$ otrzymujemy w obu kierunkach znakowych

$$
\frac{\det M_F}{(Be)^2\det M^\circ}
=(a_0+2l+2y)^2+\nu^2-1+O(e). \tag{21.5}
$$

To H2 z XVII, łącznie z lokalizacją. Nie różniczkujemy reszty rzeczywistego wyznacznika.

Dla H3 bierzemy $p=r$, $\theta=0$, $D_p=X(p)-m>0$. Przy ustalonym $0<\sigma<1/2$ i

$$
1+C e\le D_p\le(1-2\sigma)\frac{\log p}{Be}
$$

mamy $\mathcal H=BeD_p(1+O(e))\le(1-\sigma)\log q$, zatem (20.1) działa i po podzieleniu przez $|Z|^2$ daje dolną granicę

$$
(1-e^{-\mathcal H})^2-\beta^2-o(e^3).
$$

Tutaj $\beta=Be+O(e^2)$ jednostajnie, bo $\varepsilon=e(q)=e+o(e^2)$ przy tych przesunięciach. Aby dobrać $C$, ustalmy najpierw $C_1,C_2$ takie, że $\mathcal H\ge BeD_p(1-C_1e)$ i $\beta\le Be+C_2e^2$ na całym zakresie od $D_p=0$. Wtedy

$$
1-e^{-\mathcal H}\ge Be+\big(B(C-C_1)-B^2/2\big)e^2+O_C(e^3).
$$

Wystarczy $B(C-C_1)-B^2/2>C_2+1$. Różnica kwadratów przewyższa wtedy stałą dodatnią razy $e^3$. Znak testu w zerze jest dodatni, a przez ciągłość również w prawym otoczeniu zera. W szczególności obejmuje to **H3 z $K=2$** i $D_p\le(2Y+0.01)/e$ dla dużych $p$. Nie twierdzimy, że na takich niższych poziomach zachodzi dodatniość na całej półosi.

## 6. Jedno strojenie fazy i zaokrąglenie

**Góra.** Weźmy $m=\lceil X+1+C_3 e\rceil$. Przy ewentualnej porażce (21.5) wymaga $(a_0+2l+2y)^2\le1+C_4e$. Stałą $C_4$ można ustalić najpierw dla $1\le a_0\le3$ i wynikających z lokalizacji wspólnych ograniczeń $l,y,\nu$. Wybór $2C_3>C_4$ daje sprzeczność, bo $l,y\ge0$. Przez §1 ten poziom wystarcza.

**Dół.** Użyjemy wyłącznie $p=r$. Dla każdego $r$ niech $y_0$ będzie jedyną liczbą z $[M e,Y+M e)$ taką, że $\Theta_0-2By_0=\omega$ jest nieparzystą wielokrotnością $\pi$. Najpierw ustalamy stałe dla $|a_0|\le8$, $0\le y\le Y+1$. Przez osłony fazy w §5 istnieje $C_5$ takie, że dla każdego całkowitego $m$ w tym zakresie faza trafia dokładnie w $\omega$ przy $|y-y_0|\le C_5e$, o ile ten przedział mieści się w $[0,Y+1]$. Wystarczy wziąć $C_5$ większe od stałej błędu fazy podzielonej przez $B$ i użyć $\partial_y\Theta<-B$. Ustalamy $M>C_5$ i zwiększamy próg na $r$.

Teraz wybieramy poziom całkowity

$$
m=\lfloor X-2y_0+1-C_6 e\rfloor .
$$

Dla ustalonego $C_6$ i dużych $r$ mamy $|a_0|\le8$. W punkcie dostrojenia, z $\nu=l=0$,

$$
-(C_6+2C_5)e < a_0+2y\le 1-(C_6-2C_5)e .
$$

Niech $C_7 e$ ogranicza moduł reszty w (21.5) na wcześniej ustalonym zbiorze. Wybieramy $2(C_6-2C_5)>C_7+1$. Oba końce powyższego przedziału po podniesieniu do kwadratu są mniejsze od $1-C_7e$ przy dostatecznie dużym $r$. Dostajemy $T_{r,m}(t)<0$ przy $t>0$. Stąd

$$
m_f(r)\ge m+1>X-2y_0+1-C_6 e>X+1-2Y-(C_6+2M)e .
$$

To dowodzi (21.1). Wstawienie rozwinięcia $X$ z XVIII §1 daje (21.2).

**Dodatkowy wniosek.** Niech $y_*\in[0,Y)$ oznacza pierwsze trafienie fazy liniowej $\Theta_0-2By$ w nieparzystą wielokrotność $\pi$. Jeżeli $y_*$ i $Y-y_*$ przekraczają dostatecznie dużą stałą razy $e$, to

$$
\lfloor X-2y_*+1-C'e\rfloor+1
\ \le m_f(r)\le\
\lceil X-2y_*+1+C'e\rceil . \tag{21.6}
$$

Dół wynika z wyboru $y_0=y_*$. Na poziomie z prawej strony każda porażka wymaga $y=y_*+jY+O(e)$ przez lokalizację i osłonę fazy z §5. Tu $j\ge0$, bo wykluczyliśmy poprzednie trafienie tuż pod zerem. Stąd $a_0+2l+2y\ge1+(C'-C'')e$, co dla dużego $C'$ przeczy (21.5). Stałe ponownie ustalamy na $|a_0|\le8$ przed wyborem $C'$. Zatem poza tymi dwoma obszarami brzegowymi oraz odległością $\le C'e$ liczby $X-2y_*+1$ od całkowitych obie strony dają dokładnie ten sam sufit. To stwierdzenie punktowe, bez założenia o losowości faz.

## 7. Zakres weryfikacji

- XVIII §§1–2 dają dane modelu oraz dwa niezależne obszary ścisłych znaków. XIX daje rozkład pełnej macierzy z kontrolą reszty. XX.2 jest użyty dwukrotnie, dla pierwszej wagi pomocniczej w XX oraz dla pełnej wagi w §§2–4 powyżej.
- H3 służy analizie błędu po zastąpieniu minimum testem przy zerze. Dowód (21.1) używa wyłącznie H1–H2 i przejść z §1. Rozkład tego błędu z XVII ma dodatkowe kroki arytmetyczne, które dla rozkładu samej różnicy sprawdzamy w [XXII](ALFA_XXII.md).
- Najbardziej wrażliwe punkty do niezależnego audytu to (19.4) przy $a<0$, osłona obu poziomych odcinków w XIX §6, orientacje i usuwalność w XX §3 oraz wspólny wybór stałych dla $\theta\to1$ w XXI §§2–4. Testy skończone nie rozstrzygają żadnego twierdzenia o wszystkich dużych rzędach.
