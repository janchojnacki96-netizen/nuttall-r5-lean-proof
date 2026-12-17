# Alfa XLVII · wspólne oszacowanie przy zmianie skali

17 grudnia 2026 · [Punkty 4–5](STATUS.md) · [Skok](ALFA_XXXVIII.md) · [Ostatnia waga](ALFA_XLI.md) · [Kontrole](check_alfa_xlvii.py)

**Twierdzenie XLVII.1 · projekt dowodu do audytu.** Niech $F$ będzie ustaloną dodatnią sumą skończoną z [XXXIV](ALFA_XXXIV.md), z $J\ge2$ niezerowymi wagami, a $f_k(t)=F(t^k)$. Oznaczmy

$$
P=\pi/2,\qquad k_c=1-1/P,\qquad c_*=1+P(k-1).
$$

Istnieje stałe otoczenie $I$ punktu $k_c$ takie, że jednostajnie po $k\in I$, również dla $k=k(r)$,

$$
\boxed{ m_{f_k}(r)=\max\{X_b(r,k),X_J(r,k)\}+O_F(1). }\tag{47.1}
$$

Tutaj $X_b$ oznacza próg skoku z (38.4), a $X_J$ próg ostatniej wagi z XLI §4, oba przy $p=r$. Dokładne określenie drugiego progu po obu stronach $k_c$ podajemy w §1. W szczególności

$$
\boxed{\frac{k\log r}{2r}\big(m_{f_k}(r)-2r\big)
 =(1+o(1))\max\left\{\frac1{\log\log r},-c_*\right\}.}\tag{47.2}
$$

Jeśli $k=k_c-\alpha/(P\log\log r)$, wyrażenie z lewej pomnożone przez $\log\log r$ dąży do $\max(1,\alpha)$ dla dowolnego ustalonego rzeczywistego $\alpha$. Dotyczy to również $\alpha=1$. W (47.1) konieczne są pełne równania, bo rozwinięcia użyte w (47.2) tracą znacznie więcej niż jedno całkowanie.

Wynik rozwija [wzór A](AUDYT_1_8.md) i korzysta z tych samych argumentów analitycznych co XXXVIII oraz XLI. Nie dopuszcza wzrostu liczby wag ani zlewania się ich parametrów. Pełna theta wymaga odrębnej analizy.

## 1. Dwa równania i wspólny zakres

Ustalmy pierwszy $n\ge1$ z $\beta=[v^n]F(v)\ne0$. Istnieje, bo $F$ jest analityczna, dodatnia i zanika. Liczba $n k_c$ jest niecałkowita. Wybieramy zamknięty przedział $I\subset(0,1/2)$ zawierający $k_c$ we wnętrzu, na którym $\mu=nk$ pozostaje oddalone od liczb całkowitych. Wtedy $\sigma=\operatorname{sgn}(\beta\sin(\pi\mu))$ jest stały.

W całej notatce $m=2q$, $\delta=p/q-1=-s$, $e=e(q)=\varepsilon(q,0)$ jak w (36.1). Wprowadzamy oznaczenia odróżniające oba logarytmy amplitud.

- $H_b(p,q)=\log Z(p,q)$ z (38.4) dla $\mu,\beta$ powyżej. $X_b(p,k)=2q$ przy $H_b=0$ i $s\sim e/\log(1/e)$.
- $H_J(p,q,\theta)=qU_J+\Delta_J L-\tfrac12\log q-\tfrac32\log\varepsilon+\log|\mathcal Z_J|$ z XLI §4 dla $B=B_J=\log(a_J/a_1)>0$. $X_J(p,k)=2q$ przy $H_J(p,q,0)=0$ i $|\delta-c_* e|\le C e^2$ z dostatecznie dużym stałym $C$.

Dla drugiej definicji używamy wyłącznie lokalnych funkcji analitycznych z XVIII i XXV. Dopuszczamy również $\delta>0$ w tym równaniu skalarnym. W środku $\delta=c_*e$ mamy $U_J=O(e^3)$, zaś $\partial_\delta U_J=2Be+O(e^2)$. Przy ustalonym $p$ pochodna $H_J$ po $q$ wynosi $-2Be+O(e^2)$ w całym zakresie $\delta=O(e)$. Koszt pozostałych składników $O(\log q)$ jest $o(qe^3)$. Mamy więc jednoznaczne zero w podanym przedziale, a (41.5) jest jednostajne. Z kolei (38.2)–(38.5) dają jednoznaczność i $X_b'(p,k)=2+o(1)$ po $p$ przy ustalonym $k$. Na całym paśmie (36.1)

$$
\partial_m H_b=-(1+o(1))\log(1/s),\qquad
\partial_p H_b=(2+o(1))\log(1/s)
\tag{47.3}
$$

przy odpowiednio ustalonym $p$ i $m$. Przy progu skoku $\log(1/s)\sim\log\log q$.

Będziemy badać poziomy całkowite $m=\max(X_b(r,k),X_J(r,k))+O(1)$ z dowolnym ustalonym ograniczeniem błędu. Przy $p=r$ mamy wtedy $c_- e/\log(1/e)\le s\le c_+ e$. Przy $p\le r$ wystarczy powiększyć $c_+$ dla rozmiarów poza (34.2). Wszystkie **rzeczywiste** testy mają $m>2p$, nawet gdy pomocniczy próg $X_J$ wypada poniżej $2r$.

**Jednostajność w $k$.** Wskazujemy potrzebne miejsca w dowodach bazowych.

1. W argumentach z XXXIV §§1–2 o ogonie i (34.2) można wziąć ciąg $k\in I$ i przejść do podciągu z granicą wewnątrz $(0,1/2)$. Potęgi i ich pochodne na zwartych otoczeniach dodatniej osi mają wspólne osłony. W XXXIV §1 dla $y\le0$ używamy $|\psi(y)|\le |y|/\min I$, dla $y\ge1$ mamy $\psi(y)\ge c_I y^{\min I}$ przez ten sam podział w $k b_0 s^k$. Na małym dysku błąd w rozwinięciu $\psi$ ma jednolitą osłonę, bo $s^k\to\infty$ jednostajnie i $k\ge\min I$. W osłonach na nieskończoności $1/k\le1/\min I$ pozwala wybrać jeden wykładnik wielomianowy, a na odcinkach z $|\zeta|\le1-c$ mamy $|\zeta|^k\le(1-c)^{\min I}$. Stałe związane z $F$ są ustalone. W przypadku $\theta\to1$ działa argument XXXVIII §4, bo $s/\varepsilon\to0$, $\varepsilon L\to\infty$ i $qs\to\infty$.
2. Przy $\theta\le\theta_c<1$ stosujemy [XLI §§1–3](ALFA_XLI.md) po obu stronach $k_c$. Konstrukcja dla skończonej sumy nie potrzebuje znaku $c_*$ aż do podstawienia w (41.4). W szczególności w (36.7) i (41.2)–(41.3) mamy wspólne $h_0,\xi>0$, ograniczone pochodne $H$ na stosowanych zwartych zbiorach oraz ustalone $B_j$. W (37.5) błąd jest $O_{\log}(q^{-\min I/2})$ dzięki stałemu pierwszemu indeksowi $n$. Na krótkim ujemnym odcinku $L\varepsilon^{2k}=o(L)$ jednostajnie. W osłonach dla $u_*$ wszystkie odwrotności $s$ są wielomianowe w $\log q$. W (38.4) czynnik $|\beta\sin(\pi\mu)|$ ma dolną granicę dodatnią.
3. Dla wcześniejszych wag $2\le j<J$ różnica drugich współczynników w (41.5) jest oddzielona od zera, bo $\partial_B b_{k,B}=\pi k(k-1)/4<0$ na $I$. Przy $m\ge X_J(r,k)-O(1)$ mamy w $p=r,\theta=0$ dla nich $U_j\le-c e^3$. To samo ograniczenie na całym potrzebnym obszarze wynika z $\partial_p(qU_j)=2B_j\varepsilon+O(\varepsilon^2)$ i pochodnej po $\theta$ z XLI §4. Istotnie $\delta/\varepsilon\le c_*(1-\theta)+O(\varepsilon)$, więc nawias w tej pochodnej po podzieleniu przez $\varepsilon$ jest najwyżej $-1-\theta+O(\varepsilon)$. Dla ostatniej wagi w szczególności

$$
H_J(p,q,\theta)\le H_J(r,q,0)-c e(r-p)-c q e^2\theta .
\tag{47.4}
$$

Zatem na badanych poziomach $|z|=\exp H_J\le 2$, gdzie $z=\exp(H_J+i\Theta_J)$, oraz $Z=\exp H_b\le(\log q)^{C'}$ z pewnym stałym $C'$. Przez (47.4) i zniknięcie skoku dla $\theta\ge1/2$ stosujemy ustalenie znaku odniesienia z XLI §4 i XXXVIII §4. Przy $\theta\le1/2$ macierz odniesienia obejmuje tylko pierwszą wagę. Znak ilorazu wyznaczników jest znakiem $T_{p,m}$.

## 2. Trzy okna i jeden iloraz

W tej części nie odrzucamy ani skoku, ani siodeł ostatniej wagi. Oznaczmy $w_+=w_{*,J}$, $w_-=\bar w_+$ oraz $w_0=u_*$ z (38.2) przy $\theta=0$. Indeks 0 w tym paragrafie oznacza środek okna skoku. Niech

$$
h(w)=e^{2g(w)},\quad g(w)=\tfrac14\log\frac{w-A}{w-\bar A},\qquad
t_+=\frac{h(w_+)-h(w_0)}{h(w_+)+h(w_0)}
$$

z gałęzią od nieskończoności. Używamy modelu jądra dla aktualnego $\theta$. Mamy $|h(w_0)|=1$, $|h(w_+)|=O(\varepsilon)$ oraz $t_+^2=1+O(\varepsilon)$. Połóżmy

$$
Q(v)=|1+v|^2-\beta_s^2 |v|^2,\qquad
\beta_s^2=\frac{4d_+d_-}{(d_++d_-)^2},\qquad
d_+=|w_+-A|,\quad d_-=|w_+-\bar A|.
$$

Z XVIII §3 mamy $\beta_s=B\varepsilon(1+O(\varepsilon))$. W tym zapisie istnieje $\alpha>0$ takie, że

$$
\boxed{\frac{\det M}{\det M^\circ}
 =Q(z)+(-1)^p\sigma Z_\theta\,Q(t_+^2z)+O(q^{-\alpha}).}
\tag{47.5}
$$

Tu $Z_\theta\ge0$ ma własności (38.6) z ewentualnie zmniejszonym wykładnikiem błędu.

**Redukcja do trzech punktów.** Bierzemy dwa okna z XVIII §3 i jedno z XXXVIII §3. Przez (41.3), (47.4), (37.6) i osłony poza oknami z XXXVIII ich dopełnienie ma wariację mniejszą niż każda odwrotna potęga $q$. Część skoku z wyższymi potęgami w (37.5) można zachować wewnątrz okna do końca całkowania. Wariacja w oknach jest wielomianowa w $\log q$ przez ograniczenia $Z,|z|$ oraz osłony Gaussa w XVIII i XXXVIII. Odległość od $K$ pozwala zastosować [XXIII (23.3)](ALFA_XXIII.md) również dla pary złożonej z jednego punktu okna rzeczywistego i jednego z siodła. Jądro, jego model i pierwsze pochodne mają osłony wielomianowe w $\log q$.

W rozwinięciu Fredholma dla każdego obsadzonego okna zachowujemy jeden wiersz i od każdego dalszego wiersza w tym oknie odejmujemy pierwszy. Każdy taki wiersz zyskuje czynnik $O_{\log}(q^{-2/5})$ przez średnice okien. W wyrazie rzędu $n$ z $l$ punktami na zewnątrz mamy co najmniej $\max(0,n-l-3)$ takich czynników. Po oszacowaniu wyznacznika przez sumę $n!$ iloczynów i podziale przez $n!$ zostaje najwyżej stała potęga $\log q$ na punkt i $4^n$ wyborów etykiet. Punkty zewnętrzne dają dowolną stałą odwrotną potęgę $q$ na punkt. Suma z powtórzeniem okna lub punktem zewnętrznym to $O_{\log}(q^{-2/5})$ przez szereg geometryczny. W pozostałych wyrazach stopnia do 3 zamrażamy jądro w środkach i podstawiamy $K_*$ z (23.3). Koszt jest $O_{\log}(q^{-1/5})$.

Dostajemy wyznacznik $I+K_*\operatorname{diag}(\mu_+,\mu_-,\mu_0)$ na trzech punktach z masami okien. Z XVIII §3 i XXXVIII §3 iloczyny diagonalne wynoszą odpowiednio $z,\bar z,(-1)^p\sigma Z_\theta$ z błędami $O(q^{-\alpha})$ po zmniejszeniu $\alpha$. Dla okna 0 zastąpienie zmiennej $\kappa_\theta$ jej wartością w środku kosztuje $O_{\log}(q^{-2/5})$. Gdy skok znika, bierzemy $\mu_0=0$.

**Obliczenie mieszanych minorów.** Tożsamość z XVIII §3 daje, z $h_i=h(w_i)$,

$$
K_{*,ij}=\frac{i\sinh(g(w_j)-g(w_i))}{(w_j-w_i)\mathcal D_i\mathcal D_j}
=\frac{-b}{e^{g(w_i)+g(w_j)}(w_i-\bar A)(w_j-\bar A)\mathcal D_i\mathcal D_j}\frac1{h_i+h_j}.
$$

Wystarczy odjąć $h_j^2-h_i^2$ i skrócić $w_j-w_i$. Na przekątnej bierzemy granicę. Po rozwinięciu względem $\mu_0$ wyraz bez $\mu_0$ to $Q(z)$ jak w XVIII. Współczynnik przy $K_{*,00}\mu_0$ ma jądro z dopełnienia Schura

$$
K_{*,ij}-K_{*,i0}K_{*,0j}/K_{*,00}=t_i K_{*,ij}t_j,\qquad
t_i=\frac{h_i-h_0}{h_i+h_0},\quad i,j\in\{+,-\}.
$$

Wynika to z powyższej postaci Cauchy'ego. Ponieważ $h_-=1/\bar h_+$ i $|h_0|=1$, mamy $t_-=-\bar t_+$. Daje to dokładnie $Q(t_+^2 z)$, co kończy dowód (47.5). Użycie dopełnienia dotyczy skalaru $K_{*,00}=-\kappa_\theta(u_*)\ne0$. Nie zakładamy odwracalności zaburzonego bloku dwóch siodeł.

## 3. Z obu stron z błędem ograniczonym

**Osłona obu kwadratów.** Istnieje stała $C_0$ taka, że gdy $m\ge X_J(r,k)+C_0$ w badanym zakresie, dla każdego $p\le r$ w paśmie i $0\le\theta\le1/2$ mamy

$$
Q(z),Q(t_+^2z)\ \ge c e^2 .
\tag{47.6}
$$

Istotnie $|z|\le\exp(-B e C_0/2)$ przez pochodną po $m$ i (47.4), natomiast $|t_+|^2\le1+C e$, $\beta_s\le C e$. Wystarczy wybrać $C_0$ tak, by dla obu argumentów $v$ zachodziło $1-|v|\ge(2C+1)e$. Oba kwadraty są również ograniczone z góry przez stałą.

**Górna granica.** Wybieramy $m=\lceil\max(X_b(r,k),X_J(r,k))+C_1\rceil$ z $C_1\ge C_0+10$. Z (47.3) i monotoniczności po $p$ mamy $Z_\theta=O(e^5)$. Stosujemy (47.5)–(47.6), następnie §1 dla pozostałych zakresów i XXI §1 dla $SR_r$.

**Dolna granica przy przewadze skoku.** Wybierzmy $p_*\in\{r-1,r\}$ z $(-1)^{p_*}\sigma=-1$. Mamy $|X_b(p_*,k)-X_b(r,k)|\le3$ dla dużych $r$. Jeśli $X_b(r,k)\ge X_J(r,k)+C_0+20$, bierzemy $m=\lfloor X_b(p_*,k)-10\rfloor$. Wtedy $m\ge X_J(r,k)+C_0$. Dla $p=p_*,\theta=0$ zachodzi $Z_0\ge e^{-5}$, gdzie $e^{-5}$ oznacza odwrotność piątej potęgi małego parametru $e(q)$. To wynika z (47.3) i (38.6). Ujemny drugi wyraz w (47.5) dominuje przez (47.6).

**Dolna granica w pozostałym przypadku.** Tu $X_b(r,k)\le X_J(r,k)+C_0+20$. Jak w XLI §4 przy $p=r$ wybieramy $y_0\in[\pi/B,2\pi/B]$ trafiające w nieparzystą wielokrotność $\pi$ po przesunięciu fazy o $-2By_0$ od progu $X_J$. Bierzemy całkowite $m$ najbliższe $X_J-2y_0$ i dobieramy $y=qe(q)\theta=y_0+O(e)$ z dokładną fazą przez $\partial_y\Theta_J=-2B+O(e)$. Wtedy

$$
Q(z)/(Be)^2=(m-X_J+2y)^2-1+O(e)\le-3/4+O(e).
$$

Skok przy $\theta=0$ mógłby być znaczny. Tutaj na jego oknie (38.3) daje dodatkowy czynnik $\exp(-q u_*\theta/4)$, bo $u\ge u_*/2$. Mamy $u_*\asymp1/s$, $s=O(e)$ oraz $y$ oddzielone od zera. Czynnik jest najwyżej $\exp(-c/e^2)$ i pochłania wszystkie potęgi $\log q$ z osłony $Z$ i masy. Poza oknem zachowujemy poprzednie osłony. Zatem (47.5) ma ściśle ujemny znak również w tym przypadku. Obie dolne granice przechodzą na minimum przez zlanie węzłów i dziedziczenie znaku po całkowaniu. To dowodzi (47.1).

## 4. Przejście do skali

Z (38.5) i (41.5) dla $p=r$ mamy jednostajnie

$$
\frac{k\log r}{2r}(X_b-2r)=\frac{1+o(1)}{\log\log r},\qquad
\frac{k\log r}{2r}(X_J-2r)=-c_*+O_F(\log\log r/\log r).
$$

Błąd addytywny w drugim wzorze jest mniejszego rzędu niż pierwsza wielkość. Maksimum jest funkcją o stałej Lipschitza 1 w normie maksimum. Otrzymujemy (47.2) bez założenia odstępu między progami.

## 5. Gdzie dokładnie zmienia się większy próg

W modelu skalarnym istnieje dla dużych $r$ dokładnie jeden punkt $k_\times(r)\in I$ z $X_b(r,k_\times)=X_J(r,k_\times)$. Przy $\ell=\log\log r$ mamy

$$
k_\times(r)=k_c-
\frac{1/P}{\ell+\log\ell+1+\log k_c+O_F(\log\ell/\ell)} .
\tag{47.7}
$$

Poniżej tego punktu większy jest $X_J$, powyżej $X_b$. Co więcej, jednostajnie w $I$

$$
|X_b-X_J|\asymp_F \frac r{\log r}\,|k-k_\times(r)|.
\tag{47.8}
$$

W szczególności oba progi różnią się o ograniczoną liczbę całkowań dokładnie na skali $|k-k_\times|=O_F(\log r/r)$ lub mniejszej. Nie oznacza to jednoznacznego miejsca skoku całkowitego minimum.

**Dowód.** Dla $p=r$ niech $q_b=X_b/2$, $s_b=1-r/q_b$ i $e_b=e(q_b,k)$. Przy ustalonych $q,k$ oznaczmy przez $\delta_J(q,k)$ lokalne zero $H_J=0$ w zmiennej $\delta$, z $p=q(1+\delta)$. Jak w §1 mamy $\delta_J/e=c_*+O(e)$ z taką samą osłoną reszty po pochodnej po $k$ przy ustalonym $q$ i po $q\partial_q$. Wynika to przez analityczność po podzieleniu $U_J$ przez $e^2$ przy zmiennej $\delta/e$, niezerową pochodną $2B+O(e)$ i płaskość pozostałych składników po podzieleniu przez $qe^2$. Różniczkowanie równania $a_1 e^L=q/(kL)$ daje przy ustalonym $q$ pochodną $\partial_k e=O(e)$ oraz $q\partial_q e=O(e^2)$ przy ustalonym $k$.

Z (38.2) i (38.4) przy ustalonych $q,p$ i w pobliżu progu skoku mamy $\partial_k H_b=O(qe)$, bo wyraz $2s\log s$ nie zmienia się, pozostała faza jest analityczna po wyłączeniu tego wyrazu, a pochodna logarytmu prefaktora kosztuje $O(\log q)$ przez ustalony indeks $n$. Z (47.3) wynika $q_b'/q_b=O(e_b/\ell)$, więc $s_b'=O(e_b/\ell)$ i $e_b'=O(e_b)$. Stąd

$$
G(k)=\frac{s_b+\delta_J(q_b,k)}{e_b}
 =c_*+O(1/\ell),\qquad G'(k)=P+O(1/\ell).
$$

Funkcja zmienia znak na końcach $I$, więc ma dokładnie jedno zero. Przy $q_b$ znak $H_J$ jest przeciwny do znaku $G$ przez rośnięcie po $\delta$. Ponadto $|H_J(r,q_b,0)|\asymp q_b e_b^2|G|$. Stosując pochodną po $q$ przy ustalonym $p$ z §1, dostajemy (47.8) oraz podaną kolejność.

W punkcie zerowym $k=k_c+O(1/\ell)$ oraz $P(k_c-k)=s_b/e_b+O(e_b)$. Z [XXXVIII §2](ALFA_XXXVIII.md) mamy $e_b/s_b=T+\log T+1+O(\log T/T)$ przy $T=\log(1/e_b)=\ell+\log k_c+O(1/\ell)$. Błąd $O(e_b)$ przed odwróceniem daje $O(e_b\ell^2)$ w mianowniku. To dowodzi (47.7).

**Do niezależnej kontroli.** Szczególnie istotne są jednostajność (34.2) i (41.2) przy zmiennym $k$, ten sam wybór pierwszej wagi w obu normalizacjach, osłona (23.3) dla par mieszanych oraz zanik skoku po przesunięciu fazy. [Test](check_alfa_xlvii.py) porównuje bezpośredni wyznacznik z formułą po dopełnieniu Schura. Testuje też model przejścia skali. Nie kontroluje analitycznych błędów konturowych.
