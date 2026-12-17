# Alfa LXI · dolna granica dla szeregu z odseparowanym składnikiem

17 grudnia 2026 · [Punkt 2](STATUS.md#kolejnosc) · [Jedyność](ALFA_LX.md) · [Luki w szeregu](ALFA_LXII.md) · [Kontrole](check_alfa_lx_lxii.py)

**Projekt dowodu do audytu.** Przyjmujemy [XXXV §1](ALFA_XXXV.md) bez (35.2), $0<k<1/2$ ustalone. Badamy

$$
f(t)=e^{ct^k}\sum_{j\ge1}P_j(e^{b_0 t^k})\exp(-a_j e^{b_0 t^k}),\quad
u_j=\log(a_j/a_1),\qquad
E_r=\frac{k\log r}{2r}\big(m_f(r)-2r\big).
$$

Pomijamy zerowe wielomiany. Liczba wag do progu i współczynniki mają osłony wielomianowe z XXXV, $\deg P_j\le n$ i $f>0$ na półosi. Nie wymagamy jednakowych znaków współczynników dalszych wag. Niech $\|P_j\|$ oznacza maksimum modułów współczynników.

**Wystarczający warunek.** Nazwijmy indeks dopuszczalnym, gdy dla pewnej wspólnej stałej $M>0$ i $\sigma_k$ z (60.3) zachodzi

$$
\|P_j\|\ge e^{-M(1+u_j)},\qquad
\min_{i\ne j}|u_i-u_j|\ge \exp\left(-\frac{u_j}{2\sigma_k}-o(u_j)\right).
\tag{61.1}
$$

Drugą nierówność rozumiemy wzdłuż rozważanego zbioru indeksów, z jedną resztą $o(u_j)$. Porównanie jest ze wszystkimi pozostałymi wagami. Jeżeli dopuszczalne indeksy $j_s$ tworzą rosnący ciąg nieskończony, to

$$
\limsup E_r=\mathcal C(k).
\qquad
\text{Jeśli dodatkowo }\ u_{j_{s+1}}/u_{j_s}\to1,\qquad
\lim E_r=\mathcal C(k).
\tag{61.2}
$$

Górna granica pochodzi z [XLIV](ALFA_XLIV.md). Dolna wykorzystuje XX.2, XXIII, XXXVI i argument LII–LIV z poniższymi zmianami.

## 1. Audyt deformacji i amplituda pojedynczej wagi

Zachowujemy dokładną normalizację (36.1), w szczególności $a_1e^L=q\varepsilon$ i $\nu=c/b_0+n_1$, $n_1=\deg P_1$. W (52.4) zamiast $2\log j$ wstawiamy $u_j$. Dla zmiennej $u=z+u_j$ mamy zamiast (52.5)
$$
h_j(x)=B_j(u)e^{-q\varepsilon e^u},\qquad
B_j(u)=\frac{e^{(c/b_0)(u-u_j)}}{c_1 e^{n_1L}}P_j(e^{L+u-u_j}).
\tag{61.3}
$$
Na rozważanym środkowym przedziale $U$ z LIII oraz przy $u_j=O(L)$ ten czynnik i ustalona liczba pochodnych mają osłony $q^A$ ze stałym $A$. Przy większych $u_j$ na wysokości $P-\delta$ wystarczają wielomianowe osłony w $q,a_j$.

Sprawdźmy kolejność przejść w [LIII](ALFA_LIII.md).

1. Na przesuniętym pionie i na odcinku $0\le x\le X_c$ mamy całkowalność dla każdego momentu z $2p-2-m<-2$. Po przesunięciu środkowej części do $\Im z=P-\delta$ wartości $\Re e^{L+z}$ są co najmniej 1, więc (35.3) daje bezwzględną zbieżność szeregu także pod całką w $w$. Na wszystkich późniejszych pionowych łącznikach w $z$ mamy $\Im x\gtrsim\varepsilon$. Zmiany powyżej $P$ dotyczą skończenie wielu składników, osobno dla każdego ustalonego $q$. Na niezmienionym ogonie pozostaje zanik co najmniej $\exp(-c a_j e^{L+\Re z})$. Po wyjęciu połowy tego zaniku sumujemy z użyciem XXXV.
2. Przy ustalonym $x$ zmieniamy drogę w $w$ w dokładnym integrale z czynnikiem $w^{i+j-m}e^{qwx}$. Obie drogi mają wspólny początek na osi dodatniej, a przejście na lewo odbywa się powyżej końca $K$. Zamknięcie na wysokości $V$ kosztuje dla ustalonego $q$ co najwyżej $C_q V^{2p-2-m}e^{-q V\Im x}$ na odcinku ograniczonej długości. Dopiero po zmianie drogi mnożymy i dzielimy przez normalizację z $G$. Całka dla każdego $x$ ma ten sam wynik, więc nie ma pochodnej po $x$ od ruchomego konturu.
3. Dla centralnej części $A_0''=-ic$, $c>0$. Na łącznikach z LIII §3 pochodna pozioma ma znak przesunięcia pionowego, bo $\Re[-ic(\xi\pm ih)]=\pm ch$. Na obu łącznikach największa wartość jest więc przy pionie. Na wysokościach $l'$ poniżej $l_U$ mamy $U-X_{l'}<0$, powyżej $U-X_{l'}>0$. Stąd wybór $+H$ poniżej oraz $-H$ powyżej w (44.5) daje ścisły spadek po obu stronach. W (44.4) wystarcza $1+S>P(1-k)(1-\theta)$ z zapasem. W otoczeniu maksimum jest to konsekwencja LX i ciągłości. (44.3) jest używane przy $X_c$ oraz poza środkowym przedziałem.
4. W (53.2) z $y=P\pm\delta$ ubytek jest ścisły poza odcinkiem siodłowym przez $e^{t_0}\sin\delta>\delta$ i $\sin\delta<\delta$. Na łącznikach z $y>P$ dodatni koszt jest $O(\delta)$, bo wtedy $t$ jest ograniczone z góry. Dla indeksów z $X_j$ poza większym przedziałem $I_1$ mamy $\Re u\le-cL$ albo $\Re u\ge cL$. W pierwszym przypadku podniesienie do $P+\delta$ pochłania ewentualny dodatni koszt $e^{\Re u}\sin\delta$. W drugim pozostajemy przy $P-\delta$.

W konsekwencji dla $X_i\in I_0$ wystarczy ogólna osłona $q^A e^{q\Re F_{*,i}}$ na wariację. Reszta poza tymi parami ma koszt $O(e^{-c q\varepsilon})$. Dla wybranego $j$ wykażemy poniżej, że $B_j(u_*)$ ma moduł między $q^{-A}$ i $q^A$, a na oknie Gaussa zmienia się o czynnik $1+o(1)$. Wtedy (53.1) ma postać
$$
\mu_j(1)=q^{-1/2} e^{q F_{*,j}}\,D_j(1+o(1)),\quad
\|\mu_j\|_{\rm TV}\le C q^{-1/2}e^{q\Re F_{*,j}} |D_j|,
\quad
D_j=\frac{(-1+i)(1-i\kappa)x'(u_*)B_j(u_*)}
{i\sqrt{2\pi}\varepsilon\sqrt{D_w}\sqrt{D_u}} .
\tag{61.4}
$$
Tę wersję uzyskujemy z LIII §5 na tym samym oknie. Poza nim czynnik $q^A$ jest pochłonięty przez $\exp(-c\log^4 q)$. W przypadku theta wzór (61.3) oddaje dokładnie (52.5).

## 2. Dopasowanie indeksu przez czas

Ustalamy małe $\theta_0>0$ i piszemy $\sigma_0=\sigma(\theta_0)<\sigma_k$ z LX. Jeżeli $u_{j_{s+1}}/u_{j_s}\to1$, dla każdego dużego $r$ mamy dopuszczalny indeks z $u_j/\log r\to\sigma_0$ przez wzięcie ostatniego poniżej $\sigma_0\log r$. Dla samego limsup wystarcza podciąg $r=\lfloor\exp(u_j/\sigma_0)\rfloor$.

W (52.7) zachowujemy dokładne $\widehat X,\widehat C$. Niech
$$
U(q,\theta)=L\left[1-\big(\theta+(1-\theta)\widehat X(\theta,1/L)\big)^k\right],
\qquad
p_0(q,\theta)=q\left(1-\frac{\widehat C(\theta,1/L)}{kL}\right).
$$
W otoczeniu $\theta_0$ mamy $U=L\sigma(\theta)+O(1)$,
$U_\theta=L\sigma'(\theta)+O(1)$ oraz $U_{\log q}=\sigma(\theta)+O(1/L)$ przez (52.7) i (60.3). Dla $q/r\to1$ równanie $U(q,\theta_j(q))=u_j$ ma jedno bliskie rozwiązanie $\theta_j(q)\to\theta_0$, o pochodnej po $\log q$ rzędu $O(1/L)$. Na tej krzywej $p_0=q(1+O(1/L))$ i $dp_0/dq=1+O(1/L)$. Istnieje więc $Q\sim r$ z $p_0(Q,\theta_j(Q))=r$, przez porównanie w $r(1\pm C/\log r)$ z dużym $C$.

## 3. Uniknięcie zer dowolnego wielomianu

Bierzemy $n+1$ wartości $q_s=\lfloor Q\exp(-s/(\log r)^2)\rfloor$, $0\le s\le n$. Dla każdej wybieramy dokładne $\theta_j(q_s)$ i $p_s=\lfloor p_0(q_s,\theta_j(q_s))\rfloor\le r$. Zatem $r-p_s=O(r/\log^2 r+1)$. Najpierw przy rzeczywistym $p_0$ rozważmy
$$
Y(q)=\exp(L+u_*(q)-u_j).
$$
Na krzywej $U=u_j$ zmienne siodła są gładkie w $\theta,1/L$. Stąd $d\log |Y|/d\log q=1+O(1/L)$, bo $dL/d\log q=1+O(1/L)$ po krzywej. Ponadto $|Y|=q^{1-\sigma_0+o(1)}$. Zaokrąglenie $p_0$ zmienia $C$ o $O(L/q)$, więc względna zmiana $Y$ ma także tę osłonę. Moduły wszystkich $Y_s$ są zatem oddalone od siebie względnie o co najmniej $c/L^2$.

Co najwyżej $n$ z tych wartości można odrzucić z powodu bliskości do pierwiastków $P_j$. Wystarczy odrzucać przy $|Y_s-\xi|<c' L^{-2}\max(|Y_s|,|\xi|)$ z małym $c'$. Dla pozostałej wartości, z rozkładu wielomianu na czynniki,
$$
|P_j(Y_s)|\ge (c'/2L^2)^n\sum_\ell |[Y^\ell]P_j|\,|Y_s|^\ell .
\tag{61.5}
$$
Rzeczywiście suma jest co najwyżej modułem współczynnika wiodącego razy iloczyn $|Y_s|+|\xi|$. Użycie (61.1) daje wymaganą dolną osłonę. Względne zmiany $Y$ o $o(L^{-2})$ zmieniają wielomian o czynnik $1+o(1)$ z rozkładu na czynniki, a pochodna logarytmiczna po $\theta$ przy ustalonych $j,p,q$ ma osłonę $O(L^2)$ w potrzebnym oknie. Tu $X_j'=O(1)$, $L'=O(1)$ z (52.4). Dotyczy to zarówno okna Gaussa, jak i zmiany czasu $O(L^2/q)$. Wybieramy tę trójkę $q,p,\theta_j$ i $m=2q$.

## 4. Oddzielenie wszystkich pozostałych wag i znak

W chwili $\theta_j$ zachodzi $X_j=\widehat X$ i $C-\widehat C=O(L/q)$, więc $q\Re F_{*,j}=O(1)$. Na $|\theta-\theta_j|\le D L^2/q$ mamy $T_X(X_j)=O_D(L^2/q)$ i $q\Re F_{*,j}=O_D(\log q)$ przez (52.8). Dla $i\ne j$ w $I_0$ dostajemy
$$
|X_i-X_j|\gtrsim |u_i-u_j|/L\ge q^{-\sigma_0/(2\sigma_k)-o(1)}.
$$
Jest to znacznie więcej niż $L^2/q$. Z (52.7) po rozwinięciu w $X_j$ wynika
$$
q\Re(F_{*,i}-F_{*,j})\le -c q\varepsilon |X_i-X_j|^2
\le -q^{1-\sigma_0/\sigma_k-o(1)} .
\tag{61.6}
$$
Dodatni wykładnik wynika z wyboru $\theta_0>0$ **przed** granicą w $r$. Wielomianowa liczba wag w tym zakresie i czynniki w (61.3) nie zmieniają wniosku.

W (54.4) bierzemy teraz $Z_j=q^{-1/2}D_j K_*(w_*,w_*)\exp(q F_{*,j})$. Początkowo $\log|Z_j|=O(\log q)$ z obu stron. Pochodne logarytmu modułu i argumentu mają główne wyrazy z (52.8), gdyż pochodne logarytmu amplitudy kosztują $O(L^2)$. Dla dostatecznie dużego stałego $D$ w środkowej połowie okna czasu jest punkt o module 1, a w odległości $O(1/q)$ dwa czasy z (54.4). Z (61.4) wariacja jest tam ograniczona. Reszta jest mniejsza od każdej potęgi $1/q$. Z [LIV §3](ALFA_LIV.md) ilorazy wyznaczników mają przeciwne znaki, bo $\beta^2\to\tanh^2 v(\theta_0)>0$. Stąd $m_f(r)>2q$. Mamy
$$
\frac{k\log r}{2r}(2q-2r)\to C_{\theta_0}
$$
przez $r-p=o(r/\log r)$. Wysyłamy $\theta_0$ do zera, otrzymując (61.2). Dla limsup podciąg może zależeć od $\theta_0$. Jeżeli wiadomo z góry, że (61.5) zachodzi bez wyboru, np. dla theta z (52.5), można wziąć $q=\lfloor Q\rfloor$ oraz **$p=r$**. Błąd w $C$ pozostaje $O(L/q)$.

**Zakres.** Argument nie rozstrzyga zachowania bardzo gęstych grup indeksów bez odseparowanego przedstawiciela. Oprócz warunków na szereg konieczna jest kontrola wspólnej konstrukcji XX.2 i XXIII. [LXII](ALFA_LXII.md) rozważa przeciwny przypadek braku składnika.
