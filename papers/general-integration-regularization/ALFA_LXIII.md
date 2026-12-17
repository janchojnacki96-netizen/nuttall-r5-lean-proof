# Alfa LXIII · wybór kierunku dla jednej wagi przy każdej potędze całkowitej

17 grudnia 2026 · [Punkt 1](STATUS.md#kolejnosc) · [Ruchomy koniec](ALFA_LVI.md) · [Obroty](ALFA_LXIV.md) · [Próg](ALFA_LXV.md)

**Projekt dowodu do audytu.** Dla całej klasy [XL.1](ALFA_XL.md)
$$
 f(t)=e^{ct^k}P_1(e^{b_0t^k})\exp(-a_1e^{b_0t^k}),
\quad k\in\{2,3,\ldots\},\quad a_1,b_0>0,\quad c\in\mathbb R,
\quad P_1>0\ \text{na }[1,\infty)
$$
z ustalonym wielomianem rzeczywistym i ustalonymi parametrami wprowadzamy
$$
 \phi=\begin{cases}0&k\ \text{parzyste},\\ \pi/k&k\ \text{nieparzyste},\end{cases}
\qquad
 J(\psi)=4\Re\big((1+e^{i\psi})\log(1+e^{-i\psi})\big),\quad H_k=J(\phi).
\tag{63.1}
$$
Tutaj $J$ oznacza koszt kątowy z (56.5), w (45.4) literą $J$ oznaczano inną funkcję. Celem LXIII–LXV jest
$$
 m_f(r)=r-\frac{r}{k\log r}
 +\left(\frac{H_k}{2k}+o(1)\right)\frac{r}{\log r\,\log\log r}.
\tag{63.2}
$$
W tym kroku otrzymujemy stronę górną. Nie zakładamy, że ten sam kierunek jest dostępny dla wszystkich $k$. Przy nieparzystym $k$ trzeba dodatkowo rozdzielić dwa bliskie wkłady w każdym z dwóch różnych kierunków.

## 1. Audyt tożsamości i drogi z LVI

Bierzemy $m=2q$, $\lambda=p/q$, $t=\theta(L/b_0)^{1/k}$, $\varepsilon=1/(kL(1-\theta))$, $a_1e^L=q\varepsilon$ oraz $h=2+2\varepsilon-\lambda$, $B=\log(1/\varepsilon)$. Jak w LVI pozostaje
$$
 \varepsilon\to0,\quad \theta\to0,\quad h B/\varepsilon\to H\in(0,\infty).
\tag{63.3}
$$
Stosujemy [XXXI §1](ALFA_XXXI.md), [XXXIX](ALFA_XXXIX.md) i [XLV](ALFA_XLV.md) dla rzeczywistego $k$ całkowitego. Definiujemy $\zeta=\theta+(1-\theta)x$, $z=L(\zeta^k-1)$, $n_1=\deg P_1$, $\nu=c/b_0+n_1$, $c_1$ to współczynnik wiodący. Dokładna funkcja po normalizacji to
$$
 \mathfrak h(x)=e^{\nu z}\frac{P_1(e^{L+z})}{c_1e^{n_1(L+z)}}\,e^{-q\varepsilon e^z}.
\tag{63.4}
$$
Na ograniczonych zbiorach $x$ pierwszy czynnik i iloraz kosztują co najwyżej $\exp(O(L))$ w module. Dla ograniczonych $z$ iloraz wynosi $1+O(e^{-L})$, również z ustaloną liczbą pochodnych.

W (56.2) wolno używać (63.4), bo jest to funkcja całkowita w $x$. Sprawdźmy znak bez różniczkowania ruchomej dolnej granicy po promieniu. Dla $w=R'e^{i\psi}$ oraz
$$
 E(w,x)=w^{j-m}\left(\mathcal L(w)-\int_x^\infty \mathfrak h(v)e^{qwv}\,dv\right),\qquad
 J_V(\psi)=\int_{r(\psi)}^V E(w,x_b(\psi))e^{i\psi}\,dR'
$$
z LVI mamy
$$
 J_V'=[Ew_\psi]_{R'=V}-
 E(r e^{i\psi},x_b)\frac{d}{d\psi}(r e^{i\psi})
 +\int_{r(\psi)}^V w^{j-m} e^{qwx_b}\mathfrak h(x_b)x_b'e^{i\psi}dR'.
$$
Zatem całka podwójna jest sumą $J_V(\alpha)-J_V(-\alpha)$ i całki po $K'$ od dołu do góry, pomniejszoną o łuk zewnętrzny. Dla ustalonego $q$ na tym łuku w różnicy pozostają transformata lewego wielomianu i ujemna całka od $x_b$ do zera. Po dopasowaniu $N>2p-2-m$ wyrazów w zerze, całkowaniu przez części i użyciu $wx_b=-V r_b$ otrzymujemy $O_q(V^{j-m-N})$ po całkowaniu po łuku. Jest to $o(1)$ także dla $j=2p-2$. Tym sposobem w (56.2) pozostaje dodatni znak, niezależnie od $P_1$. Najpierw wysyłamy $V$ do nieskończoności przy stałym $q$.

**Warstwa odniesienia.** Przy $r_b=r_0=1+\varepsilon\log 2-\varepsilon^2$ cały dysk ma koszt $2\varepsilon+O(\varepsilon^2+L/q)$ w logarytmie podzielonym przez $q$, z $\Re z\le\log 2+O(\varepsilon)$ przez (40.3). Gdy $\theta=O(\varepsilon)$, dopuszczamy parzystą zmianę $r_b=1+O(\varepsilon)$, $r_b'=O(\varepsilon)$ na ustalonych małych otoczeniach $\pm\phi$. Są one oddzielone od kątów $\pm\pi$, więc stały zapas na $K$ i przy łączniku XL §2 pochłania nowy koszt $O(\varepsilon)$. Przy końcach nadal stosujemy XLV §4 i LVI §§3–4. W rurze należy przedłużyć $r_b$ stałą $r_0$ poza obie skrajne wartości kąta. Nie zmieniamy wyjść.

Pochodna $\bar\partial$ z LVI §3 dotyczy tylko $x_b$ i zawiera czynnik $\mathfrak h(x_b)e^{qwx_b}$. Po normalizacji jest $O(e^{-c qh})$ z ewentualnym zmniejszeniem $c$, przez $b^4=o(h)$, (56.3) oraz (63.4). Na symetrycznej rurze odejmujemy całkę Cauchy'ego–Greena z ciągłym odcięciem równym 1 na mniejszej rurze. Norma poprawki jest tej samej wielkości przez całkowalność $1/|z|$ na dysku. Odwracalność i szacunki dla jądra wymagają tu argumentów XX.2, XXIII i XL §3 ze zlewającymi się końcami. Używamy ich tak jak w LVI §3. W szczególności na stałych dyskach przy $2e^{\pm i\phi}$ i ich parach mamy $K_q=K_*+O(q^{-1/5+o(1)})$ z pochodnymi na mniejszych dyskach. Są oddzielone od $K$, bo dla $|\phi|\le\pi/3$ graniczny promień $K$ jest ściśle mniejszy od 2. Na reszcie wystarcza $q^{o(1)}$ w odległości $\gtrsim b^9$. Zmiana $k$ nie dotyka argumentu transwersalności z LVI §1 ani znaku w skali $b$ z LVI §4. Rozwinięcie $V'=2/w-1-\varepsilon\log w+O_k(\varepsilon^2)$ z (39.2) zachowuje błąd $o(h)$ po zastosowaniu (45.4).

## 2. Które kąty mogą osiągnąć próg

W (56.4) dla $r_b=r_0$ używamy dokładniejszej osłony
$$
 D(w)-r_0|w|+\varepsilon e^{\Re z(x_b)}+O(L/q).
\tag{63.5}
$$
Jeżeli graniczny kąt $\psi$ nie spełnia $(-e^{-i\psi})^k=1$, to $\Re z\le-cL$ dla dostatecznie dużego $q$. Na $|w|\to2$, $|\psi|<\pi$ graniczny koszt podzielony przez $\varepsilon$ jest z góry ograniczony przez $J(\psi)-H-2$ przez (56.5). W kierunkach pierwiastków mamy osłonę $J(\psi)-H$. Gdy $w\to-2$, używamy bez zmian silniejszych osłon $-2h+o(h)$ lub (45.5) z LVI §4. Pozostałe promienie mają stałą stratę lub całkowalny ogon.

Z LVI §4 funkcja $J$ ściśle maleje w $(0,\pi)$. Najbliższe zeru dozwolone kąty to właśnie $\pm\phi$. Dla każdego $k$ mamy
$$
 J(0)-2=8\log2-2<J(\pi/3)=3\log 3+\pi/\sqrt3\le H_k.
$$
Stąd w (63.3) dla $H>H_k$ wariacja jest $O(e^{-c qh})$. Dla $H=H_k$ to samo dotyczy dopełnienia dowolnych stałych otoczeń $\pm\phi$. Ponadto przy $H=H_k$ oraz $\liminf\theta/\varepsilon>0$ mamy ścisły spadek również wewnątrz. Istotnie tam $|\theta+(1-\theta)x_b|\le r_0-c\theta$ przez stałe oddzielenie $x_b$ od kierunku dodatniej osi. Daje to $\Re z\le\log2-c'\theta/\varepsilon+O(\varepsilon)$ i ścisłą poprawę $2\varepsilon$ w (63.5). Przy kątach zmierzających do $\pm\phi$ wystarcza dowolna taka poprawa, poza nimi wraca przypadek bez pierwiastka. Dowód działa przez podciągi, bez wymogu jednostajności po $k$.

Tak jak w XLV §4 dla dowolnego $H_0>H_k$ poziom z (45.1) jest wystarczający. Przypadki $h\gtrsim\varepsilon$ i $hB/\varepsilon\to\infty$ usuwają XL i XLV. Dla dokładniejszej lokalizacji pozostaje badanie **tylko** $H=H_k$, $\theta=o(\varepsilon)$. Ten zakres obejmuje [LXIV](ALFA_LXIV.md).

**Do sprawdzenia.** Powrót z (63.5) do macierzy nadal używa całej geometrii LVI. Powyżej sprawdzono znak przy ruchomym końcu i zakres zmian promienia, bez niezależnej weryfikacji wspólnego lematu macierzowego.
