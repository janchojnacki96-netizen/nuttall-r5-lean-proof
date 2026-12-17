# Alfa XXXIV · współczynnik 2 dla skończonych sum z potęgą niecałkowitą

16 grudnia 2026 · [Stan G05–G07](STATUS.md) · [Lemat brzegowy](ALFA_XXXIII.md) · [Potęgi całkowite](ALFA_XXXII.md) · [Testy](check_alfa_xxxiii_xxxv.py)

**Twierdzenie XXXIV.1 · projekt dowodu do niezależnego audytu.** Dla dowolnego ustalonego $k>0$ **niecałkowitego** niech

$$
f(t)=e^{ct^k}\sum_{j=1}^J P_j(e^{b_0t^k})\exp(-a_j e^{b_0t^k}),
\quad 0<a_1<\cdots<a_J,\quad b_0>0,\quad c\in\mathbb R,
$$

gdzie $1\le J<\infty$, wielomiany rzeczywiste są niezerowe, a suma jest dodatnia na $[0,\infty)$. Wtedy dla minimum z [G00](README.md#g00)

$$
\boxed{m_f(r)=2r+O_f(r/\log r),\qquad \lim_{r\to\infty} m_f(r)/r=2.} \tag{34.1}
$$

W szczególności jedna waga $f(t)=\exp(-\exp(t^k))$ ma w tej klasie współczynnik 2. Dla całkowitego $k\ge2$ w [XXXII](ALFA_XXXII.md) uzyskujemy 1. Przy $k=1$ dla tego przykładu mamy 0 przez G01. Wszystkie granice dotyczą najpierw ustalonego $k$. (34.1) obejmuje też samą parę theta przy $k=3/2,5/2,\ldots$, której analityczność w zerze zawodzi. Nie mówi, po której stronie $2r$ znajduje się minimum ani jaka jest stała następnego wyrazu.

Dowód wykorzystuje lemat [XXXIII](ALFA_XXXIII.md) oraz poniższy wynik o znaku przed osiągnięciem rzędu $m/2$. Dla przejrzystości wyprowadzamy ten znak bez przedłużania funkcji przez punkt rozgałęzienia. Zależności to kryterium Tody z [XVIII §2](ALFA_XVIII.md), geometria [XXI §2](ALFA_XXI.md), lemat macierzowy [XX §3](ALFA_XX.md) z [XXIII](ALFA_XXIII.md) i przejście od wrońskianów do $SR_r$ z XXI §1. Nie używamy dolnej granicy z XXV ani (32.1).

## 1. Zakres dodatni przy każdym ustalonym $k>0$

**Lemat XXXIV.2.** Dla powyższych danych, również przy całkowitym $k>0$, istnieje $C_f'>0$ takie, że dla wszystkich dostatecznie dużych całkowitych $m=2q$ zachodzi

$$
T_{p,m}(t)>0\quad\text{dla wszystkich }t\ge0,\quad
1\le p\le q-C_f' q/\log q. \tag{34.2}
$$

Stosujemy argument przez sprzeczność. Gdyby nie istniały wspólne $C_f'$ i próg, moglibyśmy wybrać $m\to\infty$, $p$ i niedodatnie punkty z

$$
\delta=1-p/q>0,\qquad \delta\log q\longrightarrow\infty . \tag{34.3}
$$

W tej notatce $\delta$ ma znak przeciwny do oznaczenia w XXI. Wystarczy wykluczyć **każdy** taki ciąg. W szczególności $2p-2\le m-2$ i wszystkie potrzebne pochodne są ciągłe w zerze, bo $f$ jest tam ciągła.

### Małe rozmiary i daleki ogon

Piszmy $A(v)=a_1\exp(b_0v^k)$, $\kappa_v=b_0 k v^{k-1}$. Niech $n_1\ge0$ będzie stopniem $P_1$, a $c_1$ jego współczynnikiem wiodącym. Mamy $c_1>0$ przez dominację pierwszej wagi. Przy $k\ge1$ zastosowanie XVIII §2 jest dokładnie takie jak w [XXV §3](ALFA_XXV.md). Przy małych rozmiarach wystarczają pochodne do $m-1$ przez wielomian pod całką, a na dalekim ogonie wystarcza analityczność poza zerem. Podajemy również zmiany potrzebne dla $0<k<1$.

Przy $v=t+z/\kappa_t$ i dużym $t$ mamy $b_0(v^k-t^k)=z+O((1+|z|)^2/t^k)$ na stałym małym dysku. Wobec $\Re A(v)\ge A(t)/2$ w tej skali funkcja równa się $c_1\exp(\nu b_0 v^k-A(v))(1+O(1/A(t)))$ z $\nu=c/b_0+n_1$. Przez Cauchy'ego znormalizowana ujemna druga pochodna logarytmu w zmiennej $z$ podzielona przez $A(t)$ dąży do $\exp z$. Kryterium Tody i przeniesienie ścisłych znaków na całki z XVIII §2 działają dla $A(t)\ge C_0 q$, bo $p\le q$. Wybieramy $C_0$ tak duże, by także $t$ był wystarczająco duży.

Dla małych rozmiarów niech $n=m-1$ i $s>t$ spełnia $n=(s-t)A'(s)$. Przy $s>t$ iloczyn po prawej ściśle rośnie od zera do nieskończoności, ponieważ $1/(s-t)+(k-1)/s+\kappa_s>0$. Ponadto $s\to\infty$ jednostajnie przez $n\le s A'(s)$. Piszemy $u=s-t$, $b=\kappa_s u$, $M=A(s)=n/b$. Jeśli $b<1$, to $u/s\le1/(b_0 k s^k)$ i $b_0(s^k-t^k)\le2b$ dla dużego $s$, więc $A(t)\ge e^{-2}n$. W tym podprzypadku stosujemy ten sam test Tody z $p\le\eta m$, zmniejszając $\eta$, bo wymaga tylko dostatecznie dużego ilorazu $A(t)/p$.

Przy $b\ge1$ mamy $b\le k\log(M/a_1)$, $M\to\infty$. Używamy wielomianu i fazy z XVIII §2 z

$$
y=\kappa_s(v-s),\quad B=b_0s^k,\qquad
\psi(y)=B((1+y/(k B))^k-1).
$$

Na stałych dyskach $\psi(y)=y+O(|y|^2/B)$ z pochodnymi po zmniejszeniu promienia. Na osi $-b\le y\le0$ mamy $|\psi(y)|\le |y|/k$ przy $k<1$, bo $(1-x)^k\ge1-x$ dla $0\le x\le1$. Dla $y\ge1$ mamy $\psi(y)\ge c_k y^k$ przy dużym $B$ przez podział w $y=kB$ i dolną granicę ilorazu $((1+x)^k-1)/x^k$ dla $x\ge1$. Dla $y\le-4$ wystarcza $e^{\psi(y)}-1-y\ge |y|-1$, dla dużego dodatniego $y$ dominuje $e^{\psi(y)}$, a na pozostałym zwartym zbiorze poza $(-a,a)$ stosujemy zbieżność do $e^y-1-y>0$. Zatem dla małego ustalonego $a>0$

$$
e^{\psi(y)}-1-y\ge c_a |y|\qquad(|y|\ge a,\ y\ge-b).
$$

Stąd oszacowanie $b\log|1+y/(b(1-z))|\le y+\epsilon|y|$ z XVIII dla małego $z$ daje żądany spadek. Koszt amplitudy jest najwyżej $C\exp(|\nu\psi(y)|)$ i pochłania go połowa spadku dla dużego $M$. W oknie analitycznym krzywizna to $1/b+1+\psi''(0)=1/b+1+o(1)$. Pozostała część dowodu wielomianowego z XVIII §2 daje $-(\log P)''(0)\asymp n$ oraz $|(\log P)''|\le Cn$ na stałym małym dysku, gdzie $P$ jest tamtejszym wielomianem całkowym. W szczególności kryterium Tody obejmuje $p\le\eta m$ dla pewnego $\eta>0$. Argument nie używa pochodnych $f$ w zerze.

Możemy więc wybrać w (34.3) zera przez ciągłość i ścisły znak na ogonie, z $p/q$ oddzielonym od zera i $A(t)<C_0q$. Przyjmujemy $L,\varepsilon,\theta,T_0,N_0,h,z,H_L$ z XXXI §1 dla pierwszej wagi, z $h$ określoną przez **całą sumę**. Nadal $\varepsilon\ge1/(kL)$ i $\varepsilon\le E$. Ostatnia nierówność wynika z
$A(t)=q\varepsilon\exp(-L(1-\theta^k))\ge q\varepsilon\exp(-\max(1,1/k)/\varepsilon)$.

## 2. Transformata bez pochodnych brzegowych

Po wybraniu podciągu zakładamy zbieżność $p/q,\varepsilon,\theta$ i $\delta/\varepsilon$ (ostatniego być może do nieskończoności). Dla $w=u+iv$ w prawej półpłaszczyźnie bierzemy

$$
\mathcal L(w)=\int_{x_0}^\infty e^{qwx}h(x)\,dx .
$$

Gdy $\delta/\varepsilon\to\infty$, bierzemy $x_0=0$. Gdy $\delta/\varepsilon$ jest ograniczone, (34.3) daje $\varepsilon L\to\infty$, czyli $\theta\to1$. Wtedy $x_0=-M_0$ z ustalonym dużym $M_0$, dobranym później. Dla dużego $q$ argument $t+(T_0-t)x_0$ jest dodatni. W obu przypadkach przedłużamy przez zero poniżej $x_0$. Ponieważ $2p-2\le m-2$, sama ograniczoność transformaty na pionie przy ustalonym $q$ wystarcza do bezwzględnej zbieżności wszystkich momentów. Odwrócenie Fouriera daje (31.1) bez zgodności pochodnych w $x_0$. Znak testujemy dla tej samej funkcji $g_m$ na $t\ge0$. Na poziomych łącznikach w stałym pasie przy ustalonym $q$ działa ta sama ograniczoność.

**Geometria.** Stosujemy [XXI §2](ALFA_XXI.md), gdzie $H_L\to z$ na zwartych zbiorach dla dowolnego $k>0$. Dokładny koniec $a+ib$ spełnia $a\asymp\varepsilon+\delta>0$. Z (34.3) wynika $a L\to\infty$. Na łuku i pionowych wyjściach do ustalonej wysokości $V$ mamy $u\ge a$ i stałe dolne ograniczenie $|w|$. Na pionach powyżej $V$ zachodzi

$$
D_q(a+iv)\le -2\delta\log v+C(\delta+\varepsilon). \tag{34.4}
$$

To oszacowanie z XXI §4 pochodzi wyłącznie z rozwinięcia $G_q$ na zewnątrz stałego obwodu. Przy $(\delta,\varepsilon)\to(0,0)$ używa zaniku części rzeczywistej regularnego składnika na osi urojonej dla parametrów zerowych i analityczności w parametrach, por. XIX (19.7). Przy dodatniej granicy $\delta+\varepsilon$ wystarcza ograniczoność składnika regularnego. Wybór $V$ nie zależy od $M_0$.

### Skończony odcinek

Pokażemy (31.2) z błędem $O_{\log}(q^{-1/5})$ na drodze skończonej i w jej otoczeniu o grubości $c_V a$. Niech $z_0=\sigma+i\psi$ będzie siodłem pierwszej wagi. W górnej połowie $\psi\ge0$ i $\cos\psi\ge c_V u$ przy $u\ge a/2$. Istotnie $\psi=\arg w+(1/k-1)\arg(1+z_0/L)$, stąd $\psi=\arg w+O_V(1/L)$, a znak wynika z $\arg(1+z_0/L)=O_V(|\psi|/L)$. Tu istotne jest $1/L=o(a)$.

W zmiennej $z$ przesuwamy poziomą część drogi do $z=s+i\psi$. Przy $x_0=0$ i $\lim\theta<1$ zaczynamy w $s_-=-\xi L$ z małym stałym $\xi>0$. Przy $x_0=0$ i $\theta\to1$ używamy $s_-=-h_*/\varepsilon$ z małym stałym $h_*>0$. Przy $x_0=-M_0$ wybieramy $s_-=-M_0/(2\varepsilon)$. W obu wariantach z $\theta\to1$ zachodzi $s_-/L\to0$. Przy $s\ge s_-$ i $0\le y\le\psi$ mamy $\Re(1+(s+iy)/L)>0$ i $\cos y\ge c_V u$. Dokładna suma spełnia

$$
|h(x(s+iy))|\le q^{C'}(1+e^{C' s_+})
      \exp(-q\varepsilon e^s\cos y). \tag{34.5}
$$

Wynika to z postaci skończonej sumy, dodatniości $a_j-a_1$ dla $j>1$ oraz $s_-\ge-L/2$ po zmniejszeniu $\xi$ lub zwiększeniu $q$. Przy $|s-\sigma|\le1$ składniki od drugiego mają dodatkowy spadek $c_V q\varepsilon u$ w wykładniku. Na całym pasie $H_L,H_L'$ rosną co najwyżej wielomianowo w $1+s_+$ dla $s\ge0$. W szczególności wolno zamknąć deformację po prawej w nieskończoności.

Dla wyjaśnienia przejścia przez siodło przy $k<1$ rozważmy $W(s)=\Re(wH_L(s+i\psi))-e^s\cos\psi$. Dla $s_-\le s\le L$ mamy

$$
|\Re(w H_L''(s+i\psi))|\le C_V(u/L+1/L^2)\le C'_V u/L.
$$

Część urojona $H_L''$ ma dodatkowy czynnik $1/L$ przez ograniczenie $|\psi|\le\pi/2$. Z $W'(\sigma)=0$ dla $t'=s-\sigma$ wynika

$$
W(\sigma)-W(s)
=e^\sigma\cos\psi\,(e^{t'}-1-t')+O_V(u(t')^2/L)
\ge c'_V u\min((t')^2,|t'|).
$$

Dla $t'\le-1$ wybieramy $\xi$ małe, w drugim przypadku korzystamy z $|s_-|/L\to0$. Dla $t'\ge0$ wystarcza kwadratowa dolna granica. Powyżej $L$ dominuje wykładnik $e^s\cos\psi$ nawet przy wzroście wielomianowym $H_L$. W oknie $|t'|\le q^{-2/5}$ błąd wykładnika jest $O_V(q^{-1/5})$, a przejście od całki modułu do modułu całki kosztuje $O_V(a^{-1/2})$. Poza nim mamy spadek co najmniej $c_V q^{1/5}\varepsilon a$. Obliczenie Gaussa z XXI §3 daje (31.2) z podanym błędem i amplitudą pierwszej wagi.

**Dojście do odcinka.** Od $x_0$ idziemy po osi rzeczywistej do $x(s_-)=1+\varepsilon H_L(s_-)$, potem w górę po obrazie odcinka $s_-+iy$. W pierwszym przypadku potrzebujemy, by $x(s_-)$ był dodatni i oddzielony od 1. Gdy $\theta$ ma granicę mniejszą od 1, uzyskujemy to przez odpowiednio małe $\xi$. Gdy $\theta\to1$ oraz $\delta/\varepsilon\to\infty$, mamy $\varepsilon\to0$, $s_-/L\to0$ i $x(s_-)\to1-h_*$. Wszystkie poprzednie osłony pozostają w mocy. W tych dwóch wariantach $\Re x(s_-+iy)\le1-c$ i $\Im x\ge0$, gdyż $H'_L$ ma dodatnią część rzeczywistą na tym odcinku i zmiana części rzeczywistej $x$ kosztuje $O(\varepsilon/L)$. Na dojściu $\Re(wx)\le u(1-c)$, co daje spadek względem $u+O_V(\varepsilon)$ przez $a/\varepsilon\to\infty$. Na rzeczywistym odcinku wystarcza rzeczywista całkowalność z XXXI §1. Na pionowym odcinku używamy (34.5).

W drugim przypadku, przy ograniczonym $\delta/\varepsilon$, mamy $x(s_-)=1-M_0/2+o(1)$ i taką samą osłonę z błędem $o(1)$ dla części rzeczywistej na pionowym odcinku. Wybieramy $M_0$ tak duże, by $uM_0/3$ przewyższało koszt $O_V(\varepsilon)$ z dodatnim zapasem rzędu $a$. Można tak zrobić przez $u\ge a/2\gtrsim\varepsilon$. Na odcinku rzeczywistym mamy $|h|\le q^C$ z ograniczoności $f$ na półosi. Wszystkie używane deformacje dotyczą $x$ odpowiadających dodatnim argumentom lub otoczeniu ich dodatniej gałęzi. Nie deformujemy początku w zerze poza oś rzeczywistą.

### Przywrócenie wysokich pionów

Gdy $\delta/\varepsilon\to\infty$ i $x_0=0$, wystarcza bezpośrednio
$|\mathcal L(a+iv)|\le q^{C_1}\exp(C_2 q a)$.
Istotnie na $0\le x\le X$ dla ustalonego $X$ używamy całkowalności rzeczywistej. Przy $x\ge1$ mamy $z\ge0$, $x=1+\varepsilon H_L(z)\le 1+C\varepsilon(1+z)^D$ dla pewnych stałych $C,D$ zależnych od $k$. Dla dostatecznie dużego stałego $z$ połowa $\varepsilon e^z$ pochłania $a\varepsilon H_L(z)$ oraz pozostawia całkowalny ogon w (34.5) wraz z jakobianem. Używając (34.4) i $a=O(\delta)$, po jednym wyborze dostatecznie dużego $V$ dostajemy majorantę $q^{C'}v^{-q\delta}$.

Przy ograniczonym $\delta/\varepsilon$ mamy $a\asymp\varepsilon$ i $\theta\to1$. Bierzemy $z_b=L((\theta+(1-\theta)x_0)^k-1)$ z $x_0=-M_0$. Wtedy $z_b/L\to0$, $z_b<0$. Przesuwamy drogę do $z=s+i\omega$ dla małego stałego $\omega>0$, zaczynając pionem w $z_b$. Na tym pionie $\Re x\le -M_0+o(1)$ i $\Im x\ge0$. Przez (34.5) (ze startem w $z_b$ i $\cos\omega>0$) jego koszt jest $\le q^{C'}\exp(-q a M_0/2)$.

Na odcinku poziomym $s\ge z_b$ mamy

$$
\Im x(s+i\omega)\ge c\varepsilon(1+s_+)^{-D},
\quad \Re x(s+i\omega)\le 1+C\varepsilon(1+s_+)^D .
$$

Pierwsza nierówność wynika z całkowania $\Re H_L'$ po wysokości. Druga dla $s\le0$ używa $H_L(s)\le0$, a dla $s\ge0$ wystarczy osłona wielomianowa. Stałe można dobrać niezależnie od ustalonego $M_0$ przy $q$ dostatecznie dużym. Po włączeniu (34.5) logarytm kosztu na jednostkę $q$, z pozostawieniem połowy zaniku $e^s\cos\omega$ na całkowalność, jest najwyżej

$$
C_3\varepsilon-c_3\varepsilon\sqrt v .
$$

Rzeczywiście $a\le C\varepsilon$, koszt od $(1+s_+)^D$ pochłania ćwiartka $\varepsilon e^s\cos\omega$ z błędem $O(\varepsilon)$. Dla $s>0$ suma $v/(1+s)^D+e^s$ jest co najmniej $c\sqrt v$, a dla $s\le0$ wystarcza sam składnik z $v$. Pozostała długość do $s=0$ i amplituda kosztują potęgę $q$ dla ustalonego $M_0$.

Po (34.4) najpierw ustalamy $V$ duże, potem $M_0$ duże, uwzględniając też wymaganie na dojściu w części skończonej. Dostajemy na obu pionach całkowalną majorantę $q^{C'}\exp(-c q\varepsilon)v^{-2q\delta}$. Tutaj czynnik potęgowy już wystarcza do całkowania przez (34.3). Z tego powodu nie potrzeba żadnego wielomianu Taylora przy $x_0$.

W obu przypadkach wariacja po normalizacji jest mniejsza od dowolnej odwrotnej potęgi $q$. Z XXI §2, XX.2 i (23.3) otrzymujemy odwracalność części skończonej i osłonę jądra na reszcie, gdyż $a\gtrsim1/\log q$ i otoczenie drogi oraz zapas kąta mają rozmiar co najmniej $c_V a$. Jak w XXXI §1 iloraz pełnego wyznacznika i wyznacznika części skończonej wynosi $1+o(1)$. Dostajemy sprzeczność z zerem, co kończy dowód (34.2).

## 3. Zastosowanie pierwszej potęgi niecałkowitej

Z (34.2) oraz XXI §1 istnieje stała $C_+>0$ taka, że
$m_f(r)\le\lceil2r+C_+ r/\log r\rceil$. Wystarczy wziąć $C_+>2C_f'$ i użyć $q/r\to1$, $\log q/\log r\to1$. Ta strona nie wymaga niecałkowitości $k$.

Niech teraz $k$ będzie niecałkowite. Z [XXIX (29.2)](ALFA_XXIX.md) dla $W(v)=e^{cv/b_0}\sum P_j(e^v)e^{-a_j e^v}$ istnieje pierwszy indeks $j_0$ taki, że $[v^{j_0}]W\ne0$ i $\mu=kj_0$ jest niecałkowite. Dowód używa porównania zaniku $W(v)$ na dodatniej półosi z zanikiem po skończonej liczbie obrotów. W szczególności nie wymagamy $W'(0)\ne0$.

Dla każdego ustalonego $m$ funkcja $g_m$ spełnia (33.1) z

$$
\beta=m+\mu,\qquad n=m+\lfloor\mu\rfloor,\qquad
c_{\rm frac}=(-1)^m b_0^{j_0}[v^{j_0}]W
\frac{\Gamma(1+\mu)}{\Gamma(1+m+\mu)}\ne0 .
$$

Istotnie $g_m^{(m)}=(-1)^m f$. Po $m$ całkowaniach lokalnego szeregu w potęgach $t^k$ dochodzi wielomian stałych całkowania stopnia $\le m-1$. Każda potrzebna pochodna reszty ma wymaganą osłonę, gdyż szereg $W$ jest zbieżny na większym dysku, a koszt ustalonej liczby różniczkowań w indeksie $j$ jest wielomianowy. Otoczenie zera może się kurczyć z $m$.

Wybieramy $s_0=\lfloor q-C_f'q/\log q\rfloor$ z (34.2). Mamy $T_{s_0,m}(0)>0$, a z XXXIII.1 znajdziemy ujemny podpisany wrońskian przy dowolnie małych $t>0$ o rozmiarze

$$
p\le n-s_0+4\le q+C_f' q/\log q+\lfloor\mu\rfloor+5 .
$$

Przy $m=\lfloor2r-C_- r/\log r\rfloor$ z dowolnym $C_->2C_f'$ mamy więc $p\le r$ dla dużych $r$. Przez zlanie obu list węzłów $SR_r(g_m)$ zawodzi. Ponieważ całkowanie zachowuje $SR_r$, otrzymujemy $m_f(r)\ge m+1$. Razem z górną granicą daje to (34.1).

**Zakres.** Wystarczy niecałkowity wyraz w zerze oraz niezależnie uzyskany (34.2). Pierwszego składnika tej argumentacji nie zapewnia sama postać $F(t^k)$ dla nieskończonej sumy. W szczególności pełna theta przy $2k$ całkowitym korzysta z parzystości, a przy $k=1/2$ nie wolno przenosić wyniku z obcięcia na całą funkcję. W (34.1) nie udowodniono uniwersalnej różnicy najwyżej dwóch całkowań między parą a pełną theta. Kontrola rzędu $r/\log r$ nie rozstrzyga tak dokładnego porównania.

## 4. Certyfikat dla $k=3/2$ i rzędu 101

Dla **jednej** funkcji $f(t)=\exp(-\exp(t^{3/2}))$ otrzymujemy niezależnie od (34.1)

$$
\boxed{m_f(101)\ge199.} \tag{34.6}
$$

**Argument znakowy.** Na poziomie $m=198$ wrońskian rozmiaru 100 w zerze istnieje i jest niezerowy przez certyfikat poniżej. Jeśli jest ujemny po uwzględnieniu znaku, ten rozmiar już wystarcza do wykluczenia $SR_{101}$. Jeśli jest dodatni, w rozmiarze 101 wszystkie wpisy z wyjątkiem ostatniego mają skończone granice, gdyż $g_{198}^{(199)}=f'\to0$. W ostatnim wpisie

$$
g_{198}^{(200)}(t)=f''(t)\sim-\frac{3}{4\exp(1)}t^{-1/2}.
$$

Współczynnik tego wpisu to wyznacznik rozmiaru 100, a stosunek znaków obu rozmiarów wynosi $(-1)^{100}=1$. Wobec tego podpisany wyznacznik rozmiaru 101 jest ujemny dostatecznie blisko zera. W obu przypadkach zlanie obu list węzłów i dziedziczenie znaku przy całkowaniu dają (34.6). Nie sprawdzamy wystarczalności 199 całkowań.

**Jak powtórzyć.** W katalogu notatki uruchomić [weryfikator](verify_alfa_xxxiv_r101.py) w Pythonie 3 z mpmath, bez optymalizacji.

~~~bash
python3 verify_alfa_xxxiv_r101.py
~~~

**Normalizacja macierzy.** Dla $0\le i,j<100$, $l=198-i-j$, wpis po usunięciu $(-1)^{i+j}$ i przemnożeniu przez $(96/4)^l$ wynosi

$$
A_{ij}=
\begin{cases}
\exp(-1),&l=0,\\
\displaystyle\frac{96^l}{(l-1)!}\int_0^\infty(z/2)^{2l-1}
            \exp(-\exp(z^3))\,dz,&l\ge1 .
\end{cases}
$$

Wynika to z $t=z^2$ i wzoru na całkę iterowaną. Mnożniki rozdzielają się na wiersze i kolumny. Do argumentu znakowego potrzebna jest tylko nieosobliwość.

**Osłona całek.** Dzielimy $[0,15/8]$ na 30 odcinków $z=(i+u)/32$ dla nieparzystych $i=1,\ldots,59$ i $-1\le u\le1$. Dla $|u|\le4$ mamy $|\Re z|<2$, $|\Im z|\le1/8$, więc $|\Im z^3|\le 3\cdot4/8+1/512<\pi/2$. Zatem $|\exp(-\exp(z^3))|\le1$ na tym dysku. Przy $N=360$ błąd po pozostawieniu potęg od 0 do $N-1$ na $[-1,1]$ wynosi najwyżej $(4/3)4^{-N}$ z Cauchy'ego. Waga $(z/2)^{2l-1}$ jest na rzeczywistym odcinku najwyżej 1, a długość całkowita mniejsza niż 2. Wystarcza błąd $(8/3)4^{-N}$ przed mnożnikiem $96^l/(l-1)!$.

Dla $z\ge15/8$ mamy $\exp(z^3)>660$ i pochodna logarytmu całkowanej funkcji jest równa $(2l-1)/z-3z^2\exp(z^3)<-1$ nawet dla $l=198$. Zatem ogon jest mniejszy niż $\exp(-660)<10^{-280}$. Obie stałe sprawdza też program.

**Rachunek przedziałowy.** Jeśli $a(u)=\exp(z^3)$ i $h(u)=\exp(-a(u))$, to $a'=3(i+u)^2 a/32^3$, $h'=-a'h$. Z tych tożsamości program tworzy współczynniki, całkuje jednomiany na $[-1,1]$ i stosuje wzór dwumianowy do czynnika $(z/2)^{2l-1}$. Końce przedziałów są całkowite w jednostkach $1/S$, $S=10^{420}$. Dolne ilorazy zaokrąglamy w dół, górne w górę. Dla iloczynu sprawdzamy cztery pary. Początkowe wykładniki o dodatnim argumencie dzielimy w argumencie przez 1024, stosujemy szereg do wyrazu 250 z dodatkowym ostatnim wyrazem jako górną granicą ogona, potem dziesięć razy podnosimy do kwadratu. Działa to, bo po podziale argument jest w $[0,1]$. Dla wykładnika ujemnego bierzemy odwrotność z zaokrągleniem na zewnątrz.

**Test odwracalności.** Z przybliżonej odwrotności macierzy środków mpmath proponuje macierz całkowitą $B$. Dla każdej dopuszczalnej macierzy $A$ program sprawdza już wyłącznie całkowitoliczbowo, że $\|(B/S)A-I\|_\infty<1$ w normie maksymalnej sumy modułów wiersza. Macierz z jądrem niezerowym nie może spełniać tej nierówności. Przy $N=360$ program potwierdził osłonę normy przez $10^{-40}$. Poprawność obliczenia zmiennoprzecinkowego odwrotności nie jest przesłanką. Ten certyfikat jest niezależny od analizy konturu i od lematu XXXIII.
