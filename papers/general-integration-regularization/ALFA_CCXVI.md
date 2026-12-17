# Alfa CCXVI · poprawka dla rozproszonych wag o współczynnikach 1

17 grudnia 2026 · [A6](ARCHIWUM_A.md) · [Ogon](ALFA_CCXV.md) · [Interpolacja](ALFA_CXXXII.md) · [Test](check_alfa_ccxvi.py)

**Projekt twierdzenia pod założeniami analitycznymi.** Dla $0<k<1/2$, $0<\delta<1$ i $f(t)=\sum_{j\ge1}e^{-j^\delta e^{t^k}}$ otrzymujemy
$$
 E_r=\max\{0,R_k(\min(\delta,\sigma_k))\}+o(1).\tag{216.1}
$$
Korzystamy z wejść macierzowych i deformacji dla pojedynczej wagi z LXXIX, z (131.1)–(131.2), (130.4) i przejścia CXXII, CXXV–CXXVI, CXXXIII od prostokątów do znaku. Nowym krokiem jest zastąpienie całego ogona **jednym funkcjonałem**. Jego osłony i sposób użycia podajemy poniżej. Wspólną deformację z §2 uzasadnia [CCXXV](ALFA_CCXXV.md), a [CCXXVI](ALFA_CCXXVI.md) uściśla koszt i wybór poziomu. Niezależna weryfikacja łańcucha pozostaje otwarta. W szczególności (216.1) nie jest certyfikatem skończonych minimów.

Dla $\delta\ge\sigma_k$ stosujemy CCXIV §1. Dalej $s=\delta<\sigma_k$, $c_*=\max(0,R_k(s))$, $q=m/2$, $T=\log q$, $R=q/T$. Na całym środkowym przedziale LXXIX rozdzielamy szereg na $j<J$ i $H_J$, z $J$ z (215.6). Nie zmieniamy macierzy odniesienia ani interpolacji przy $X_c$. Dla każdego ustalonego $q$ rozdzielenie zaczynamy na $\Im z=P-\delta_0$ z dodatnim cosinusem, gdzie $z=L((\theta+(1-\theta)y)^k-1)$, $y$ jest zmienną całkowania. Tu $Z=J^\delta Y=q\varepsilon e^u$, $u=z+T x_J$. Wszelkie zmiany wysokości w ogonie stosujemy do jego przedłużenia z CCXV.

## 1. Góra

Przy $C=kL(1-p/q)\to C_0>c_*$ i $\theta\to\theta_0<1$ są spełnione obie ścisłe nierówności z LXXIX §1. Dla $j<J$ wszystkie graniczne położenia leżą w $[0,s]$. Na kartach wewnętrznych zachodzi $G(x,C_0,\theta_0)<0$ z jednostajnym zapasem przez (77.2)–(77.4). Liczba wyrazów kosztuje $O(T)$ w logarytmie. Stosujemy LXXIX §2 z zerowym kosztem. Pozostaje $H_J$.

Prowadzimy drogę LXXIX dla fikcyjnej wagi $J^\delta$ z trzema uściśleniami.

1. Na odcinkach o ograniczonej $\Re u$ i na ich przedłużeniu w lewo do ustalonego $-M$ korzystamy z (215.4). Dobieramy wcześniej $\delta_0$ i odcinek skośny tak małe, by mieściły się w $|\Im u-P|<\eta$. Dostajemy te same osłony co dla wagi $J^\delta$ z kosztem $O(T)$ w logarytmie, również na łącznikach w tym pasie. Dalej po prawej przy $\Im u\le P-\delta_0/2$ i dużej $\Re u$ wystarcza suma na osi indeksów z CCXV §2, gdyż połowa zaniku wystarcza w LXXIX.
2. Na drodze wysokości $P+H$ i pionie prowadzącym do niej przy $t=-M$ w LXXIX wybieramy $M$ po $H$. Tu $|Z|\le C e^{-M}R$, $\log|Z|\ge-C_1 T$. Koszt (215.5) jest mniejszy niż połowa bezwzględnego zapasu. Na początku tego pionu zapas przy $P+\delta_0+o(1)$ wynika z (53.2) bez wyrazu wykładniczego, z $U=X_J+O_M(1/T)$ i $J(U)\le o(1)$ w oznaczeniu LXXIX, także w zastosowaniu dolnym. Wyżej spadek jest liniowy. Przy krańcach $U_\pm$ obowiązuje stały zapas LXXIX. Pion końcowy do $P-\delta_0$ powyżej pasa z punktu 1 występuje tylko przy małym iloczynie. Wypełnienie deformacji nie wymaga osłony modułu w całym wnętrzu. Wystarcza tam holomorficzność (215.1)–(215.2) w $u$.
3. Jeżeli położenie $X_J=((1-Tx_J/L)^{1/k}-\theta)/(1-\theta)$ wypada poza poszerzonym $I_1$, w całym środku $\Re u$ jest albo $\le-cL$, albo $\ge cL$. W pierwszym przypadku działa (215.5) z dowolnie małym $\epsilon$ na wysokiej drodze, w drugim zostajemy na wejściu. Przy brzegach $I_1$ mamy zapas na $[U_-,U_+]$ jak w LXXIX. Po wyborze $u$ droga w $w$ pozostaje drogą z LIII §3, niezależną od rozkładu ogona.

Daje to wariację $O(e^{-cR})$ także dla ogona. Z LXXIX §3, z pozostałymi zakresami rozmiarów i czasu jak tam, mamy $\limsup E_r\le c_*$. To samo rozumowanie daje wersję dla rozmiaru pomocniczego w zerze z końca LXXIX. Przy $c_*=0$ mamy $B_k=0$ i $F'(0)=-\sum_j j^\delta e^{-j^\delta}<0$ dla $F(v)=f(v^{1/k})$ na $v\ge0$. Działa LXXXI §4, co kończy ten przypadek.

## 2. Dolna osłona na środkowej karcie przy dodatnim progu

Teraz $c_*=R_k(s)>B_k$. Ustalamy $0<6\eta_1<c_*-B_k$ i $q=\lfloor r+(c_*-3\eta_1)r/(k\log r)\rfloor$. Bierzemy $I$ małych dodatnich czasów i rodzinę $C_a$ z CXXVII §1, oznaczając tamtą małą zmianę poziomu przez $\Delta$, by nie mylić jej z $\delta$. Próg odniesienia to $C_b(\theta)=B(s,0,\theta)>c_*-\eta_1$. Na krótkiej karcie wokół $s$ mamy (131.1), bo $G_x(s,c_*,0)=v_s R_k'(s)>0$, a (95.1) daje niezerową pochodną mieszaną. Poza kartą po lewej mamy stały ubytek dla małych czasów przez ścisły wzrost do $s$. Ustalamy małe stałe $h_1,h_2$ prostokątów (122.1), potem $\gamma>0$ w (215.6), szerokość $h$ karty i zakres $\Delta$ odpowiednio małe. Zatrzymujemy wszystkie $j<J$ z $s-h\le x_j=\delta\log j/T$ i dodajemy (215.6). Oznaczamy sumę tych ewaluacji i funkcjonału przez $\Lambda$.

Używamy **tej samej** holomorficznej funkcji $W(x,\theta)=e^{\mathcal P(x,\theta)}V(x,\theta)$ z (131.2) dla obu części. Dla rzeczywistych parametrów masa górna na ruchomych prostokątach, po zsumowaniu, wynosi
$$
 I(\theta,a)=\Lambda(W(\cdot,\theta))
 \quad\text{z błędem }O(e^{-cR})\quad(\Delta=o(1)). \tag{216.2}
$$
Dokładniej na prostokącie wagi $J^\delta$ wstawiamy (215.3). Z CCXV §2 po odrzuceniu $v>\gamma J$ mamy zysk $c_\gamma R$ względem górnej osłony pojedynczej wagi. Jej wysokość centralna jest $\le o(R)$ z góry. Dla każdego z $x_\pm(v)$ przenosimy prostokąt do jego własnego zespolonego środka w (131.2). W lokalnym $u$ zmiana to $O(\gamma)$, w $w$ to $O(\gamma/T)$ przez zależność $y$ od $u$ i $x$. Łączymy prostokąty jak w CXXII §3. W zmiennych $t_1,t_2$ koszt przesunięcia w osłonie kwadratowej wynosi $O(R\gamma^2+q\gamma^2/T^2)$. Zmiana centralnego działania kosztuje najwyżej $C\gamma R$ przez $\mathcal P_x=O(q)$. Boki tracą co najmniej $c\min(Rh_1^2,qh_2^2)$ przed tymi kosztami. Wybór $\gamma$ po $h_1,h_2$ wystarcza. Długość całkowania i jakobiany kosztują $e^{O(T)}$. Wniosek zachodzi również w normie na holomorficznych testach w $w$, ze wspólnym zapasem do brzegu dysku. Poza tym prostokątem wystarcza §1 z wysokością środkową $\le o(R)$ oraz stałą stratą na zewnątrz. Oznacza to osłonę reszty na pierwotnych drogach, a nie osłonę wariacji różnicy dwóch przesuniętych miar.

## 3. Dlaczego masa nie znika po dodaniu ogona

Dla $a=1$, $\theta=\theta_b+z/T$ na małym stałym dysku, normujemy jak w CXXXI,
$$
 I_z(g)=e^{-\mathcal P(s,\theta)}\Lambda(W(\cdot,\theta)g).
$$
Dla rzeczywistych $x_j$ osłona $e^{o(R)}$ wynika z (131.1). Na odcinku zespolonym nie wystarcza sama odległość $O(1/T)$. Przez (95.1), na całej używanej karcie $\Im\mathcal P_x\le-c q$ po zmniejszeniu otoczenia. Dla $v\le\gamma J$ mamy $\Re x_\pm-x_J=O((v/J)^2/T)$, $|\Im x_\pm|\asymp v/(JT)$ i $x_J-s=O(1/(qT))$. Stąd
$$
 \Re(\mathcal P(x_-,\theta)-\mathcal P(s,\theta))\le O(1)-c'R v/J,
 \quad
 \Re(\mathcal P(x_+,\theta)-\mathcal P(s,\theta))\le O(1)+C R v/J .
$$
Dla pierwszej nierówności całkujemy najpierw poziomo z kosztem $O(q(v/J)^2/T)$, potem pionowo w dół. W drugiej $d(v)\le e^{-2\pi v}$ pochłania wzrost. Zatem $\sup_z\|I_z\|\le e^{o(R)}$ także na ogonie. To samo działa przy wszystkich rzeczywistych $\theta\in I$, $|a|\le1$.

Ustalmy $\xi>0$ małe. Wybieramy $s-2\xi<x_*<s-\xi$ z siatki $x_j$. Na dysku promienia $\rho$ wokół $s$ używamy testu (132.3) z pojedynczymi zerami w pozostałych $x_j\le s-\beta\xi$ na karcie. Jest ich $O(q^{1-\beta\xi/\delta})$, a odstępy wynoszą co najmniej $c/(qT)$. Koszt iloczynu poza pierwszą potęgą to $o(R)$ w logarytmie. Potęga $m=\lceil K\xi R\rceil$ kosztuje $m\log(\rho/\xi)$ na dysku, a na $|x-s|\le2\beta\xi$ wnosi czynnik co najwyżej $(2\beta)^m$. W tym mniejszym dysku mieszczą się również **wszystkie** punkty (215.6) dla dużych rzędów. Z poprzednich osłon ich wkład oraz sumę pozostałych rzeczywistych wartości ogranicza $(2\beta)^m e^{o(R)}$. Wkład wybranego punktu ma moduł $\ge e^{-2C_1\xi R-o(R)}$ z (131.1)–(131.2). Bierzemy $K\log(1/(2\beta))>2C_1+2$. Po podzieleniu przez normę testu i wysłaniu $\xi$ do zera otrzymujemy
$$
 \log\|I_0\|=o(R),\qquad \log\max_{|z|\le a_0,\,z\in\mathbb R}|I_z(1)|=o(R).
$$
Drugi wniosek to (130.4) dla jednego $\Lambda$ niezależnego od $z$ i wspólnej fazy z CXXXI §3. Nie przypisujemy dolnej granicy samej całce po zespolonych położeniach.

## 4. Powrót do znaków

W CXXXIII §2 przyjmujemy $\Delta\downarrow0$ wolniej od wspólnego błędu w §3 i w (79.2), z $\Delta\ge T^{-1/2}$. Powyższe osłony obowiązują dla dowolnego ciągu $0\le\Delta\le\Delta_1$ w §3. Przy $a=1$ w środku dostajemy maksimum rosnące do nieskończoności, przy $a=-1$ oraz na końcowych częściach $I$ zanik. Używamy (129.1). W punkcie wyboru $\widehat\theta,a_*$ zamrażamy fizyczne prostokąty z $x_j$ i **rzeczywisty** prostokąt $x_J$ z $H_J$ przed zamianą (216.2). Przy zespolonym ruchu $|T(\theta-\widehat\theta)|\le C$ wzór (122.4) zachowuje $Y$ dokładnie. Na zamrożonym prostokącie (215.4) ogranicza wariację przez tę dla wagi $J^\delta$ razy $e^{O(T)}$. W (122.5) koszt ruchu wynosi $O(q/T^2)=o(R)$, osłona działa również na bokach, na których nadal obowiązuje (215.4). Po odjęciu obrotu z (124.2) pozostaje $e^{o(R)}$ przez (131.1) dla rzeczywistych położeń, które przy stracie $o(R)$ muszą dążyć do $s$. Używamy (216.2) na osi i CXX, CXXXIII §3 w zmiennej $w$.

Przy zmianie $q$ o $1/2$ zachowujemy stary indeks $J$ i listę. Przesunięcie $O(1/q)$ czasu oraz zmiana $p$ o $O(1)$ mieszczą się w tych samych osłonach. Przejście (125.5)–(126.2) daje dwa przeciwne znaki przy jednym $p'\le r$ i $2q'\ge2q$, więc $\liminf E_r\ge c_*-3\eta_1$. Zmniejszamy $\eta_1$ i stosujemy §1.

**Różnica klas przy tych założeniach.** Przy $k=1/4,\delta=1/6$ otrzymujemy ok. $0.239693$ zamiast pełnego maksimum ok. $0.267552$ z (214.2) przy tym samym wykładniku liczności. Dla $k>k_c$ i $0<\delta\le\sigma_z$ poprawka w tej skali zanika. W obu przypadkach $m_f(r)/r\to2$ w ramach projektu. Dowód wykorzystuje regularność dokładnego ogona i nie obejmuje dowolnych współczynników o module 1.
