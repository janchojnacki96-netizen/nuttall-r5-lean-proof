# Alfa XLIII · częstości, kolejne równe minima i rozkład wspólny

16 grudnia 2026 · [Punkt 7](STATUS.md) · [Znaki lokalne](ALFA_XXI.md) · [Błąd testu przy zerze](ALFA_XXII.md) · [Testy](check_alfa_xxxix_xliii.py)

**Projekt dowodu do audytu.** Rozwijamy Alfę XVII, części o częstości, blokach powtórzeń i szerokim oknie. Dla pełnej $\Phi(t^k)$, $k=3/2,5/2,\ldots$, mamy $B=\log4$. Dopuszczamy całą klasę [XXV §1](ALFA_XXV.md) z $B=\log(a_2/a_1)$, **z wyjątkiem** wartości zerującej wyznacznik dwóch wektorów na końcu XXV. Przyjmujemy wyniki analityczne XVIII–XXV z ich przesłankami. Części 1–3 wymagają H1 i H2, a rozkład błędu w §4 również H3. Nie przenosimy tego rachunku na progi z [XXXVIII](ALFA_XXXVIII.md), gdzie o znaku decyduje inna parzystość.

Piszemy $M_r=m_f(r)$, $b_r$ to najwyższa dolna granica uzyskana z ujemnego wrońskianu na całym dostatecznie krótkim przedziale po prawej od zera jak w XXII. Niech $g(r)=M_r-b_r$, $Y=\pi/B$, $n=\lfloor 2Y\rfloor$, $\eta=2Y-n$ oraz

$$
P(a)=\tfrac12(a\sqrt{1-a^2}+\arcsin a),\qquad
\gamma=P(\eta)+P(1-\eta)-\pi/4,\qquad
e_r=e(X(r)/2)\sim1/(k\log r).
$$

Przez $\Pr_N$ oznaczamy odsetek liczb całkowitych w $[N,2N)$. Dla każdego ustalonego całkowitego $h\ge0$

$$
\Pr_N(g\le h)=
\frac{e_N}{2Y}\left(2Y+h+\frac\pi2+(-1)^{n+h}\gamma\right)+O_h(e_N^2).
\tag{43.1}
$$

Dla dokładnej różnicy $h\ge1$ współczynnik w nawiasie zmienia się na $1+2(-1)^{n+h}\gamma$. Dla ustalonego całkowitego $d\ge1$ dostajemy ponadto

$$
\begin{aligned}
\Pr_N(M_r=M_{r+1}=\cdots=M_{r+d})&=\frac{e_N}{2Y}A_d+O_d(e_N^2),\\
A_d&=\begin{cases}
 2Y-2d+1+(-1)^n\gamma,&n\ge 2d-1,\\
 0,&n<2d-1 .
\end{cases}
\end{aligned}
\tag{43.2}
$$

Liczymy początki okien, w tym okna zachodzące na siebie. Aby policzyć początki **maksymalnych** ciągów długości dokładnie $d+1$, odejmujemy przedłużenia z lewej i prawej oraz dodajemy wspólne przedłużenie. Daje to $A_d-2A_{d+1}+A_{d+2}$ zamiast $A_d$. Przy $A_d=0$ pozostaje osłona na liczbę wyjątków.

## 1. Przejście od fazy do częstości

Niech $s=\Theta_0/(2\pi)$ i $x=X-2r$. Z [XVIII §1](ALFA_XVIII.md) oraz XXV mamy

$$
(x,s)'=v_1 e+v_2 e^2+O(e^3),\quad v_1=(-2c_*,-1/Y),\quad
\det(v_1,v_2)\ne0,\quad e'\sim-ke^2/r .
$$

Pochodne reszty rzędu $j=1,2$ po $e$ są $O(e^{3-j})$. Przypominamy argument z XVII, bo potrzebujemy błędu mniejszego od częstości samego zdarzenia. Dla każdego stałego $A>0$ rozbieżność na prostokątach w torusie $(\{X+1\},\{s\})$ wynosi $O_A(\log^{-A}N)$.

Istotnie dla całkowitego wektora $b$, $1\le H=\|b\|_\infty\le\log^D N$ oraz $F=b\cdot(x,s)$ piszemy $F'=f(e)$. Na całym bloku albo $|f'|\gtrsim H$, albo $|f''|\gtrsim H$ przez niezależność wektorów. W drugim przypadku są najwyżej dwie gałęzie monotoniczności. Usuwamy $|f-l|<\sigma=N^{-1/2}$ dla całkowitych $|l|=O(H+1)$. Na każdą taką liczbę tracimy długość $O(\sqrt{\sigma/H})$ w $e$, oddzielając w drugim przypadku część $|f'|\le\sqrt{\sigma H}$. W $r$ daje to łącznie $O(N\log^2 N\sqrt{H\sigma}+H)$ indeksów. Na reszcie monotoniczne różnice $F(r+1)-F(r)$ leżą po odrzuceniu skrajnych jednostek w przedziałach $[l+\sigma,l+1-\sigma]$. Sumowanie przez części z czynnikiem $(1-\exp(2\pi i t))^{-1}$ o wariacji $O(1/\sigma)$ kosztuje $O(H/\sigma)$ w sumie. Średnia wykładnicza jest $O_D(N^{-1/4}\log^{C_D}N)$.

Biorąc splot wskaźnika prostokąta poszerzonego lub zwężonego o $\delta=\log^{-A-1}N$ z iloczynem dwóch jąder Fejéra stopnia $L=\lceil\log^{2A+4} N\rceil$ dostajemy osłony po dodaniu lub odjęciu $O(1/(L\delta))$ przez całkowanie $1/(4Lt^2)$ poza $\delta$ na półokresie. Wkład niezerowych częstości jest co najwyżej powyższą osłoną średniej razy $O(L^2)$ dla $D>2A+4$. Dowodzi to oszacowania na prostokątach. Dla obszarów o brzegach złożonych z ograniczonej liczby krzywych o ograniczonej długości wystarcza siatka o boku porównywalnym z $e_N^2$ i np. $A=9$. Koszt komórek brzegowych jest $O(e_N^2)$ przez podział krzywych na łuki długości boku. Koszt rozbieżności dla $O(e_N^{-4})$ komórek jest mniejszy.

## 2. Cienkie pasy i dokładność testu przy zerze

Dla $m=X+a_0$ z ograniczonym $a_0$, każdy niedodatni test do rozmiaru $r$ wymaga z (21.5) ograniczonych $l=r-p$, $y=q e(q)\theta$ oraz $\nu=(\Theta-\Omega)/(Be_r)$, gdzie $q=m/2$ i $\Omega$ jest nieparzystą wielokrotnością $\pi$. Po dodatnim normowaniu znak wyznacza

$$
(a_0+2l+2y)^2+\nu^2-1+O(e_r),\quad
\Theta(0)=\Theta_0-Be_r a_0+O(e_r^2),\quad
\partial_y\Theta=-2B+O(e_r).
\tag{43.3}
$$

Przy $g\le h$ mamy ujemny test brzegowy na $m=M_r-1-O(h)$, stąd przez (25.1) i (43.3) jesteśmy w pasie $|\Theta_0-\Omega|=O_h(e_r)$. Rozważmy pas dowolnie dużej stałej szerokości w zmiennej $z$ i oznaczmy

$$
u=\{X+1\},\quad z=\frac{\Theta_0-\Omega}{Be_r},\quad
m_i=\lfloor X+1\rfloor-i,\quad d_i=1-u-i,\quad J=\lceil 2Y-u\rceil .
$$

Dla $i\ge0$ niech $w_i=\sqrt{1-(1-u)^2}$ dla parzystych $i$, $w_i=\sqrt{1-u^2}$ dla nieparzystych, $L_i=d_i-w_i$, $U_i=d_i+w_i$. Pomijamy poniżej dokładnie opisane pasy błędu. Poziomy $i<0$ są dobre przez (25.1) i (43.3). Dla $i\ge0$ przy $y=0$ najmniejszy moduł $d_i+2l$ otrzymujemy dla $l=\lfloor i/2\rfloor$. Zatem test brzegowy zawodzi dla $L_i<z<U_i$. Poza pasami znaki w zerze są ścisłe i decydują o znaku po prawej.

W całym teście musi być $y=aY+O(e_r)$, $a\ge0$ całkowite. Dla $a=0$ druga współrzędna maleje od $z-d_i+O(e_r)$, więc po optymalizacji pozostaje $z>L_i$. Przy dodatniej wartości początkowej można trafić w zero w odległości $O(e_r)$, przy ujemnej jej moduł rośnie. Zmiana pierwszej współrzędnej jest $O(e_r)$. Dla $a=1$ można ustawić drugą współrzędną na zero przez przesunięcie w obie strony. Pierwszy dopuszczalny indeks to $J$, gdyż $0\le d_J+2Y\le1$, a dla $i<J$ mamy $d_i+2Y>1$. Późniejsze trafienia nie mogą tego wyprzedzić.

Oba ciągi końców maleją i sąsiednie przedziały nachodzą na siebie, bo $w_i+w_{i+1}\ge1$ i $|w_i-w_{i+1}|\le1$. Najwyższy zły poziom ma więc indeks

$$
D(z,u)=\#\{0\le i<J:z<L_i\},\qquad M_r=1+\lfloor X+1\rfloor-D(z,u).
\tag{43.4}
$$

Wystarczają ścisły znak dodatni powyżej i jeden ujemny w tym miejscu, przez [XXI §1](ALFA_XXI.md). Gdy $z<U_0$, pierwszy zły test brzegowy ma indeks równy pierwszemu $i$ z $z>L_i$, o ile sięgniemy do niego. Przy $z>U_0$ w rozważanym oknie go nie ma. Stąd $g\le h$ wtedy i tylko wtedy, gdy $L_{J+h}<z<U_0$. Potrzeba skończenie wielu $i$ do $J+h$.

**Oszacowanie błędu.** Usuwamy $u$ w odległości $\le C e_N$ od $0,1,\eta$ wewnątrz pasa oraz
$|(z-d_i)^2-w_i^2|\le C e_N$ dla rozważanych indeksów. Pierwsze wycięcie gwarantuje zapas dla $J$, $i<0$ i dla testu przy wyzerowaniu drugiej współrzędnej. Drugie rozstrzyga pozostałe kwadraty z (43.3). Zamiast otoczeń stałej szerokości $O(\sqrt{e_N})$ przyjmujemy faktyczną łączną szerokość w $z$ co najwyżej $C'e_N/(w_i+\sqrt{e_N})$ przez różnicę pierwiastków. Jej całka po $u$ jest $O(e_N)$, gdyż $1/w_i$ jest całkowalne. Przy przejściu do $\{s\}$ mnożymy przez $e_r/(2Y)$, a zamiana $e_r$ na $e_N$ na tym bloku kosztuje $O(e_N^2)$ w tej skali. Pasy mają po kawałkach brzegi o ograniczonej długości przez monotoniczność pierwiastków. Z §1 całkowity koszt wynosi $O_h(e_N^2)$. Pole główne to

$$
\frac{e_N}{2Y}\int_0^1 (J+h+w_0+w_{J+h})\,du .
$$

Mamy $J=n+1$ do $\eta$, potem $J=n$. Całki trzech składników to $2Y+h$, $\pi/4$ i $\pi/4+(-1)^{n+h}\gamma$. Otrzymujemy (43.1), także dla $\eta=0$ i $n=0$.

## 3. Równe minima kolejnych rzędów

Poza pasem $|\Theta_0-\Omega|\le C_d e_N$ dla dostatecznie dużego $C_d$ przez wszystkie $d$ kroków mamy to samo przejście fazy w (21.6). W klasie XXV używamy tam ograniczenia $|a_0|\le 4+2Y$ zamiast 8. Liczba $X+1-2Y\{s-1/2\}$ rośnie w jednym kroku o $2+O(e_N)$, a obie granice w (21.6) są sufitami tej liczby z błędem wewnątrz $O(e_N)$. Przyrost minimum jest zatem co najmniej 1, także gdy sufit jest niepewny.

W pasie używamy wspólnej $\Omega$ dla rzędów $r+j$, $0\le j\le d$. Z §1

$$
u_{r+j}=u+O_d(e_N),\quad z_{r+j}=z-2j+O_d(e_N),\quad
\lfloor X(r+j)+1\rfloor=\lfloor X(r)+1\rfloor+2j
$$

po usunięciu brzegów $u$ jak w §2. W (43.4) zachowujemy to samo $J$. Aby porównać progi, wycinamy pasy z §2 także dla $z-2j$. Kwadraty zmieniają się o $O_d(e_N)$, ponieważ $w_i^2$ ma ograniczoną pochodną. Koszt to nadal $O_d(e_N^2)$. Wobec monotoniczności $M$ równość wszystkich minimów jest równoważna równości skrajnych. Przez (43.4) oznacza to dokładnie $2d$ punktów $L_i$, $0\le i<J$, w $(z-2d,z)$.

Mamy $L_i-L_{i+2}=2$, więc więcej punktów się nie mieści. Dla $J\ge2d$ wybieramy pierwszy indeks $i$ bloku $2d$ punktów. Przedział dla $z$ ma długość $2d+L_{i+2d-1}-L_i=1+w_i-w_{i+1}$. Te przedziały są rozłączne poza końcami przez rozstaw co dwa. Suma długości to $J-2d+1+w_0-w_{J-2d+1}$, co daje zero również przy $J=2d-1$. Przy $n<2d-1$ nie ma żadnego bloku. W pozostałym przypadku całkowanie jak w §2 daje (43.2).

Dla pełnej theta $2Y=4.53236\ldots$, $\gamma=0.170608\ldots$. Przy $k=3/2$ liczba rzędów do $R$, dla których sam test brzegowy wskazuje minimum, wynosi asymptotycznie $0.92281059\ldots\,R/\log R$. Liczby początków par i trójek równych minimów mają odpowiednio współczynniki $A_1/(3Y)$ i $A_2/(3Y)$ przy $R/\log R$. Początki czwórek to $O(R/\log^2R)$. Przejście od bloków do tej postaci uzyskujemy sumując dyadycznie. Bloki poniżej $\sqrt R$ są zaniedbywalne, na pozostałych $e_N\ll e_R$, a dla każdego ustalonego $N/R>0$ mamy $e_N/e_R\to1$.

W tym przykładzie można jeszcze wykluczyć wszystkie czwórki od pewnego rzędu. Ogólnie przez (25.1) mamy $M_{r+d}-M_r>2d-2Y-1+o(1)$ przy stałym $d$. Dla $B=\log4$ i $d=3$ prawa strona ma dodatnią granicę. Ponieważ $A_1-A_2=2$, udział trójek wśród maksymalnych bloków powtórzeń wynosi w granicy $A_2/2=0.85148\ldots$ zgodnie z Alfą XVII, tw. 3a. Z liczenia na blokach i sumowania przy zachowaniu wspólnej wagi $e_N$ w liczniku i mianowniku dostajemy błąd $O(1/\log R)$ tego udziału. Nie znamy stałej w reszcie. To nie jest udział trójek wśród wszystkich rzędów.

## 4. Położenie i łączna długość przedziałów ujemnego znaku

Na poziomie $m=M_r-1$ oznaczmy przez $\mathcal B_r$ zbiór $t\ge0$, gdzie co najmniej jeden $T_{p,m}(t)$, $p\le r$, jest ujemny. Niech $q=m/2$, $T_q=(L(q,0)/b_0)^{1/k}$, $U_r=\{s-1/2\}$ i $V_r=\{X+1-2YU_r\}$. Dla dwóch niezależnych jednostajnych zmiennych $U,V$ na $[0,1]$ otrzymujemy zbieżność według częstości na blokach oraz do $R$

$$
\left(e_r g(r),\ M_r-X(r),\ \frac{q}{T_q}|\mathcal B_r|\right)
\ \Longrightarrow\
\left(2Y(1-U),\ 2-2YU-V,\ W_Y(V)\right),
\tag{43.5}
$$

$$
W_Y(v)=\sum_{a\ge0:\ 2aY<v}\sqrt{1-(1-v+2aY)^2}.
$$

W szczególności pierwsza i trzecia współrzędna są w granicy niezależne. Gdy $2Y\ge1$ wystarcza sam wyraz $a=0$. Dla $2Y<1$ mogą występować następne okna. W tym zakresie pominięcie ich zmieniałoby nawet średnią długość.

Rzeczywiście przez §1 para $(U_r,V_r)$ ma rozkład graniczny jednostajny na kwadracie. Jest to przesunięcie jednej współrzędnej zależne od drugiej i zachowuje pole. Pomijamy odległości $O(e_N)$ od brzegów obu współrzędnych oraz $|V_r-2aY|\le C e_N$ dla skończenie wielu $2aY\le1$. Koszt to $O(e_N)$ przez §1. Z (21.6) mamy $M_r=1+\lfloor X+1-2YU_r\rfloor$, zaś z [XXII (22.7)](ALFA_XXII.md) po pominięciu dalszych $O(Ne_N)$ rzędów mamy $e_rg(r)=2Y(1-U_r)+O(e_N)$.

Każde ujemne miejsce musi mieć $y=YU_r+aY+O(e_N)$ dla całkowitego $a\ge0$ przez (43.3). Pierwsza współrzędna w (43.3) to $1-V_r+2aY+2l+O(e_N)$, co wymusza $l=0$ i $2aY<V_r$ poza wyjątkami. Dla każdego takiego $a$ istnieje dokładnie jedno trafienie fazy $y_a$ w jego otoczeniu przez osłonę pochodnej. W odległości $O(e_r)$ od niego mamy $\nu=-2(y-y_a)/e_r+O(e_r)$. Przedziały o środku $y_a$ i promieniach

$$
\frac{e_r}2\sqrt{\max(0,1-(1-V_r+2aY)^2\pm C e_r)}
$$

ograniczają z dołu i góry zbiór ujemny w tym oknie. Różnica długości jest $O(e_r^{3/2})$. Poszczególne okna są oddalone o stałą. Z równania $L+\log L=\log(q/(ka_1))-\log(1-\theta)$ i $y=q e(q)\theta$ otrzymujemy $dt/dy=T_q/(q e(q))(1+O(1/q))$ na ograniczonym zakresie, przy $e(q)/e_r=1+O(e_r/r)$. To daje trzecią współrzędną z błędem $O(\sqrt{e_r})$. Na wyjątkach (43.3) i lokalizacja wciąż dają $O(1)$ po przeskalowaniu długości. Przejście do rozkładu granicznego wynika przez całkowanie ciągłych funkcji testowych i sumowanie bloków.

**Zależności.** Gdyby pojawiła się luka tylko w H3, dotyczyłaby w tym tekście pierwszej współrzędnej (43.5). Współczynniki (43.1)–(43.2) oraz dwie pozostałe współrzędne wymagają pełnej lokalizacji H2 na półosi. Świadectwo w skończonej liczbie rzędów nie potwierdza żadnego z tych praw częstości.
