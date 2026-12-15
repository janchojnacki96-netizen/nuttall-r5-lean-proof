# Jądro Sry. Dolna granica z szeregu theta

Etap 35 · 14 grudnia 2026 · Dowód analityczny do niezależnego audytu

## Co daje ten argument

Dla każdej dostatecznie dużej macierzy pochodnych w zerze znajdujemy **minor główny o rozmiarze proporcjonalnym do rozmiaru macierzy**, którego znormalizowany moduł jest co najmniej \(\exp(-Cs^2)\), gdzie \(s\) to rozmiar minora. Można zostawić luki w indeksach. Wystarczy to do zastosowania eliminacji z etapu 34, ponieważ tę eliminację można przenieść na wszystkie minory naraz.

W połączeniu z oszacowaniami momentów z wcześniejszych etapów dostajemy
\[
 \boxed{\quad m_{\rm Sra}(r)\ \ge\ 2r-O\!\left(\frac{r}{\log\log r}\right),
 \qquad \liminf_{r\to\infty}\frac{m_{\rm Sra}(r)}r\ge2.\quad} \tag{A}
\]
Nie używamy RH. Dowód dolnej osłony minora w §§1–5 jest samodzielny. W §§6–8 podajemy pełne przejście do (A), z wyszczególnieniem wcześniejszych wejść analitycznych. Dodatek na końcu podaje drugą, skróconą weryfikację tych wejść. Dowód nie był formalizowany w Lean ani niezależnie zrecenzowany.

Nie otrzymujemy tu oszacowania od dołu dla każdego ustalonego bloku kolejnych indeksów ani górnej granicy z tym samym współczynnikiem 2. Stałe w (A) są asymptotyczne. W szczególności nie poprawiamy w ten sposób liczbowego certyfikatu dla rzędów 100–630.

## 1. Macierz i twierdzenie o minorach

Zachowujemy
\[
 b=\pi/8,\quad \rho=b^2,\qquad
 S(t)=\Phi(\sqrt t),\quad
 \Phi(u)=e^u\sum_{m\ge1}x_m(2x_m-3)e^{-x_m},\qquad x_m=\pi m^2e^{4u}.
\]
Niech \(a_{-j}=(-1)^j S^{(j)}(0)\) dla \(j\ge0\). Definiujemy rzeczywistą macierz symetryczną
\[
 A^{(p)}_{ij}=\frac{\rho^{i+j}}{i!j!}a_{-i-j},\qquad 0\le i,j<p.
\]
Dla pierwszych \(s\) indeksów moduł wyznacznika jest dokładnie \(Z_{s,0}\) z etapu 34.

**Twierdzenie 1.** Istnieją stałe \(\eta>0,C>0\), takie że dla wszystkich dostatecznie dużych \(p\) zachodzą dwa stwierdzenia.

1. Co najmniej \(\eta p\) wartości osobliwych \(A^{(p)}\) jest nie mniejszych niż \(e^{-Cp}\).
2. Istnieje \(E\subset\{0,\ldots,p-1\}\), \(|E|=s\ge\eta p\), dla którego
\[
 \boxed{
 \left|\det A^{(p)}[E,E]\right|
 = \frac{\rho^{2\sum_{j\in E}j}}{\prod_{j\in E}(j!)^2}
   \left|\det[a_{-i-j}]_{i,j\in E}\right|
 \ge e^{-Cs^2}.} \tag{1}
\]
Możemy zmniejszać \(\eta\) i zwiększać \(C\). Inne dodatnie stałe oznaczamy \(c,C\), również ze zmiennymi wartościami. Zapis \(f\lesssim g\) oznacza \(f\le Cg\), a \(f\asymp g\) obie takie nierówności.

**Pomysł.** Blisko brzegu zespolonego obszaru regularności można jednocześnie zmierzyć całkowitą energię jądra i maksymalną energię przenoszoną w jednym kierunku. Współrzędna, w której szereg theta jest sumą wykładniczą, pozwala oszacować tę drugą wielkość za pomocą rozdzielenia kwadratów \(m^2\). Nieliniowe przejście do zmiennej \(t\) daje dodatkowe skupienie wzdłuż przekątnej. Oba efekty są potrzebne. Następnie przenosimy oszacowanie na skończoną tablicę pochodnych. W tym kroku ważne jest zachowanie rozmiaru proporcjonalnego do liczby potrzebnych kierunków.

## 2. Sprowadzenie do pionowej prostej

Dla \(|\Im u|<b\) szereg jest zbieżny lokalnie jednostajnie ze wszystkimi pochodnymi. Funkcja
\(H(u)=e^u\sum_{k\in\mathbb Z}\exp(-\pi k^2 e^{4u})\)
jest parzysta ze wzoru Poissona dla Gaussa na osi rzeczywistej i przedłużenia analitycznego. Ponieważ \(H''-H=16\Phi\), również \(\Phi\) jest parzysta. Dlatego S jest jednoznaczna i holomorficzna w wypukłym obszarze
\[
 \Omega=\{t:\ B(t)=\Re t+\rho-(\Im t)^2/(4\rho)>0\}.
\]
Istotnie \(B((a+iy)^2)=(b^2-y^2)(1+a^2/b^2)\). Definiujemy na prawej półpłaszczyźnie
\[
 \tau(z)=(\log z)^2/16,\qquad
 K(z,w)=S\!\left(\frac{\tau(z)+\tau(w)}2\right),
\]
z główną gałęzią logarytmu. Oba obrazy leżą w \(\Omega\), podobnie jak ich średnia. W szczególności K jest holomorficzne w obu zmiennych.

Na brzegu \(z=iv\), \(v>0\), mamy \(\tau(iv)=(\log(v)/4+ib)^2\). Użyjemy tożsamości
\[
 B((t+t')/2)=\frac{B(t)+B(t')}2+\frac{(\Im t-\Im t')^2}{16\rho}. \tag{2}
\]
Na dowolnym ustalonym zwartym przedziale dodatnich v i dla małych \(x\ge0\) zachodzi \(B(\tau(x+iv))\asymp x\). Pochodna \(\Im\tau(iv)\) względem v wynosi \(b/(2v)>0\). Dla \(z=x+iv,\ w=y+iv'\) blisko tego odcinka z (2) wynika
\[
 B((\tau(z)+\tau(w))/2)\asymp x+y+(v-v')^2. \tag{3}
\]
Przy różnych x i y do dolnej granicy używamy \(|v-v'|\le C(|\Im\tau(z)-\Im\tau(w)|+x+y)\).

W pobliżu przekątnej tego odcinka wybieramy lokalny pierwiastek średniej z dodatnią częścią urojoną, zgodny na przekątnej z \(\log z/4\). Nie ma tam zera pod pierwiastkiem. Piszemy
\[
 W(z,w)=\exp\left(4\sqrt{(\tau(z)+\tau(w))/2}\right).
\]
Wówczas \(\Re W\asymp x+y+(v-v')^2\), ponieważ w tej okolicy \(\cos(4\Im\sqrt t)\asymp b-\Im\sqrt t\). Moduł W jest ograniczony z góry i oddzielony od zera. Dokładna suma to
\[
 K(z,w)=W^{1/4}\sum_{m\ge1}
   (2\pi^2m^4 W^2-3\pi m^2W)e^{-\pi m^2 W}. \tag{4}
\]
Na pozostałej zwartej części par z rozdzielonymi v i \(v'\) jądro jest jednostajnie ograniczone przez (2). Dodatkowo sama suma modułów w (4) daje oszacowanie
\[
 |K(z,w)|\lesssim (x+y+(v-v')^2)^{-5/2} \tag{5}
\]
w okolicy odcinka. Wynika ono z \(\sum m^4 e^{-c m^2 a}\lesssim a^{-5/2}\) dla \(0<a\le1\), np. przez porównanie z całką na obu stronach maksimum.

## 3. Dwa różne oszacowania tej samej sumy

Niech \(J\) będzie ustalonym domkniętym przedziałem dodatniej długości w \((0,\infty)\), \(0<\epsilon\ll1\). Rozpatrujemy operator na zespolonym \(L^2(J,dv)\) o jądrze
\[
 K_\epsilon(v,v')=K(\epsilon+iv,\epsilon+iv').
\]
Przez \(\|\cdot\|_2\) dla jądra oznaczamy normę Hilberta–Schmidta, czyli pierwiastek z całki z kwadratu modułu po obu zmiennych. Przez \(\|\cdot\|_{\rm op}\) oznaczamy normę operatorową. Wykażemy
\[
 \boxed{\quad c\epsilon^{-4}\le\|K_\epsilon\|_2^2\le C\epsilon^{-4},
 \qquad \|K_\epsilon\|_{\rm op}\le C\epsilon^{-3/2}.\quad} \tag{6}
\]

### 3.1. Oszacowania z góry

Piszemy \(u=(v+v')/2,\ d=v-v'\). Jakobian ma moduł 1. Odcinamy gładko do małego stałego otoczenia \(d=0\) oraz do nieco większego przedziału w u, z odcięciem równym 1 nad potrzebną częścią. Poza tym otoczeniem na \(J^2\) obie normy są ograniczone. Część odciętą przedłużamy na \(\mathbb R^2\). Z symetrii i z \(W(z,z)=z\)
\[
 W=\epsilon+iu+d^2 R_\epsilon(u,d),\qquad
 \Re W\ge c(\epsilon+d^2),
\]
gdzie R i każda ustalona liczba pochodnych są jednostajnie ograniczone. R nie musi mieć określonego znaku części urojonej.

Wkład m w (4) po odcięciu piszemy jako
\[
 m^4 e^{-i\pi m^2u} B_{m,\epsilon}(u,md).
\]
Dla dowolnych stałych nieujemnych \(a,j,D\) mamy
\[
 |\partial_u^a\partial_q^j B_{m,\epsilon}(u,q)|
 \le C_{a,j,D} e^{-c\epsilon m^2}(1+|q|)^{-D}.
\]
Rzeczywiście wykładnik po zdjęciu oscylacji to \(-\pi(m^2\epsilon+q^2 R_\epsilon(u,q/m))\). Pochodne wnoszą najwyżej wielomiany w q, a moduł wykładnika po eksponencjacji maleje jak \(e^{-c(m^2\epsilon+q^2)}\). Nośnik w u mieści się w ustalonym przedziale.

Transformujemy operator unitarną transformacją Fouriera, ze znakami \(-i\xi v+i\zeta v'\) w jądrze. Po zmianie \(q=md\) i całkowaniu przez części w u i q moduł jego m-tego składnika jest najwyżej
\[
 C m^3 e^{-c\epsilon m^2}(1+|\xi-\zeta+\pi m^2|)^{-4}
   (1+|\xi+\zeta|/m)^{-4}. \tag{7}
\]
Istotne jest, że środek częstotliwości przesuwa się w **różnicy** \(\xi-\zeta\). Dla stałego \(\xi\), po podstawieniu \(a=\xi-\zeta+\pi m^2\), mamy \(\xi+\zeta=2\xi+\pi m^2-a\). Zwiększając w (7) pierwszą potęgę z 4 do 8 i stosując nierówność trójkąta, po scałkowaniu po \(\zeta\) otrzymujemy
\[
 C m^3 e^{-c\epsilon m^2}(1+|2\xi+\pi m^2|/m)^{-4}.
\]
Dla dowolnej rzeczywistej liczby h suma \(\sum_{m\ge1}(1+|m^2-h|/m)^{-4}\) jest jednostajnie ograniczona. Dla \(h\ge0\) używamy \(|m^2-h|/m\ge|m-\sqrt h|\), a dla \(h<0\) dolnej granicy m. Wystarczy więc wziąć supremum \(m^3 e^{-c\epsilon m^2}\lesssim\epsilon^{-3/2}\). Dla kolumn argument jest identyczny z odwróceniem znaku częstotliwości. Test Schura daje drugą część (6).

Dla normy Hilberta–Schmidta korzystamy z jednostajnego ograniczenia sumy \(\sum_m(1+|\xi-\zeta+\pi m^2|)^{-4}\), wynikającego już ze stałego odstępu między środkami. Nierówność Cauchy’ego–Schwarza z tymi wagami, a potem całka w \(\xi-\zeta,\xi+\zeta\), dają
\[
 \|K_\epsilon\|_2^2\lesssim 1+\sum_{m\ge1}m^7 e^{-2c\epsilon m^2}
 \lesssim\epsilon^{-4}.
\]
Czynnik m ponad \(m^6\) pochodzi z całki w drugiej zmiennej częstotliwościowej.

### 3.2. Dolna granica mimo oscylacji

Używamy gładkiej wagi \(0\le\chi(u)\le1\), niezerowej, o nośniku zwartym we wnętrzu J, oraz \(|d|\le\sqrt\epsilon\). Przy małym \(\epsilon\) odcięcie z §3.1 jest tutaj równe 1. Rozwijamy kwadrat modułu i całkujemy z wagą \(\chi\) w u. Dla każdego takiego d suma składników diagonalnych jest co najmniej
\[
 c\sum_{\epsilon^{-1/2}\le m\le2\epsilon^{-1/2}}m^8
 \ge c'\epsilon^{-9/2}.
\]
W tym paśmie \(m^2\Re W\le C\), a moduł \(W^{1/4}(2\pi^2 W^2-3\pi W/m^2)\) jest oddzielony od zera. Dla \(m\ne l\) dwa całkowania przez części w u ograniczają sumę modułów całek mieszanych przez
\[
 C\sum_{m\ne l}\frac{m^4l^4e^{-c\epsilon(m^2+l^2)}}{|m^2-l^2|^2}
 \le C'\sum_m m^6 e^{-c\epsilon m^2}
 \lesssim \epsilon^{-7/2}.
\]
W drugiej nierówności bierzemy \(m>l\), stosujemy \(m+l\ge m\) i sumujemy \((m-l)^{-2}\). Pochodne amplitud są kontrolowane w §3.1. Wyrazy mieszane kosztują zatem najwyżej stałą razy \(\epsilon\) względem uzyskanej dolnej granicy. Całkowanie po d daje pierwszą część (6).

**Wniosek.** Dla dowolnego operatora R rzędu co najwyżej r, przez rzut ortogonalny na jego obraz,
\[
 \|K_\epsilon-R\|_2^2\ \ge\ \|K_\epsilon\|_2^2-r\|K_\epsilon\|_{\rm op}^2. \tag{8}
\]
W szczególności przy \(r\le c_0/\epsilon\) błąd w normie Hilberta–Schmidta wynosi co najmniej \(c_1\epsilon^{-2}\) dla pewnych stałych \(c_0,c_1>0\).

## 4. Powrót do pochodnych w zerze bez straty logarytmu

Ten krok jest istotny. Oszacowanie błędu tylko przez supremum jądra na brzegu mogłoby wymagać dodatkowego czynnika \(\log(1/\epsilon)\) w liczbie współczynników.

Ustalmy \(J=[1{,}1,1{,}9]\) i otwarty wielokąt
\[
 D=\{z=x+iy:0<x<2,\ 1-2x<y<2\}.
\]
Punkt 1 leży w D. Niech \(q:D\to\mathbb D\) będzie odwzorowaniem konforemnym na dysk jednostkowy z \(q(1)=0\), istniejącym z twierdzenia Riemanna. Korzystamy z trzech elementarnych własności.

* Na \(z=\epsilon+iv,\ v\in J\), zachodzi \(|q(z)|\le 1-c_2\epsilon\). Istotnie dyski o dostatecznie małym stałym promieniu a i środkach \(a+iv\) leżą w D. Moduły q w środkach mają wspólną górną granicę \(q_0<1\). Lemat Schwarza po złożeniu z automorfizmem dysku daje osłonę \((q_0+1-\epsilon/a)/(1+q_0(1-\epsilon/a))\).
* W całym D mamy \(|q(z)|\ge|(z-1)/(z+1)|\) przez zastosowanie lematu Schwarza do złożenia \(q^{-1}\) z odwzorowaniem prawej półpłaszczyzny na dysk. W szczególności na \(x=\delta\) mamy \(|q|\ge1-2\delta\).
* Gdy z zbliża się do brzegu D, \(|q(z)|\to1\), gdyż przeciwobraz każdego domkniętego dysku o promieniu mniejszym od 1 jest zwarty w D.

Bierzemy \(\delta=\kappa\epsilon\) z małym ustalonym \(\kappa>0\). Całkujemy po dodatnio zorientowanym brzegu \(\Gamma\) wielokąta
\[
 \delta<x<2-\lambda,\qquad 1-2x+\lambda<y<2-\lambda,
\]
gdzie \(0<\lambda<\delta\) wybieramy tak małe, by na trzech bokach poza \(x=\delta\) mieć \(|q|\ge1-2\delta\). Poprzednie własności zapewniają dla małego \(\kappa\)
\[
 \sup_{v\in J,\,\zeta\in\Gamma}|q(\epsilon+iv)/q(\zeta)|
 \le e^{-c_3\epsilon}. \tag{9}
\]
Punkty docelowe leżą wewnątrz konturu, podobnie jak 1.

**Dwie jednostajne normy.** Na \(\Gamma\) stosujemy długość łuku. Mamy
\[
 \|K\|_{L^2(\Gamma\times\Gamma)}\le C\delta^{-2},\qquad
 \left\|f\mapsto \frac{1}{2\pi i}\int_\Gamma
 \frac{f(\zeta)\,d\zeta}{\zeta-(\epsilon+iv)}\right\|_{L^2(\Gamma)\to L^2(J)}
 \le C. \tag{10}
\]
Dla pierwszej nierówności na dwóch pionowych lewych bokach stosujemy górną granicę z (6) na wspólnym większym przedziale np. \([1/2,5/2]\). Boki, na których x jest oddalone od 0, dają ograniczone wkłady dzięki (2) i zwartości. Dla pary z jednym bokiem nachylonym lub poziomym blisko lewego końca, a drugim lewym pionowym, z (5) całka z kwadratu jest najwyżej
\[
 C\int_\delta^{c_4}\int_{\mathbb R}
  (x+\delta+t^2)^{-5}\,dt\,dx\lesssim\delta^{-7/2}.
\]
Na dwóch bokach niepionowych w tej okolicy wystarcza \(C\int_\delta^{c_4}\int_\delta^{c_4}(x+y)^{-5}\,dx\,dy\lesssim\delta^{-3}\). Wszystkie osłony są jednostajne w \(\lambda\). W drugiej nierówności (10) trzy pozostałe boki są w dodatniej stałej odległości od punktów docelowych. Na lewym boku przedłużamy dane zerami na prostą. Otrzymujemy z dokładnością do znaku splot z jądrem Cauchy’ego dla odległości \(\epsilon-\delta\). Jego mnożnik Fouriera ma moduł najwyżej 1, co wynika np. z \(1/(a+it)=\int_0^\infty e^{-a\xi-it\xi}\,d\xi\) dla \(a>0\) i wzoru Plancherela.

**Operator obcięcia.** Dla funkcji holomorficznej wewnątrz i na konturze, przy \(z=\epsilon+iv\), niech
\[
 P_p f(z)=\frac{1}{2\pi i}\int_\Gamma
 \frac{1-(q(z)/q(\zeta))^p}{\zeta-z}f(\zeta)\,d\zeta .
\]
Operator ten zależy tylko od pierwszych p współczynników Taylora w punkcie 1. Dokładniej,
\[
 P_p f(z)=\sum_{j=0}^{p-1}b_{p,j}(z)[(\zeta-1)^j]f(\zeta),
 \qquad
 b_{p,j}(z)=-q(z)^p\operatorname{Res}_{\zeta=1}
 \frac{(\zeta-1)^j}{q(\zeta)^p(\zeta-z)}. \tag{11}
\]
W istocie czynnik w liczniku usuwa biegun przy \(\zeta=z\), a jedynym pozostałym biegunem jest 1. Współczynniki \(b_{p,j}\) spełniają \(\sup_{v\in J}|b_{p,j}(\epsilon+iv)|\le e^{Cp}\), jak widać po obliczaniu residuum na małym stałym okręgu wokół 1, oddalonym od wszystkich z. Potrzebna jest wyłącznie (11).

Niech \(\mathcal C\) oznacza drugą mapę z (10), a \(\mathcal E_p=\mathcal C-P_p\). Z (9)–(10) otrzymujemy
\(\|\mathcal E_p\|\le C e^{-c_3 p\epsilon}\), gdyż mnożymy przed i po \(\mathcal C\) przez \(q^{-p}\) i \(q^p\) na odpowiednich zbiorach. Stosujemy mapy w obu zmiennych. Wzór Cauchy’ego daje \((\mathcal C\otimes\mathcal C)K=K_\epsilon\). Z rozpisania różnicy iloczynów, przez (10), mamy
\[
 \|K_\epsilon-(P_p\otimes P_p)K\|_2
 \le C e^{-c_3p\epsilon}\epsilon^{-2}. \tag{12}
\]
Stała pochłania ustalone \(\kappa^{-2}\). Używamy tu tylko osłony normy na \(L^2\) najpierw w jednej, a następnie w drugiej zmiennej.

**Powiązanie z macierzą.** W otoczeniu zera połóżmy \(g(x)=-\tau(1+x)/(2\rho)\). Z \(g(0)=0\) dostajemy
\[
 K(1+x,1+y)=\sum_{i,j\ge0} A_{ij}g(x)^i g(y)^j .
\]
Współczynniki o obu stopniach poniżej p tworzą macierz \(D_p A^{(p)}D_p^{\mathsf T}\), gdzie \((D_p)_{li}=[x^l]g(x)^i\). Norma \(D_p\) jest co najwyżej \(e^{Cp}\) z oszacowania Cauchy’ego na stałym małym okręgu. Nie odwracamy tej macierzy, co jest ważne, bo \(g'(0)=0\). Z (11) dostajemy
\[
 (P_p\otimes P_p)K=\mathcal B_p A^{(p)}\mathcal B_p^{\mathsf T},
 \qquad \|\mathcal B_p\|_{\ell^2_p\to L^2(J)}\le e^{C_5 p}. \tag{13}
\]
Tutaj \(\mathcal B_p\) ma kolumny \(\sum_l b_{p,l}D_{li}\). Transpozycja w jądrze jest bez sprzężenia, a jej norma jest taka sama jak normy operatora sprzężonego.

Teraz wybieramy stałą \(D_0\) tak dużą, by \(Ce^{-c_3D_0}<c_1/3\) w (12), i kładziemy \(\epsilon=D_0/p\). Gdyby liczba wartości osobliwych \(A^{(p)}\) co najmniej \(e^{-(2C_5+1)p}\) wynosiła najwyżej \(c_0/\epsilon\), można by pozostałe usunąć. W (13) kosztowałoby to w normie Hilberta–Schmidta najwyżej \(\sqrt p\,e^{-p}\). Razem z (12) przeczyłoby to (8). Stąd pierwsza teza twierdzenia 1.

## 5. Jeden zbiór indeksów po obu stronach

Przez oszacowanie Cauchy’ego dla S w zerze na promieniu \(\rho/2\) i \(\binom{i+j}{i}\le 2^{i+j}\) mamy \(\|A^{(p)}\|\le e^{C_6p}\). Ponieważ A jest rzeczywista symetryczna, wartości osobliwe są modułami wartości własnych \(\lambda_j\). Niech co najmniej \(\eta_0p\) z nich będzie \(\ge e^{-C_7p}\). Kładąc \(T=e^{(C_7+1)p}\), otrzymujemy
\[
 |\det(I+iT A^{(p)})|
 =\prod_j\sqrt{1+T^2\lambda_j^2}\ge e^{\eta_0 p^2}.
\]
Rozwinięcie po minorach głównych ma \(2^p\) składników. Dla pewnego E zachodzi więc
\[
 T^s|\det A^{(p)}[E,E]|\ge 2^{-p}e^{\eta_0p^2},\qquad s=|E|.
\]
Lewa strona jest najwyżej \(\exp((C_6+C_7+1)ps)\). Stąd \(s\ge\eta p\) dla ustalonego \(\eta>0\) i dużego p. Po podzieleniu przez \(T^s\) dostajemy (1). To kończy dowód twierdzenia 1.

W przykładzie z etapu 34 dla \(\sum_{m\ge1}e^{-m^2(t+\rho)}\) brak dodatniego składnika proporcjonalnego do \((v-v')^2\) w części rzeczywistej argumentu po uśrednieniu dwóch punktów brzegu. W (7) nie uzyskuje się wtedy czynnika \(1/m\) z szerokości w d. To wyjaśnia, dlaczego samo rozdzielenie kwadratów nie dowodzi (1).


## 6. Eliminacja z dowolnymi lukami

Niech \(If(t)=\int_t^\infty f(x)\,dx\), \(a_j(t)=I^j S(t)\) dla \(j\ge0\), \(a_{-j}(t)=(-1)^j S^{(j)}(t)\) dla \(j>0\). Pomijamy argument w zerze. Niech
\[
 F_j(L;t)=(-1)^{j(j-1)/2}\det[a_{L-i-k}(t)]_{0\le i,k<j},\qquad F_0=1 .
\]
Ustalmy liczby całkowite \(n,h\) z \(2\le h\le n/8\), a także
\[
 M=2n-1-h,\quad L_*=3n+1,\quad p=1+\lfloor h/2\rfloor.
\]
Na razie pracujemy w jednym punkcie t. Zakładamy
\[
 \begin{split}
 &F_j(L)>0\quad(1\le j\le n,\ M-n+j-1\le L\le L_*),\\
 &F_{n+1}(L)>0\quad(M+1\le L\le L_*).
 \end{split} \tag{14}
\]

### 6.1. Współczynniki

Przypominamy argument z etapu 34. Niech \(\mathcal L_L(X^i)=a_{L-i}\), a \(Q_j^L\) będzie monicznym wielomianem stopnia j ortogonalnym do potęg \(0,\ldots,j-1\) względem \(\mathcal L_L\). Istnieje i jest jednoznaczny dla \(F_j(L)\ne0\). Mamy \(Q_0^L=1\). Po przyjęciu \(P_j(L)=F_{j+1}(L)/F_j(L)\) otrzymujemy \(\mathcal L_L(X^jQ_j^L)=(-1)^jP_j(L)\) przez eliminację ostatniej kolumny. Ponieważ \(\mathcal L_L(XD)=\mathcal L_{L-1}(D)\), porównując człony stopnia j oraz ortogonalność do potęg poniżej \(j-1\), dostajemy
\[
 \begin{aligned}
 Q_j^L &= XQ_{j-1}^{L-1}-\frac{P_{j-1}(L-1)}{P_{j-1}(L)} Q_{j-1}^L,\\
 Q_j^L &= Q_j^{L-1}-\frac{P_j(L)}{P_{j-1}(L-1)} Q_{j-1}^{L-1}.
 \end{aligned} \tag{15}
\]
W pierwszym wierszu współczynnik ustala test przez \(X^{j-1}\) w \(\mathcal L_L\), w drugim w \(\mathcal L_{L-1}\). Pierwsza równość daje indukcyjnie naprzemienność współczynników dla \(L\ge M-n+j\) do \(L_*\). Z drugiej przy \(j=n\) ich moduły rosną przy przejściu od M do \(L_*\).

Bierzemy \(w>0\) i definiujemy
\[
 c_l=w^{-l}[X^{n-l}]Q_n^M,\quad
 B_*=\sum_{l=0}^n w^{-l}|[X^{n-l}]Q_n^{L_*}|,\qquad v_i=w^ia_i .
\]
Mamy \(c_0=1,\ \sum|c_l|\le B_*\), a ortogonalność oznacza dokładnie
\[
 \sum_{l=0}^n c_l v_{u+l}=0\qquad (-h\le u\le M-n). \tag{16}
\]

### 6.2. Cała macierz

Dla \(0\le i,j<p\) kładziemy \(V_{ij}=v_{-i-j}\), \(C_{ij}=c_{i-j}\) dla \(i\ge j\), z zerami ponad przekątną. Wtedy \(\det C=1\). Po dwukrotnym użyciu (16) macierz \(D=CVC^{\mathsf T}\) spełnia dla \(d=i+j\)
\[
 D_{ij}=\sum_{l=i+1}^n\sum_{b'=j+1}^n c_l c_{b'}v_{l+b'-d}
 -\sum_{l=M-n+d+1}^n\sum_{b'=0}^n c_l c_{b'}v_{l+b'-d}. \tag{17}
\]
Rzeczywiście w zakresie \(b'\le j\) uzupełniamy sumę po l do n i używamy (16) z \(u=b'-d\). W pozostałej ujemnej sumie po \(l>i\) uzupełniamy \(b'\) do n. Pełna suma znika dla \(l-d\le M-n\). Zakres dolny wynika z \(2p-2\le h\). W obu sumach po prawej występują wyłącznie **dodatnie indeksy**. Dla \(U_*=\max_{1\le i\le2n}|v_i|\) mamy
\[
 \max |D_{ij}|\le 2 B_*^2 U_*.
\]

**Nowy krok.** Nie ograniczamy osobno wpisów \(C^{-1}\). Z tożsamości Jacobiego dla minorów dopełniających, dla dowolnych s-elementowych E i J,
\[
 |\det C^{-1}[E,J]|=|\det C[J^c,E^c]|\le (p-s)!\, B_*^{p-s}.
\]
Iloczyn trzech macierzy \(V=C^{-1}D C^{-\mathsf T}\) i dwukrotny wzór Cauchy’ego–Bineta dają
\[
 \boxed{
 |\det V[E,E]|\le \binom{p}{s}^{\!2}((p-s)!)^2\,s!\,
 B_*^{2p}(2U_*)^s.} \tag{18}
\]
W szczególności nie występuje koszt \(B_*^{2ps}\), który zniszczyłby wniosek. To samo oszacowanie działa z różnymi zbiorami indeksów wierszy i kolumn.

## 7. Wejścia analityczne i słabe znaki

Liczbę \(m_{\rm Sra}(r)\) definiujemy jako najmniejszy nieujemny m, dla którego
\[
 (-1)^{j(j-1)/2}\det[I^m S(x_i+y_k)]_{i,k=1}^j\ge0
\]
dla \(1\le j\le r\) i obu rosnących ciągów nieujemnych węzłów. W razie braku takiego m można przyjąć \(+\infty\). Znak zachowuje się po kolejnym całkowaniu. Wystarczy od każdego wiersza poza ostatnim odjąć następny, a potem całkować po kolejnych uporządkowanych przedziałach między węzłami i ostatniej półprostej. Zlewając każdą grupę węzłów w \(t/2\) i dzieląc przez dodatnie czynniki Vandermonde’a, otrzymujemy \(F_j(L;t)\ge0\) dla wszystkich \(L\ge m,\ t\ge0\).

**Używane wyniki o momentach.** Potrzebne są tylko następujące dwa fakty z argumentu o macierzy trójprzekątniowej. Dla dużego N definiujemy
\[
 \pi \Lambda_N e^{2\Lambda_N}=N,\qquad u_N=\Lambda_N^2/4.
\]

* Dla dużego N, \(1\le j\) i \(1-2j/N\ge1/\log\Lambda_N\) mamy \(F_j(N+1;0)>0\). Do samego wniosku o granicy dolnej wystarczy wersja z dowolnym **stałym** dodatnim odstępem od zera.
* Dla \(N=3n,\ w=N/u_N\) wiodąca macierz
\[
 [w^{N+1-i-k}a_{N+1-i-k}]_{0\le i,k<n}
\]
ma odwrotność o normie co najwyżej \(e^{Cn}\).

W etapie 34, §4, pierwsze wejście dla małych j uzyskano z liniowej granicy górnej, a w pozostałym zakresie z Sra_Toda_zakres_liniowy.md, §§2–6 oraz Sra_Toda_krawedz.md, część II. Drugie pochodzi wyłącznie z wnętrza zakresu. W dodatku poniżej podajemy wspólny argument dla obu, z osobnym uwzględnieniem lewego końca macierzy. Nie jest potrzebna asymptotyka ilorazu Toda z tamtych not.

Przypuśćmy, że
\[
 m_{\rm Sra}(n+1)\le 2n-4h,\qquad
 6n/\log\log n\le h\le n/8. \tag{19}
\]
Dla \(j\ge n-2h\) w (14) najniższy poziom jest co najmniej \(2n-3h-2\ge2n-4h\), a drugi wiersz (14) także mieści się w (19). Tu dostajemy słabe znaki dla wszystkich \(t\ge0\). Dla \(j<n-2h\), \(N=L-1\), pierwszy wiersz (14) daje
\[
 N-2j\ge n-3-h-j\ge h-2,\qquad n-2-h\le N\le3n .
\]
Zatem \(1-2j/N\ge1/\log\Lambda_N\) dla dostatecznie dużego n, ponieważ \(\log\Lambda_N/\log\log n\to1\) jednostajnie w tym zakresie. To daje ścisłe znaki w zerze. Dla \(h=\lfloor\alpha n\rfloor,\ 0<\alpha<1/8\), wystarczy odpowiedni stały odstęp.

**Usunięcie możliwych zer.** Przy ustalonym n wybieramy \(t\downarrow0\) omijając zera skończonej listy wrońskianów. Są analityczne i żaden nie znika tożsamościowo. Istotnie, dla funkcji analitycznych liniowa niezależność daje po eliminacji różne początkowe stopnie Taylora, a iloczyny kolejnych malejących liczb całkowitych w najniższym wyrazie wrońskianu dają niezerowy wyznacznik Vandermonde’a. Zależność funkcji \(I^L S\) i jej kolejnych pochodnych oznaczałaby równanie liniowe o stałych współczynnikach. Wektor funkcji i pochodnych do rzędu niższego od rzędu równania można wtedy odzyskać w zerze z jego wartości w t kosztem \(e^{Ct}\), przez wykładnik macierzy. Tymczasem wszystkie te funkcje zanikają szybciej od każdej eksponenty przez szereg theta, a \(I^L S(0)>0\). Używamy więc (18) przy ścisłych znakach i przechodzimy w niej do granicy. Wyższy poziom \(L_*\) jest odwracalny w zerze, zatem \(B_*\) jest tam ciągłe. Nie trzeba dzielić przez \(F_n(M;0)\).

**Rozmiar danych po prawej stronie.** Niech \(N=3n,\ w=N/u_N\). Ponieważ \(S(x)\le C\exp(-c e^{4\sqrt x})\) dla \(x\ge0\), mamy
\[
 a_j\le (C\log^2(j+2)/j)^j\qquad (j\ge1).
\]
Przykładowo wydzielamy połowę tłumienia na całkowanie. Maksimum \(x^{j-1}\exp(-c e^{4\sqrt x}/2)\) występuje przed \(C'\log^2(j+2)\) z pochodnej logarytmu. Dzielimy przez \((j-1)!\). Dlatego \(w^ja_j\le e^{Cn}\) dla \(1\le j\le 3n+1\), korzystając z \((C'n/j)^j\le e^{C''n}\). W szczególności \(U_*\le e^{Cn}\).

Wielomian \(w^{-n}Q_n^{L_*}(wX)\) ma ostatni współczynnik 1, a wektor jego współczynników zeruje pierwszych n wierszy macierzy z drugiego wejścia po dołączeniu kolumny \(k=n\). Ostatnia kolumna ma normę co najwyżej \(e^{Cn}\) przez właśnie uzyskaną osłonę. Drugie wejście daje \(B_*\le e^{C'n}\). Stałe są niezależne od h.

## 8. Sprzeczność i granica dolna

W (18) mamy zatem \(|\det V[E,E]|\le e^{Cnp}\), gdzie koszt silni i wyboru indeksów jest włączony do stałej. W zerze przejście do macierzy z twierdzenia 1 oznacza mnożenie jej odpowiednika V po obu stronach przez przekątną o elementach \((\rho w)^i/i!\). Dla \(i\le p\le n\), ze wzrostu \(\Lambda_{3n}\asymp\log n\), otrzymujemy
\[
 \log\frac{(\rho w)^i}{i!}
 \le -2i\log\log n+i\log(n/i)+Ci
 \le -2i\log\log n+C'n.
\]
Przy \(i=0\) używamy wartości 0. Dla każdego zbioru E rozmiaru s suma indeksów wynosi co najmniej \(s(s-1)/2\). Stąd
\[
 \boxed{\quad \log|\det A^{(p)}[E,E]|
 \le -2s(s-1)\log\log n+C_8np.\quad} \tag{20}
\]
Przy zerowym minorze przyjmujemy logarytm \(-\infty\).

Bierzemy zbiór E z (1). Dla dużego p mamy \(2s(s-1)\ge \eta^2 p^2\), więc z (20)
\[
 \eta^2 p^2\log\log n\le Cp^2+C_8np .
\]
To wymusza \(p\le C_9 n/\log\log n\) przy dużym n. Wybieramy teraz \(h=\lceil K n/\log\log n\rceil\) z ustalonym \(K>\max(6,2C_9)\). Wtedy \(p=1+\lfloor h/2\rfloor>C_9n/\log\log n\), a także \(h\le n/8\) od pewnego miejsca. Sprzeczność wyklucza (19). Podstawienie \(r=n+1\) daje (A).

Dla samego \(\liminf\) można wziąć dowolne stałe \(0<\alpha<1/8\) i \(h=\lfloor\alpha n\rfloor\). Wówczas prawa strona ostatniej nierówności po podzieleniu przez \(p^2\) jest ograniczona przy \(n\to\infty\), a lewa dąży do nieskończoności. Dostajemy \(\liminf m_{\rm Sra}(r)/r\ge2-4\alpha\) i przechodzimy z \(\alpha\) do zera. Ta wersja omija zależność oszacowań od malejącego odstępu w dodatku.


## Dodatek. Weryfikacja dwóch wejść z §7

Poniższy wariant wykorzystuje wcześniejszą reprezentację przez potęgę symetryczną, analizę siodła i równanie Laxa. Nowym uproszczeniem jest diagonalna zmiana bazy przed zastosowaniem rachunku lokalnego. Usuwa osobliwość współczynników przy indeksie 0 i pozwala użyć jednej faktoryzacji na całym potrzebnym odcinku. Nie przenosimy tutaj oszacowania na dowolny rzeczywisty punkt t.

### D1. Reprezentacja i skala

W dodatku N jest dużą liczbą całkowitą, j rozmiarem potrzebnego bloku. Ustalmy
\[
 \Lambda=\Lambda_N,\quad Y=N/\Lambda=\pi e^{2\Lambda},\quad u=u_N,\quad
 \sigma=\min(1/4,1-2j/N)\ge1/\log\Lambda .
\]
Przez \(P_\sigma\) w oszacowaniach rozumiemy wielkości ograniczone przez \(C\sigma^{-C}\), z być może różnymi stałymi. W szczególności \(P_\sigma/\Lambda=o(\sigma^a)\) dla każdej stałej \(a>0\). Dla ustalonego dolnego ograniczenia na \(\sigma\) wszystkie te czynniki są ograniczone.

Niech \(J_N\) ma indeksy \(0,\ldots,N\), przekątną \(N-2k\) i dwie równe sąsiednie przekątne o wpisach \(-\mathrm i\sqrt{(k+1)(N-k)}\) między k i \(k+1\). Definiujemy
\[
 \Psi(\xi)=\int_0^\infty e^{(x/u-1)\xi}S(x)\,dx .
\]
Przez bardzo szybki zanik S jest to funkcja całkowita. Wiodący blok rozmiaru j macierzy \(\Psi(J_N)\) jest kongruencją trójkątną macierzy
\[
 B'_{ak}=\frac{N!u^{a+k-N}}{a!k!}\,a_{N+1-a-k},\qquad 0\le a,k<j. \tag{21}
\]
Macierz kongruencji ma wpisy \(T_{la}=\mathrm i^a(-\mathrm i)^{l-a}\binom{N-a}{l-a}/\sqrt{\binom Nl}\) dla \(a\le l\), a zero dla \(a>l\).

Istotnie (21) to współczynniki \((r+z+w)^N\) po całkowaniu z wagą \(S(x)\,dx\), gdzie \(r=x/u\). W obu zmiennych stosujemy podstawienie \(z\mapsto \mathrm iz/(1-\mathrm iz)\) i mnożenie przez \((1-\mathrm iz)^N\). Otrzymujemy
\[
 [r+\mathrm i(1-r)(z+w)+(2-r)zw]^N.
\]
Po normalizacji dwumianowej współczynniki są macierzą N-tej potęgi symetrycznej w ortonormalnej bazie, co wynika z rozwinięcia iloczynu N jednakowych czynników na symetrycznych tensorach. Macierz dwuwymiarowa to \(I+(r-1)D\), gdzie \(D=\left(\begin{smallmatrix}1&-\mathrm i\\-\mathrm i&-1\end{smallmatrix}\right)\), \(D^2=0\). Zatem jest równa \(e^{(r-1)D}\), a na tensorach symetrycznych pochodna w \(r=1\) daje właśnie \(J_N\). Stąd dokładny wykładnik \(e^{(r-1)J_N}\) i \(\|J_N\|\le2N\). Ponieważ \((\det T)^2\) ma znak \((-1)^{j(j-1)/2}\), dodatniość wyznacznika bloku \(\Psi(J_N)\) oznacza \(F_j(N+1;0)>0\).

### D2. Logarytm na dysku

Dla dowolnych stałych \(c_0,C_0>0\) potrzebujemy na dyskach wewnątrz
\(\Re z\ge c_0\sigma,\ |z|\le C_0/\sigma\) zawierających 1 logarytmu
\[
 G(z)=\log(\Psi(Nz)/\Psi(N)),\qquad G(1)=0,\qquad
 |G|\le P_\sigma Y,\qquad |\log\Psi(N)|\le C Y. \tag{22}
\]
Przypominamy szczegóły siodła, bo sama osłona na moduł \(\Psi\) nie wystarcza do istnienia G.

Po zmianie \(\eta=4\sqrt x-2\Lambda\) i wydzieleniu dodatniego czynnika \((\Lambda/2)Y^2 e^{\Lambda/2-Y}\) otrzymujemy całkę od \(-2\Lambda\) do nieskończoności z \(e^{Y\phi}\) pomnożonego przez amplitudę, gdzie
\[
 \begin{split}
 \phi(\eta,z)&=z(\eta+\eta^2/(4\Lambda))-e^\eta+1,\\
 A(\eta)&=(1+\eta/(2\Lambda))e^{9\eta/4}
 \sum_{m\ge1}m^4\left(1-\frac{3}{2m^2Ye^\eta}\right)
              e^{-(m^2-1)Ye^\eta}.
 \end{split}
\]
Na pierwotnej osi \(Ye^\eta\ge\pi\), więc suma w amplitudzie jest ograniczona. Siodło \(\eta_z\) rozwiązuje
\(\eta_z=\log z+\log(1+\eta_z/(2\Lambda))\) przez kontrakcję na dysku o promieniu 1 wokół \(\log z\). Mamy \(\eta_z=\log z+O(P_\sigma/\Lambda)\), \(\Re e^{\eta_z}\ge c\sigma\), \(|\Im\eta_z|\le\pi/2-c\sigma^2\). Rozwiązanie zależy holomorficznie od z.

Dla \(A_0=C_1\sigma^{-4}\) z dostatecznie dużym stałym \(C_1\) przenosimy odcinek \([-A_0,A_0]\) na wysokość siodła. Na całym prostokącie \(\Re(Ye^\eta)\ge cY e^{-A_0}\sigma^2\to\infty\), więc szereg jest tam holomorficzny i ograniczony po zdjęciu czynników przed sumą. Na lewym łączniku \(\Re\phi\le-c\sigma A_0+O(1/\sigma+A_0^2/(\sigma\Lambda))\), na prawym dominuje \(-c\sigma^2e^{A_0}\). Na lewej pozostałej części osi mamy \(\eta+\eta^2/(4\Lambda)\le\eta/2\), na prawej dominuje \(-e^\eta\). Wszystkie te części są wykładniczo mniejsze od wkładu siodła, bo \(|\phi(\eta_z,z)|\le C(1+|\log\sigma|)/\sigma\). Na przesuniętym odcinku dla rzeczywistego s zachodzi dokładnie
\[
 \phi(\eta_z+s,z)-\phi(\eta_z,z)
 =-e^{\eta_z}(e^s-1-s)+zs^2/(4\Lambda).
\]
Część rzeczywista jest co najwyżej \(-c\sigma s^2/(1+|s|)\) dla \(|s|\le2A_0\), z nierówności \(e^s-1-s\ge c s^2/(1+|s|)\) i \(A_0/(\Lambda\sigma^2)=o(1)\). Zatem poza \(|s|\le Y^{-2/5}\) koszt względny do modułu wykładnika w siodle jest najwyżej \(O(\exp(C A_0-c\sigma Y^{1/5}))\).

W małym otoczeniu siodła suma w amplitudzie równa się \(1+O(P_\sigma/Y)\), a amplituda i jej pierwsza pochodna są ograniczone przez \(P_\sigma\). Przy \(|s|\le Y^{-2/5}\) błąd fazy po składniku kwadratowym jest \(O(P_\sigma |s|^3)\). Po zmianie \(y=s\sqrt Y\) różnica wobec całki Gaussa, po zdjęciu czynnika \(e^{Y\phi(\eta_z,z)}/\sqrt Y\), jest ograniczona przez
\(C P_\sigma Y^{-1/2}\int_{\mathbb R} (1+|y|^3)e^{-c\sigma y^2}\,dy\)
oraz wykładniczo mały ogon. Czynnik wiodący
\[
 A(\eta_z)\sqrt{2\pi/(e^{\eta_z}-z/(2\Lambda))}
 =\sqrt{2\pi}\,z^{7/4}(1+O(P_\sigma/\Lambda))
\]
ma odwrotność ograniczoną przez \(P_\sigma\). Zatem po podzieleniu przez jawne niezerowe czynniki reszta jest holomorficzna i jednostajnie bliska 1. Biorąc logarytm przez szereg wokół 1 oraz gałąź potęgi w prawej półpłaszczyźnie, otrzymujemy (22). Dla \(z=1\) mamy dokładnie \(\eta_z=0\).

### D3. Przycięcie fizyczne

Niech \(q_*=\lfloor(1/2-\sigma/4)N\rfloor\), a \(B\) będzie blokiem \(J_N/N\) rozmiaru \(q_*\). Jego część hermitowska jest co najmniej \(\sigma/2\) razy I, norma najwyżej 2. Piszemy \([\,\cdot\,]_j\) dla wiodącego bloku rozmiaru j. Wtedy
\[
 [\Psi(J_N)/\Psi(N)]_j=[\exp G(B)]_j+O(e^{-c N\sigma^2}) \tag{23}
\]
w normie operatorowej. Aby sprawdzić ten wzór, porównujemy \(e^{vJ_N}\) i \(e^{NvB}\) dla \(v=x/u-1\). Przy \(|v|\le c_2\sigma\) szeregi na obu blokach są zgodne do długości mniejszej od \(2(q_*-j+1)\), gdyż droga trójprzekątniowa musi wyjść i wrócić. Ogony są \(O(e^{-c N\sigma})\) z \(\sum_{l\ge 2(q_*-j+1)}(2Nc_2\sigma)^l/l!\) dla małego \(c_2\). Dla \(v\le-c_2\sigma\) przycięty wykładnik jest ograniczony przez \(e^{Nv\sigma/2}\) przez różniczkowanie kwadratu normy. W pełnym wykładniku używamy macierzy \(I+vD\) z D1. Pomnożenie z obu stron przez \(\operatorname{diag}(1,\sqrt{(1+v)/(1-v)})\) daje wielokrotność macierzy unitarnej ze skalą \(\sqrt{(1+v)/(1-v)}\). Potęga symetryczna i cofnięcie skalowania na pierwszych j indeksach dają normę co najwyżej
\(((1+v)/(1-v))^{(N-2j+2)/2}\). Punkt \(v=-1\) obsługujemy przez granicę. Dla \(v\ge c_2\sigma\) wystarcza \(e^{2Nv}\), gdyż
\[
 \frac{\pi e^{4\sqrt x}}{N(1+v)}
 =\frac{e^{2\Lambda(\sqrt{1+v}-1)}}{\Lambda(1+v)}
\]
rośnie i dąży do nieskończoności już na lewym końcu. Po pozostawieniu połowy tłumienia na całkowanie otrzymujemy wykładniczo mały błąd. Koszt dzielenia przez \(\Psi(N)\) to \(e^{O(Y)}\), zatem (23) wynika z rachunku funkcyjnego na dysku opisanym poniżej, na którym \(\exp G(z)=\Psi(Nz)/\Psi(N)\).

### D4. Jedna baza do lewego końca

Wybieramy \(\delta=d_0\sigma^6\) z dostatecznie małą ustaloną stałą \(d_0>0\), a następnie dodatnią macierz diagonalną E rozmiaru \(q_*\) przez
\[
 E_{00}=1,\qquad E_{k+1,k+1}/E_{kk}=\sqrt{1+N\delta/(k+1)}.
\]
Macierz \(\widetilde B=E^{-1}BE\) ma, w wierszu \(x=k/N\), przekątną i odpowiednio górną oraz dolną sąsiednią przekątną
\[
 1-2x,\qquad
 -\mathrm i\sqrt{(x+1/N+\delta)(1-x)},\qquad
 -\mathrm i\,x\sqrt{\frac{1-x+1/N}{x+\delta}} . \tag{24}
\]
Dolna przekątna znika **dokładnie** przy \(x=0\). Zmiana od B w normie jest \(O(\sqrt\delta)\), bo \(|\sqrt{v+\delta}-\sqrt v|\le\sqrt\delta\) i \(0\le\sqrt v-v/\sqrt{v+\delta}\le\sqrt\delta\) dla \(v\ge0\). Ponadto
\[
 \log(\|E\|\|E^{-1}\|)
 \le (N/2)\int_0^1\log(1+\delta/x)\,dx
 \le C N\delta\log(e/\delta).
\]
Wybieramy \(d_0\) tak małe, by ostatnia wielkość była mniejsza od połowy wykładnika zaniku w (23). Można więc przenieść (23) do zmienionej bazy z zachowaniem błędu \(O(e^{-c'N\sigma^2})\).

Dla rachunku lokalnego rozważamy jednocześnie wszystkie środki \(x_0\in[0,(j-1)/N]\) i przesunięcia całkowite od \(-H_0\) do \(H_0\), gdzie \(H_0=\lfloor c_3\delta N\rfloor\). Na tych odcinkach budujemy macierze (24) ze zmienną \(x_0+s+k/N\), \(|s|\le c_4\delta\), \(c_3\ll c_4\ll1\). Nie wymagamy tutaj k nieujemnego. Gałęzie pierwiastków są analityczne, bo argument \(x+\delta\) ma część rzeczywistą \(\ge\delta/2\) i \(1-x\) jest oddzielone od 0. Dla \(s=0\) i wierszy o nieujemnej współrzędnej różnica wobec symetrycznych urojonych przekątnych jest \(O(\sqrt\delta)\) jak wyżej. Dla współrzędnych ujemnych obie przekątne boczne mają moduł \(O(\sqrt\delta)\). Także zmiana przy zespolonym s jest \(O(\sqrt\delta)\), bo pochodne w tym pasie są \(O(\delta^{-1/2})\). Z osłony sum wierszy i kolumn część hermitowska ma dolną granicę \(c\sigma I\), a norma jest ograniczona stałą. Dotyczy to również B i \(\widetilde B\).

We wszystkich tych macierzach X mamy zatem dla wspólnego \(R=C_3/\sigma\)
\[
 \|I-X/R\|\le1-c_5\sigma^2,
\]
przez rozwinięcie kwadratu normy. Dysk \(|z-R|\le R(1-c_5\sigma^2/2)\) zawiera 1 po ewentualnym zmniejszeniu \(c_5\) i spełnia założenia (22), także po niewielkim zwiększeniu promienia o stałą razy \(R\sigma^2\). Szeregi dla G i \(\exp(tG)\), \(0\le t\le1\), w zmiennej \(1-z/R\) po podstawieniu X mają więc ogony za długością \(H_0\) ograniczone odpowiednio przez
\[
 P_\sigma Y e^{-c\sigma^2 H_0},\qquad
 \exp(P_\sigma Y-c\sigma^2 H_0). \tag{25}
\]


### D5. Faktoryzacja w rachunku obciętych długości

Przechowujemy wyrazy \(a_{l,k}(x)\) o długości \(0\le l\le H_0\) i przesunięciu \(|k|\le l\). Ich iloczyn z \(b_{m,d}(x)\) to
\[
 a_{l,k}(x)b_{m,d}(x+k/N)
 \quad\text{w pozycji }(l+m,k+d).
\]
Odrzucamy długości ponad \(H_0\). Iloczyn jest łączny, bo przesunięcia się dodają. Dla przedziału \(I_0=[0,(j-1)/N]\) używamy normy
\[
 \|a\|_{\nu,r}=\sum_{l,k,d}e^{\nu l}
 \frac{\sup_{x_0\in I_0}|a_{l,k}^{(d)}(x_0)|}{d!}(r-l/N)^d. \tag{26}
\]
Taylor w każdym środku i \(|k|/N\le l/N\) dają submultiplikatywność. Niech \(\mathcal D\) oznacza mnożenie przez l, a \(\partial\) pochodną w x. Obie operacje są derywacjami. Odejmując iloczyn skalarny bez przesunięcia, który kasuje się w komutatorze, i całkując pochodną po przesunięciu, dostajemy
\[
 \|[a,b]\|\le N^{-1}
 (\|\mathcal D a\|\|\partial b\|+\|\partial a\|\|\mathcal D b\|).
 \tag{27}
\]
Stosujemy rachunek do elementu Z długości 1 o trzech współczynnikach \(I-\widetilde B/R\) ze wzoru (24). Wpisy \(Z^l\) w zmiennej \(x_0+s\) są dokładnie środkowym wierszem l-tej potęgi odpowiedniej macierzy z D4. Droga o długości \(l\le H_0\) nie zdąży wyjść z podanego okna. W szczególności zachowujemy kasowanie w potędze, zanim bierzemy moduły. Niech \(\mathcal A\) będzie obcięciem szeregu \(G(R(1-Z))\). Z osłony potęg w D4 i Cauchy’ego dla \(|s|\le c_4\delta\), przy \(r_0=c_4\delta/2,\ \nu_0=c_6\sigma^2\) z małym \(c_6>0\), mamy
\[
 \|\mathcal A\|+\|\mathcal D\mathcal A\|+\|\partial\mathcal A\|
 \le K_0=P_\sigma Y .
\]
Istotnie Cauchy dla współczynników G kosztuje \(P_\sigma Y(1-c_5\sigma^2/2)^{-l}\). Z normy potęgi mamy \((1-c_5\sigma^2)^l\), a liczba przesunięć, mnożenie przez l i jedna pochodna dokładają co najwyżej \(C(l+1)^2/\delta\). Zostaje suma geometryczna z wagą wielomianową, ograniczona przez \(P_\sigma\).

Niech minus oznacza rzut na \(k<0\), plus rzut na \(k\ge0\). W rachunku obciętym rozwiązujemy
\[
 \dot C=[C,C_-],\quad C(0)=\mathcal A,\qquad
 \dot{\mathcal L}=\mathcal L C_-,\quad
 \dot{\mathcal U}=C_+\mathcal U,\qquad
 \mathcal L(0)=\mathcal U(0)=I.
\]
Wyraz długości zero w C jest stałym skalarem. W równaniu komutatora znika jego udział. Dlatego współczynniki C dodatniej długości otrzymujemy kolejno przez całkowanie skończonych wyrażeń o mniejszych długościach. Rozwiązanie istnieje do czasu 1, jest analityczne w x na potrzebnych dyskach z zapasem na przesunięcia. Tak samo rozwiązujemy równania liniowe dla czynników i ich odwrotności, uwzględniając skalarny wyraz długości zero. To omija konieczność przechodzenia do granicy z dodatkowym obcięciem stopni Taylora.

Dla \(E_0=\|C\|+\|\mathcal D C\|+\|\partial C\|\) z (27) otrzymujemy
\[
 D_t^+ E_0\le 2E_0^2/N+
 (\nu'+2E_0/N)\partial_\nu E_0+
 (r'+2E_0/N)\partial_r E_0 .
\]
Bowiem pochodne normy po promieniach dają dokładnie normy po zastosowaniu odpowiednio \(\mathcal D,\partial\) w (26), a oba komutatory po różniczkowaniu szacujemy przez (27). Dla ustalonych promieni górną pochodną normy ogranicza norma prawej strony. Wybieramy \(\nu'=r'=-4K_0/N\), startując od \(\nu_0,r_0\). Do czasu 1 pozostaje ponad połowa obu promieni oraz zapas nad \(H_0/N\), bo \(K_0/N=o(\sigma^a)\) dla każdej ustalonej potęgi a. Dopóki \(E_0\le2K_0\), mamy \(E_0\le K_0/(1-2K_0 t/N)<2K_0\), zatem osłona utrzymuje się przez cały czas.

Normy \(\mathcal L,\mathcal U\) i ich odwrotności są najwyżej \(e^{2K_0}\) w końcowych promieniach, przez równania liniowe. Różniczkowanie daje \(\mathcal L C\mathcal L^{-1}=\mathcal A\), a dalej
\[
 e^{t\mathcal A}=\mathcal L(t)\mathcal U(t). \tag{28}
\]

### D6. Przeniesienie na rzeczywisty blok

Ewaluujemy element a jako macierz rozmiaru j, w wierszu i podstawiając \(x=i/N\) i sumując po długościach dla przesunięcia \(k\) prowadzącego do kolumny \(i+k\). Trzeba uzasadnić, że (28) daje dobrą faktoryzację po takim przycięciu.

1. Każdy współczynnik przekraczający z nieujemnego indeksu poniżej zera jest zerowy przed odrzuceniem go przy ewaluacji. Dla Z wynika to z dolnego wpisu (24) w zerze. Własność zachowują sumy, rzuty oraz iloczyny, bo albo pierwszy czynnik przekracza brzeg, albo drugi zaczyna w nieujemnym indeksie i przekracza brzeg. Gdy zaczynamy tuż przy 0, pośrednie nieujemne indeksy mogą przekroczyć \(j-1\) dla małego j. W tym stwierdzeniu rozpatrujemy wszystkie drogi długości do \(H_0\) z punktu startowego w bloku, wraz z ich poddrogami na rozszerzonym przedziale. Współczynniki powstają z iloczynów przesuniętych wpisów Z i skalarów przez skończoną rekurencję po długości. Każda droga schodząca poniżej zera zawiera czynnik Z z wiersza 0 do \(-1\). Z prawej strony odległość do \(q_*\) jest większa niż \(H_0\).
2. W iloczynie dolnego i górnego czynnika indeks pośredni nie przekracza mniejszego z obu indeksów końcowych. Dla dwóch trójkątnych czynników tej samej orientacji leży między końcami. Wobec punktu 1 nie tracimy zatem żadnej drogi o łącznej długości co najwyżej \(H_0\) w iloczynie LU ani w iloczynach czynnika z jego formalną odwrotnością. Łączna norma błędu od dłuższych par jest co najwyżej \(e^{4K_0-\nu(1)H_0}\), przez wagi z (26) i ograniczenie sum po wierszach oraz kolumnach. Ewaluowane czynniki mają więc odwrotności macierzowe o normie najwyżej \(2e^{2K_0}\), z szeregu Neumanna.
3. W rachunku obciętym \(e^{t\mathcal A}\) to dokładnie szereg skalarny \(\exp(tG(R(1-Z)))\) do długości \(H_0\), ponieważ Z ma długość 1. Po ewaluacji współczynniki te zgadzają się z wiodącym blokiem odpowiednich potęg \(I-\widetilde B/R\) przez punkt 1. Pozostały ogon jest ograniczony przez (25).

W konsekwencji dla każdego \(0\le t\le1\) macierz \([\exp(tG(\widetilde B))]_j\) jest odwracalna, a norma jej odwrotności jest najwyżej \(e^{P_\sigma Y}\). Istotnie \(\sigma^2 H_0\ge c N \sigma^8\) dla dużych N, co dominuje \(P_\sigma Y\) również po powiększeniu stałych. Wyznacznik jest rzeczywisty, gdyż sprzężenie zespolone macierzy (24) odpowiada podobieństwu przez \(\operatorname{diag}((-1)^k)\), a G zachowuje sprzężenie. Z ciągłości od \(t=0\) znak pozostaje dodatni. Błąd w (23) po zmianie bazy jest mniejszy od odwrotności normy macierzy odwrotnej, więc również na odcinku prostym do fizycznego bloku znak się zachowuje. Cofnięcie podobieństwa nie zmienia wyznacznika. To daje pierwsze wejście z §7.

Dla \(N=3n,\ j=n\) mamy stałe \(\sigma=1/4\). Cofnięcie podobieństwa kosztuje w normie co najwyżej \(e^{CN}\), normalizacja \(\Psi(N)\) ma koszt \(e^{CY}\). Z (21) blok \(\Psi(J_N)\) równa się \(T B'T^{\mathsf T}\), gdzie \(\|T\|\le (N+1)2^N\). Ponadto
\[
 B'_{ak}=\frac{N!}{N^N w}
 \frac{N^a}{a!}\frac{N^k}{k!}\,w^{N+1-a-k}a_{N+1-a-k},
 \qquad w=N/u .
\]
Aby oszacować odwrotność macierzy z drugiego wejścia, mnożymy odwrotność bloku przez same czynniki kongruencji. Ponieważ \(N^a/a!\le e^N\), cały koszt jest najwyżej \(e^{Cn}\). To kończy weryfikację.

## Kontrole i zakres wyniku

Skrypt sra_round35/minors.py sprawdza na 27 dokładnych układach wymiernych równość (17), dopełnienia, dwukrotne rozwinięcie minorów, normalizację i rozwinięcie \(\det(I+iT A)\). Łącznie sprawdzono 352 minory główne, licząc też puste. Skrypt nie zakłada znaków losowanych danych. Dodatkowo sra_round35/gauge.py sprawdza kongruencję i obie przekątne po zmianie bazy w (24) dla N od 2 do 9. Sprawdza też tożsamość szeregową (28) do stopnia 7 w czasie na wszystkich wiodących blokach przykładowej macierzy rozmiaru 8.

Osobna kontrola numeryczna sra_round35/spectrum.py oblicza na \(J=[1{,}1,1{,}9]\) przy \(\epsilon=1/N\) przybliżony stosunek \(\|K_\epsilon\|_2^2/\|K_\epsilon\|_{\rm op}^2\). Na gęstszej z dwóch siatek otrzymano poniższe wartości.

| N | Przybliżony stosunek | Stosunek podzielony przez N |
|---:|---:|---:|
| 16 | 1,78 | 0,1111 |
| 32 | 2,61 | 0,0817 |
| 64 | 4,12 | 0,0643 |
| 128 | 7,52 | 0,0588 |
| 256 | 13,34 | 0,0521 |
| 512 | 21,86 | 0,0427 |

To kwadratura punktów środkowych ze zwykłą arytmetyką zmiennoprzecinkową. Nie ustala dodatniej stałej granicznej i nie jest używana w dowodzie. N w tabeli jest parametrem położenia prostej, nie rzędem regularności znaku. Odtworzenie z katalogu głównego archiwum wymaga Pythona 3, SymPy, NumPy i SciPy.

    python sra_round35/minors.py
    python sra_round35/gauge.py
    python sra_round35/spectrum.py

Najważniejsze miejsca do niezależnego audytu to oszacowanie operatorowe (7), norma błędu (12) bez straty logarytmu oraz zgodność obciętej faktoryzacji na obu końcach w D6. Wniosek o minorach (1) można weryfikować niezależnie od całego dodatku.

