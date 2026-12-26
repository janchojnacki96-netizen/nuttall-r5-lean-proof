# Lambda IX. Twierdzenia ogólne i granice przenoszenia znaku

26 grudnia 2026 · Λ.H1–H3 · A1, A7, B5, B8, C8, E5–E8

Przez ogólną teorię rozumiemy rachunek lokalnych macierzy analitycznych i deformacji na wskazanych dziedzinach. W szczególności nie wymagamy jednego obszaru niezerowości dla wszystkich jąder. Podajemy kryteria, kiedy taki obszar można otrzymać, oraz przykłady wykluczające twierdzenia bez odpowiednich założeń.

## 1. Kongruencja wszystkich rzędów

Dla holomorficznego zarodka $K(u,v)$ w $(0,0)$ oznaczamy przez $A_r(K)$ macierz współczynników Taylora o indeksach $0\le i,j<r$. Niech $h(0)=0$, $g(0)h'(0)\ne0$ i $c\ne0$. Przy zmianie

$$
\widetilde K(u,v)=c\,g(u)g(v)K(h(u),h(v))
$$

zachodzi dokładnie

$$
A_r(\widetilde K)=cT_r A_r(K)T_r^{\mathsf T},\qquad
T_{ik}=[u^i]g(u)h(u)^k,\qquad
\det A_r(\widetilde K)=c^r g(0)^{2r}h'(0)^{r(r-1)}\det A_r(K).
\tag{1}
$$

To bezpośrednia ekstrakcja współczynników, bo $h^k$ zaczyna się od stopnia $k$. Macierze są zgodne przy obcięciu. Zmiany składają się według reguły $(g,h)(G,H)=(g\cdot(G\circ h),H\circ h)$, gdzie pierwszy iloczyn oznacza mnożenie funkcji. Odwrotność ma funkcje $1/(g\circ h^{-1}),h^{-1}$. Przy zależności holomorficznej od parametrów rzędy zer na każdej krzywej analitycznej są zachowane. Gdy czynniki w (1) mogą znikać, dodajemy do rzędu zera pierwotnego odpowiednio $r,2r,r(r-1)$ razy ich rzędy. Zakładamy wtedy skończoność rozpatrywanych rzędów. Przy parametrach meromorficznych to samo działa z rzędami ujemnymi. Dla $K(u,v)=f(t+u+v)$ macierz wyjściowa ma wpisy $f^{(i+j)}(t)/(i!j!)$.

**Rozróżnienie.** Podstawienie osobne w obu zmiennych różni się od zastąpienia $f(t+u+v)$ przez $f((t+u+v)^\lambda)$. W drugim przypadku trzeba zastosować poprawkę z [III §3](LAMBDA_III.md) lub pracować bezpośrednio na pochodnych złożenia.

### Kanoniczne usunięcie pierwszego wiersza i pierwszej kolumny wyrazów mieszanych

Niech $K$ będzie symetryczne, $K(0,0)\ne0$ i $L=\log K$ lokalnie. Piszmy

$$
B(u,v)=L(u,v)-L(u,0)-L(0,v)+L(0,0),\quad
a=B_{uv}(0,0),\quad b(u)=B_v(u,0).
$$

Jeśli $a\ne0$, wybieramy $\kappa^2=-a$ i $h(u)=b^{-1}(-\kappa u)$, gdzie odwrotność oznacza lokalną odwrotność funkcji, a $h'(0)=1/\kappa$. Wtedy

$$
\frac{K(h(u),h(v))K(0,0)}{K(h(u),0)K(0,h(v))}
=\exp(-uv+u^2v^2 P(u,v))
\tag{2}
$$

z holomorficznym $P$. Istotnie po logarytmowaniu otrzymujemy $B(h(u),h(v))$ i jego pochodna po $v$ przy $v=0$ to $-u$. Symetria daje drugą tożsamość. Na osiach logarytm znika, pozostałe wyrazy są więc podzielne przez $u^2v^2$. Warunki normalizacji wyznaczają zmianę przy wybranym znaku $\kappa$, bo równanie dla $b$ jest odwracalne. Przy $a=0$ już wyznacznik bloku drugiego rzędu jest zerowy i (1) nie może dać (2).

**Kiedy znika cała poprawka?** Dla $K(u,v)=f(t+u+v)$ oznaczmy $q(s)=(\log f)''(t+s)$, $q(0)\ne0$. Równość $P\equiv0$ jest równoważna
$q(u+v)q(0)=q(u)q(v)$. W jedną stronę różniczkujemy rozdzielony iloczyn w logarytmie po powrocie do pierwotnych zmiennych. W drugą całkujemy tę równość w obu zmiennych z zerowymi wartościami na osiach, co daje $B(u,v)=b(u)b(v)/q(0)$. Różniczkowanie w $v=0$ daje $q(s)=q(0)e^{ds}$ dla stałej $d$. Zatem dokładnie logarytmy kwadratowe lub postaci $A+Bs+Ce^{ds}$ z niezerową krzywizną dają czystą przekątną w tej postaci. Dla rzeczywistego jądra z $f(t)>0$ i ujemną krzywizną mamy w obu rodzinach właściwy znak każdego rzędu w punkcie, przez (1).

### Warunek ilościowy i operator

Piszmy $P=\sum p_{ij}u^iv^j$, $R=\sqrt{r-1}$. W skali $A_{ij}\sqrt{i!j!}$ z II §3 iloczyn przez $u^iv^j$ działa z normą co najwyżej $R^{i+j}$. Zatem odległość macierzy (2) od $J=\operatorname{diag}((-1)^i)$ nie przekracza

$$
\exp\left(R^4\sum_{0\le i,j<r}|p_{ij}|R^{i+j}\right)-1.
$$

Wystarczy rozwinąć wykładnik po obcięciu modulo $(u^r,v^r)$, używając normy mnożenia i $\|J\|=1$. Dla $r=1$ wniosek jest bezpośredni. Jeśli argument funkcji wykładniczej jest mniejszy od $\log 2$, blok jest odwracalny. Na rzeczywistych danych dodatnia wartość $f(t)$ i ujemna krzywizna dają wtedy właściwy znak. Dla zespolonych danych (1) określa dokładny czynnik fazy. W szczególności na polidysku promienia $D>R$ z $|P|\le M$ wystarcza $R^4 M/(1-R/D)^2<\log 2$ z oszacowania Cauchy’ego. Jest to test wystarczający. Dla pełnej theta [II](LAMBDA_II.md) i [V](LAMBDA_V.md) dają własne szersze obszary stosowalności.

Dla dowolnego zarodka istnieje również wspólna realizacja operatorowa wszystkich bloków. Jeśli $|K|\le M$ na polidysku promienia $D$, przy $0<\sigma<D$ macierz $C_{ij}=\sigma^{i+j}[u^iv^j]K$ ma sumę modułów najwyżej $M/(1-\sigma/D)^2$. Jest więc sumą operatorów rangi jeden z sumowalnymi normami śladowymi na $\ell^2$. Niech $Z(w)=\operatorname{diag}(w^{2^i})_{i\ge0}$ dla $|w|<1$. Wówczas

$$
[w^{2^r-1}]\det(I+Z(w)C)
=\sigma^{r(r-1)}\det A_r(K).
$$

W obcięciu wynika to z rozwinięcia przez minory główne i jednoznaczności zapisu binarnego. Przejście do granicy jest jednostajne na zwartych poddyskach, bo suma modułów minorów rozmiaru $k$ jest ograniczona przez $(\sum|C_{ij}|)^k/k!$ z rozwinięcia po permutacjach. To daje zbieżny wyznacznik Fredholma i tę samą tożsamość współczynników. Nie używamy interpolacji wymiaru ani ograniczoności nieskalowanej macierzy na całej przestrzeni.

## 2. Dziedziny i rzeczywista granica sektora

Na pokryciu $t=e^w$ dla $\Re\lambda>0$ stosujemy $x=e^{\lambda w}$. Wspólne otwarte dziedziny wynikają przez przeciwobraz.

| Jądro w $x$ | Dziedzina wystarczająca | Uzasadnienie |
|---|---|---|
| Wielomian razy wykładnik | Cała płaszczyzna | Szereg wykładniczy |
| $\Theta$ | $\Re e^{4x}>0$ | I §1 |
| $\Psi_1$ | Składowa $\lvert\Im x\rvert<\pi/8$ | II §1, poziome całkowanie |
| $K,H$ z IV | $\Re x>0$ | IV §§2,5 |

Dla $\Theta$ i $\Psi_1$ nie można przejść lokalnie przez linię brzegową pasa centralnego. Oto dowód. W płaszczyźnie $y=\pi e^{4x}$ rozpatrzmy $y_0=2\pi i a/c$ z całkowitymi względnie pierwszymi $a,c$, $c>0$ nieparzystym i $a\ne0$. Dla $y=y_0+\epsilon$ i $k=1,2$ mamy

$$
\epsilon^{k+1/2}\sum_{n\ge1} n^{2k} e^{-yn^2}
\longrightarrow
\frac{\Gamma(k+1/2)}{2c}\sum_{l\bmod c} e^{-2\pi i a l^2/c}.
$$

W każdej klasie jest to suma Riemanna z krokiem $c\sqrt\epsilon$ dla $v^{2k}e^{-v^2}$, z wykładniczo zanikającym ogonem. Moduł ostatniej sumy jest $\sqrt c$, bo po podniesieniu modułu do kwadratu zmiana $(l,j)\mapsto(l-j,l+j)$ jest odwracalna modulo nieparzystego $c$ i zostaje suma charakterów. W $\Theta$ wyraz z $k=2$ ma niezerowy czynnik $2e^x y^2$ na granicy i dominuje nad $k=1$. Punkty $y_0$ są gęste na osi urojonej. Przedłużenie przez jakikolwiek fragment prowadziłoby do lokalnej ograniczoności w otoczeniu jednego z nich. Dla $\Psi_1$ pochodna dałaby przedłużenie $-\Theta$. To samo rozumowanie przez lokalnie odwracalne zmiany działa na podniesionych brzegach deformacji. Dla tych funkcji przejście przez promień brzegowy nie sprowadza się do zmiany wyrazu asymptotycznego. Dla pojedynczego składnika gamma właściwy sektor opisujemy w §5.

## 3. Całkowanie, stabilność i specjalizacja alfa

Dla funkcji z [I §2](LAMBDA_I.md) i $\nu=1/\lambda$ na spirali $t=x^\nu$ obowiązuje również rachunek Mellina. Niech $\mathcal M f(s)=\int_0^\infty x^{s-1}f(x)\,dx$. Dla $m\ge0$ i $\Re(\nu s)>0$ zachodzi

$$
\int_\gamma t^{s-1}G_m(t)\,dt=
\frac{\nu\,\mathcal M f(\nu(s+m))}{s(s+1)\cdots(s+m-1)} .
\tag{3}
$$

Dla $m=0$ iloczyn jest pusty i wystarcza podstawienie. Dla $m>0$ zamieniamy całki w I (1). Przy $x\le y$ mamy $|y^\nu-x^\nu|\le2y^{\Re\nu}$, a całka z $x^{\Re(\nu s)-1}$ do $y$ jest skończona. Otrzymujemy bezwzględną zbieżność dzięki momentom. Wewnętrzną całkę po spirali od 0 do $y^\nu$ obliczamy po rozwinięciu potęgi różnicy i całkowaniu potęg na pokryciu. To daje współczynnik $\sum_{j=0}^{m-1}(-1)^j\binom{m-1}j/((m-1)!(s+j))=1/\prod_{j<m}(s+j)$ przez ułamki proste. Człony w zerze znikają, bo $\Re(\nu(s+j))>0$. Na osi rzeczywistej $\nu=1/\alpha$ odzyskujemy dokładnie operator $I^m[f((\cdot)^\alpha)]$ i jego Mellina. Dla $K$ z IV warunki momentowe wynikają z płaskości przy zerze i IV (4) z pionem pomiędzy zerami a zerem, korzystając z braku zer o nieujemnej części rzeczywistej z IV i skończonej weryfikacji. Dla $H$ wymagamy osobnego sprawdzenia przy zerze, np. $\Re(\nu s)>1$ wystarcza do wersji $m=0$ przez sumowanie $\sum_p m_p(-\Re p)^{-\Re(\nu s)}$.

**Stabilność.** Przy $x>0$ całka z I i wszystkie skończone pochodne są holomorficzne w parametrze na prawej półpłaszczyźnie przez oszacowania na zwartych zbiorach. Dla ustalonego $x$ i $j,m$ zbiór zer w parametrze jest dyskretny, o ile wyznacznik nie znika tożsamościowo. Na zwartym przedziale $J\subset(0,\infty)$ warunek niezerowości do rzędu $r$ przy ustalonym $m$ jest otwarty w parametrze przez dodatnie minimum modułu. Stąd zbiór parametrów o koszcie niezerowości najwyżej $M$ jest otwarty jako suma skończona. Dla pełnej $\Theta$ tak samo działa to na $[a,\infty)$, $a>0$, dzięki jednostajnej asymptotyce z I §3. W szczególności dotyczy to każdego skończonego odcinka prostej $\lambda=1+i\beta$. Nie ma w tych całkach osobliwości w $\lambda=1$. Surowy koszt sektorowy na ogonie wykazuje tam jednak skok z I §4.

**Dokładny powrót do definicji G00.** Dla rzeczywistych $\alpha>0$ i $\Theta$ koszt minorów addytywnych $m_f(r)$ to najmniejsze $m$, dla którego na wnętrzu półosi

$$
T_{j,m}>0\quad(1\le j<r),\qquad T_{r,m}\ge0 .
$$

Zastosowano [Alfa LXVII (67.1), rewizja b14e321](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXVII.md) z założeniami ciągłości na domkniętej półosi, analityczności we wnętrzu oraz braku tożsamościowo zerowych wrońskianów. Pierwsze dwa wynikają z I §§1–2, ostatnie z I §3. Dla jasności, konieczność ścisłości niżej opiera się na zlewaniu węzłów i wyborze dwóch różnych układów po obu stronach hipotetycznego zera, jak w LXVII §1. Wystarczalność opiera się na dwukrotnym użyciu kryterium wrońskianowego z LXVII §2. To jedyne użyte tu twierdzenie porównawcze z teorii alfa. Nie przejmujemy automatycznie żadnego oszacowania tempa deficytu. Gdy wrońskiany mają właściwy ścisły znak na ogonie, równoważnie niższe rzędy nie mogą mieć żadnego zera wewnętrznego, a wszystkie zera ostatniego rzędu muszą mieć parzystą krotność. Wynika to z rzeczywistej analityczności. Zespolona niezerowość na drodze w parametrze nie zastępuje kontroli końcowego znaku.

## 4. Dlaczego omijanie przeszkód ma ograniczenia

Pierwszy przykład w I §2 wyklucza całkowanie po pierwotnej półosi nawet dla $e^{-x}$ przy $\Im\lambda\ne0$. Przykład w I §4 pokazuje zmianę znaku mimo obejścia punktu krytycznego. Poniższe twierdzenie dotyczy nawet wszystkich poziomów całkowania na konturze dostosowanym.

**Twierdzenie.** Dla dowolnego ustalonego $\nu=a+ib$, $a>0$, $b\ne0$, istnieje rzeczywiste, dodatnie, ściśle malejące jądro $f$ analityczne na dodatniej półosi, z $f(0)=1$ i wszystkimi momentami skończonymi, dla którego $G_m(0)=0$ dla każdego $m\ge1$ przy $\lambda=1/\nu$.

**Dowód.** Weźmy $d=\pi/|b|$, $\eta=1/(1+e^{ad})$ i niezależne zmienne Bernoulliego $B_j$ o prawdopodobieństwie $\eta$ jedynki. Zmienna $V=\sum_{j\ge1}(d/j)(B_j-\eta)$ istnieje w $L^2$ przez sumowalność wariancji. Dla każdego ustalonego rzeczywistego $s$ wartości oczekiwane wykładników sum częściowych są wspólnie ograniczone. Istotnie od pewnego miejsca każdy czynnik iloczynu jest $1+O_s(j^{-2})$ przez centrowanie. To samo dla $2s$ daje jednostajną całkowalność i przejście do granicy dla wykładników zespolonych o części rzeczywistej $s$. Dodajmy niezależną standardową zmienną normalną $Z$ i połóżmy $U=V+Z$. Dla każdego $m\ge1$ w wartości oczekiwanej $e^{m\nu U}$ występuje czynnik

$$
e^{-\nu d\eta}(1-\eta+\eta e^{\nu d})=0
$$

z indeksu $j=m$. Niech $f(x)=\Pr(U>\log x)$ dla $x>0$. Gęstość $U$ jest dodatnia i ma całkowite przedłużenie przez splot z gaussowską, bo moduł zespolonego jądra na zwartym zbiorze jest ograniczony niezależnie od rzeczywistego przesunięcia. Stąd żądana analityczność po złożeniu z logarytmem. Dla $\Re s>0$ Fubini daje $\mathcal M f(s)=\mathbb E e^{sU}/s$, więc wszystkie momenty istnieją. Z I (1) w zerze otrzymujemy $G_m(0)=\nu\,\mathcal M f(m\nu)/(m-1)! = 0$, co kończy dowód.

W tym przykładzie nie pomoże homotopia zachowująca wartości całek, także na prostej $\lambda=1+i\beta$, $\beta\ne0$. Jądro zależy od wybranego parametru. Nie jest to wniosek o zerach samej $\Theta$ ani o każdym punkcie wewnętrznym spirali. Razem z (1)–(3) rozstrzyga to zakres ogólnego rachunku. Dalsza jednostajna regularizacja wymaga informacji o konkretnym jądrze.

## 5. Sektory dla normalizacji R5 i składnika gamma

W [II §2](LAMBDA_II.md) wstawiamy $z=pY$, $p=n^2$. Dla każdego $0<\eta<\pi/2$, $\lvert\arg z\rvert\le\pi/2-\eta$ oraz $N\ge1$ mamy, przy $a=5/4$,

$$
e^z z^{-a}\Gamma(a,z)=
\sum_{k=0}^{N-1}\frac{(a-1)^{\underline{k}}}{z^{k+1}}
+\mathcal R_N,\qquad
|\mathcal R_N|\le
\frac{|(a-1)^{\underline N}|}{|z|^{N+1}\sin\eta}.
$$

Potęga z podkreśleniem jest silnią opadającą. Po podstawieniu wzdłuż promienia dostajemy $\int_0^\infty e^{-zu}(1+u)^{a-1}\,du$, najpierw dla dodatniego $z$, następnie przez holomorficzność. Po $N$ całkowaniach przez części pozostaje całka z wykładnikiem $a-1-N<0$, ograniczona przez $1/\Re z$. Ta sama reprezentacja daje dokładne sumowanie Laplace’a szeregu w całej prawej półpłaszczyźnie. Transformata Borela $\sum_k (a-1)^{\underline k}u^k/k!=(1+u)^{a-1}$ ma jedyny skończony punkt rozgałęzienia w $-1$. Obrót promienia $u$ między kierunkami z $\Re(zu)>0$ w tej samej otwartej półpłaszczyźnie co kierunek dodatni nie napotyka tego punktu, a łuk w nieskończoności zanika wykładniczo. W tym zakresie nie ma skoku sum bocznych. Rekurencja z II redukuje $\Gamma(9/4,z)$ do tego przypadku. Dla całej sumy theta granicę stosowania obrotu daje §2. Nie przedłużamy sumy przez gęste osobliwości na brzegu i nie wnioskujemy z samej asymptotyki o znaku w pobliżu brzegu.
