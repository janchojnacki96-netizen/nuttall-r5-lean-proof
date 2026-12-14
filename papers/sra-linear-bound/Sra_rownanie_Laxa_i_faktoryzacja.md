# Liniowa granica liczby całkowań dla jądra Sry i deformacji potęgowych

Projekt Zrozumienie, 14 grudnia 2026.

**Twierdzenie.** Dla każdej ustalonej $0<\alpha<1$ istnieje $C_\alpha<\infty$ takie, że $m_\alpha(r)\le C_\alpha r$ dla $f_\alpha(t)=\Phi(t^\alpha)$. W szczególności jądro Sry, odpowiadające $\alpha=1/2$, ma liniową górną granicę liczby całkowań. Dowód jest bezwarunkowy względem hipotezy Riemanna.

W poprzednim kroku znak całkowitego wyznacznika został sprowadzony do macierzy w oknie przy prawej krawędzi. Tutaj kontrolujemy pełną faktoryzację przez równanie Laxa. Lokalna algebra z całkowitą długością ścieżki zachowuje rzeczywiste współczynniki macierzy. Niezależne od małego $p/M$ osłony łączą dowód po całkowaniu z wcześniejszymi surowymi znakami i z granicą $O_\alpha(r\log r)$ dla mniejszych rzędów.

## 1. Norma i rachunek komutatora

Na całkowitej siatce zapisujemy $B f(j)=\sum_k b_k(j) f(j+k)$. Używamy
$$
\tau b_k(j)=b_k(j+1),\qquad \Delta B=M(\tau B-B),\qquad
(DB)_k(j)=k b_k(j).
$$
Przy $\eta,\rho>0$ przyjmujemy normę
$$
\|B\|_{\eta,\rho}
=\sum_{n\ge0}\frac{\rho^n}{n!}
\sum_k e^{\eta|k|}\sup_j|(\Delta^n B)_k(j)|.
\tag{1}
$$
Rzuty na dowolny zbiór przekątnych mają normę najwyżej 1. Norma jest submultiplikatywna. Dla iloczynu przesunięcie w indeksie pośrednim komutuje z $\Delta$, a reguła Leibniza ma postać
$\Delta^n(bc)=\sum_{d=0}^{n}\binom nd(\Delta^d b)\,\tau^d(\Delta^{n-d}c)$. Sumy dwumianowe kasują się z $n!$. Przy $n=0$ norma dominuje normę operatorową na $\ell^2$ przez sumy po wierszach i kolumnach. Pochodne normy względem promieni spełniają
$$
\partial_\eta\|B\|_{\eta,\rho}=\|DB\|_{\eta,\rho},\qquad
\partial_\rho\|B\|_{\eta,\rho}=\|\Delta B\|_{\eta,\rho}
\tag{2}
$$
w obszarze zbieżności.

Dokładny rachunek przesunięć daje
$$
\|[B,C]\|_{\eta,\rho}
\le\frac{1}{M}\left(
\|DB\|_{\eta,\rho}\|\Delta C\|_{\eta,\rho}
+\|\Delta B\|_{\eta,\rho}\|DC\|_{\eta,\rho}\right).
\tag{3}
$$
Współczynnik iloczynu dwóch wybranych przesunięć jest
$b_k(j)c_\ell(j+k)$. W komutatorze dodajemy i odejmujemy
$b_k(j)c_\ell(j)$. Teleskopowanie pełnego przesunięcia o $k$ lub $\ell$
wnosi odpowiednio $|k|/M$ lub $|\ell|/M$ razy normę pierwszej różnicy.
Zastosowanie reguły Leibniza do kolejnych różnic i sumowanie w (1)
daje (3). W szczególności rachunek działa na całej siatce przed obcięciem,
więc w komutatorze nie powstaje sztuczny wpis brzegowy.

## 2. Pełne rozwiązanie równania Laxa przy małym $K/M$

**Twierdzenie.** Niech $A$ ma symetrię parzystości
$\overline A=SAS$, gdzie $S_{jj}=(-1)^j$. Załóżmy, że dla pewnych promieni
$\eta_0,\rho_0>0$
$$
\|A\|_{\eta_0,\rho_0}+\|\Delta A\|_{\eta_0,\rho_0}+\|DA\|_{\eta_0,\rho_0}\le K,
\qquad
K/M\le c\min(1,\eta_0,\rho_0)
\tag{4}
$$
dla bezwzględnej dostatecznie małej stałej $c>0$. Wtedy dla każdego
$s\in[0,1]$ istnieje dokładna faktoryzacja
$$
e^{sA}=L(s)U(s),
\tag{5}
$$
gdzie $L$ jest dolnotrójkątna z przekątną 1, $U$ jest górnotrójkątna z dodatnią rzeczywistą przekątną, a normy obu czynników i ich odwrotności w węższej wadze wykładniczej są najwyżej $e^{C K}$.

**Dowód.** Niech $P_-$ wybiera część ściśle dolnotrójkątną, a $P_+=1-P_-$. Rozwiązujemy równanie Laxa
$$
\dot B=[B,P_-B],\qquad B(0)=A.
\tag{6}
$$
Na potrzeby oszacowania piszemy $V=DB$ i $W=\Delta B$. Różniczkowanie daje dokładnie
$$
\dot V=[V,P_-B]+[B,P_-V],\qquad
\dot W=[W,P_-\tau B]+[B,P_-W].
$$
Pierwsza formuła używa własności derywacji $D$; druga używa
$\Delta[B,C]=[\Delta B,\tau C]+[B,\Delta C]$. Nie dochodzi dodatkowy czynnik $M$.

W normie o chwilowych promieniach $\eta(s),\rho(s)$ piszemy $E=\|B\|+\|V\|+\|W\|$. Z (2)–(3) dostajemy dla górnej pochodnej Diniego
$$
\frac{d^+E}{ds}
\le \frac{2 E^2}{M}
+\left(\eta'+\frac{2E}{M}\right)\partial_\eta E
+\left(\rho'+\frac{2E}{M}\right)\partial_\rho E.
\tag{7}
$$
Na przykład dwa komutatory w równaniu dla $W$ kosztują co najwyżej
$2(\|DW\|\|W\|+\|\Delta W\|\|V\|)/M$. Analogicznie dla $V$.
Wybieramy $\eta'=\rho'=-4K/M$. Dopóki $E\le2K$, dwa ostatnie
współczynniki są niedodatnie. Ze skalarnej nierówności
$E'\le2E^2/M$ mamy $E(s)\le K/(1-2Ks/M)<2K$ na $[0,1]$
przy (4). Promienie pozostają co najmniej połową początkowych.
To daje pełną osłonę, także gdy $K$ rośnie z rozmiarem.

Dla ścisłości można najpierw obciąć równanie i dane początkowe do
przekątnych $|k|\le N$, rzutując prawą stronę (6) przez ten sam rzut.
Rzut komutuje z $D,\Delta,\tau,P_-$ i nie zwiększa norm, więc (7)
działa jednostajnie w $N$. Dla ustalonego $N$ jest to zwykłe
równanie w przestrzeni Banacha złożonej ze skończenie wielu ciągów
ograniczonych. Szeregi po $n$ w (1) są wtedy zbieżne dla każdego
promienia, bo $\Delta$ jest ograniczone przez $2M$, i można
różniczkować promienie. Osłona $E$ pozwala przedłużyć rozwiązanie do 1.
W mniejszej wadze $\eta$ różnica dwóch prawych stron wynikająca z
rzutu ma moduł $O(K^2 e^{-c_\eta N})$, bo waga użyta w tym rachunku
jest ściśle mniejsza od połowy $\eta_0$. W zwykłej normie
iloczynowej komutator ma stałą Lipschitza $O(K)$ na ograniczonej
kuli. Dla ustalonego $M,K$ nierówność Grönwalla daje zbieżność
galerkinowską w mniejszej wadze i równanie (6) w granicy. Osłony
norm pochodnych przechodzą przez granicę przez półciągłość sum
nieujemnych. To także uzasadnia zachowanie parzystości przez jednoznaczność.

Teraz rozwiązujemy
$$
\dot L=L\,P_-B,\qquad
\dot U=P_+B\,U,\qquad L(0)=U(0)=I.
$$
Równania są liniowe w odpowiedniej algebrze normowanej i zachowują
trójkątność. Rozwiązania i ich odwrotności mają normę najwyżej
$e^{2K}$ w węższej wadze, z osłony $\|B(s)\|\le2K$. Przekątna
$L$ jest stała, a przekątna $U$ wynosi
$\exp(\int_0^s B_{jj}(v)\,dv)>0$, ponieważ symetria parzystości
daje rzeczywiste $B_{jj}$. Z (6) wynika $(LBL^{-1})'=0$,
więc $LBL^{-1}=A$. Stąd $(LU)'=A LU$ i dostajemy (5).

## 3. Lokalne rachunki z zachowaniem całkowitej długości ścieżki

Globalne przedłużenie z §2 można zastąpić skończonym rachunkiem analitycznym, w którym przechowujemy długość drogi osobno od jej wypadkowego przesunięcia. To zachowuje fizyczne współczynniki i tę samą energię Laxa.

Przy $p/M=\theta$ bierzemy środek położony w indeksie $p$; wpis w wierszu $j$ zależy od $x=j/M-\theta$. Element algebry ma współczynniki $a_{n,k}(x)$, gdzie $0\le n\le N$, $|k|\le n$. Liczba $n$ jest całkowitą długością drogi, a $k$ jej wypadkowym przesunięciem. Mnożenie par to
$$
(a_{n,k} b_{m,\ell})(x)=a_{n,k}(x)b_{m,\ell}(x+k/M)
$$
w stopniu $n+m$ i przesunięciu $k+\ell$. Wyrazy o $n+m>N$ odrzucamy. Jest to iloczyn łączny, bo przesunięcia sumują się oraz długość jest addytywna. Dla promienia $r>N/M$ niech $|f|_d$ będzie sumą modułów współczynników Taylora $f$ w promieniu $d$ wokół zera. Definiujemy
$$
\|A\|_{\eta,r}^{\mathrm{lok}}=\sum_{n=0}^N e^{\eta n}\sum_{|k|\le n}|a_{n,k}|_{r-n/M}.
\tag{8}
$$
Jeżeli $|x|\le r-(n+m)/M$, to $|x+k/M|\le r-m/M$. Tę samą regułę stosujemy w normie Taylora, korzystając z $|f(\cdot+h)|_d\le |f|_{d+|h|}$, więc (8) jest submultiplikatywna. Tożsamość dla różnicy przesunięcia wynika z całkowania po odcinku długości $|k|/M$, który mieści się w tym samym zakresie promieni. Oznaczając przez $\mathscr D$ mnożenie stopnia $n$ przez $n$, a przez $\partial_x$ różniczkowanie funkcji współczynnikowych, mamy
$$
\|[A,B]\|^{\mathrm{lok}}_{\eta,r}
\le \frac{1}{M}\left(
\|\mathscr D A\|^{\mathrm{lok}}_{\eta,r}\|\partial_x B\|^{\mathrm{lok}}_{\eta,r}
+\|\partial_x A\|^{\mathrm{lok}}_{\eta,r}\|\mathscr D B\|^{\mathrm{lok}}_{\eta,r}\right).
\tag{9}
$$
W dowodzie odejmujemy w każdym składniku iloczyn bez przesunięcia i korzystamy z $|k|\le n$. Obie pochodne są derywacjami, komutują z rzutami trójkątnymi, a $\partial_\eta\|A\|^{\mathrm{lok}}=\|\mathscr D A\|^{\mathrm{lok}}$ i $\partial_r\|A\|^{\mathrm{lok}}=\|\partial_x A\|^{\mathrm{lok}}$.

Wykorzystujemy dowód §2 z $V=\mathscr D B,\ W=\theta\partial_x B$. Piszemy $E=\|B\|+\|V\|+\|W\|$. Zamiast (7) dostajemy
$$
\frac{d^+ E}{ds}
\le \frac{2E^2}{M\theta}
+\left(\eta'+\frac{2E}{M\theta}\right)\partial_\eta E
+\left(r'+\frac{2E}{M}\right)\partial_r E.
\tag{10}
$$
Istotnie, w osłonie komutatora z $V$ lub $W$ derywacja po $x$ wnosi $1/\theta$, który w części związanej z $\partial_r E$ znosi przeskalowanie $W$. Dla $E(0)\le K$ wybieramy $\eta'=-4K/(M\theta),\ r'=-4K/M$. Jeżeli $K/(M\theta)$ jest dostatecznie małe względem początkowej wagi oraz zapasu $(r(0)-N/M)/\theta$, to $E(s)\le2K$ dla $0\le s\le1$. Jak poprzednio rozwiązujemy równanie Laxa i otrzymujemy $e^{sA}=\mathcal L(s)\mathcal U(s)$ dokładnie w algebrze obciętych długości, z osłoną $e^{2K}$ na czynniki i odwrotności.

Dla ścisłości w dowodzie energii można rzutować dane i równanie na stopnie Taylora najwyżej $D_0$ w $x$. Rzut jest kontrakcją. Przy różniczkowaniu po $x$ dostajemy rzut na stopnie najwyżej $D_0-1$ współczynników zróżniczkowanej prawej strony, co nadal daje nierówność (10). Przy $\mathscr D$ rzut komutuje dokładnie. Otrzymujemy zatem niezależną od $D_0$ osłonę i rozwiązanie do czasu 1. Na nieco mniejszym promieniu $r$, wciąż większym od $N/M$, ogony Taylora maleją geometrycznie, z ilorazem ograniczonym przez $\max_{0\le n\le N}(r'-n/M)/(r-n/M)<1$ dla $r'<r$. Iloczyn ma w tej normie stałą 1, więc granicę uzyskujemy przez porównanie równań całkowych i Grönwalla. Trójkątność, symetria parzystości i osłony przechodzą do granicy. Przekątna $\mathcal L$ jest tożsamością w algebrze, a $\mathcal U$ ma tam odwracalną przekątną. Po lokalnej ewaluacji znak przekątnej $\mathcal U$ sprawdzimy przez ciągłość, używając przybliżonej odwrotności.

## 4. Rozmiar generatora istotny dla progu liniowego

Wracamy do $M=m-1,\ k(a)u=L,\ Y=y(a),\ M=LY$ oraz funkcji
$$
G(z)=\log\frac{\Psi(M(1+z))}{\Psi(M)}.
$$
Potrzebne jest nieco ostrzejsze wejście od poprzedniego $\|G\|\le C_\alpha Y$. Jednostajnie dla $L\ge L_0$ i dużych $M$,
$$
G(0)=0,\qquad G'(0)=O_\alpha(1),\qquad \sup_{|z|\le\delta}|G(z)|\le C_\alpha Y.
\tag{11}
$$
Dwie skrajne własności już mamy z *Sra_lokalizacja_macierzy_po_calkowaniu*, §3. Dla środkowej zachowujemy pełną postać wyniku analizy siodła. Wyraz główny to $Y\psi(\eta_z,z)$, z $\psi(\eta,z)=(1+z)L v(\eta)-(e^\eta-1)$ i prostym siodłem $\eta_z$. Pozostały logarytm po normalizacji wartością w zerze jest analityczny i jednostajnie ograniczony na małym dysku. Wynika to z analitycznej, jednostajnie niezerowej amplitudy i z osłony $1+O(Y^{-1/2})$ dla czynnika błędu w jednostajnym oszacowaniu siodłowym. W $z=0$ siodło jest dokładnie $\eta_0=0$ i $\psi_\eta(0,0)=0$. Ponadto $\psi_z(0,0)=L v(0)=0$. A zatem pochodna głównego wykładnika w zerze znika dokładnie. Osłona dla pochodnej pozostałego czynnika wynika z Cauchy'ego na mniejszym dysku.

Niech $\theta=p/M$ będzie małą dodatnią stałą. Możemy objąć jednym rachunkiem $\theta$ z małego ustalonego podprzedziału dodatniej półosi, ale poniższe osłony mają stałe jednostajne aż do małych $\theta$, z warunkiem, że $M$ jest dostatecznie duże dla wybranego $\theta$. On pozwala w szczególności wymusić $Y\sqrt\theta\ge1$. Przy środku $x=0$ odpowiadającym indeksowi $p$, przekątna $Z=(J_M-MI)/M$ jest funkcją $-2(\theta+x)$, a górna i dolna sąsiednia przekątna to
$$
-\mathrm{i}\sqrt{(\theta+x+1/M)(1-\theta-x)},\qquad
-\mathrm{i}\sqrt{(\theta+x)(1-\theta-x+1/M)}.
$$
Gałęzie zgodne z rzeczywistymi pierwiastkami są analityczne na $|x|\le\theta/2$ i ograniczone przez $C\sqrt\theta$. Przekątnej dajemy stopień długości 0, obu sąsiednim przekątnym stopień 1. Oznaczmy $N=\lfloor\theta M/16\rfloor$, $r(0)=\theta/4$, $\eta(0)=1$. Osłony od Cauchy'ego dla funkcji współczynnikowych dają
$$
\|Z\|+\|\theta\partial_x Z\|+\|\mathscr D Z\|\le C\sqrt\theta
$$
w lokalnej normie początkowej. Dla argumentu o normie $O(\sqrt\theta)$ z (11) mamy
$$
\|G(Z)\|+\|\theta\partial_x G(Z)\|+\|\mathscr D G(Z)\|
\le C(\sqrt\theta+Y\theta)\le C'Y\theta.
\tag{12}
$$
Wynika to z szeregu Cauchy'ego dla $G$. Wyraz liniowy ma współczynnik ograniczony bez udziału $Y$, a wyrazy stopni co najmniej 2 kosztują $O(Y\theta)$. Derywacje szeregu dodają czynnik równy stopniowi, co nie zmienia tych osłon.

A zatem możemy wziąć $A=G(Z)$ w algebrze lokalnej i $K=CY\theta$, dzięki czemu $K/(M\theta)=C/L$. Straty $\eta,r/\theta$ w (10) są $O(1/L)$. Wybieramy $L_0$ niezależne od małego $\theta$. Pozwala to zachować promień $r\ge\theta/8>N/M$ i $\eta\ge1/2$ w całej homotopii. Warunek $G'(0)=O(1)$ ma tu znaczenie, bo pozwala utrzymać tę samą stałą $L_0$ dla wszystkich dostatecznie małych proporcji $p/M$.

## 5. Lokalizacja fizyczna ze stałymi niezależnymi od $p/M$

Wybieramy $q=4p$ oraz $d_0=\lambda\sqrt\theta$ z małą stałą bezwzględną $\lambda>0$. Niech $J_q$ oznacza wiodący blok $J_M$. W porównaniu z wcześniejszym lematem potrzebujemy oszacowania
$$
\left\|P_p\bigl(\Psi(J_M)-\Psi(J_q)\bigr)P_p/\Psi(M)\right\|
\le C e^{-c\theta M},
\tag{13}
$$
ze stałymi niezależnymi od małego $\theta$ i przy $L\ge L_0$ ze stałym $L_0$. Poniższe osłony działają jednostajnie, gdy $\theta\ge c_*/\log M$ dla ustalonego $c_*>0$ i dużego $M$.

Oznaczmy $d=(x-a)/u=r_x-1$ i $A_M=J_M-MI$. Dla $|d|\le d_0$ porównujemy $e^{d A_M}$ i $e^{d A_q}$. Ich wiodące bloki zgadzają się w potęgach stopnia $n<h=2(q-p+1)$, ponieważ ścieżka trójprzekątniowa musi wyjść poza $q$ i wrócić. Dla każdej wyższej potęgi wystarczy blok indeksów do $p+n$, bo zaczynamy w pierwszych $p$ współrzędnych. Z jawnych wpisów $A_M$ norma tego bloku jest najwyżej $C\sqrt{M(p+n)}$, z naturalnym obcięciem na końcu macierzy. Gdy $n\ge h$, jest to najwyżej $C'\sqrt{Mn}$. Tak samo dla przyciętej macierzy. Stąd
$$
\|P_p(e^{dA_M}-e^{dA_q})P_p\|
\le 2\sum_{n\ge h} (C e |d|\sqrt{M/n})^n
\le Ce^{-c\theta M}
$$
po wyborze małego $\lambda$, bo $h\ge6\theta M$. Mnożymy przez $e^{Md}$ i całkujemy z $f_\alpha(x)$. Czynnik $\Psi(M)=\int e^{Md}f_\alpha(x)\,dx$ dominuje masę użytego odcinka.

Na ogonach nie porównujemy już całej funkcji $f_\alpha$ przez jej stałe maksimum przy $d$ małym. Zamiast tego zachowujemy jej tłumienie po obu stronach $a$. Dla $|d|\le d_1$ z małym ustalonym $d_1>0$, $\eta=4(x^\alpha-a^\alpha)$ spełnia
$$
|\eta-Ld|\le C_\alpha Ld^2,\qquad
\eta\le Ld,\qquad
\eta\ \text{ma znak}\ d,
\tag{14}
$$
przez wklęsłość i Taylora $x^\alpha$ na $x/a=1+(u/a)d$, gdzie $u/a\le1$. Dla $x$ z tego odcinka mamy
$f_\alpha(x)\le C_\alpha Y^{9/4} e^{-Y} e^{(9/4)\eta-Y(e^\eta-1)}$.
Dolna osłona mianownika to
$\Psi(M)\ge c_\alpha Y^{9/4} e^{-Y}/(k(a)\sqrt Y)$
z rzeczywistego siodła. Długość rozpatrywanego odcinka w $x$ jest najwyżej $2d_1 u$, więc względny czynnik objętościowy jest wielomianowy, rzędu najwyżej $C L\sqrt Y$.

Dla $d=-b<0,\ d_0\le b\le d_1$, pełny blok jest osłonięty przez
$\exp[-(M-2p)b]$ z dokładnej postaci unitarnej po skalowaniu. Blok przycięty ma osłonę $\exp[-(M-2q)b]$, ponieważ część hermitowska $J_q$ to przekątna $M-2j$. Po podzieleniu wykładnika przez $M$, wspólnie z zanikiem $f_\alpha$, górna granica jest co najwyżej
$$
-b+8\theta b+\frac{1-e^{-L(b+C_\alpha b^2)}}{L}.
$$
Dla $Lb\le2$ stosujemy $1-e^{-z}\le z-c z^2$ na odpowiednim ustalonym zwartym przedziale, a dla $Lb\ge2$ wystarcza $1-e^{-z}\le1$. Po zwiększeniu stałego $L_0$ suma bez $8\theta b$ jest najwyżej $-c b\min(Lb,1)$. Ponieważ $b\ge\lambda\sqrt\theta$, dla dostatecznie małego $\theta$ człon $8\theta b$ zużywa najwyżej połowę tej osłony, jednostajnie przy $L\ge L_0$. Całość jest najwyżej $-c'\theta$. Czynnik $e^{(9/4)\eta}$ na tym ogonie jest co najwyżej 1.

Dla $d_0\le d\le d_1$ pełny wiodący blok ma normę najwyżej
$\exp(M\operatorname{artanh}d)$. Jest to to samo skalowanie macierzy $B_r$ przez $\operatorname{diag}(1,\sqrt{r/(2-r)})$, tym razem dla $r=1+d<2$; odwrotne skalowanie w bloku ma normę najwyżej 1. Przycięta macierz ma nawet osłonę $e^{Md}$ przez jej część hermitowską. Mamy $\operatorname{artanh}d\le d+Cd^3$, a z (14)
$(e^\eta-1)/L\ge d+cLd^2$ dla małego $d_1$ i dużego stałego $L_0$.
To daje wykładnik najwyżej $-c M L d^2$, po zmianie stałej. Czynnik $e^{(9/4)\eta}$ wnosi najwyżej $e^{C L d}$ i jest pochłaniany przy dużym $M$ i $\theta\ge c_*/\log M$. Dostajemy $\exp(-c'\theta M)$ również z prawej.

Dla $d\le-d_1$ wystarczy poprzednia globalna osłona zanikająca jak $\exp(-cM)$ i $\Psi(M)\ge ce^{-Y}$. Dla $d\ge d_1$ używamy poprzedniego prawego ogona $y(x)/4\ge M(2d+1)$, przy $L_0$ zależnym od stałego $d_1$, a nie od $\theta$. Te dwie osłony są silniejsze niż potrzebne. Wielomianowe czynniki w porównaniach pochłania $\exp(-c\theta M)$ przez $\theta M\gg\log M$. To dowodzi (13).

## 6. Ewaluacja lokalnej faktoryzacji i znak prawej krawędzi

Pracujemy z dokładnym $A_q=G(Z_q)$, a $P=P_p$. Wybieramy okno
$W=[p-2w,p+w)$ oraz jego lewą część $P_W=[p-2w,p)$, gdzie
$$
w=\lceil K_1\theta Y\rceil
$$
dla dostatecznie dużej stałej $K_1$. Przy $L_0$ dużym okno mieści się w bloku $q$ i w $|x|\le\theta/32$. W §2–3 noty *Sra_okno_brzegowe_macierzy_po_calkowaniu* wszystkie wagi i osłony działają teraz z $\theta Y$ zamiast $Y$: na pełnym bloku $q=4p$ oraz po przecinaniu krawędzi $\|Z\|_\nu\le C\sqrt{\theta}$, a (11) daje $\|A\|_\nu\le C\theta Y$. Dla różnicy generatorów po przecięciu krawędzi używamy szeregu (11) na okręgu promienia $C'\sqrt\theta$ z $C'$ wybranym większym od stałej normy $Z$. Względna osłona współczynnika Cauchy'ego to $\exp(O(\theta Y))$ dla $e^{sG}$, a dla $G$ jest $O(\theta Y)$ na tym okręgu. W teleskopowej osłonie różnicy oscylatory $R-\|Z\|_\nu$ są rzędu $\sqrt\theta$, co znosi czynnik $\sqrt\theta$ z przeciętej krawędzi. W rezultacie (3)–(7) poprzedniej noty zachodzą z $CY$ zastąpionym przez $C\theta Y$, i z innymi stałymi bezwzględnymi w wadze.

Pozostaje ustalić znak lokalnej poprawki w $W$. Poniżej $\mathcal E(B)$ oznacza fizyczną ewaluację uciętego szeregu: wpis $(j,j+k)$ jest sumą $b_{n,k}(j/M-\theta)$ po przechowywanych długościach. Z (8) przy odpowiedniej małej $\nu>0$ wagi $\|\cdot\|_\nu$ ewaluowanych czynników są najwyżej $e^{CK}$. W produktach ograniczonych do $W$ wyrazy o sumie długości większej niż $N$ mają normę co najwyżej $e^{CK-\nu N}$. W wyrazach o sumie długości najwyżej $N$ wszystkie potrzebne pozycje są w obszarze analitycznym, nawet gdy pośredni indeks wychodzi z $W$: dla $|x|\le\theta/32$ i przesunięcia o module najwyżej $n/M$ pozostaje wymagany promień $r-m/M$, ponieważ $n+m\le N$ i $r\ge\theta/8$.

Niech $L_W(s),U_W(s)$ będą ograniczeniami ewaluowanych czynników $\mathcal L(s),\mathcal U(s)$. Są trójkątne i zachowują parzystość. Zarówno one, jak i ich ograniczenia do $P_W$, mają odwrotności o normie najwyżej $e^{CK}$, po zmianie stałej. Istotnie, mnożenie czynnika przez ewaluowaną formalną odwrotność daje identyczność z błędem $e^{CK-\nu N}$. Iloczyn dwóch macierzy tej samej orientacji trójkątnej dla wpisu w przyciętym odcinku potrzebuje tylko indeksów pośrednich pomiędzy jego wierszem i kolumną. Nie powstaje więc strata z obcięcia prowadząca przez lewą lub prawą krawędź. Dla $L_0$ dużego mamy $CK\ll\nu N$, a wniosek wynika z szeregu Neumanna. Przekątne pozostają rzeczywiste, niezerowe i dodatnie wzdłuż $s\in[0,1]$.

Zapiszmy $Q_W(s)=L_W(s)U_W(s)$ oraz $A_W=G(Z_W)$, gdzie $Z_W$ to rzeczywiste przycięcie do $W$. Dla $i,j\in W$ różnica pomiędzy $Q_W(s)$ a $e^{sA_W}$ ma osłonę
$$
C e^{C\theta Y}\Bigl(
e^{-\nu N}
+e^{-\nu(d_{\ell}(i)+d_{\ell}(j))}
+e^{-\nu(d_r(i)+d_r(j))}
\Bigr).
\tag{14}
$$
Tu $d_{\ell},d_r$ są odległościami od odpowiednich końców $W$. Uzasadnienie jest dwuetapowe.

Po pierwsze, licząc $e^{sA_W}= (e^{sG})(Z_W)$ przez skalarne współczynniki potęg, można odrzucić ścieżki o długości przekraczającej $N$ z błędem $C e^{C\theta Y-\nu N}$. Istotnie, na dysku promienia $C'\sqrt\theta$ mamy $|e^{sG}|\le e^{C\theta Y}$, a ważona suma bezwzględnych wpisów $Z_W$ jest mniejsza niż połowa tego promienia przy wyborze $C'$. Pozostałe ścieżki zgadzają się z ewaluacją $e^{sG(Z)}$ w algebrze lokalnej, z wyjątkiem ścieżek, które wychodzą poza $W$. Gdy taka ścieżka przekracza lewą krawędź i wraca, ma długość co najmniej $d_\ell(i)+d_\ell(j)$, a analogicznie dla prawej. Suma bezwzględna po ścieżkach jest ograniczona przez tę samą majorantę Cauchy'ego, bo wszystkie odwiedzone współczynniki w zasięgu do $N$ kroków mają moduł $O(\sqrt\theta)$. Waga długości daje dwa ostatnie wyrazy w (14).

Po drugie, porównujemy ewaluację formalnego iloczynu $\mathcal L\mathcal U$ z $L_W U_W$. Długości wyższe od $N$ kosztują $e^{CK-\nu N}$ przez normy czynników. Dla pozostałych długości jedyna różnica pochodzi z indeksu pośredniego poza $W$, wymaganego do obliczenia wpisu iloczynu. Dolna, a potem górna orientacja wymusza, że ten indeks jest co najwyżej $\min(i,j)$, zatem tylko lewa krawędź może dać brakujący wpis. Łączna długość musi obejmować odległości obu końców od lewej krawędzi. Normy ważone obu czynników dają osłonę jak w (14). Dokładna faktoryzacja w algebrze obciętych długości umożliwia połączenie obu porównań.

Na $P_W$ rozważamy
$$
B(s)=e^{-s A_{p,W}}P_W Q_W(s)P_W,\qquad
A_{p,W}=P_W A_W P_W .
$$
Blok $P_W Q_W P_W$ jest dokładnie iloczynem dwóch przyciętych trójkątnych czynników, bo tym razem może on potrzebować tylko indeksów pośrednich z $P_W$. Cała macierz $B(s)$ ma więc normę odwrotności najwyżej $e^{C\theta Y}$, jednostajnie w $s$, zachowuje parzystość i $B(0)=I$.

Z (14), po pomnożeniu z lewej przez $e^{-sA_{p,W}}$, otrzymujemy
$$
B(s)=I+K_{\rm prawy}(s)+H_{\rm lewy}(s)+E_{\rm mały}(s).
$$
Tutaj $K_{\rm prawy}=e^{-sA_{p,W}}P_W e^{sA_W}P_W-I$ ma osłonę (3) z $CY$ zastąpioną przez $C\theta Y$, a $H_{\rm lewy}$ ma analogiczną osłonę z odległościami od lewego końca $W$. Błąd ma normę najwyżej $C e^{C\theta Y-c w}+C e^{C\theta Y-c N}$. Rzeczywiście prawy koniec $W$ jest odległy o $w$ od $P_W$, a mnożenie przez $e^{-sA_{p,W}}$ zachowuje osłony w odległości od końca przez jego ważoną normę. Można formalnie wziąć jako $H_{\rm lewy}$ zmianę obciętą do pierwszych $w$ indeksów i włączyć pozostałe wpisy do $E_{\rm mały}$, korzystając z (14). Po ograniczeniu $K_{\rm prawy}$ do ostatnich $w$ indeksów pozostaje błąd tej samej wielkości. Zatem $B(s)$ jest z dokładnością do tego błędu sumą prostą dwóch rozłącznych macierzy brzegowych. Lewa pochodzi od $H_{\rm lewy}$, a prawa to $C_W(s)$ z *Sra_okno_brzegowe_macierzy_po_calkowaniu* z parametrem $s$.

Przy dużym $K_1$ i następnie dużym $L_0$, błąd pomnożony przez $\|B(s)^{-1}\|$ ma normę poniżej $1/2$, bo $w\asymp K_1\theta Y$ i $N\asymp\theta M$. Suma prosta jest odwracalna jednostajnie w $s$, każdy jej blok ma normę odwrotności najwyżej $C e^{C\theta Y}$, a obie determinanty są rzeczywiste i zaczynają od 1. Prawa macierz $C_W(1)$ ma więc dodatni wyznacznik. Kontrola prawego okna z poprzedniej noty przechodzi teraz na $P_p e^{A_q}P_p$, z dodatnim znakiem i normą odwrotności najwyżej $C e^{C\theta Y}$. W ostatnim kroku (13) zachowuje znak dla pełnego wyznacznika: $C e^{-c\theta M}e^{C\theta Y}$ jest małe po stałym zwiększeniu $L_0$. Wszystkie wybory $K_1,L_0$ są niezależne od małego $\theta$.

## 7. Od dodatniego okna do $m_\alpha(r)=O_\alpha(r)$

Niech $M=\lceil K_\alpha r\rceil$, $m=M+1$, ze stałą $K_\alpha$
do wybrania. Weryfikujemy wszystkie $D_p[I^{m}f_\alpha](t)$, $p\le r$,
$t\ge0$. Korzystamy z dwóch wcześniejszych rezultatów z
*Sra_granica_r_log*.

Po pierwsze, istnieje $C'_\alpha$ takie, że ścisłe znaki do rzędu $p$
są zapewnione globalnie po co najwyżej $C'_\alpha p\log(2+p)$
całkowaniach. Znaki te utrzymują się po dalszym całkowaniu. Zatem małe
rzędy $p\le c_\alpha M/\log M$ są objęte tym wynikiem, przy ustalonym
odpowiednio małym $c_\alpha>0$. Dla pozostałych
$$
c_\alpha/\log M\le\theta=p/M\le 1/K_\alpha.
$$
To jest dokładnie zakres, w którym osłony powyżej są jednostajne. W
szczególności $\theta M\gg\log M$, $\theta Y\to\infty$ i
$Y\sqrt\theta\to\infty$, korzystając z
$L\le\alpha\log(Y/\pi)$.

Po drugie, dla surowego $f_\alpha$ wystarcza próg $y(t)\ge C''_\alpha p$
do ścisłych znaków do rzędu $p$ na całym ogonie od $t$. Znaki
utrzymują się na tym ogonie po całkowaniu. Jeżeli w danym $t$ mamy
$L\ge L_0$, stosujemy §3–6. Stałe $L_0$ oraz górną dopuszczalną granicę
$\theta_*$ wybraliśmy niezależnie od $\theta$.

Gdy $L<L_0$, z $0<\alpha<1$ mamy
$(t/a)^\alpha\ge t/a$, więc
$$
4(a^\alpha-t^\alpha)\le4a^\alpha(1-t/a)=L/\alpha .
$$
Stąd
$$
y(t)\ge Y e^{-L/\alpha}=\frac{M}{L}e^{-L/\alpha}
\ge \frac{M}{L_0} e^{-L_0/\alpha}.
$$
Wybieramy $K_\alpha\ge
\max(\theta_*^{-1}, C''_\alpha L_0 e^{L_0/\alpha})$.
Wtedy w tym zakresie działa wcześniejszy surowy próg. Wybór jest
niesprzeczny, ponieważ $L_0$ nie rośnie przy zmniejszeniu $p/M$.
To daje ścisłe znaki dla wszystkich $p\le r$ i $t\ge0$, przy
dostatecznie dużym $r$. Zwiększenie stałej obejmuje skończony
początkowy zakres $r$. Kryterium wrońskianowe daje
$m_\alpha(r)=O_\alpha(r)$.

Dowód ustala skończoną górną granicę liniową. Istnienie granicy
$m_\alpha(r)/r$ i jej dokładna wartość pozostają osobnymi pytaniami.

## 8. Stan certyfikatu rzędu 100

Dla poziomu 180 ciągły certyfikat w pobliżu zera obejmuje
$[0,0{,}8945]$. Dodatni ogon zaczyna się przy
$t=1{,}500625=(49/40)^2$. Jest to certyfikat surowych znaków,
który przechodzi na poziom 180 przez całkowanie ogonowe.

Nowe pasmo ogona korzysta ze wspólnej osłony części rzeczywistej i
urojonej $\Delta$ na dysku $|w|\le77/50$. Przy
$\sqrt{1+w/(2b)}=X+\mathrm{i}V$ i $\eta=4b|V|$ mamy
$$
 X^2\ge 1-\frac{\eta^2}{16b^2}
 -\frac{\sqrt{(77/50)^2-\eta^2}}{2b}.
$$
Wynika to z tożsamości
$\left|(X+\mathrm{i}V)^2-1\right|^2=(X^2+V^2-1)^2+4V^2$.
Sprawdzamy nierówność dla $\Re(y e^\Delta)/y=e^{4b(X-1)}\cos\eta$
na 256 przedziałach dla $\eta$, zachowując obie zależności naraz.
Dolna granica przekracza $1/49$. W połączeniu z poprzednim
rozdzieleniem logarytmu pierwszego modu od reszty daje to górną
osłonę perturbacji mniejszą niż $0{,}375<\log 2$ na
$[(49/40)^2,(31/25)^2]$. Poprzedni ogon zaczynał się przy
$(31/25)^2$.

Ujemny świadek na poziomie 179 daje $m_{1/2}(100)\ge180$.
Do ustalenia równości potrzebne jest jeszcze pokrycie luki pomiędzy
$0{,}8945$ a $1{,}500625$. Ogólne twierdzenie liniowe zapewnia
skończoną wielokrotność $r$; samo nie ustala wartości $m_{1/2}(100)$.
