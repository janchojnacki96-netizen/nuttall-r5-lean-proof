# Λ IV. Jak wykryć nierzeczywisty biegun w jądrze dualnym

**Zakres Λ.F1–F8, próba Λ.F9.** Ustalamy normalizację przez $F$ z planu #242. Wszystkie równoważności poniżej są niezależne od założenia RH. Ich prawa strona pozostaje do udowodnienia. Nie zakładamy prostoty zer, rozdzielenia ich części rzeczywistych ani bezwzględnej zbieżności nieskończonego szeregu residuów odwrotności.

Dwa wyniki można stosować oddzielnie.

- Dla odwrotności $1/F$ wystarczy badać wspólne **przedziały bez zer** skończonych rodzin wrońskianów daleko na półosi. Długość tych przedziałów musi być nieograniczona dla każdego ustalonego rzędu. Przy pierwszej nierzeczywistej parze podajemy ograniczenie rzędu potrzebnego do jej wykrycia.
- Dla pochodnej logarytmicznej $F'/F$ wystarczy badać **jeden punkt** i wszystkie rzędy. Indeks ujemny ciągu macierzy w tym punkcie liczy różne pary nierzeczywistych zer $F$. Pokazujemy, jak zbudować te macierze również z pochodnych jądra $1/F$.

## 1. Normalizacja i iloczyn (F1, F8)

Niech

$$
\xi(w)=\tfrac12 w(w-1)\pi^{-w/2}\Gamma(w/2)\zeta(w),\qquad
F(s)=\frac{\xi(1/2+\sqrt s/2)}{\xi(1/2)},\qquad R(s)=\frac{F'(s)}{F(s)}.
$$

Funkcja $\xi$ jest całkowita. Wystarczą równanie funkcyjne, usunięcie bieguna w $1$ i odbicie do prawej półpłaszczyzny. Nie ma zer rzeczywistych. W $(0,1)$ wynika to z dodatniości sumy naprzemiennej dla $(1-2^{1-w})\zeta(w)$, poza tym przedziałem z iloczynu Eulera, wartości granicznych i symetrii. Parzystość względem $1/2$ usuwa zależność od pierwiastka w $F$, a $F(0)=1$. Oznaczamy przez $p$ **różne** zera $F$, a przez $m_p$ ich krotności. Dla $\rho=\tfrac12+\delta+i\gamma$ mamy

$$
p=4(\rho-\tfrac12)^2=4(\delta^2-\gamma^2)+8i\delta\gamma,\quad
|\delta|<\tfrac12,\quad\gamma\ne0.
$$

Para $\rho,1-\rho$ daje jeden punkt $p$ z pierwotną krotnością, bo podstawienie jest lokalnie odwracalne. W każdej półpłaszczyźnie $\Re p\ge b$ jest skończenie wiele punktów. Gdy $|p|\to\infty$, mamy $\Re p=-|p|+O(1)$ oraz $|\Im p|=O(\sqrt{|p|})$. Wszystkie rzeczywiste $p$ są ujemne.

**Uzasadnienie wzrostu.** Dla $\Re w\ge1/2$ reprezentacja
$\zeta(w)=w/(w-1)-w\int_1^\infty \{x\}x^{-w-1}\,dx$
wynika z całkowania funkcji schodkowej dla $\Re w>1$ i przedłużenia. Stąd $(w-1)\zeta(w)=O((1+|w|)^2)$. Nierówność $|\Gamma(w/2)|\le\Gamma(\Re w/2)$ i wzór Stirlinga dają $\log\max_{|s|=u}|F(s)|=O(\sqrt u\log u)$, wybierając pierwiastek o nieujemnej części rzeczywistej. Wzdłuż dodatniej osi wzór Stirlinga i $\zeta(w)\to1$ dają rząd dokładnie $1/2$. Z twierdzenia Hadamarda dla rzędu mniejszego od jedności

$$
\sum_p\frac{m_p}{|p|}<\infty,\qquad
F(s)=\prod_p(1-s/p)^{m_p},\qquad
R(s)=\sum_p\frac{m_p}{s-p}.
\tag{1}
$$

Szereg dla $R$ jest lokalnie normalnie zbieżny poza biegunami. Przy RH każdy składnik ma ściśle ujemną część urojoną w górnej półpłaszczyźnie. Odwrotnie, przy biegunie $p$ w tej półpłaszczyźnie wstawiamy $s=p-i\varepsilon$ dla dostatecznie małego $\varepsilon>0$. Otrzymujemy $\Im R(s)=m_p/\varepsilon+O(1)>0$. Sprzężenie i opis $p$ kończą dowód

$$
\mathrm{RH}\quad\Longleftrightarrow\quad
\Im R(s)<0\quad(\Im s>0,\ F(s)\ne0).
\tag{2}
$$

## 2. Kontur i kontrola reszty dla 1/F (F1, F2, F7)

Przyjmujemy transformatę Laplace’a z czynnikiem $e^{-st}$. Ustalamy $c>1$ i dla rzeczywistych $t$ kładziemy

$$
K(t)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}\frac{e^{st}}{F(s)}\,ds .
$$

W każdym sektorze $|\arg s|\le\pi-\varepsilon$ dla dostatecznie dużego $|s|$ zachodzi

$$
|1/F(s)|\le\exp(-c_\varepsilon\sqrt{|s|}\log|s|),\qquad c_\varepsilon>0 .
\tag{3}
$$

Istotnie $\Re w\gg_\varepsilon\sqrt{|s|}$ dla $w=1/2+\sqrt s/2$ z główną gałęzią. W $\log|\Gamma(w/2)|$ składnik $(\Re w/2-1/2)\log|w/2|$ dominuje nad wyrazami $O(|w|)$, a $\zeta(w)=1+o(1)$ jednostajnie. To dowodzi (3). Można różniczkować całkę dowolną ustaloną liczbę razy. Zamknięcie w prawo półokręgiem dla $t\le0$ daje $K^{(j)}(t)=0$. Dla $\Re z>c$ zamiana całek i zamknięcie w prawo całki z $1/((z-s)F(s))$ daje $\mathcal L K(z)=1/F(z)$. Sprzężenie daje rzeczywistość $K$.

Dla $t>0$ można zastąpić prostą przez kontur $\Gamma$ z odcinkiem od $c-iY$ do $c+iY$ i dwoma ramionami wychodzącymi z końców pod kątami $\pm(\pi-\varepsilon)$, zorientowany od dolnej nieskończoności ku górnej, $0<\varepsilon<\pi/2$. Wybieramy $Y$ tak duże, by obracane części leżały w obszarze (3). Na łukach łączących $\Re s\le c$, więc ich wkład znika. Na ramionach wykładnik daje lokalnie jednostajny zanik wykładniczy dla $|\arg t|<\pi/2-\varepsilon$. Zgodność na dodatniej osi i dowolność $\varepsilon$ dają holomorficzność $K$ na $\Re t>0$.

Dla dowolnego $b<c$ bez zer na prostej $\Re s=b$ przesuwamy pion w lewo. W skończonym pasie odcinki poziome znikają na mocy (3). Jeżeli część główna $1/F$ w $p$ to $\sum_{\ell=1}^{m_p}a_{p,\ell}(s-p)^{-\ell}$, wówczas dla $t>0$

$$
K(t)=\sum_{\Re p>b} e^{pt}P_p(t)+E_b(t),\qquad
P_p(t)=\sum_{\ell=1}^{m_p}a_{p,\ell}\frac{t^{\ell-1}}{(\ell-1)!},
$$

$$
|E_b^{(j)}(t)|\le e^{bt}\frac1{2\pi}
\int_{\mathbb R}\frac{|b+iy|^j}{|F(b+iy)|}\,dy .
\tag{4}
$$

Stała jest skończona dla każdego ustalonego $b,j$. W szczególności $\deg P_p=m_p-1$. Nie przesuwamy $b$ do $-\infty$ w (4).

## 3. Kongruencja i dominujące bieguny rzeczywiste (F3, F4, F6, F7)

Niech $D=d/dt$, $M_r(f)=(D^{i+j}f)_{0\le i,j<r}$ oraz $W_r(f)=(-1)^{r(r-1)/2}\det M_r(f)$. Dla wielomianu $Q$ oznaczmy $Q^{[a]}(p)=Q^{(a)}(p)/a!$. Dla każdego bloku z (4)

$$
Q(D)U(D)(e^{pt}P_p(t))=
e^{pt}\sum_{a,d<m_p}Q^{[a]}(p)P_p^{(a+d)}(t)U^{[d]}(p).
\tag{5}
$$

Jest to rozwinięcie $Q(p+D)U(p+D)$ na wielomianie. Dla $Q_i(X)=X^i$ otrzymujemy więc $M_r(K)=V B V^{\mathsf T}+M_r(E_b)$ z $V_{i,(p,a)}=Q_i^{[a]}(p)$ i blokami $B_p=e^{pt}(P_p^{(a+d)})_{a,d<m_p}$. Zmiana na bazę monicznych wielomianów kolejnych stopni jest kongruencją trójkątną z wyznacznikiem jeden. Przykładowo kolejne iloczyny czynników $(X-p)$, po jednym na każde wystąpienie w liście węzłów, dają bazę Newtona z powtórzeniami. Używamy transpozycji bez sprzężenia.

**Lemat o wiodącym składniku.** Załóżmy, że wszystkie bieguny do pewnego progu włącznie są rzeczywiste, w porządku $p_1>p_2>\cdots>p_h$, a pozostałe mają ściśle mniejsze części rzeczywiste. Wówczas dla $1\le r\le\sum_{j\le h}m_{p_j}$ mamy $W_r(K)(t)>0$ dla wszystkich dostatecznie dużych $t$ zależnych od $r$.

**Dowód.** Dobieramy $b$ w luce za $p_h$. Wypełnijmy $r$ miejsc kolejno od $p_1$, biorąc $k_j$ kopii z bloku $j$ aż do wyczerpania jego krotności lub wszystkich miejsc. Rozwijając wyznacznik przez Cauchy’ego–Bineta dwukrotnie, widzimy, że w każdym niezerowym składniku trzeba wybrać tyle samo wierszy co kolumn z każdego bloku $B_p$. Największy wykładnik $\sum_j k_j p_j$ ma dokładnie powyższy wybór liczebności. Składniki z resztą w (4) mają ściśle mniejszy wykładnik. Formalnie można do $V$ dopisać $I_r$, a do $B$ blok $M_r(E_b)$. Każde miejsce z tego bloku kosztuje wykładnik $b<p_h$.

W wybranym bloku piszemy $k=k_j$, $d=m_{p_j}-1$, $P_{p_j}(t)=A_j t^d+\cdots$. Dla zbiorów indeksów $I,J$ długości $k$ stopień wielomianu w minorze po usunięciu wykładnika jest co najwyżej $kd-\sum I-\sum J$. Maksimum wymaga $I=J=\{0,\ldots,k-1\}$. Współczynnik najwyższej potęgi jest wtedy równy

$$
A_j^k\det[(d)_{\underline{a+l}}]_{a,l<k}
=A_j^k(-1)^{k(k-1)/2}\prod_{a=0}^{k-1}(d)_{\underline a}\,a!\ne0 .
$$

Wyłączamy silnie opadające $(d)_{\underline a}$ z wierszy, po czym zostaje wyznacznik Vandermonde’a w punktach $d-a$. Odpowiedni minor $V$ wchodzi w kwadracie. Jest rzeczywisty i niezerowy, bo wielomian stopnia poniżej $r$ zerujący się z krotnościami $k_j$ jest zerowy.

Z (1) mamy $\operatorname{sgn} A_j=(-1)^{\sum_{l<j}m_{p_l}}$. Czynnik od samego $p_j$ ma dodatni współczynnik wiodący w $F$, a pary sprzężone wnoszą dodatni iloczyn. Znak wcześniejszych bloków liczymy z krotnościami. Dla $k_j>0$ wcześniejsze bloki są pełne, zatem łączny wykładnik znaku to $\sum_j\binom{k_j}{2}+\sum_{l<j} k_l k_j=\binom r2$. Czynnik w $W_r$ znosi ten znak. Dowód działa również dla niepełnego ostatniego bloku. $\square$

## 4. Pierwsza para i arbitralnie długie przedziały (F4–F8)

**Twierdzenie 1.** Następujące warunki są równoważne.

1. Zachodzi RH.
2. Dla każdego ustalonego $r$ mamy $W_r(K)(t)>0$ od pewnego miejsca.
3. Dla każdego $r\ge1$ i dowolnych $L,T>0$ istnieje przedział długości $L$ na prawo od $T$, na którym **żaden** z $W_1(K),\ldots,W_r(K)$ nie znika.

**Dowód.** Pierwsza implikacja wynika z lematu w §3, a druga z wzięcia maksimum skończonej liczby progów. Dla ostatniej implikacji przypuśćmy, że istnieją nierzeczywiste zera $F$. Ustalmy

$$
u=\max_{\Im p\ne0}\Re p,\quad
M=\max_{\Re p=u,\ \Im p\ne0}m_p,\quad
h=\sum_{\Re p>u}m_p .
$$

Niech $m$ oznacza krotność zera w punkcie rzeczywistym $u$, równą zero przy braku zera. Tworzymy rzeczywisty wielomian

$$
Q(X)=(X-u)^{\max(0,m-M+1)}\prod_{p>u,\ p\in\mathbb R}(X-p)^{m_p},\qquad
d=\deg Q=h+\max(0,m-M+1).
\tag{6}
$$

W (4) wybieramy $b$ tuż poniżej $u$, tak by nie wprowadzić dalszych biegunów. Wtedy (5) daje

$$
e^{-ut}t^{1-M}Q(D)K(t)=S(t)+o(1),\qquad
S(t)=\sum_{\substack{\Re p=u,\ \Im p\ne0\\m_p=M}}
Q(p)\frac{a_{p,M}}{(M-1)!}e^{i(\Im p)t}.
\tag{7}
$$

Filtr usuwa wcześniejsze bieguny. Przy remisie obniża stopień rzeczywistego wielomianu do co najwyżej $M-2$, przy czym stopień ujemny oznacza zniknięcie. Wielomian trygonometryczny $S$ jest rzeczywisty, bez wyrazu stałego, o różnych częstotliwościach z niezerowymi współczynnikami.

Na dowolnym przedziale długości $l$ średnia $S$ jest $O(1/l)$, zaś średnia $S^2$ to $A+O(1/l)$, gdzie $A>0$ jest sumą kwadratów modułów współczynników. Wynika to z całkowania wykładników i jest jednostajne w początku przedziału. Niech $B$ będzie sumą modułów współczynników. Z $|S|\ge S^2/B$ średnie obu części $S_+$ i $S_-$ są dla dostatecznie dużego ustalonego $l$ co najmniej $A/(4B)$. Zatem na każdym takim przedziale dostatecznie daleko $Q(D)K$ przyjmuje oba znaki. Dotyczy to również dowolnie małego, lecz niezerowego wkładu oscylacyjnego. Próg może od niego zależeć.

Jeżeli na pewnym przedziale pierwsze $d+1$ wrońskianów nie znikają, każda nietrywialna rzeczywista kombinacja $K,DK,\dots,D^dK$ ma tam najwyżej $d$ różnych zer. Istotnie, dla rodziny $f_0,\dots,f_d$ dzielimy kombinację przez niezerową $f_0$ i różniczkujemy. Początkowe wrońskiany bez czynnika orientacji nowej rodziny $(f_j/f_0)'$, $j\ge1$, są równe odpowiednim wrońskianom $f_0,\dots,f_j$ podzielonym przez $f_0^{j+1}$. Wynika to z reguły Leibniza i rozwinięcia względem kolumny stałej. Indukcja i twierdzenie Rolle’a dają ograniczenie, a przypadek kombinacji samego $f_0$ jest bezpośredni.

Tymczasem $d+1$ kolejnych odcinków długości $l$ daje po jednym zerze $Q(D)K$ w każdym wnętrzu. Warunek 3 zawodzi już przy

$$
r=d+1\le h+m+1.
$$

To dowodzi twierdzenia. $\square$

**Wniosek.** Gdy $m<M$, wystarcza $r=h+1$, a pierwsze $h$ rzędów są ostatecznie dodatnie z lematu. Wtedy konkretnie $W_{h+1}$ ma zera w każdym dostatecznie odległym przedziale pewnej stałej długości. W ogólnym remisie wniosek dotyczy sumy zbiorów zer rzędów $h+1,\ldots,d+1$. Nie wynika z niego automatycznie zmiana znaku każdego wrońskianu. Dla $y=1/t$ przedział $[T,T+L]$ zmienia się w $[1/(T+L),1/T]$ o długości $L/(T(T+L))$. Równoważnie wystarczą wspólne przedziały bez zer w zmiennej $y$, których oba końce dążą do zera, a różnica odwrotności końców rośnie do nieskończoności.

## 5. Dokładne przejście od K do pochodnej logarytmicznej (F1, F2, F7)

Definiujemy na $\Re t>0$

$$
H(t)=\sum_p m_p e^{pt}.
$$

Z geometrii $p$ w §1 i (1) mamy zbieżność normalną wraz ze wszystkimi pochodnymi na zwartych podzbiorach. Dla $\Re s>1$ suma $\sum_p m_p/(\Re s-\Re p)$ jest skończona, więc $\mathcal LH(s)=R(s)$. W szczególności $H$ różni się od $K$. Jeśli $F(s)=\sum_{n\ge0}f_n s^n$, zachodzi dla $t>0$ i $j\ge0$

$$
H^{(j)}(t)=\sum_{n=0}^{\infty}(n+1)f_{n+1}K^{(n+j)}(t).
\tag{8}
$$

**Dowód.** Na konturze $\Gamma$ z §2 wstawiamy szereg $F'(s)$ do całki z $s^j e^{st}/F(s)$. Suma modułów szeregu $F'(s)$ rośnie jak $\exp(o(|s|))$, co wynika z oszacowania Cauchy’ego dla $F$ na kole o promieniu $2|s|$ i §1. Zanik $e^{st}$ na ramionach i (3) pozwalają zamienić szereg z całką. W powstałej całce wstawiamy (1) dla $R$. Na $\Gamma$ zachodzi

$$
|s-p|\ge c_0(1+|s|+|p|),\qquad c_0>0.
$$

Dla dużych argumentów wynika to z dodatniego odstępu kątowego między ramionami i asymptotycznym kierunkiem $p$, a w pozostałej części z rozłączności i zwartości po ograniczeniu obu zmiennych. Stąd (1) pozwala zamienić sumę z całką. Każdy punkt $p$ leży po lewej stronie konturu. Dla pojedynczego ułamka zamykamy kontur łukiem w lewo, gdzie na dużym łuku $\Re s\le-c_1|s|$ z $c_1>0$. Otrzymujemy $p^j e^{pt}$ z twierdzenia o residuach. To kończy dowód (8) ze zbieżnością bezwzględną i lokalnie jednostajną dla $t>0$. $\square$

## 6. Jeden punkt i dokładna liczba par (F5–F9)

**Twierdzenie 2.** Dla dowolnego ustalonego $t_0>0$ i $\nu_-$ oznaczającego liczbę ściśle ujemnych wartości własnych z krotnościami,

$$
\sup_{r\ge1}\nu_-\big(M_r(H)(t_0)\big)
=\#\{p:\ F(p)=0,\ \Im p>0\}.
\tag{9}
$$

Po prawej liczymy różne punkty, dopuszczając nieskończoność. W szczególności RH jest równoważna dodatniej półokreśloności wszystkich tych macierzy w jednym punkcie. Pod RH są nawet dodatnio określone, ponieważ nieskończenie wiele rzeczywistych punktów nie może być zerami jednego niezerowego wielomianu.

**Dowód.** Niech $w_p=m_p e^{t_0\Re p}$. Wielomiany są gęste w zespolonej przestrzeni $\ell^2(w)$ funkcji na zbiorze punktów $p$. Aby to wykazać, weźmy $v$ ortogonalny do wszystkich wielomianów. Szereg

$$
G(z)=\sum_p w_p\overline{v_p}\,e^{pz}
$$

jest holomorficzny na $\Re z>-t_0/2$ z nierówności Cauchy’ego–Schwarza i geometrii §1. Wszystkie pochodne w zerze znikają, więc $G=0$. Gdyby $v\ne0$, wybieramy największą część rzeczywistą $u$ w jego nośniku. Dla rzeczywistego $x\to\infty$ w $e^{-ux}G(x)$ ogon $\Re p<u$ znika przez zbieżność zdominowaną, ponieważ $\sum_p w_p|v_p|<\infty$. Pozostała skończona suma wykładników o różnych częstotliwościach musiałaby dążyć do zera. Średnia kwadratu modułu dąży jednak do sumy kwadratów modułów jej współczynników. Sprzeczność dowodzi gęstości. Symetryzując $Q(X)$ przez $(Q(X)+\overline{Q(\bar X)})/2$, otrzymujemy gęstość rzeczywistych wielomianów w rzeczywistej podprzestrzeni $v_{\bar p}=\overline{v_p}$.

Na tej podprzestrzeni ciągła forma kwadratowa

$$
\mathcal B(v)=\sum_p w_p e^{it_0\Im p}v_p^2
$$

jest dodatnia na każdej rzeczywistej współrzędnej. Na każdej parze sprzężonej ma postać $2w_p\Re((e^{it_0\Im p/2}v_p)^2)$, czyli jeden kierunek dodatni i jeden ujemny. Ograniczenie do $v_p=Q(p)$ przy $\deg Q<r$ ma macierz $M_r(H)(t_0)$. Stąd górne ograniczenie w (9). Dla dowolnej skończonej liczby par wybieramy po jednym kierunku ujemnym o nośniku w danej parze. Aproksymujemy wszystkie te wektory wielomianami. Ich macierz formy pozostaje ujemnie określona dla dość dokładnej aproksymacji przez ciągłość i skończony wymiar. Maksimum stopni jest skończone, co daje dolne ograniczenie. $\square$

**Związek z deformacją zespoloną.** Dla rzeczywistego $a>1$ zmienna $t=a^\lambda$ ma przy $\lambda=\log(t_0)/\log a$ niezerową pochodną. Dla $t_0>1$ jest to punkt wewnątrz $\Re\lambda>0$. Zastosujmy tę zmianę **oddzielnie** do dwóch zmiennych jądra $H((t+u)/2)$ w punkcie $t=u=t_0$. Macierz mieszanych pochodnych przed zmianą jest kongruentna z $M_r(H)(t_0)$ przez diagonalę $2^{-i}$. Po zmianie działa jeszcze rzeczywista macierz trójkątna z przekątną $(t_0\log a)^i$, z reguły łańcuchowej. Indeks (9) pozostaje ten sam. Dla pochodnych w zmiennych sprzężonych stosujemy jądro $H((a^\lambda+a^{\bar\mu})/2)$ w punkcie rzeczywistym. Ta obserwacja nie dotyczy automatycznie macierzy zwykłych pochodnych jednego złożenia.

**Co pozostało w F9.** Z (8)–(9) wystarczyłoby np. w $t_0=2$ wykazać dla każdego rzeczywistego wielomianu $Q$

$$
\sum_{n\ge0}(n+1)f_{n+1}\left[D^n Q(D)^2 K\right](2)\ge0 .
\tag{10}
$$

Otrzymaliśmy zbieżny test i wykrywanie każdego hipotetycznego odstępstwa. Dotąd brak oszacowania lewej strony (10) od dołu dla dowolnego stopnia. Ani kongruencja odwracalna, ani sama kontrola reszty dla ustalonego stopnia tego nie dają. Alternatywny cel stanowi warunek 3 z twierdzenia 1. Żaden z tych wyników sam w sobie nie dodaje punktów do pokrycia $D(n,r)$.

## 7. Dlaczego sam słaby znak bywa niewystarczający (G2–G3, F6)

W skończonym modelu z parametrem $\omega>0$ połóżmy

$$
F_\omega(s)=\frac{(s+1)((s+1)^2+\omega^2)}{1+\omega^2},\qquad A=\frac{1+\omega^2}{\omega^2}.
$$

Z ułamków prostych $K_\omega=Ae^{-t}(1-\cos\omega t)$ oraz $H_\omega=e^{-t}(1+2\cos\omega t)$ dla $t>0$. Bezpośrednie różniczkowanie daje

$$
W_2(K_\omega)=A^2\omega^2 e^{-2t}(1-\cos\omega t),\qquad
W_3(K_\omega)=A^3\omega^6e^{-3t}.
$$

Dalsze wrońskiany znikają identycznie z powodu rzędu trzy. Wszystkie są nieujemne pomimo pary nierzeczywistej. Wspólne przedziały niezerowości pierwszych dwóch rzędów mają długość najwyżej $2\pi/\omega$, która może być dowolnie duża przy zmianie modelu. Tymczasem $\det M_3(H_\omega)=-4\omega^6 e^{-3t}<0$ w każdym punkcie. To ostrzeżenie dotyczy wnioskowania z samej struktury biegunów. Model skończony nie ma całej struktury $\xi$.

[Skrypt odtwarzający](check_lambda_IV.py) działa poleceniem `python check_lambda_IV.py` z SymPy 1.14. Oblicza symbolicznie powyższe wyznaczniki i przejście (8) dla $t>0$, dodatkowo sprawdza filtr i (8) dla $(s+1)^2((s+2)^2+1)^2/25$ z wielokrotnymi biegunami. Przesunięcie $x=s+c$ usuwa czynnik $e^{-ct}$ z jądra. Reguła Leibniza daje wówczas kongruencję przez dolnotrójkątną macierz dwumianową z jedynkami na przekątnej i czynnik $e^{-rct}$ w wyznaczniku. Obliczenia w obu modelach są dokładne. Nie służą do numerycznego wnioskowania o zerach $\xi$.

## Źródła i zależności

- [NIST DLMF §25.2](https://dlmf.nist.gov/25.2), [§25.4](https://dlmf.nist.gov/25.4) i [§25.10](https://dlmf.nist.gov/25.10) dla normalizacji, symetrii i pasa zer.
- [NIST DLMF §5.11](https://dlmf.nist.gov/5.11) dla sektorowego wzoru Stirlinga.
- [Wykład HKUST, rozdział 4, Proposition 4.7.12 oraz Theorem 4.7.16](https://www.math.hkust.edu.hk/~machiang/5030/notes/Chap4.pdf) dla wykładnika zbieżności i faktoryzacji Hadamarda.
- [K. Gröchenig, *Schoenberg’s Theory of Totally Positive Functions and the Riemann Zeta Function*](https://arxiv.org/abs/2007.12889) jako kontekst kryteriów opartych na odwrotności. Dowody powyżej nie korzystają z kryterium Schoenberga.

Wersja do kontroli matematycznej. Użyto klasycznych twierdzeń analizy zespolonej, algebry liniowej i analizy funkcjonalnej. Brak formalizacji Lean i audytu pierwszeństwa wyników.
