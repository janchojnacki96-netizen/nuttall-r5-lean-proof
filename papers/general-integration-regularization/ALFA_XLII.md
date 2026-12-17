# Alfa XLII · jeden czynnik o przeciwnym znaku i rodzina bez całkowań

16 grudnia 2026 · [Punkt 3](STATUS.md) · [Mapa porównawcza](AUDYT_1_8.md) · [Kontrole](check_alfa_xxxix_xliii.py)

**Projekt dowodu do audytu.** Dla $k=1$ po dodatnim przeskalowaniu czasu kładziemy $x=ae^t$, $g(t)=\exp(ct-x)$, $A=-d/dt$. Na wielomianach po wyłączeniu $g$ działa $\mathcal A p=(x-c)p-xp'$. W Alfie XV badano iloczyny czynników $A-v_i$ przy $v_i\ge0$. Tutaj zaczynamy od **ujemnego** $v=-u$. Wyniki dotyczą $m_f(r)$ z [G00](README.md#g00). W przypadku parametrów zależnych od $r$ minimum zawsze liczymy dla jednej funkcji przy ustalonym $r$.

## 1. Próg dla czynnika liniowego

Załóżmy $a>\beta>0$, $c=\beta+u$, $0<u\le U$, gdzie $a,\beta$ należą do ustalonego zwartego podzbioru $(0,\infty)$. Mamy

$$
f=(A+u)g=(x-\beta)g,\qquad
H(j,m)=d(\log(d/a)-1)+m\log(u/d),\qquad d=j-m>0 .
$$

Dla $1\le m\le 0.55r$ niech $j_*$ będzie największym $j\le r$ z **nieparzystym** $j-m$, czyli $r$ albo $r-1$. Definiujemy

$$
F_r(m)=H(j_*,m)+(2\beta-1/2)\log r.
$$

Istnieje stała $K$ zależna tylko od podanych ograniczeń, dla której przy dużych $r$

$$
\begin{aligned}
 F_r(m)>K&\ \Longrightarrow\ T_{j_*,m}(0)<0,\quad m_f(r)>m,\\
 F_r(m)<-K&\ \Longrightarrow\ T_{j,m}(t)>0\quad(1\le j\le r,\ t\ge0),\quad m_f(r)\le m .
\end{aligned}
\tag{42.1}
$$

Niech $\mu$ będzie rozwiązaniem $H(r,\mu)=0$ na $[0,0.55r]$. Wtedy

$$
m_f(r)=\mu+O(1).
\tag{42.2}
$$

Dla ustalonego $u>0$ mamy

$$
m_f(r)=\frac r2+\frac14\log\frac{u}{ea}\frac r{\log r}
             +O\left(\frac r{\log^2 r}\right).
\tag{42.3}
$$

Dla $u=r^{-\rho+o(1)}$, $\rho\ge0$, otrzymujemy granicę $m_f(r)/r\to 1/(2+\rho)$. Dla $\log u\sim-\sigma r\log r$, $\sigma>0$, i $1/\sigma\notin\mathbb Z$ od pewnego rzędu minimum wynosi $\lceil1/\sigma\rceil$. Przy $\sigma=1/n$ pozostają $n,n+1$ i można użyć dokładniejszego testu (42.1). Dla $u=0$ od pewnego miejsca wystarcza i jest konieczne jedno całkowanie. Nie ma ograniczenia dolnego na dodatnie $u$ w (42.1).

Dalsze części podają też [dokładny test dla każdego rzędu](#test), [rodzinę z kosztem zero](#pascal) i [klasyfikację liniową dla ustalonych parametrów rzeczywistych](#liniowy). W całym tekście $T_{j,m}[f]=(-1)^{j(j-1)/2}\det[(I^mf)^{(i+l)}]_{0\le i,l<j}$.

## 2. Dokładny znak na półosi

Odtwarzamy redukcję z Alfy XV §3 dla jednego czynnika. Ustalmy $j,m$, $n=\min(j,m)$, $d=j-n$, $\ell=m-n$, $y(z)=\log(z/x)$ i $w(z)=(z-x)^d y(z)^\ell z^{c-1}e^{-z}$ dla $z>x$. Dla $V$ oznaczającego iloczyn różnic w kolejności rosnącej kładziemy

$$
Z_N(W)=\int_{x<z_1<\cdots<z_N} V(z)V(\log z)\prod_i W(z_i)\,dz_i,\qquad Z_0=1 .
$$

Przez $E_{N,W}$ oznaczamy odpowiadającą średnią. Niech $Q_n(z)=E_{n,w}\prod_i(z-z_i)$, $q_n=Z_n(zw)/Z_n(w)$. Rozwinięcie wyznacznika momentów z ostatnim wierszem $(1,z,\ldots,z^n)$ daje ortogonalność $Q_n$ do $y^i$ dla $i<n$ z wagą $w$ oraz $Q_n(0)=(-1)^n q_n$.

W podpisanym wrońskianie zastąpmy pochodne w kolumnach przez potęgi $A$. Komutują z $I$. Po odwróceniu pierwszych $n$ wierszy dostajemy całki z $p(z)y^{\ell+i}z^{c-1}e^{-z}$ dla $0\le i<n$, a z pozostałych $d$ wierszy wartości $p^{(i)}(x)$ dla $i<d$ po eliminacji niższych pochodnych. Przenosimy te ostatnie na początek. Łączny znak wynosi $(-1)^{2\binom n2+md+nd}=1$. W bazie monicznej stopni $0,\ldots,j-1$ wyznacznik po usunięciu dodatnich czynników wynosi $Z_n(w)\prod_{i<d}i!>0$, przez użycie $(z-x)^d z^i$ w ostatnich $n$ kolumnach. W szczególności $T_{j,m}[g]>0$.

Wielomian $P=(z-x)^d Q_n$ należy do jądra tych $j$ wierszy. Dopiszmy nad nimi $\Lambda_\beta(p)=\int_0^\infty p(z)z^{\beta-1}e^{-z}\,dz$. Mamy $\Lambda_\beta\mathcal A=(\beta-c)\Lambda_\beta$, więc funkcjonał znika na $\mathcal A^i(z-\beta)$. Porównanie baz monicznych $1,\mathcal A^i(z-\beta)$ dla $0\le i<j$ oraz $1,z,\ldots,z^{j-1},P$ daje

$$
\frac{T_{j,m}[f]}{T_{j,m}[g]}=
\frac{(-1)^j\Lambda_\beta(P)}{\Gamma(\beta)}
=\frac{q_n}{\Gamma(\beta)}(L+R),
$$

$$
\begin{aligned}
L&=\int_0^x(x-z)^d z^{\beta-1}e^{-z}
                   E_{n,zw}\prod_i(1-z/z_i)\,dz>0,\\
R&=(-1)^j\frac{Z_{n+1}(w)}{Z_n(zw)}
 E_{n+1,w}\,\phi[y(z_1),\ldots,y(z_{n+1})],\qquad
 \phi(y)=x^{-u}e^{-uy} y^{-\ell}.
\end{aligned}
\tag{42.4}
$$

Dla $R$ całkujemy ostatni wiersz wyznacznika dla $Q_n$ po prawej od $x$. Zastąpienie ostatniej potęgi $y^n$ przez $\phi$ w wyznaczniku Vandermonde'a mnoży go przez różnicę dzieloną. Całki istnieją również dla $\ell>0$, gdyż odpowiednie potęgi wagi skracają osobliwość. Znak pochodnej rzędu $n$ funkcji $\phi$ to $(-1)^n$ dla $u>0$. Stąd znak $R$ to $(-1)^d$. Tylko $j>m$ z nieparzystym $d$ mogą dać porażkę. Dla $j>m$ całkowanie po sympleksie $\lambda_i\ge0$, $\sum\lambda_i=1$ z jednostajną miarą prawdopodobieństwa niezależną od punktów daje

$$
|R|=\frac{u^m}{m!}\,Z(x)\ E\prod_{i=1}^{m+1} z_i^{-u\lambda_i},\qquad
Z(x)=\frac{Z_{m+1}(w)}{Z_m(zw)}.
\tag{42.5}
$$

Tu $z_i$ mają rozkład licznika. Jest to formuła całkowa na różnicę dzieloną, otrzymywana indukcyjnie przez całkowanie po odcinku między skrajnymi węzłami. Dla $m=0$ znak dla nieparzystego $j$ jest ujemny przy $x=a$ i dużym $j$, bo całka po $[j,j+1]$ z $(z-a)^j z^{\beta-1}e^{-z}$ przeważa nad $a^j\Gamma(\beta)$. Działa to też przy $u=0$, kiedy $If=g$.

## 3. Jednostajność w u

Dla $j>m$ mamy $L\ge C^{-1}x^d j^{-\beta}$, całkując do $a_{\min}/(2j)$ i ograniczając wszystkie $j$ czynników z dołu. Przy $d\ge 0.4r$ oraz $x=a$ mamy też $L\le C a^d r^{-\beta}$ przez $(1-z/a)^d\le e^{-dz/a}$.

Podajemy szczegóły osłon z Alfy XV §7, aby wskazać ich zakres dla $c=\beta+u$. Dla $D=d+c$ mamy

$$
 Z(x)\le Z(0)=\frac{\Gamma(D)m!}{D^m},\qquad
 Z(x)\asymp Z(0)\quad (a\le x\le2a,\ d\ge0.4r).
\tag{42.6}
$$

W drugiej części $m\le0.55r$. W tym samym zakresie $E\prod z_i^{-u\lambda_i}\asymp r^{-u}$, zaś wszędzie jest $\le x^{-u}$.

Oznaczmy przez $Z(N,C;x)$ całkę z wagą $(z-x)^d z^{C-d-1}e^{-z}$, $N=m,m+1$, $C=D+O(1)$. Przy $x=0$ wyznacznik momentów jest wrońskianem funkcji $\Gamma(C+i)$, $0\le i<N$. Po wyłączeniu wspólnego czynnika $\Gamma(C)$ zostają moniczne wielomiany. Stąd $Z(N,C;0)=\Gamma(C)^N\prod_{i<N}i!$. Ponadto

$$
 G(N,C)=E_{N,C;0}\sum_i z_i^{-1}=(C/(C-1))^N-1\qquad(C>1).
$$

Istotnie dla średniego wielomianu $\sum p_i z^i$ dla $C-1$ mamy $\sum p_i(y)^{\overline i}=(y-C+1)^N$ przez ortogonalność do potęg logarytmu, gdzie kreska oznacza silnię rosnącą. Wartości w $0,-1$ dają $p_1=(1-C)^N-(-C)^N=(-1)^{N-1}(C-1)^N G(N,C)$.

Dla gęstości proporcjonalnej do $V(z)V(\psi(z))\prod W(z_i)$ na uporządkowanym przedziale z rosnącą $\psi$ funkcje rosnące współrzędnie mają nieujemną kowariancję. Wymiar jeden wynika z porównania dwóch kopii. Warunkując po największym punkcie $t$ i zmniejszając go do $t'<t$ mnożymy gęstość pozostałych przez malejący czynnik proporcjonalny do

$$
\mathbf1_{z_{N-1}<t'}\prod_{i<N}
\frac{(t'-z_i)(\psi(t')-\psi(z_i))}{(t-z_i)(\psi(t)-\psi(z_i))}.
$$

Z indukcji średnie warunkowe rosną w $t$, co kończy dowód przez rozkład kowariancji. Przechodzimy do nieograniczonych funkcji przez obcięcie. Logarytmiczna pochodna $Z(N,C;x)$ to $-d E\sum_i(z_i-x)^{-1}$ przy $d\ge1$. Warunkując licznik $Z(x)$ po największym $t$, mnożymy rozkład mianownika przez malejący czynnik proporcjonalny do $\mathbf1_{z_m<t}\prod_{i\le m}(t-z_i)\log(t/z_i)/z_i$. Zatem $Z(x)$ maleje. To daje pierwszą część (42.6) dla każdego $d\ge1$.

Dalej $d\ge0.4r$. Przy $x=0$ po wydzieleniu najmniejszego punktu $t$ jego gęstość to

$$
\frac{C^{N-1}t^{C-1}e^{-t}}{\Gamma(C)(N-1)!}
 E_{N-1,C+1;0}\left[\mathbf1_{t<z_1}\prod_i(1-t/z_i)\log(z_i/t)\right].
$$

Dla $N=1$ nawias to 1. Po wstawieniu $t=r v$ i użyciu $\log y\le4y^{1/4}$ dla $y\ge1$ gęstość $v$ jest co najwyżej $\exp(O(r))v^{C-1-(N-1)/4}$. Istotnie $\prod (z_i/r)^{1/4}\le\exp(\sum z_i/(4r))$, a średnia tego wykładnika kosztuje $\exp(O(r))$ przez skalowanie całki w zerze. Potęga $v$ przekracza $r/5$. Zatem dla dostatecznie małego $\kappa>0$ średnia $1+\sum z_i^{-1}$ ograniczona do $z_1<\kappa r$ jest wykładniczo mała z dowolnie dużą stałą w wykładniku. Dla największego punktu użycie $(t-z)\log(t/z)\le t^2/z$ ogranicza gęstość przez $t^{C+2N-3}e^{-t}/(\Gamma(C)(N-1)!(C-1)^{N-1})$. Całka powyżej $Br$ jest $\le\exp(-Br/2+O(r))$ przez wzór gamma.

Po przesunięciu $s_i=z_i-x$ względem miary w zerze mamy mnożnik proporcjonalny do

$$
 J=\prod_i(1+x/s_i)^{C-d-1}\prod_{i<j}
 \frac{\log(s_j+x)-\log(s_i+x)}{\log s_j-\log s_i}.
$$

Iloraz jest średnią $b/(b+x)$ przy $b=s_i^{1-t}s_j^t$, $0<t<1$. Rośnie w obu zmiennych i na $s_1\ge\kappa r$ jego logarytmiczna pochodna po logarytmie każdej z nich jest $O(1/r)$ dla $0\le x\le2a$. Stąd przy stałym dostatecznie dużym $K_0$ czynnik $J\prod s_i^{K_0}$ rośnie globalnie, a $J\prod s_i^{-K_0}$ maleje na tym obcięciu. Porównanie średniej $\sum s_i^{-1}$ z $G(N,C-K_0)$ z góry oraz z $G(N,C+K_0)-O(e^{-r})$ z dołu (najpierw warunkujemy po $s_1\ge\kappa r$) daje $G(N,C)+O(1/r)$. Ponieważ $G(m+1,D)-G(m,D+1)=O(1/r)$, pochodna $\log Z(x)$ jest ograniczona na tym odcinku. Każda normalizacja osobno zmienia się o czynnik $\exp(O(r))$. Osłony obu ogonów z zerowego $x$ przechodzą więc na punkty $z_i$ przez mnożnik $\prod_i(1-x/z_i)_+^d\le1$ przy odpowiednich $\kappa,B$. Poza zbiorem wykładniczo małym wszystkie $z_i$ należą do $[\kappa r,Br]$. Na wyjątku wystarcza $x^{-u}$ dla $x\ge a$. To kończy dowód (42.6) i osłony średniej, jednostajnie aż do $u=0$.

## 4. Przejście do wszystkich rozmiarów

Z (42.5)–(42.6) i wzoru Stirlinga dla $d\ge0.4r$ mamy

$$
\sup_{x\ge a}\frac{|R|}L\ \asymp\
\left.\frac{|R|}L\right|_{x=a}
\ \asymp\ r^{2\beta-1/2}\exp H(j,m).
\tag{42.7}
$$

Dla $x>2a$ koszt utraty $r^{-u}$ pochłania $(a/x)^d$. W potędze $r$ skracają się $+u$ z $\Gamma(d+c)$ i $-u$ ze średniej. Zastąpienie $(d+c)^m$ przez $d^m$ kosztuje stały czynnik. Pochodna $H$ po $d$ przy ustalonym $m$ wynosi $\log(d/a)-m/d\ge\log r-O(1)$, więc wystarcza największy dopuszczalny nieparzysty $d_*=j_*-m$.

Dla $1\le d\le0.4r$ mamy osłonę $C r^{C'}\Gamma(d+c)a^{-d}(u/(d+c))^m$. Jej logarytm jest wypukły w $d$ przez nierówność Höldera dla gamma i wypukłość $-\log(d+c)$. Przy $F_r(m)<-K$ prawy koniec daje $\exp(-c_0 r\log r)$ przez porównanie z $d_*\ge0.45r-1$ jak w (42.7), z dopuszczeniem czynników potęgowych. W $d=1$ mamy $u/(1+c)\le U/(1+U)<1$. To wystarcza dla $m\ge C''\log r$ z dużym $C''$. Dla mniejszych $m$ sam warunek $F_r(m)<-K$ wymusza $u^m\le\exp(-c_1 r\log r)$. Otrzymaliśmy (42.1) przez [XXI §1](ALFA_XXI.md).

Mamy $H(r,0)>0$, $H(r,0.55r)<0$ i $\partial_m H(r,m)=-2\log(r-m)+\log(au)+m/(r-m)\le-\log r$ na podanym odcinku dla dużych $r$. Zmiana $j_*$ na $r$ kosztuje $O(\log r)$, co daje (42.2) z wykluczeniem $m=0$ z §2 i $\mu<0.54r$ dla dużych $r$. Wstawienie prawej strony (42.3) bez reszty do równania daje błąd $O(r/\log r)$, co wystarcza po podzieleniu przez pochodną. Pozostałe granice wynikają bezpośrednio przez podzielenie $F_r(m)$ przez $r\log r$ dla $m/r$ z ustaloną granicą w pierwszym przypadku oraz ustalonego $m$ w drugim.

<a name="pascal"></a>

## 5. Dokładnie zero całkowań przy dowolnie wielu specjalnych czynnikach

Niech $0\le N_1<\cdots<N_s$ będą całkowite. Dla dowolnych $c\in\mathbb R$, $a>0$ zachodzi

$$
 f=\prod_{i=1}^s(A+c+N_i)\,g
 \quad\Longrightarrow\quad f(t)>0,\qquad m_f(r)=0\quad(r\ge1).
\tag{42.8}
$$

Dla $b\in\mathbb R$ definiujemy algebraicznie $\lambda_b(z^\ell)=(b)^{\overline\ell}$. Z monomów mamy $\lambda_b\mathcal A=(b-c)\lambda_b$. W §2 przy $m=0$ dopisujemy $s$ wierszy $\lambda_{-N_i}$, które zerują wszystkie kolumny wielomianu dla $f$ i jego kolejnych obrazów przez $\mathcal A$. W pierwszej bazie przed tymi kolumnami używamy $1,\ldots,z^{s-1}$, w drugiej po $1,\ldots,z^{j-1}$ używamy $(z-x)^j z^b$, $0\le b<s$. Porównanie wyznaczników daje

$$
\frac{T_{j,0}[f]}{T_{j,0}[g]}=
\frac{\det[(-1)^j\lambda_{-N_i}((z-x)^jz^b)]_{i,b}}{V(-N)} .
$$

Po wyłączeniu $(-1)^b$ z kolumn (znaki skracają się z $V(-N)$) zostaje macierz

$$
 \sum_{\ell=0}^{j+s-1}
 \binom{N_i}{\ell}\ell!\binom j{\ell-b}x^{j-\ell+b}.
$$

Współczynniki spoza zakresu to zera. Oba czynniki macierzowe mają wszystkie minory nieujemne. Drugi pochodzi z $(xI+S)^j$, $S$ ma jedynki tuż pod przekątną. Dla pierwszego skończona dolna macierz Pascala rozmiaru $M+1$ jest iloczynem $L_M\cdots L_1$, gdzie $L_p$ ma jedynki na przekątnej i na podprzekątnej w wierszach $p,\ldots,M$ liczonych od zera. Wynika to z rekurencji Pascala. Każda z tych dwudiagonalnych macierzy ma nieujemne minory przez bezpośrednie rozwinięcie. W Cauchym–Binecie wybór $\ell=0,\ldots,s-1$ daje $V(N)x^{js}>0$. Stąd wszystkie podpisane wrońskiany są dodatnie, w tym $j=1$. To dowodzi (42.8).


<a name="test"></a>

## 6. Dokładna reguła dla każdego rzędu przy dodatnich $\beta,u$

Dla danych z §1 przy $u>0$ mamy bez asymptotyki i bez lematu macierzowego

$$
 SR_r(I^m f)\quad\Longleftrightarrow\quad
 T_{j,m}[f](0)\ge0\qquad (m<j\le r,\ j-m\ \text{nieparzyste}).
\tag{42.9}
$$

Wystarczy rozstrzygnąć, co robi znak $L-|R|$ z (42.4) po zwiększeniu $x$. Zmiana dolnego końca z $x$ na $x'>x$ mnoży rozkład punktów dla $w$ i dla $zw$ przez stałą razy rosnący czynnik $\prod_i ((z_i-x')_+/(z_i-x))^d$, gdyż $\ell=0$. Z porządku z §3 średnia funkcji rosnącej wzrasta w słabym sensie. Przy ustalonym $0<z<x$ iloczyn w $L$ rośnie w każdym $z_i$, a $(x-z)^d$ rośnie ściśle w $x$. Stąd $L$ rośnie ściśle. Średnia w (42.5) maleje, również $Z(x)$ maleje z §3. Wniosek działa też dla $m=0$ z pustym iloczynem w $L$. Przy równości w zerze natychmiast uzyskujemy ścisły znak na wnętrzu. Pozostałe rozmiary są tam dobre z §2. To dowodzi wystarczalności, a konieczność wynika przez zlanie węzłów.

W konsekwencji dla $M_r=m_f(r)$

$$
M_{r+1}-M_r\in\{0,1\},\qquad
 r-M_r\ \text{nieparzyste}\ \Longrightarrow\ M_{r+1}=M_r .
\tag{42.10}
$$

Istotnie $M_r\le r$ przez pusty test. Jeśli $r-M_r$ jest nieparzyste, dodatkowy rozmiar jest dobry automatycznie. Jeśli jest parzyste, całkujemy raz, zachowujemy wszystkie poprzednie rozmiary i nowy ma parzystą różnicę. Startując od $M_1=0$ otrzymujemy też $M_r\le r-2$ dla $r\ge2$.

Dla stałych $u>0$ wynika stąd również częstość równych sąsiadów. Liczba indeksów $r<R$ z $M_{r+1}=M_r$ wynosi dokładnie $R-1-M_R$. Przez (42.3) jest to $R/2-\tfrac14\log(u/(ea))R/\log R+O(R/\log^2R)$. Począwszy od $r=2$, każdy maksymalny skończony ciąg kroków zerowych ma długość parzystą, licząc ciągi w ogonie od 2. Wchodzi się w niego z parzystym $r-M_r$, a po pierwszym kroku zerowym następny krok też musi być zerowy.

**Dokładny przykład.** Dla $a=3/2,\ \beta=1,\ c=2$ otrzymujemy minima

| $r$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $m_f(r)$ | 0 | 0 | 1 | 1 | 1 | 2 | 2 |

Przy $m=0$ iloraz $T_{3,0}[f]/T_{3,0}[g]$ wynosi $-3/8$. Dla $m=1$ w §2 mamy $Q_1(z)=z-t_j$ z $t_j=(a^2+2aj+j(j+1))/(a+j)$ przez przesunięcie $z-a$. Iloraz dla $j=4$ wynosi $843/176$, dla $j=6$ wynosi $-2811/320$. Pozostałe porównania wynikają z (42.9)–(42.10), w tym znak dla $j=2$ przy $m=1$ przez dziedziczenie. To przykład ze ścisłymi liczbami wymiernymi.

<a name="liniowy"></a>

## 7. Klasyfikacja liniowego wielomianu przy ustalonych parametrach rzeczywistych

Można objąć również ujemne niecałkowite $\beta$, korzystając z [XL](ALFA_XL.md) dla małych różnic rozmiaru i poziomu. Ta część ma dodatkową zależność analityczną. Ustalmy dowolne $c,\beta\in\mathbb R$, $a>\max(0,\beta)$ i $v=\beta-c$. Dla $f=(x-\beta)g$ projekt klasyfikacji daje

$$
m_f(r)=
\begin{cases}
0 &\beta\in\{0,-1,-2,\ldots\},\\
1 &\beta\notin\{0,-1,-2,\ldots\},\quad v=0,\\
\displaystyle\frac r2+\frac14\log\frac{|v|}{ea}\frac r{\log r}
             +O_f(r/\log^2 r)&\text{w pozostałych przypadkach}
\end{cases}
\tag{42.11}
$$

od pewnego rzędu. W pierwszej linii wynik obowiązuje dla wszystkich $r$. W ostatniej mamy także (42.2) z $u=|v|$. Dla ustalonych parametrów i $0.4r\le m\le0.55r$ w (42.1) używamy teraz największego $j\le r$ z

$$
(-1)^j\operatorname{sgn}(v)^m\operatorname{sgn}\Gamma(\beta)=-1.
\tag{42.12}
$$

**Małe różnice.** Dla każdego ustalonego $D_0$ przy $m\to\infty$ mamy $T_{j,m}>0$ na całej półosi dla $j\le m+D_0$. Precyzujemy użycie XL przy $k=1$. Wystarczy jego dowód wykluczenia ciągów zer z $r=m+D_0$. Wtedy $q=m/2$, $\lambda\le2+O(1/m)$, $h\ge\varepsilon$ dla dużego $m$. Przy $k=1$ w zmiennej transformaty oznaczonej tutaj przez $\xi$ mamy **dokładnie** $z=(\xi-1)/\varepsilon$, $H(z)=z$, $z_0=\log w$. Dla małych rozmiarów i na ogonie używamy [XXXIV §1](ALFA_XXXIV.md), który obejmuje $k=1$. W [XXVI](ALFA_XXVI.md) oraz [XXXI](ALFA_XXXI.md) osłona (26.3) zachodzi przez $\Re z\le-(1-r_0)/\varepsilon$, a w [XXXII](ALFA_XXXII.md) (32.3) ma zerowy błąd w $z$. Funkcja jest całkowita. Zatem pozostają te same zakresy graniczne co w XL §4. Przy $\lambda\to2,\varepsilon\to0$ równania (39.2) nie mają reszt w pierwszych dwóch liniach. W XL §2 pion ma $y_b=Y_b/\varepsilon$, $\Re z(x_b)=(r_0\cos\rho-1)/\varepsilon$, a (40.5) jest równością. Zamiast ścisłej wklęsłości działa liniowość części afinicznej. Na poziomym odcinku wykładnicza funkcja liniowego argumentu jest wypukła. Zapas pochodzi z $\Re W<0,\Im W>0$, więc nie wymaga $H''\ne0$. Pozostałe osłony XL §3 używają tylko kart, analityczności i wielkości $b$. Nie używamy tu dolnej granicy XXVII, która wymaga $k\ge2$.

**Duże różnice.** Wybieramy całkowite $D\ge0$ takie, że $\beta+D>0$, oraz całkowite $D_0>D+1+\lceil|v|\rceil$ z $D_0+c>|v|+1$. Niech $j>m+D_0$, $d=j-m$. Dla $\beta$ spoza pierwszej linii (42.11) używamy algebraicznej $\lambda_\beta$ z §5 i $P$ z §2. Nadal iloraz wynosi $(-1)^j\lambda_\beta(P)$. Dla każdego wielomianu $p$

$$
\lambda_\beta(p)=\frac{(-1)^D}{\Gamma(\beta+D)}
 \int_0^\infty z^{\beta+D-1}(p(z)e^{-z})^{(D)}\,dz .
$$

Wynika to z całkowania przez części dla $\beta>0$ i przedłużenia analitycznego do $\Re\beta>-D$ (lub z rozwinięcia na monomach). Dzielimy jak w §2 przez $q_n>0$. Na lewo otrzymujemy dodatnią część $L_*$ z całką przeciw $z^{\beta+D-1}/\Gamma(\beta+D)$ z funkcji

$$
 (-1)^D\frac{d^D}{dz^D}
 \left[(x-z)^d e^{-z} E_{m,zw}\prod_i(1-z/z_i)\right].
$$

Wszystkie składniki Leibniza są nieujemne. Na prawo cofamy $D$ pochodnych przez części, bo $d>D$. Dostajemy $R_*$ jak w (42.4) z $\phi=x^v e^{vy}$ i dodatkowym dzielnikiem $\Gamma(\beta)$. Jego znak dla $v\ne0$ daje (42.12). Dla $m=0$ czytamy $v^0=1$, również przy $v=0$.

Wyraz z pochodnymi na wykładniczej daje $L_*\gtrsim x^d j^{-\beta-D}$ jak w §3. Przy $d\ge0.4r$ oraz $a\le x\le2a$ wyraz ze wszystkimi pochodnymi na $(x-z)^d$ daje $L_*\gtrsim x^d r^{-\beta}$. Od góry w tym zakresie jest ta sama osłona, bo pochodne kosztują najwyżej $C r^D$ i zostaje $(1-z/x)^{d-D}$. Dla $R_*$ stosujemy (42.5)–(42.6) z $|v|$ zamiast $u$ oraz średnią $\prod z_i^{v\lambda_i}$. Dla $v>0$ i $a\le x\le 2a$ średnia ta jest porównywalna z $r^v$ przez ogony z §3, także po pomnożeniu gęstości największego punktu przez jego stałą potęgę. Dla $v<0$ działa wcześniejsze oszacowanie.

Globalnie dla $v>0$ wystarczy osłona wielomianowa w $r+x$. Rzeczywiście przy $N=m+1$ i $S=\sum(z_i-x)$ w mierze licznika (42.5) przez skalowanie $z_i-x\mapsto t(z_i-x)$ i różniczkowanie w $t=1$ dostajemy dla całkowitych $h\ge0$

$$
 E S^{h+1}\le\left(h+N(d+1+|c-1|)+2\binom N2\right) E S^h.
$$

Jacobian wnosi $N$, każdy czynnik $z_i^{c-1}$ kosztuje najwyżej $|c-1|$, a logarytmiczna pochodna różnicy logarytmów ma postać $(x/z_i-x/z_j)/\log(z_j/z_i)\le1$ dla $i<j$. Różniczkowanie jest dozwolone przez zanik wykładniczy i $x\ge a>0$. Bierzemy $h$ do $\lceil v\rceil$, używając $z_N\le x+S$. Dlatego przy $d\ge0.4r$ i $x>2a$ koszt pochłania $(a/x)^d$.

Otrzymujemy (42.7) z $L_*,R_*$, ponieważ w wykładniku $c+v=\beta$. Dla $D_0\le d\le0.4r$ argument wypukłości z §4 działa z lewym końcem $D_0$, gdyż przy $m\ge0.4r$ czynnik $(|v|/(D_0+c))^m$ pochłania wszystkie potęgi $r$, a $x^{-d}$ pochłania wzrost w $x$ po zwiększeniu $D_0$. To daje (42.1) z (42.12) w zadanym paśmie, a jego wnętrze zawiera $\mu+O(1)$ dla stałego $v\ne0$. Gdy $v=0$, $If=g$, zaś przy $m=0$ dla dużego $j$ o $(-1)^j\operatorname{sgn}\Gamma(\beta)=-1$ w $x=a$ całka po $[j,j+1]$ z prawej przeważa nad $L_*$ jak w §2. Pierwszą linię (42.11) daje (42.8). To kończy argument.

**Pozostaje otwarte.** Pełny opis wielomianów wyższych stopni, w tym węzłów zespolonych i powtórzonych, oraz jednostajna granica przy zbliżaniu $\beta$ do niedodatniej liczby całkowitej.
