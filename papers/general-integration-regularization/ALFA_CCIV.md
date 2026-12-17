# Alfa CCIV · pierwsza całka i skończona lista porównań w punktach algebraicznych

17 grudnia 2026 · [C4 i C5](PLAN_ABC_PO_CXCVIII.md) · [Dane wymierne](ALFA_CXCV.md) · [Rachunek](check_alfa_cc.py)

## 1. Pierwsza funkcja z planu

Dla $s=a e^t$, $a>0$, $f(t)=e^{-s}$ mamy **dla każdego** $p\ge1,m\ge0,t\ge0$ ścisły znak $T_{p,m}(t)>0$. Na poziomie zerowym
$$
 T_{p,0}(t)=e^{-ps}s^{p(p-1)/2}\prod_{i=0}^{p-1} i!.
$$
To diagonalizacja z [CXCVII §1](ALFA_CXCVII.md) bez mnożnika $x-z$. Dalej stosujemy (196.2) po rozmiarach i poziomach, łącznie z zerem, przez analityczność. Zatem wszystkie testy brzegowe są dodatnie, chociaż pierwsza pierwotna nie przechodzi (195.1). W szczególności nie jest potrzebna decyzja o arytmetycznej naturze konkretnego momentu, aby wykluczyć zerowanie tych wyznaczników.

## 2. Jedna waga i dowolny wielomian

Dla $f(t)=e^{-s}P(s)$, $P\in\mathbb Q[s]$, $a>0$ wymiernego i $P>0$ na $[a,\infty)$ wprowadzamy
$$
 R(s)=e^s\int_s^\infty e^{-u}\frac{du}{u}
     =\int_0^\infty\frac{e^{-v}}{s+v}\,dv,\qquad R'=R-1/s .
$$
Jeśli $P=\sum c_j s^j$, to $g_1=e^{-s}(Q+c_0R)$ z
$$
 Q=\sum_{j\ge1}c_j(j-1)!\sum_{l=0}^{j-1}s^l/l!.
$$
Przez $g_1'=-f$ jedynym wpisem zawierającym $R$ jest lewy górny, więc
$$
 e^{ps} T_{p,1}=A_p(s)+B_p(s)R(s),\qquad A_p,B_p\in\mathbb Q[s].\tag{204.1}
$$
Tu litery $A_p,B_p$ oznaczają współczynniki wielomianowe, lokalnie inne niż w CC. Tworzymy macierz z $Q$ w rogu i $-(s\partial_s-s)^{i+j-1}P$ dla $i+j>0$. Jej podpisany wyznacznik daje $A_p$, a podpisany kofaktor rogu razy $c_0$ daje $B_p$. Przy $B_p=0$ wystarczy rachunek wielomianowy. W zerze czasu pozostaje najwyżej jedno porównanie $R(a)$ z liczbą wymierną na rozmiar. Jeśli stwierdzono równość, dalsze pochodne w $a$ liczymy wymiernie z równania na $R$.

## 3. Wszystkie możliwe styki w dodatnim czasie

Przy $B=B_p\ne0$, $A=A_p$ na przedziałach bez zer $B$ mamy
$$
 \frac{d}{ds}\left(e^{-s}\frac{A+B R}{B}\right)
 =\frac{e^{-s}}{s B^2}\,K(s),\qquad
 K=s(BA'-(B'+B)A)-B^2.\tag{204.2}
$$
Wielomian $K$ nie jest tożsamościowo zerowy. W przeciwnym razie wymierna funkcja $U=A/B$ spełniałaby $U'-U=1/s$. Biegun w zerze dałby po lewej biegun rzędu co najmniej dwa, a brak bieguna dałby regularność.

Dzielimy $[a,\infty)$ przez zera $B$ i $K$. Jeśli $\deg B=b,\deg K=d$, mamy najwyżej $b+d$ różnych punktów wewnętrznych. Wszystkie są algebraiczne. Na otwartych częściach iloraz w (204.2) jest ściśle monotoniczny, a $B$ ma stały znak. Stąd każde zero na takiej części jest proste i oznacza porażkę obu rodzajów testu. Aby ustalić znak wystarczy znać jednostronne znaki przy obu końcach, bez szukania położenia takiego zera. W nieskończoności znamy dodatni znak wyznacznika przez CLXXX.

W każdym skończonym punkcie podziału $\alpha$ wystarczy znać porównanie $R(\alpha)$ z **co najwyżej jedną** liczbą algebraiczną. Istotnie najpierw wyjmujemy wspólną lokalną potęgę $s-\alpha$ z $A,B$. Jeśli pozostały współczynnik przy $R$ znika, drugi jest niezerowy. W przeciwnym razie porównujemy z ujemnym ilorazem pozostałych współczynników. Przy równości otrzymujemy algebraiczną wartość $R(\alpha)$ i wszystkie pochodne przez rekurencję. Pierwszy niezerowy wyraz istnieje przez dodatni ogon i analityczność. Przywracamy wspólną potęgę, sprawdzamy znaki z obu stron oraz samą wartość dla $\alpha>a$. Zero przy $a$ jest dopuszczalne, jeśli znak bezpośrednio na prawo jest prawidłowy. Wewnątrz zero jest dopuszczalne wyłącznie przy $p=r$ i obu znakach dodatnich po bokach.

Wynik daje najwyżej $1+b+d$ porównań specjalnych na rozmiar. Dla nierówności ścisłych przybliżamy $R$ z drugiej całki z §2, z ogonem $\le e^{-V}/\alpha$ po odcięciu w $V$. Przy $\alpha>0$ można też korzystać z $1/(\alpha+1)<R(\alpha)<1/\alpha$, przez ścisłą wypukłość i całkowanie. Wniosek jest **redukcją**, nie rozstrzygnięciem wszystkich równości.

## 4. Kolejne poziomy i konkretna luka

Dla $j\ge1$ połóżmy
$$
 H_j(s)=\frac{e^s}{(j-1)!}\int_s^\infty
 e^{-u}P(u)(\log(u/s))^{j-1}\frac{du}{u},
 \quad H_0=P,\qquad H_{-l}=(-1)^l(s\partial_s-s)^l P\quad(l\ge1).
$$
Wtedy $s H_j'=sH_j-H_{j-1}$ dla $j\ge1$ oraz
$$
 e^{ps}T_{p,m}=\epsilon_p\det[H_{m-i-j}(s)]_{i,j=0}^{p-1}.
$$
W szczególności przy $p=2$ dokładny test w zerze to znak $H_{m-1}(a)^2-H_m(a)H_{m-2}(a)$. Przy $p>1$ współczynnik przy $H_m$ jest równy $(-1)^{p-1}$ razy podpisany wyznacznik rozmiaru $p-1$ z indeksem początkowym $m-2$.

Pozostaje dowód rozstrzygający równości $R(\alpha)=\beta$ dla par algebraicznych powstających w §3 albo argument omijający te porównania, jak w §1. Nie zakładamy przestępności $R(\alpha)$. Dla kolejnych poziomów trzeba rozstrzygać wskazane wielomiany w momentach oraz analogiczne wartości w punktach krytycznych. C4 i C5 w pełnej klasie zostają otwarte.
