# Alfa CCXLVIII · cena bliska całemu działaniu

17 grudnia 2026 · [B2 i B7](PLAN_ABC_PO_CXCVIII.md) · [Poprzedni zakres](ALFA_CCXIII.md) · [Złożenie](ALFA_CCXLIX.md)

**Projekt nowego argumentu konturowego do audytu.** Zachowujemy klasę CCXI, w tym $M_d,c\to0$, oraz wejścia analityczne CCXII. Litera $\rho=\sqrt{Z_i}$ dotyczy jednej części po rozdrobnieniu. Poniżej $\rho/b\to\infty$, $\rho\to0$. Nie zakładamy wspólnej skali kosztów. Piszemy
$$
 U=\log(\sqrt2/\rho),\quad a=1-2k>0,\quad
 B_i=\frac{kT D_i}{2r},\quad
 V_i=\operatorname{arctanh}(1-\rho^2),\quad
 I_i=\frac{\arccos(1-\rho^2)-(\pi/2)\rho^{2-2k}}
 {\rho\sqrt{2-\rho^2}} .
$$
Na tej karcie kandydatem jest **pełny** $(I_i-B_i)/V_i$ z (77.1). Różnica między $I_i$ i 1 jest istotna. Istotnie
$$
 I_i=1-\frac{\pi}{2\sqrt2}\rho^a+O(\rho^2),\qquad V_i=U+O(\rho^2). \tag{248.1}
$$
Na przykład dla $\rho=W^{-1/(2a)}$, $1-B_i=\gamma/\sqrt W$ konkurencja ze skokiem zmienia się przy $\gamma=\pi/(2\sqrt2)$ dla stałych po obu stronach. Wstawienie samego $(1-B_i)/U$ dałoby zwycięstwo grupy dla każdego $\gamma>0$. Przy dokładnej równości w tym przykładzie wygrywa skok. Dane można realizować wzdłuż ciągu CCXIII §3, zmieniając $c_n$ i współczynnik na $\exp[-2r_n B_i/(kT_n)]$.

## 1. Dwie postacie jednego siodła

Przy $p=r$, $q=r+rE/(kT)$ wystarczą $E\gtrsim 1/W$, $EU=O(1)$. Przy $EU$ większym od dużej stałej działa osłona bez ceny na pionie z CLXXII §3 na niższym poziomie $2/U$, następnie monotoniczność przy dużym $|w|$. Przy porównaniu $p\le r$ w górze w (36.3) wzrost $s$ zmniejsza działanie, bo $-2\log|w|$ dominuje ograniczone pochodne reszt. Na nowych drogach poniżej również $|w|\to\infty$.

Używamy $X=x/\rho^2$, $z=\theta/\rho^2$, $v=\rho w$, $D=T\rho^{2k}$, $\tau=s/\rho$, $N=q\rho$. Na $z$ bliskich zeru niech $P_i(E,z)$ oznacza rzeczywistą część dokładnego wykładnika bez ceny, pomnożoną przez $kT/(2r)$. Zachodzi
$$
 P_i(E,0)=I_i-EV_i+o(U/W^2),\quad
 P_{i,E}=-(1+o(1))U,\qquad
 -P_{i,z}(E,0)=\tfrac12(E+\tfrac{\pi}{2\sqrt2}\rho^a)(1+o(1)).
 \tag{248.2}
$$
W dwóch ostatnich osłonach błędy po jednej pochodnej po $\log\rho$ przy stałym $E$ są odpowiednio $o(U)$ i $o(E+\rho^a)$. Dla pierwszej pochodnej po $E$ używamy również $\partial_{\log\rho}P_{i,E}=O(1)+o(U)$. Ceny nie różniczkujemy. Dowodzimy tego na podciągach.

**Jeżeli $\rho\le T^{-\epsilon}$ dla stałego $\epsilon>0$**, to $\tau\to0$ przez $EU=O(1)$ i $\rho/b\to\infty$. Mamy $D\tau\gtrsim T^{a\epsilon}/W$ i $\varepsilon/\tau=O(\rho W)$. Działa (166.1) z rachunkiem CCXXIII §1, przy czym stałą $2\varepsilon$ i logarytm wynosimy przed skalowanie. Przy $m=1-z$ część zmienna w jednostkach $qs$ ma granicę $\log m$ po odjęciu $-2U$ z logarytmu. Zatem $P_i=1-EU+(E/2)\log m+o(E)$, a tu $U\asymp W$ i $E\asymp1/W$. Współczynniki po przeskalowaniu są analityczne na wspólnych dyskach w $z,\log(\rho/\rho_0),E/E_0$ wokół rozważanych $\rho_0,E_0$, jak w CCXXIII. W wyrazie stałym błąd to $O(W/T+\rho^2)$, poza nim po podzieleniu przez $E$ wystarczają $O(\tau+\rho^2+\varepsilon/\tau+1/(D\tau)+W/D)$. To daje podane pochodne. W tej części stosujemy CLXXIV z ceną jak w CCXIII. Przy dużym iloczynie $\tau r/(r/T)\gtrsim1/(\rho W)\to\infty$. Przy małym używamy (212.2). Dla $z$ poza krótką kartą pion z CLXXII dla $m$ obciętego od dołu do małej stałej daje ścisłą stratę względem wartości w zerze, bo $\log m<0$.

**Jeżeli $\rho=T^{-o(1)}$**, rachunek przez $D\tau\to\infty$ może zawieść. Wracamy do (52.6), używając argumentu $\sigma=u_i/L$. Na $m$ oddzielonym od zera koszty pochodnych w zmiennych przeskalowanych są najwyżej potęgami $\rho^{-1},W$. Dokładniej pierwsze równanie (166.1) w granicy ma pochodną $-4/v^3$ przy $v=i\sqrt{2/m}$, drugie pochodną $k$ po $X$. Po eliminacji $v$ logarytm argumentu wykładniczego przesuwa $X$ o $O(W/D)$. W (52.6) można rozwinąć fazę do pierwszego rzędu w $1/L$ przy stałych $\sigma,C=kLs,\theta$. Przy $1/L=0$ część rzeczywista znika. Reszta po pomnożeniu przez $kT/2$ jest $O(T^{-1}\operatorname{poly}(W,\rho^{-1}))$. Aby zobaczyć jednostajność, w równaniu dla logarytmu używamy $u=\log(A_iY/(q\varepsilon))$, $x=((1-\sigma+u/L)^{1/k}-\theta)/(1-\theta)$. Przy zerowym parametrze $u=\log(2l Z^{1-k})+i\pi/2$. W równaniu $u=\log(w\,(\partial_u x)/\varepsilon)$ pochodna prawej strony po $u$ znika przy $1/L=0$ po eliminacji $w$. Na dysku stałego promienia w $u$ wszystkie pozostałe mianowniki po wyłączeniu $1/L$ są ograniczone od dołu przez potęgi $\rho$. Twierdzenie o funkcji uwikłanej przez kontrakcję daje więc promień co najmniej odwrotności wielomianu w $\rho^{-1},W$. Tak samo dla stałej liczby pochodnych zewnętrznych. Zastąpienie $L$ przez $T$ w danych kosztuje $T^{-1+o(1)}$.

Otrzymujemy z (77.1) $P_i=G(u_i/T,E,\theta)+T^{-1+o(1)}$. Rozwijając przy stałym $\rho$, dostajemy dla małego $z$
$$
 G=1-EU+\tfrac12 E\log(1-z)
 -\frac{\pi\rho^a}{2\sqrt{2(1-z)}}+O((1+E)\rho^2).
$$
Błąd zachowuje rząd po różniczkowaniu po $z,\log\rho$. W zerze używamy dokładnego $G$, przez co nie tracimy $O(\rho^2)$ w pierwszym równaniu (248.2).

## 2. Kontur dla drugiego przypadku

Podajemy konstrukcję, gdy $\rho=T^{-o(1)}$. Osobno kontrolujemy końce, ponieważ stały prostokąt z LIII nie sięga do $X=0$. Stosujemy podział momentów z CLVI, przed normalizacją. Niech
$$
 \delta=\exp[-K(1+\rho^a/E)],\quad K\text{ duże stałe}.
$$
Mamy $\delta^{-1}=T^{o(1)}$, bo $\rho^a W=o(W)$. Na osi $0\le X\le 2\delta$ bierzemy prawy łuk i pion CLXXII z $A=1/(2\delta)$. W (172.2) trzeba tu zachować dokładny wyraz stały oraz oszacować resztę **na pionie**. Wyraz $O(\varepsilon/|v|)$ w tamtej osłonie po pomnożeniu przez $T\rho$ kosztuje $O(\rho/|v|)$. Dla $|v|\ge1$ jest $o(\rho^a)$, dla $|v|<1$ pochłania go $EA/|v|^2$, gdyż $EA\gtrsim K\rho^a$. Nieparzysta reszta kosztuje $O(EA\rho^2/|v|^4)$ na pionie poza małym stałym kołem. Na łuku działa CLXXII §2. Maksymalizacja po $|v|$ jak w (172.2), z $2$ zastąpionym przez $2-O(\rho^2)$ w ujemnym wyrazie, daje co najwyżej
$$
 1-EU+(E/2)\log(2\delta)+O(\rho+\rho^2)+o(E)
$$
w jednostkach $P_i$ przy $\theta=O(\rho^2)$. Jest zapas względem $P_i(E,0)$ rzędu $E+\rho^a$. Dla $X>2$ działa CLVI §3. Dla $\theta>2\rho^2$ ten sam zanik działa od początku, bo $\log(A_iY/r)\gtrsim D\gg W$. Jeśli $(1-z)/(1-\theta)\le3\delta/2$, wystarcza już ta osłona pionowa do $2\delta$ i zanik dalej.

W pozostałych przypadkach deformujemy $X\in[\delta,2]$. Rozcinamy pion $v$ w małym stałym dodatnim punkcie $v_0$, używając sprzężonych połówek. Dla górnej połowy wybieramy $\Im u\ge0$. Przy deformacji $X$ można najpierw zatrzymać pion przez $v_0$, ponieważ jego ogon ma czynnik $\exp(-N\Im v\Im X)$ i całkowalną potęgę. Poziome łączniki dla zmiany pionu znikają dla każdego ustalonego rzędu. Wspólny koniec $v_0$ pozostaje stały.

Dla rzeczywistego $X_0\in[\delta,2]$ kładziemy $t_0=\sqrt{2/X_0}$, $v=t_0 V$. Część główna w $F$ to $\sqrt{2X_0}(V-1/V)$. Na drodze
$$
 V=\eta(1-y)+iy,\qquad 0\le y\le2,\qquad 0<\eta<1/4
$$
jej część rzeczywista to $\sqrt{2X_0}\eta(1-y)(1-|V|^{-2})$, ujemna poza $y=1$ z ubytkiem kwadratowym. Dołączamy odcinek rzeczywisty od $v_0$ do $\eta t_0$ i pion $\Re V=-\eta$ powyżej 2. Na odcinku rzeczywistym $0<V<1$ z zapasem. Wszędzie $|w|\gtrsim1/\rho$, więc droga omija całą kartę macierzową. Dla zespolonego $X$ odpowiadającego ograniczonym wysokościom $u$ przesuwamy małą środkową część do dokładnego siodła z (166.1), pierwsze równanie przy ustalonym $X$. Przesunięcie w $V$ to $O(\rho^2)+T^{-1+o(1)}$ przez nieparzystą resztę i $|\Im X|\le T^{-1+o(1)}$. Współczynniki po podzieleniu przez $\sqrt{X_0}$ mają tę samą kontrolę na otoczeniu $i$. Łączniki poza tym otoczeniem zachowują zapas, pion ma dodatkowo zanik potęgowy od logarytmu. To uzasadnia eliminację $v$ z osłoną wariacji także dla $\Re v_*<0$.

Na drodze w $u$ po eliminacji $v$ stosujemy nachylenie z LIII §4. Szczegóły potrzebne przy małym $X_0$ są następujące. Niech $u_*$ będzie dokładnym siodłem i $t=\Re(u-u_*)$. W jednostkach $q\varepsilon$ różnica działania to
$$
 iB[(u-u_*)-(e^{u-u_*}-1)]+O(T^{-1+o(1)}),\qquad
 B=2l Z^{1-k}\asymp \rho^a/\sqrt{1-z}
$$
dla $|t|\le C W$, z ograniczoną wysokością, przy czym błąd przy wykładniku należy mnożyć przez $1+e^t$. Wynika to przez całkowanie $w\,\partial_u x/\varepsilon=iB+T^{-1+o(1)}$ i równanie siodła. Przy $|t|\le1$ błąd jest $O(T^{-1+o(1)}|u-u_*|^2)$ przez dokładną stacjonarność. Na $u-u_*=(1-i\kappa)t$ dostajemy spadek $\gtrsim B t^2$ dla małego $|t|$. Dalej przy przesunięciu wysokości $h=\pm h_0$ różnica rzeczywista to $B(-h+e^t\sin h)$, ujemna dla $t$ po właściwej stronie po wyborze małego $h_0=\kappa t_1$ oraz $|t|\ge t_1$.

Po prawej zostajemy na wysokości niższej do $X=2$, po lewej przy $t=-CW$ podnosimy wysokość do $\pi/2+H$ ze stałym $H$ dużym. Na pionie przy $-CW$ pochodna wysokości ma znak ujemny przez $B\ge T^{-o(1)}$. Dalej po lewej dla $X_0\in[\delta,(1-z)/(1-\theta)+o(1)]$ działanie bez ceny w jednostkach $P_i$ ma górną osłonę
$$
 1-EU+(E/2)\log X_0
 -(\pi/2+H)\rho^a\frac{(z+(1-\theta)X_0)^{1-k}}{\sqrt{2X_0}}
 +O(\rho^2)+o(\rho^a)+T^{-1+o(1)} .
$$
W tej osłonie względną poprawkę w ujemnym składniku można ograniczyć przez $O(\rho^2)$ i zmniejszyć jego współczynnik. **Przy $z=0$ sam stały $H$ nie wystarcza dla wszystkich małych $X_0$.** Stosujemy więc zamiast stałego $H$ wartość $H_0\delta^{-1}$ na całej lewej części. Nadal wynosi ona $T^{o(1)}$, wszystkie reszty Taylora w $1/T$ pozostają $T^{-1+o(1)}$, a względna poprawka w ujemnym wyrazie jest pochłonięta przez jego połowę. Wtedy $(z+(1-\theta)X_0)^{1-k}/\sqrt{X_0}\gtrsim\delta^{a/2}$. Zapas wobec zera czasu wynosi co najmniej stałą razy $\rho^a$. Na lewym łączniku do osi przy $\delta$ wystarcza składnik logarytmiczny jak przy $2\delta$, iloczyn wykładniczy jest mały przez odstęp $\delta/2$. Po prawej od $CW$ dodatni cosinus daje zanik pierwotny, także na końcowym łączniku. Gdy $|A_iY|\le rT^4$ stosujemy (212.2), dalej na prawej drodze sumę pierwotną. Na części z ujemnym cosinusem moduł iloczynu jest $\le rT^{-1+o(1)}$. Nie przesuwamy tam nieskończonego szeregu.

Przy $m'=(1-z)/(1-\theta)\ge3\delta/2$ w tym samym rachunku wartość centralna wynosi $G(u_i/T,E,\theta)+T^{-1+o(1)}$. Ścisły spadek (77.2) i (248.2) dają stratę $\gtrsim(E+\rho^a)\min(z,1)$ do błędu $T^{-1+o(1)}$. W otoczeniu zera używamy dokładnej pochodnej. W obu zmiennych po usunięciu mieszanej pochodnej przez $v_*(X)$ pozostają niezdegenerowane zespolone całki Gaussa. Krzywizny i ich odwrotności kosztują potęgi $T$ po wyłączeniu $r$. Poza promieniami $r^{-7/20}$ strata jest $\ge r^{3/10-o(1)}$. To jest nowy fragment projektu. Samo (173.1) nie uzasadniałoby tej deformacji, gdy $D\tau$ jest małe.
