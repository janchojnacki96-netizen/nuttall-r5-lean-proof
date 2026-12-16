# Alfa XXIV · znak na promieniu i wspólny wybór stałych

16 grudnia 2026 · [G07](STATUS.md) · [XIX](ALFA_XIX.md) · [XXI](ALFA_XXI.md) · [XXIII](ALFA_XXIII.md) · [Zastosowanie](ALFA_XXV.md)

**Wynik audytu wewnętrznego.** Podajemy wzór na cały wyraz pierwszego rzędu w (19.4), osobno dla obu znaków $a$. Sprawdzamy budżet błędów po obu stronach wspólnej wysokości. Dla znaku zewnętrznego z XXI zastępujemy wybieranie podciągów podziałem na trzy zakresy z ustalonymi stałymi. Wysokości użyte w dwóch różnych reprezentacjach macierzy mogą być różne. W obrębie jednej reprezentacji wysokość pozostaje wspólna.

## 1. Pierwiastek przy ujemnym końcu

Używamy $P=\pi/2$, $\mu=1-1/k$, $d=(k-1)(1-\theta)$, $D=\Re(2G-\ell-2\log w)$ i $E=\Re(w+\varepsilon F_0)$ jak w XIX. Na razie $|\delta|\le C\varepsilon$ i $\theta\le\theta_c<1$. Zapiszmy $v=b l$, $1\le l\le V/b$, $h=b\sqrt{l^2-1}$, $w=a_++a_- l+i b l$. Tu $a_-=\min(a,0)$ jest liczbą niedodatnią. Przed przesunięciem o $\varepsilon^5$ mamy dokładnie

$$
T^2=-h^2\left(1-\frac{a_-^2}{b^2}\frac{l-1}{l+1}
                   -2i\frac{a_-}{b}\frac{l}{l+1}\right).
$$

Bierzemy $T=ih$ razy pierwiastek nawiasu bliski 1. W szczególności $\Re T\le0$ i
$T=ih+(a_-/b)h l/(l+1)+O_V(\varepsilon^2 h)$ także przy $l\downarrow1$. To eliminuje rozwijanie różnicy dwóch liczb bliskich zeru. W (19.2) wkład wymierny do $\Re(\varphi'(w)dw/dv)$ jest

$$
\begin{cases}
(2/R_a)\Re T/v,&a<0,\\
-(2/R_a)a h/(a^2+v^2),&a\ge0.
\end{cases}
$$

W pierwszym wierszu $w'/w=1/v$. Drugi wynika z $T=ih$. Oba mają znak niedodatni. Część całkowa wnosi $-\varepsilon h\Re I(iv)+O_V(\varepsilon^2 h)$, z $\Re I(iv)\ge c_V>0$. To potwierdza (19.3). Przejście na przesunięty promień zmienia wartości fazy o $O_V(\varepsilon^5)$, bo łączące odcinki biegną po prawej stronie lub nad końcem i $\varphi'$ jest ograniczona.

## 2. Jawna całka dla kosztu normalizacji

Niech

$$
\begin{aligned}
A_1(l)&=l\arcsin(1/l)+\operatorname{arcosh} l-P,\\
A_2(l)&=l-1-\sqrt{l^2-1}+\operatorname{arcosh} l,\\
A_3(l)&=\operatorname{arcosh} l-\sqrt{l^2-1}/l .
\end{aligned}
$$

Wszystkie znikają w 1. Zachodzi jednostajnie na ustalonym odcinku również dla przesuniętego promienia $w_3$ z XIX

$$
D(w_3(bl))=-a+2P\varepsilon+2\varepsilon A_1(l)
             -a_- A_2(l)-a_+ A_3(l)+O_V(\varepsilon^2). \tag{24.1}
$$

**Wyprowadzenie.** W punkcie początkowym $D(A)=-E(A)=-a+2P\varepsilon+O(\varepsilon^2)$. Z $F_0'=H(z_0)$ wynika $dE/dl=a_--bP\varepsilon+O_V(\varepsilon^2)$. W wyrazie całkowym z §1 można podstawić $b=2$ przy stałym $l$, bo $h=b\sqrt{l^2-1}$ i $\Re I(ibl)$ jest gładka dla $bl$ w tym zakresie. Tym sposobem nawet w końcu nie różniczkujemy $\sqrt{v^2-b^2}$ po $b$ przy stałym $v$. Podstawienie $s+1/s$ w części rzeczywistej $I$ daje

$$
\Re I(2il)=\int_2^\infty\frac{du}{u^2+4(l^2-1)},\qquad
P-2\sqrt{l^2-1}\Re I(2il)=\arcsin(1/l).
$$

Po odjęciu $dE/dl$ dostajemy współczynniki $2\varepsilon,-a_-,-a_+$ przy kolejnych funkcjach

$$
\arcsin(1/l),\qquad 1-\sqrt{(l-1)/(l+1)},\qquad
\sqrt{l^2-1}/l^2 .
$$

Są to dokładnie pochodne $A_1,A_2,A_3$. Pierwsza jest najwyżej $P/l$ przez wypukłość arcusa sinusa, druga najwyżej $1/l$ przez podniesienie do kwadratu, a trzecia nieujemna. Z dolnej granicy $a\ge-2Pd\varepsilon-O(\varepsilon^2)$ wynika więc

$$
D(w_3(bl))\le 2P(1+d)\varepsilon(1+\log l)+O_V(\varepsilon^2). \tag{24.2}
$$

W (19.4) można użyć $l=v/b$ zamiast $v/2$, bo $b=2+O(\varepsilon^2)$. Ujemne $a$ podnosi prawą stronę przez $-a_- A_2$, a dodatnie $a$ ją obniża przez $-a_+A_3$. Zamiana znaku w pierwszym z tych wyrazów zaniżyłaby koszt.

## 3. Zapas między drugą a trzecią wagą

Tutaj dopuszczamy dowolne stałe $0<B<B_3$. Przy zmianie $B$ korzystamy na razie tylko z $C'=B\varepsilon+O(\varepsilon^2)$ oraz $S(w_*)+C(A)=-i B^3\varepsilon^3/3+O(\varepsilon^4)$. Oba wynikają z karty XVIII §1, bo $\xi_*=B\varepsilon+O(\varepsilon^2)$ dla każdego ustalonego $B>0$. Z $qU\le C\log q$ i $\partial_\nu V[\nu]=\varepsilon Q_\nu$ dostajemy

$$
\frac1B\int_0^B\Re Q_\nu(A)\,d\nu\ge-O(\varepsilon^3),\qquad
Q_\nu=wH'(z_\nu),\quad \partial_\nu Q_\nu=\frac{\mu Q_\nu}{L+z_\nu+\mu}.
$$

Zatem $a+\pi d\varepsilon\ge-O(\varepsilon^2)$ i $\delta\le(1+Pd)\varepsilon+O(\varepsilon^2)$ z równania końca. Jeśli $a+\pi d\varepsilon$ przekracza dostatecznie dużą stałą razy $\varepsilon^2$, wszystkie $\Re Q_\nu(A)$ na $[0,B_3]$ są co najmniej $c\varepsilon^2$. W drugim przypadku są $O(\varepsilon^2)$. W liczniku części rzeczywistej ilorazu w pochodnej mamy wtedy $\mu(\Re Q_\nu(L+\Re z_\nu+\mu)+\Im Q_\nu\Im z_\nu)=\mu\pi+O(\varepsilon)$. Po scałkowaniu otrzymujemy w tym drugim przypadku jawnie

$$
\begin{aligned}
\Re Q_{B_3}(A)&\ge\frac{\mu\pi}{L^2}(B_3-B/2)-O(\varepsilon^3),\\
\Re(V[B_3]-V[0])(A)&\ge
\frac{\varepsilon\mu\pi}{2L^2}B_3(B_3-B)-O(\varepsilon^4).
\end{aligned} \tag{24.3}
$$

Obie stałe są dodatnie dla $k>1$ i $B_3>B$. Do przeniesienia na $K+\varepsilon^5$ używamy $\partial_w Q_\nu=1+O(\varepsilon)$ i $\Re(w-A)\ge c|w-A|$ na fragmencie przy końcu. Dalej na górnej połowie łuku $\Re w\ge c>0$. W szczególności $\cos(\Im z_{B_3})\ge c\varepsilon^2$. Na wyjściu kąt jest zamrożony w $A'$, a maksimum w XIX §5 przesuwa się najwyżej o $\log l$. W porównaniu $W-F_0$ pierwsze wyrazy $-P(v-b)$ znoszą się. Zostaje do zapłacenia $C_V\varepsilon^2(v-b)$ w fazie. Dokładne maksimum

$$
\max_{\tau\ge0}\left(C_V\varepsilon^2\tau-c_V\varepsilon\tau^{3/2}\right)
=\frac{4C_V^3}{27c_V^2}\varepsilon^4
$$

jest mniejsze od połowy zapasu rzędu $\varepsilon^3$ po zwiększeniu $q$. Przy braku trzeciej wagi i dalszych składników po odjęciu na wspólnej części pod całką mamy zero. Można wtedy użyć dowolnego pomocniczego $B_3>B$ do wyboru dopuszczalnej drogi.

## 4. Pierwszy pion, łącznik i obcięcie

Zapiszmy $R_0=P(1+d)$, $R=R_0+\eta$, $J=\lfloor2Rq\varepsilon\rfloor$. Na promieniu do $V$ maksimum logarytmu pierwszej majoranty z (19.6) po podzieleniu przez $q\varepsilon$, po dodaniu (24.2) podzielonego przez $\varepsilon$, wynosi co najwyżej

$$
-2\eta(1+\log l)-2R\log(1+2\eta/R)+O_V(\varepsilon).
$$

Skutek zaokrąglenia w $J$ to $O_V((q\varepsilon)^{-1})$ przez maksimum w $s=J/(q\varepsilon v)$, jednostajnie oddzielone od zera. Dla górnego końca pionu używamy $1+\log l\le l$ i $|w|\ge b=2+O(\varepsilon^2)$. Wewnętrzna suma w (19.6) kosztuje najwyżej $J\exp(O(J\varepsilon^2))$ na promieniu. Na łuku w pobliżu końca, pisząc $\tau=b-v\ge0$, otrzymujemy $D\le 2R_0\varepsilon-c\tau+O(\varepsilon^2)$ przez nachylenie i ograniczone pochodne $F_0$. Ponieważ $|w|\ge b-\tau$, dodatkowy logarytmiczny koszt podzielony przez $q$ jest $O(\varepsilon(\tau+\varepsilon^2))+O(\log q/q)$, a podobny koszt ma zmiana maksimum pierwszej majoranty. Pochłania go $-c\tau$ i zapas w $\eta$. Dalej na łuku $D\le-c'$.

Aby wybrać szerokość pasa w XIX §4, ustalamy najpierw małe $\xi>0$, tak że $x_1+c\le X_0\le 1-c$. Dla $z_*=(1-\xi)^{1/k}<1$ funkcja $t^{1-k}-1-(k-1)(1-t)$ jest ściśle dodatnia na $0<t\le z_*$. Dlatego można wybrać wspólne $\eta$ na dysku przy zerze i na łączniku. Na drodze od $X=0$ do $X_0$ nad odcinkiem z $\zeta(X)$ bliskim zera nie używamy szeregu osobnych składników po drugiej stronie rozgałęzienia. Wystarcza holomorficzny germ pełnej funkcji w fizycznej zmiennej. Gdy $u=\Re w\to0$, w osłonie łącznika po odjęciu $E$ mamy

$$
-(1-X)(u+Pd\varepsilon v)-\eta\varepsilon v+o_V(\varepsilon).
$$

Na promieniu $u+Pd\varepsilon v\ge-O_V(\varepsilon^2)$, przy końcu łuku dodatkowo mamy dodatni składnik co najmniej $c\tau$ z nachylenia. Pion końcowy prowadzi wtedy w górę przez ścisłą nierówność wypukłości w $z_*$. Przy $u$ oddzielonym od zera wystarcza luka $1-X_0\ge c$. Na wspólnej części droga pozioma w zmiennej $z$ i jej zejście do osi rzeczywistej leżą w pasie dopuszczalnym, bo $\Im z$ na pionie łączącym rośnie z wysokością i $1+\Re z/L$ jest oddzielone od zera.

Przy $x_1$ promień Cauchy'ego dla poszczególnych dwóch wag jest stały. Ich koszt $q^{1-c'}$ w logarytmie jest $o(q\varepsilon)$, a reszta pionu zawiera $(C\varepsilon)^{\lfloor\gamma q\rfloor}$. Dolne wyrazy brzegowe kasują dokładnie wielomiany. Na wysokich pionach wystarcza $J-2q\delta\ge(\pi-2+\eta)q\varepsilon$ i (19.7). Na obu poziomych odcinkach górnych po połączeniu (19.7) z osłoną wykresu z XIX §6 mamy dla części z $X\ge x_1$, na jednostkę $q$,

$$
-\left(x_1-C/V^2\right)|u_-|
  +\varepsilon(C_1+C_2\log V-c\sqrt V)+o_V(\varepsilon).
$$

Tu $u_-=\min(u,0)$, $u_+\le C\varepsilon$ z położenia $w_3(V)$. Stałe w nawiasach są niezależne od dostatecznie dużego $V$. Bierzemy $C/V^2<x_1/2$ i $c\sqrt V>C_1+C_2\log V+1$. Następnie ustalamy $\gamma$ i nachylenia z XX §1 tak, by $-1\le u$, i dopiero na końcu $q$. Na dole stosujemy odbicie. W szczególności nie występuje koszt odwrotności nieznormalizowanej macierzy przy dołączaniu tych odcinków.

## 5. Jeden podział obszaru zewnętrznego

W XXI §1 po zastosowaniu XVIII §2 mamy $0<\lambda_{\min}\le\lambda\le1+o(1)$ i $c/\log q\le\varepsilon\le E$. Na całym obszarze (21.3) zachodzi dla dużych $q$

$$
\delta_+\le\varepsilon/4 .
$$

Dla $p\le q$ jest to natychmiastowe. Dla $p>q$ używamy $\delta/\varepsilon\le c_*(1-\theta)+o(1)$ jednostajnie przez $L=\log q+O(\log\log q)$ i ścisły wybór $\theta_0$. Niech $\delta_-=\max(0,-\delta)$ w dalszym rachunku.

Dla równania na $R$ z XXI §2 zachodzi $R>1$, bo przy $R=1$ lewa strona wynosi 2, a prawa najwyżej 1. Ponadto $R$ jest jednostajnie ograniczone z góry i $b_0$ oddzielone od zera. Dostajemy $a_0\asymp\varepsilon+\delta_-$ z jawnego wzoru. Dokładne końce zachowują to porównanie przez błąd $O(\varepsilon/L)$. Jednostajność na tym zakresie wynika z pokrycia zwartego zbioru granicznego $\lambda\in[\lambda_{\min},1]$, $\varepsilon\in[0,E]$ skończoną liczbą otoczeń z XXI §2. W każdym mamy niezerowy jakobian, dodatnią pochodną poziomą na środkowym wykresie i regularne karty. Po wyborze dowolnej stałej wysokości można zmniejszyć te otoczenia. Osłona w nieskończoności zależy tylko od stałych obwodów wokół łuków, bez wysokości.

**Najpierw wysokość $V_{\rm ext}$.** W (21.4) i przy przywracaniu pionów używamy $J=\lfloor q\varepsilon\rfloor$. Wybieramy mały stały promień $c_0\varepsilon$ dysku i wysokość $\eta_1\varepsilon$ pionu w $x$ jak w XXI §4. Dla ujemnego początku $s_0=-M_0$ będziemy wymagać jedynie $\zeta(s_0)\ge1/2$. Przy $s_0=0$ obowiązuje warunek na germ. Stałe w tych osłonach można ustalić przed $M_0$. Po dodaniu $D$ składnik z reszty Taylora i suma pozostałych wkładów mają odpowiednio górne osłony logarytmu na jednostkę $q$, z pominięciem $O(\log q/q)+O(\log(1+M_0)/q)$,

$$
\begin{aligned}
&C(\varepsilon+\delta_-)-(\varepsilon/2+2\delta_-)\log v,\\
&C(\varepsilon+\delta_-)+(\varepsilon/2-2\delta_-)\log v-c\varepsilon\sqrt v .
\end{aligned}
$$

Istotnie $J+1\ge q\varepsilon$, $a=O(\varepsilon+\delta_-)$, $a s_0\le0$, a $2\delta\le\varepsilon/2-2\delta_-$. W drugim wierszu używamy osłony wykresu z XXI §4. Oba wiersze są najwyżej $-c'(\varepsilon+\delta_-)\log v$ po jednym wyborze dostatecznie dużego $V_{\rm ext}$. Koszty pominięte powyżej pochłaniamy dla dużego $q$ po ustaleniu $M_0$. To usuwa potrzebę rozdzielania tempa $-\delta/\varepsilon$ na wysokich pionach.

**Następnie początek po lewej.** Po ustaleniu $V_{\rm ext}$ mamy $u\ge a/2\ge c_1(\varepsilon+\delta_-)$ w rurze przy skończonej drodze z XXI. Ustalamy stałą $C_V$ większą od kosztów $\sup|\Re F_0|$ oraz wykładnika sumy brzegowej w jednostkach $q\varepsilon$ z XXI §3, z zapasem 2. Zwiększamy $M_0$ tak, by $c_1M_0/3>2C_V$ i $-M_0/(2E)<\inf\Re z_0-1$. Wybieramy $\theta_1\in(\theta_0,1)$ tak blisko jedności, by przy $\theta\ge\theta_1$ zachodziły $\zeta(-M_0)\ge1/2$ i

$$
1-2M_0/3\le\Re(1+\varepsilon H(-M_0/(2\varepsilon)+i\psi))\le1-M_0/3 .
$$

Rzeczywiście przez Taylora środek wynosi $1-M_0/2+O_k(M_0^2(1-\theta)+E/L)$, bo $1/(\varepsilon L)=k(1-\theta)$. Można przyjąć $M_0>6$. Cały odcinek dojścia jest na prawo od $s_0=-M_0$ i daje spadek co najmniej $uM_0/3$ przed kosztem $\varepsilon\Re F_0$. Przy $s_0$ suma brzegowa ma jeszcze większy zapas.

**Wreszcie pozostałe rozmiary.** Dla $\theta\le\theta_1$ wybieramy małe $\xi>0$ tak, by początek $s=-\xi L$ w XXI §3 miał $c_2\le\Re x\le1-c_2$ dla ustalonego $c_2>0$. Wybieramy $K_0$ tak duże, by $c_1 c_2(1+K_0)>2C_V$. To wystarcza dla dojścia i sumy brzegowej przy $s_0=0$ i $\delta<-K_0\varepsilon$. Zostaje następujący podział.

| Zakres w (21.3) | Transformata i kontrola |
|---|---|
| $\theta\ge\theta_1$ | Pełna, $s_0=-M_0$, (21.4) i (23.3) |
| $\theta<\theta_1$, $\delta<-K_0\varepsilon$ | Pełna, $s_0=0$, (21.4) i (23.3) |
| $\theta<\theta_1$, $\delta\ge-K_0\varepsilon$ | Dwie wagi, $\theta_c=\theta_1$, stała $K_0$ już ustalona, $U\le-c\varepsilon^2$ i (20.1) |

W trzecim wierszu (19.1) może wymagać nowej wysokości zależnej od $\theta_1,K_0$. Nie wraca ona do wyboru $V_{\rm ext}$. Różne przedłużenia odtwarzają ten sam rzeczywisty test przez XVIII §6. Do ciągłości znaku używamy tego testu. Macierz odniesienia prowadzimy po jednej rodzinie dróg dopiero dla $q<p\le r$, $0\le\theta\le\theta_0$.

**Rezultat.** Wybór stałych w zewnętrznej części H2 i przy ustalaniu znaku mianownika w H3 można wykonać w opisanej kolejności. Pozostaje zależność od osłon lokalnych XVIII–XXI. Oszacowania nie dają liczbowego $r_0(k)$ i nie dotyczą granicy $k\downarrow1$.
