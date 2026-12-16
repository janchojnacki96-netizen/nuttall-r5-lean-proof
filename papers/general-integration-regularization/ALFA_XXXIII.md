# Alfa XXXIII · pierwsza niecałkowita potęga wymusza zły znak

16 grudnia 2026 · [G05–G07](STATUS.md) · [Zastosowanie](ALFA_XXXIV.md) · [Testy](check_alfa_xxxiii_xxxv.py)

**Lemat XXXIII.1 do audytu.** Niech $g$ będzie rzeczywista, gładka dla $t>0$. Załóżmy, że przy $t\downarrow0$ dla $\beta=n+\eta$, $n\ge0$ całkowitego, $0<\eta<1$, zachodzi

$$
g(t)=\sum_{j=0}^n a_j\frac{t^j}{j!}+c t^\beta+o(t^\beta),\qquad c\ne0. \tag{33.1}
$$

Żądamy, aby po każdym potrzebnym różniczkowaniu rzędu $j$ reszta była $o(t^{\beta-j})$. Piszemy $H_s(t)=[g^{(i+j)}(t)]_{0\le i,j<s}$ i $T_s(t)=(-1)^{s(s-1)/2}\det H_s(t)$. Załóżmy, że dla pewnego $1\le s_0\le\lfloor n/2\rfloor+1$ mamy $\det H_{s_0}(0)\ne0$. Wówczas dla pewnego całkowitego

$$
1\le p\le n-s_0+4
$$

zachodzi $T_p(t)<0$ dla wszystkich dostatecznie małych $t>0$. Wystarczy założenie o resztach do rzędu $2(n-s_0+4)-2$.

W konsekwencji $SR_r(g)$ zawodzi dla $r\ge n-s_0+4$ przez zlanie obu list węzłów w dodatnim punkcie. Lemat działa dla obu znaków $c$. Nie wymaga niezerowości wszystkich wrońskianów zbudowanych z pochodnych istniejących w zerze. Ta ostatnia kwestia jest istotna dla słabego warunku z G00.

## 1. Ostatni dostępny niezerowy wyznacznik

Oznaczmy $J=\lfloor n/2\rfloor+1$. Niech $s$ będzie największym indeksem $\le J$ z niezerowym wyznacznikiem w zerze. Wtedy $s\ge s_0$. Jeżeli $T_s(0)<0$, wniosek jest natychmiastowy przez ciągłość. Dalej $T_s(0)>0$.

Piszmy $D=d/dt$. Istnieje jeden moniczny wielomian $P$ stopnia $s$, dla którego $P(D)g$ ma zerowe współczynniki całkowite w rzędach od 0 do $s-1$, o ile dostępne są dane do rzędu $2s-1$. Gdy $n=2s-2$, ustalamy pomocniczo $a_{2s-1}=0$ wyłącznie w tym układzie liniowym. Macierzą układu jest $H_s(0)$. Oznaczmy

$$
R_j=\sum_{i=0}^s P_i a_{j+i},\qquad P(X)=\sum_{i=0}^s P_i X^i,\quad P_s=1,\quad 0\le j\le n-s .
$$

Zatem $R_j=0$ dla $j<s$ w dostępnym zakresie. Albo wszystkie dostępne $R_j$ są równe zero, albo istnieje pierwszy $j\ge s$ z $R_j\ne0$. W drugim przypadku piszemy $j=s+h$, $d=2s+h\le n$.

W każdym rozmiarze $s+l$ stosujemy po wierszach i po kolumnach zamiast kolejnych potęg $D$ bazę

$$
1,D,\ldots,D^{s-1},\quad P(D),DP(D),\ldots,D^{l-1}P(D).
$$

Wpis dla operatorów $A,B$ to $A B g$. Obie zmiany są trójkątne z jedynkami na przekątnej. Blok $H_s(t)$ jest odwracalny dla małych $t$. Jego dopełnienie Schura to

$$
S_{ij}(t)=D^{i+j}P(D)^2 g(t)-v_i(t)^{\mathsf T}H_s(t)^{-1}v_j(t),
\qquad (v_i)_a=D^{a+i}P(D)g(t),\quad 0\le a<s ,
\tag{33.2}
$$

gdzie $0\le i,j<l$ i $\det H_{s+l}=\det H_s\det S$. W całej notatce $x^{\underline j}=x(x-1)\cdots(x-j+1)$ z wartością 1 dla $j=0$.

## 2. Gdy wszystkie dostępne współczynniki znikają

Piszmy $\delta=\beta-2s>-2$. Z (33.1) i definicji $R_j$ mamy
$t^i v_i=O(t^{\beta-2s+1})$ oraz

$$
t^{i+j-\delta} S_{ij}(t)
 \longrightarrow c\,\beta^{\underline{2s}}\,\delta^{\underline{i+j}} .
\tag{33.3}
$$

Istotnie w $P(D)g$ nie ma żadnego wkładu całkowitego do stopnia $n-s$ włącznie, a w $P(D)^2g$ do stopnia $n-2s$ włącznie. Gdy górny stopień jest ujemny, część niecałkowita już dominuje. Po przeskalowaniu iloczyn w (33.2) ma rząd $O(t^{\delta+2})=o(1)$. Stosujemy to dla ustalonego $g$ i skończonych indeksów, bez żądania jednostajnego otoczenia zera w zastosowaniach.

Potrzebna jest elementarna tożsamość dla dowolnego niecałkowitego $x$,

$$
\det[x^{\underline{i+j}}]_{0\le i,j<l}
=(-1)^{l(l-1)/2}\prod_{i=0}^{l-1}i!\,x^{\underline i}. \tag{33.4}
$$

Po wyłączeniu $x^{\underline i}$ z wierszy dostajemy wielomiany moniczne w $x-i$ i wyznacznik Vandermonde'a. Znak ilorazu $T_{s+l}/T_{s+l-1}$ jest więc dla małych $t$ znakiem

$$
(-1)^s c\,\beta^{\underline{2s}}\,\delta^{\underline{l-1}} .
$$

Dla $l=1$ oraz $l=\max(2,\lfloor\delta\rfloor+3)$ te znaki są przeciwne. Istotnie gdy $\delta<0$ już $\delta^{\underline 1}<0$, a przy $\delta>0$ pierwszy ujemny czynnik pojawia się w silni rzędu $\lfloor\delta\rfloor+2$. Wszystkie rozważane wyznaczniki są niezerowe w dostatecznie krótkim otoczeniu przez (33.3)–(33.4). Jeden z nich ma więc zły znak. Największy potrzebny rozmiar to $\max(s+2,n-s+3)\le n-s+4$.

## 3. Gdy przed potęgą niecałkowitą zostaje część całkowita

Niech $h,d$ będą jak w §1. Gdyby $s+h+1\le J$, w zerze moglibyśmy policzyć cały wyznacznik tego rozmiaru. W (33.2) z $l=h+1$ każdy $v_i(0)$ jest zerowy, a blok dolny ma zera przy $i+j<h$ i niezerowy wspólny wpis $R_{s+h}$ na antyprzekątnej $i+j=h$. To przeczy maksymalności $s$. Stąd

$$
s+h\ge J,\qquad
\zeta=\beta-d>0,\qquad h-\zeta=2(s+h)-\beta>0 . \tag{33.5}
$$

W szczególności $h>0$. Przyjmijmy $l=h+1+j$ dla $j=0,1,2$ oraz $\widehat S_{uv}=t^{u+v-h} S_{uv}$. Takie skalowanie nie zmienia znaku wyznacznika. Z (33.1) mamy dla pewnych rzeczywistych $\alpha_i$ z $\alpha_0=R_{s+h}/h!\ne0$

$$
\widehat S_{uv}=
\sum_{i=0}^{\lfloor\zeta\rfloor}
 \alpha_i (h+i)^{\underline{u+v}} t^i
 +c\,\beta^{\underline{2s}}(h+\zeta)^{\underline{u+v}}t^\zeta
 +o(t^\zeta). \tag{33.6}
$$

W rzeczywistości $P(D)g$ ma pierwszy wyraz całkowity w stopniu $s+h$, więc $t^u v_u=O(t^{h+1})$. Koszt korekty w (33.2) po skalowaniu to $O(t^{h+2})=o(t^\zeta)$ z (33.5). W $P(D)^2g$ pierwszy wyraz ma stopień $h$, a wkład niecałkowity zaczyna się od $c\,\beta^{\underline{2s}}t^{h+\zeta}$. To uzasadnia (33.6) również dla pochodnych wysokich rzędów.

Oznaczmy przez $A$ początkowy blok $\widehat S$ rozmiaru $h+1$. Ma odwracalną granicę przez antyprzekątną. Potrzebujemy dokładniejszej osłony jego odwrotności. Z (33.6)

$$
A_{uv}=O(t^{\min(\zeta,(u+v-h)_+)}),\qquad
(A^{-1})_{uv}=O(t^{\min(\zeta,(h-u-v)_+)}).
$$

W rozwinięciu dopełnienia algebraicznego po usunięciu wiersza $v$ i kolumny $u$ suma liczb $i+j-h$ w każdym iloczynie wynosi $h-u-v$. Przejście do części dodatnich może tylko zwiększyć sumę. Jeżeli choć raz działa ograniczenie przez $\zeta$, mamy już wymagany wykładnik. Mianownik ma niezerową granicę.

Wpisy łączące indeks $u\le h$ z indeksem $\ge h+1$ są $O(t^{\min(\zeta,u+1)})$. Zatem po wyeliminowaniu $A$ każdy wkład mieszany jest $o(t^\zeta)$. Istotnie bez ograniczania wykładników suma $u+1+v+1+(h-u-v)_+$ jest co najmniej $h+2>\zeta$. Gdy działa ograniczenie do $\zeta$, zostaje jeszcze dodatni wykładnik z co najmniej jednego wpisu łączącego.

Na bloku końcowym sam wyraz całkowity z (33.6) znika, bo $u+v\ge2h+2>h+\zeta$. Po podzieleniu dopełnienia Schura przez $t^\zeta$ granicą jest

$$
c\,\beta^{\underline{2s+2h+2}}\,
 [(\zeta-h-2)^{\underline{i+l'}}]_{0\le i,l'<j}.
$$

Wykładnik $\zeta-h-2$ jest ujemny. Tak jak w §2 przez (33.4) kolejne dwa ilorazy podpisanych wyznaczników przy dodaniu pierwszego i drugiego wiersza końcowego mają przeciwne znaki. Jeśli już blok początkowy z $j=0$ ma zły znak, to wystarcza on sam. Największy potrzebny rozmiar to

$$
s+h+3=d-s+3\le n-s+3 .
$$

Kończy to dowód w obu przypadkach. Nie zakładaliśmy, że ostatni istniejący w zerze wyznacznik jest różny od zera. W [XXXIV](ALFA_XXXIV.md) wystarczy nam jeden niezerowy wyznacznik nieco poniżej połowy rzędu różniczkowalności.
