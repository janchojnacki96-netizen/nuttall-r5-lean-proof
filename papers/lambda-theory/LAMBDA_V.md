# Lambda V. Wzrost rzędu i liczby całkowań na spirali

26 grudnia 2026 · Λ.B8, D6, E2–E8, H3 · projekt dowodu

W [I §3](LAMBDA_I.md) rząd i liczba całkowań były ustalone. W [II](LAMBDA_II.md) dla $\lambda=1$ i $m=0,1$ uzyskaliśmy jawne progi. Teraz dopuszczamy jednoczesny wzrost obu indeksów i zespolone $\lambda$. Nie zakładamy RH ani wyników asymptotycznych teorii alfa.

**Twierdzenie.** Niech $K$ będzie zwartym podzbiorem $\Re\nu>0$, $\nu=1/\lambda$, $\gamma(x)=x^\nu$, $Y=\pi e^{4x}$. Ustalmy dowolne $0<c_*<1/2$. Dla pełnej $\Theta$ i $G_m,T_{j,m}$ z I istnieją $\delta_K>0$ i $X_K$, takie że dla wszystkich $x\ge X_K$, $\nu\in K$ i całkowitych

$$
0\le m\le\delta_K Y,\qquad 1\le j\le c_* Y
\quad\Longrightarrow\quad T_{j,m}(\gamma(x))\ne0.
\tag{1}
$$

Dla rzeczywistego dodatniego $\nu$ w tym zbiorze mamy $T_{j,m}>0$. Stałe $X_K,\delta_K$ są egzystencjalne i zależą także od $c_*$. Nie przesądzamy punktu $c_*=1/2$. W szczególności wynik obejmuje $\lambda=1/2$ i każdą zwartą część prostej $\lambda=1+i\beta$. Parametr $x$ jest argumentem przed deformacją, np. dla $\lambda=1/2$ zmienna wyznacznika wynosi $x^2$. Nie jest to wspólne oszacowanie na całej półosi.

## 1. Lemat lokalny Tody

Zmieniamy współrzędną na $u=1-e^{z/2}$, $z=2\log(1-u)$ z wartością 0 w zerze. Niech $0<R<1/\sqrt2$ i niech $g(z)$ będzie holomorficzna i niezerowa na otoczeniu obrazu $|u|\le R$. Oznaczmy

$$
W_j=(-1)^{j(j-1)/2}\det[g^{(i+k)}]_{i,k<j},\qquad W_0=1,
\qquad H=-(\log g)'',\quad \varphi=Y/H,\quad a=(\log H)''.
$$

Pochodne liczymy względem $z$, $Y>0$ jest parametrem. Niech $H$ nie znika na tym obszarze. Dla $U$ analitycznej po podstawieniu $z=2\log(1-u)$ połóżmy $\|U\|_R=\sum_{n\ge0}|[u^n]U| R^n$. Zapis $U\prec V$ oznacza dominację współczynników w $u$ przez nieujemne współczynniki $V$ po wzięciu modułów. Załóżmy

$$
\|e^z\varphi\|_R\le M,\qquad \|\tfrac12\varphi a\|_R\le A,\qquad
C=M/R^2,\qquad c_* C<1.
\tag{2}
$$

Dla dostatecznie małego $A\ge0$ zależnie od $c_*,C$ mamy $W_j(0)\ne0$ dla $1\le j\le c_*Y+1$. Jeśli $g$ jest rzeczywista na osi i $g(0),H(0)>0$, wszystkie te wartości są dodatnie.

**Dowód.** Wyznacznikowa tożsamość Tody ma postać $W_{j+1}W_{j-1}=(W_j')^2-W_j W_j''$. Wynika z tożsamości Desnanota–Jacobiego na dwóch ostatnich wierszach i kolumnach. Pochodna przesuwa ostatnią kolumnę, pochodna tak otrzymanego minora przesuwa ostatni wiersz, inne składniki mają powtórzenie.

Chcemy skonstruować $H_j=H\exp f_j$ tak, by $- (\log W_j)''=jH_j$. Formalny parametr $w$ wprowadzamy **przy ustalonej funkcji** $g$. Połóżmy dla $j\ge1$

$$
f_j=\log\left(1-w\varphi\left[\frac{j-1}2 a+
\frac1j\sum_{i=1}^{j-1}(j-i) f_i''\right]\right),\quad
f_j=\sum_{k\ge1} f_{j,k}(z)w^k.
\tag{3}
$$

Start to $f_1=0$. Praca na szeregach formalnych nie wymaga założenia niezerowości kolejnych wyznaczników. Przy $w=1/Y$ równanie (3) wymusza

$$
-\left(\log\left[g^j\prod_{i<j,\ i\ge1}(iH_i)^{j-i}\right]\right)''=jH_j .
\tag{4}
$$

Wystarczy uzasadnić podstawienie na otoczeniu zera. Niech $B(v)=\sum_{k\ge1}b_k v^k$ będzie rozwiązaniem formalnym

$$
B=-\log(1-v(A+CB)).
\tag{5}
$$

Wtedy

$$
f_{j,k}\prec b_k j^k(1-u/R)^{-2k}.
\tag{6}
$$

Dla $d\ge1$ i $U\prec (1-u/R)^{-d}$ zachodzi $VU\prec\|V\|_R(1-u/R)^{-d}$, bo współczynniki po przemnożeniu przez $R^n$ są w majorancie niemalejące. To załatwia wyraz rzędu 1 pod logarytmem. W pozostałych korzystamy z dokładnego rachunku

$$
\varphi\partial_z^2=\frac{e^z\varphi}4
\left(\partial_u^2-\frac1{1-u}\partial_u\right).
$$

Dla $k\ge2$ i $d=2(k-1)$ działanie na majorantę rzędu $k-1$ daje wykładnik $d+2=2k$ i mnożnik najwyżej
$M d(d+1+R)/(4R^2)\le C k(k-1)$, gdyż $1/(1-u)\prec 1/(1-u/R)$. Mnożnik ten kompensuje suma

$$
\frac{\sum_{i=1}^{j-1}(j-i)i^{k-1}}{j^{k+1}}
\le\frac{1}{k(k-1)} .
$$

Istotnie $(1-y)^{k-1}e^{ky}$ na $0\le y\le1$ przyjmuje maksimum w $1/k$, o wartości $e(1-1/k)^{k-1}\le k/(k-1)$. Przy $y=(j-i)/j$ stosujemy następnie $\sum_{n\ge1}ne^{-tn}=1/(4\sinh^2(t/2))\le1/t^2$ z $t=k/j$. W iloczynach przy rozwinięciu logarytmu wykładniki $2k$ dodają się dokładnie. Porównanie z (5) daje (6) indukcyjnie po $k$.

Szereg (5) ma nieujemne współczynniki. Wybierzmy $c_*<v_0<1/C$ i małe $b>0$ tak, by $v_0 C b<1-e^{-b}$. Wystarczy $v_0(A+C b)\le1-e^{-b}$. Wtedy iteracja (5) od zera stabilizuje każdy współczynnik i w $v_0$ pozostaje poniżej lub na poziomie $b$, co daje zbieżność. Dla $j/Y\le c_*$ można wziąć otoczenie zera z $j|w|/(1-|u|/R)^2<v_0$ także przy $w=1/Y$. To daje zbieżność lokalnie jednostajną i pochodne na mniejszych dyskach. Tożsamość po eksponentacji (3) przenosi się z szeregów na funkcje.

Iloczyny w (4) są niezerowe i odtwarzają $W_0,W_1$. Ich iloraz dla indeksów $j+1,j-1$ przez kwadrat dla $j$ jest równy $jH_j$. Z (4) spełniają więc dokładnie Todę do ostatniego potrzebnego kroku. Przez indukcję równe są wyznacznikom z definicji $W_j$. Dla rzeczywistych danych $f_j(0)$ są rzeczywiste, co daje znak. Ponadto $|f_j(0)|\le b$. Lemat jest dowiedziony.

## 2. Kontrola wejścia dla pełnej theta

Przyjmijmy

$$
t=\gamma(x),\quad h=\gamma'(x)/4,\quad
g(z)=G_m(t+hz),\qquad Z=(t+hz)^{1/\nu}
=x(1+\nu z/(4x))^{1/\nu}.
$$

Wszystkie gałęzie kontynuujemy od $z=0$ na pokryciu z I. Wybierzmy $\sqrt{c_*}<R<R_1<1/\sqrt2$. Na obrazie dysku $|u|\le R_1$ mamy $|\Im z|\le2\arcsin R_1<\pi/2$ i ograniczoną część rzeczywistą. Zachodzi $Z=x+z/4+O_K(1/x)$ oraz $Q=\pi e^{4Z}=Y(e^z+O_K(1/x))$, w szczególności $\Re Q\ge cY$. Wykażemy na obrazie nieco mniejszego dysku, wciąż o promieniu większym od $R$, że dla **każdego ciągu** $x\to\infty$, $\nu\in K$, $m/Y\to0$

$$
g\ne0,\qquad H/Y\longrightarrow e^z.
\tag{7}
$$

Dla ustalonego $m$ wystarczy dowód (3) z I §3, który działa dla $|\Im Z|\le d<\pi/8$ i ograniczonego $|\Re Z-x|$ (w majorancie wystarcza $\Re Q/Y\ge c$). W logarytmie po usunięciu stałych niezależnych od $z$ pozostaje $-Q+O_K(1)$ dla ustalonego $m$. Przechodzimy do pochodnych przez oszacowania Cauchy’ego. Pozostaje przypadek $m\to\infty$.

**Dokładna zmiana zmiennej.** Połóżmy $L=Q/Y$, $D=m/Y$, $w(v)=\tfrac14\log(1+Dv/L)$ oraz

$$
A(v)=\frac{\gamma(Z+w(v))-\gamma(Z)}{\gamma'(Z)Dv/(4L)},\qquad
B(v)=(1+Dv/L)^{5/4}\frac{\gamma'(Z+w(v))}{\gamma'(Z)}\,M_0(Q+mv).
$$

Przy zerze iloraz przedłużamy wartością 1. Funkcja $M_0$ pochodzi z II §2. W całce (1) z I przechodzimy z $y=Z+w(v)$ do $v\in[0,\infty)$. W zmiennej $q=\pi e^{4y}$ jest to półprosta $Q+mv$ zamiast promienia $Q e^{4s}$, $s\ge0$. Łączniki między końcami przy równych dużych modułach pozostają w sektorze $\Re q\ge c'|q|$ i zanikają przez wykładnik dla każdego ustalonego zestawu parametrów. Obszar między drogami leży w $\Re q\ge\Re Q$ i nie napotyka cięć. Ponieważ $dy=m\,dv/(4(Q+mv))$, otrzymujemy

$$
g(z)=\frac{2\pi^2 e^{9Z-Q}}{(m-1)!}
\left(\frac{m\gamma'(Z)}{4Q}\right)^m
\int_0^\infty v^{m-1}e^{-mv} A(v)^{m-1} B(v)\,dv .
\tag{8}
$$

**Jednostajne oszacowanie siodła.** Na każdym stałym otoczeniu zwartego odcinka dodatniej osi $v$ (dostatecznie małym) mamy $A=1+O_K(D)$, $B=1+O_K(D+1/Y)$, także z dowolną stałą liczbą pochodnych na mniejszym otoczeniu. Wynika to z lokalnych szeregów oraz $M_0(q)=1+O(1/Y)$ w tym zakresie. Na całej półosi zachodzi $|A|+|B|\le C(1+v)^N$ dla pewnych wspólnych $C,N$. Istotnie $\Re w\ge0$, $|w|\le C\min(Dv,1+\log(1+Dv))$, a na odcinku od $Z$ do $Z+w$ iloraz pochodnych potęgowych jest ograniczony przez $C(1+|w|)^N$. Dla $A$ używamy całkowania po tym odcinku. Dla $B$ korzystamy z $\Re(Q+mv)\ge cY$.

Ustalmy małe $\epsilon>0$. Poza $[1-\epsilon,1+\epsilon]$ wkład jest $O(e^{-m(1+c_1)})$ z pewnym $c_1>0$. Przy $v$ małym wystarcza całka z $C_0^m v^{m-1}$ do dostatecznie małej stałej. Przy $v$ dużym wybieramy stałą dolną granicę tak dużą, by $v C(1+v)^N\le e^{v/2}$ i całkujemy zanik $e^{-mv/2}$ z czynnikiem wielomianowym. Na pozostałym zwartym zbiorze mamy ścisłą lukę w $\log v-v$ względem $-1$ i $A\to1$.

W otoczeniu 1 faza $P(v)=\log v-v+\log A(v)$ ma jedno lokalne siodło $v_*=1+O_K(D)$, $P''(v_*)=-1+O_K(D)$ z twierdzenia o funkcji uwikłanej lub Rouchégo na małym okręgu. Przesuwamy odcinek o $v_*-1$ w płaszczyźnie zespolonej. Na końcowych łącznikach nadal mamy ścisłą lukę. Dla rzeczywistego $|s|\le\epsilon$ zachodzi $\Re(P(v_*+s)-P(v_*))\le-s^2/4$, przez wspólną kontrolę trzeciej pochodnej po zmniejszeniu $\epsilon$. Po podstawieniu $s=u/\sqrt m$ i zdominowaniu przez gaussowski wykładnik mamy dla całki z (8)

$$
e^{mP(v_*)}\sqrt{2\pi/m}\,(1+o(1)).
$$

Tu amplituda $B(v)/(vA(v))$ dąży w siodle do 1. Oszacowania są jednostajne również dla zespolonego $z$ w dysku. Siodło zależy holomorficznie od $z$ przez lokalną jednoznaczność. Mamy $P(v_*)=-1+O_K(D)$. Iloraz całki przez podany czynnik główny jest holomorficzny względem $z$ i jednostajnie bliski 1, więc logarytm tego ilorazu jest $o(1)$ również z pochodnymi na mniejszych obszarach. Wobec tego $g$ nie znika, a w logarytmie (8) po odjęciu stałej niezależnej od $z$ pozostaje $-Q+O_K(1+m)+o(1)$. W szczególności $\log(\gamma'(Z)/\gamma'(x))$ i $\log(Q/Y)$ są jednostajnie ograniczone. Po dwóch różniczkowaniach i podzieleniu przez $Y$ otrzymujemy (7). Każdy ciąg indeksów ma podciąg o stałym $m$ albo z $m\to\infty$, więc oba przypadki wystarczają.

## 3. Złożenie i odwrócenie nieskończoności

Z (7) na obrazie nieco mniejszego dysku $e^z\varphi\to1$ i $a\to0$ lokalnie jednostajnie. Zbieżność na okręgu o promieniu $R'>R$ w zmiennej $u$ daje zbieżność w normie $\|\cdot\|_R$ przez sumowanie geometrycznych oszacowań Cauchy’ego. Wybieramy $1<M<R^2/c_*$. Dostajemy (2) z dowolnie małym ustalonym $A>0$ dla dużych indeksów każdego z rozważanych ciągów. Istnieją więc wspólne $X_K,\delta_K$ dla tych warunków. W przeciwnym razie można wybierać kolejno $x\ge n$ i $m/Y\le1/n$ naruszające warunki, w sprzeczności z (7). Tak samo $H(0)>0$ dla parametrów rzeczywistych w tym zakresie, a $g(0)>0$ wynika z całki.

Wreszcie $W_j(0)=h^{j(j-1)}T_{j,m}(t)$. Czynnik jest niezerowy i dodatni przy danych rzeczywistych. Lemat z §1 daje (1). W zmiennej odwróconej $\eta=Y^{-1/2}$ można więc dopuścić $j\eta^2\le c_*$, $m\eta^2\le\delta_K$ przy dostatecznie małym $\eta$. W przypadku $m=o(Y)$ ilorazy Tody $W_{j+1}W_{j-1}/(jYW_j^2)$ dążą do 1 jednostajnie dla $j\le c_* Y$, gdyż w (5) można brać $A\to0$, a w dowodzie zbieżności dla $v\le c_*$ można wtedy brać dowolnie małe $b>0$. Nie wynika stąd zbieżność całego iloczynu w (4) do jedności.

**Granica zastosowania.** Lemat wymaga kontroli funkcji na zespolonym dysku po przeskalowaniu. W jądrze dualnym z IV dominacja pojedynczej eksponenty może prowadzić do zaniku krzywizny logarytmicznej. Brakuje tam przesłanki (2). Nie wolno podstawiać do niej oszacowań uzyskanych dla $\Theta$.
