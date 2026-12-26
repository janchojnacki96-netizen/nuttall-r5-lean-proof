# Lambda XIV. Pierwsze wyrównanie momentów i różnica dwóch kolejnych krzywizn

26 grudnia 2026 · F9 i H6 · projekt do niezależnego audytu

[Punkt wyjścia, XIII (15)](LAMBDA_XIII.md) · [Dodatkowe wiersze DNR](LAMBDA_XIVb.md) · [Sprawdzenia](check_lambda_XIV.py)

**Wynik w skrócie.** Wybieramy pierwszy punkt podczas przejścia od $v=1$ w stronę zera, w którym odpowiednio unormowany pierwszy moment różnicy dwóch miar znika, a ich masa różni się od $1/2$ o wielkość między $1/k$ a $2/k$. W razie braku takiego punktu liczymy tę samą krzywiznę przy $v=1$. Dla otrzymanego ciągu $J_k$ wystarczyłoby wykazać

$$
 \boxed{\liminf_{k\to\infty}|J_{k+1}-J_k|=0.}
 \tag{1}
$$

W §9 wystarcza już istnienie dowolnie długich odcinków, na których $v_{k+1}\le v_k$. W obecnym rachunku bez obu twierdzeń tensorowych lewa strona leży między 0 a $3\cdot10^{-51}$. Wyznaczamy ją dokładnie w funkcji ewentualnego pierwszego kontaktu. Dowodzimy też, że $J_k$ jest dodatnie dla wszystkich dostatecznie dużych $k$ nawet w analizie wariantu z hipotetyczną parą. Zatem sama dodatniość nowego testu nie zamyka dowodu. **Równość w (1) jest otwarta.**

W [Tempie, §§8–9](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/4f68b1455c1f2d4760cdc8c66b77a19b42a832c0/papers/deficit-asymptotics/Tempo.tex#L340-L467) reguluje się osobno amplitudę i fazę wkładów sprzężonych. Tutaj wyprowadzamy taki mechanizm bezpośrednio dla formy arytmetycznej. Nie potrzebujemy twierdzenia o asymptotyce $m(r)$ ani założeń konturowych Tempa. Z noty projektu o teście faz Eulera i Tody zachowujemy zasadę badania rzeczywistej formy na dwóch kolejnych kierunkach.

## 1. Definicje z samych liczb pierwszych

Niech $k\ge3$ będzie całkowite, $v\in[k^{-1/3},1]$, $a=1/v$ i $g_l(x)=e^{-x}x^{l-1}/(l-1)!$. Dla $l=k,k+1,k+2$ używamy sumy

$$
 U_l(v)=(1-v/2)^{-l}-
 a\sum_{\log p\le16k}\frac{\log p}{\sqrt p}\,g_l(a\log p).
 \tag{2}
$$

Sumujemy po liczbach pierwszych. W całym bloku zamrażamy odcięcie $16k$ w zmiennej $\log p$, także podczas różniczkowania. Przy przejściu od bloku $k$ do bloku $k+1$ odcięcie zmieniamy. W XIII obcinano przy $a\log p\le16k$, co przy zmiennym $v$ daje skoki. Obie wersje mają wykładniczo mały błąd względem tej samej sumy nieskończonej, jak sprawdzamy w §3.

Oznaczmy $\Delta U_l=U_{l+1}-U_l$, $f=U_k-1/2$. Bezpośrednie różniczkowanie daje

$$
 vU_l'=l\Delta U_l,\qquad v^2U_k''=k(k+1)\Delta^2U_k.
 \tag{3}
$$

Kongruencja przez $\left(\begin{smallmatrix}1&0\\-\sqrt{k}&\sqrt{k}\end{smallmatrix}\right)$ na macierzy z XIII (2) daje

$$
 C_k(v)=\begin{pmatrix}
 U_k&\sqrt{k}\Delta U_k\\
 \sqrt{k}\Delta U_k&U_{k+2}+k\Delta^2U_k
 \end{pmatrix},\qquad \det C_k=k T_k(U).
 \tag{4}
$$

Jawnie, dla $z(x)=(1,(ax-k)/\sqrt{k})^{\mathsf T}$ mamy

$$
 C_k=a\int_0^\infty g_k(ax)e^{x/2}z(x)z(x)^{\mathsf T}\,dx
 -a\sum_{\log p\le16k}\frac{\log p}{\sqrt p}\,g_k(a\log p)z(\log p)z(\log p)^{\mathsf T}.
 \tag{5}
$$

Zatem $\Delta U_k=0$ oznacza dokładną równość pierwszych momentów względem środka $ax=k$. W takim punkcie $C_k$ jest diagonalna i

$$
 \det C_k=U_k(U_k+(k+1)\Delta^2 U_k)
 = U_k\left(U_k+\frac{v^2}{k}U_k''\right).
 \tag{6}
$$

Skalę i test można zdefiniować bez znajomości zer. Przyjmujemy

$$
 \begin{aligned}
 E_k&=\{v\in[k^{-1/3},1]:\,\Delta U_k(v)=0,\quad 1\le kf(v)\le2\},\\
 v_k&=\max E_k\quad\text{gdy } E_k\ne\varnothing,\qquad
 v_k=1\quad\text{w przeciwnym razie},\\
 J_k&=\det C_k(v_k).
 \end{aligned}
 \tag{7}
$$

Maksimum istnieje dla niepustego zbioru przez ciągłość. To test matematyczny z ciągłym poszukiwaniem punktu. Nie przedstawiamy efektywnego algorytmu rozstrzygania dokładnej równości na liczbach zmiennoprzecinkowych. Nie wolno też podstawiać $J_k$ w miejsce średniej $S_k$ z XIII bez nowego dowodu.

## 2. Twierdzenie o oscylacji

Piszemy $y_\rho=\rho-1/2=\delta+i\gamma$ dla nietrywialnych zer. Jeżeli wszystkie $\delta=0$, to $E_k$ jest puste od pewnego miejsca i $J_k\to1/4$.

W przeciwnym przypadku wybieramy największy dodatni punkt kontaktu

$$
 V=\max_{\delta>0}\frac{2\delta}{\delta^2+\gamma^2}.
$$

Wśród zer osiągających $V$ wybieramy najmniejszą dodatnią $\delta$, a z pary jej przedstawiciela z $\gamma>0$. Oznaczamy jego krotność przez $m$. Przy tej konwencji określamy

$$
 r_*=\delta/\gamma,\quad \theta=2\arctan r_*,\quad
 d=\delta V=\frac{2r_*^2}{1+r_*^2}.
$$

Litera $r_*$ jest stosunkiem dwóch współrzędnych, nie rzędem DNR. Maksimum $V$ może pochodzić od innego zera niż największy stosunek w XIII. Wówczas dla wszystkich dużych $k$ zbiór $E_k$ jest niepusty oraz

$$
 v_k=V+\frac{\log k+O(1)}{\delta k},\qquad
 \frac{-\Delta^2U_k(v_k)}{2 f(v_k)}\longrightarrow d.
 \tag{8}
$$

Ponadto

$$
 \begin{aligned}
 \limsup J_k&=\tfrac14-d, &
 \liminf J_k&=\tfrac14-de^{2\pi r_*},\\
 \boxed{\displaystyle\liminf |J_{k+1}-J_k|}
 &=\boxed{\displaystyle d\left(e^{r_*\theta}-1\right)>0.}
 \end{aligned}
 \tag{9}
$$

Tak więc (1), zbieżność $J_k$ i RH są równoważne. Przejście od RH do wszystkich $D(n,r)>0$ jest w [VI §1](LAMBDA_VI.md). Przez [VIII](LAMBDA_VIII.md) otrzymalibyśmy także zanik granicy Lambda. Poniżej dowód obu kierunków (1).

## 3. Dokładne oddzielenie potęg parzystych

Wprowadzamy

$$
 \lambda_\rho=(1-v y_\rho)^{-1},\qquad
 \nu_\rho=(1+v(1-\rho)/2)^{-1}.
$$

Jednostajnie dla trzech indeksów z (2) mamy

$$
 U_l=\frac12+\sum_\rho\lambda_\rho^l
       -\frac12\sum_\rho\nu_\rho^l
       +G_l^{(1)}-\frac12 G_l^{(2)}+O_l^{\rm odd}+R_l ,
 \tag{10}
$$

gdzie

$$
 \begin{aligned}
 G_l^{(1)}&=\sum_{h\ge1}(1+v(1/2+2h))^{-l},\\
 G_l^{(2)}&=\sum_{h\ge1}(1+v(1/2+h))^{-l},\\
 O_l^{\rm odd}&=a\sum_{p,\ j\ge3\ {\rm nieparzyste}}
   \frac{\log p}{p^{j/2}}g_l(aj\log p),\\
 R_l&=a\sum_{\log p>16k}\frac{\log p}{\sqrt p}g_l(a\log p).
 \end{aligned}
$$

W XIII (8) wszystkie potęgi pochodzą z $-a\zeta'(s)/\zeta(s)$ przy $s=1/2+a(1-z)$. Część parzysta to dokładnie $-a\zeta'(2s)/\zeta(2s)$, bez dodatkowego mnożnika 2. Przy wydobywaniu współczynnika $z^{l-1}$ biegun w $2s=1$ daje $1/2$, zera dają $-\frac12\sum\nu_\rho^l$, a część gamma daje $-\frac12 G_l^{(2)}$. Czynnik $1/2$ wynika z nachylenia $-2a$ w $2s$. Pozostałe nieparzyste potęgi od trzeciej oraz odrzucony ogon pierwszych wracają ze znakiem dodatnim. To dowodzi (10).

**Błędy.** Z $\sum\gamma^{-2}<10$ i $|\gamma|^2>3/4$ z XIII §§3,8 otrzymujemy

$$
 \sum|\nu_\rho|^2\le40 a^2,\qquad |\nu_\rho|^{-2}\ge1+3v^2/16 .
$$

Dla $j\ge3$ wydzielamy $p^{-2j/5}$, a pozostałe $p^{-j/10}$ włączamy do $g_l$. Ponieważ $\sup g_l\le1$,

$$
 0\le O_l^{\rm odd}\le 130a(1+v/10)^{1-l}.
$$

Istotnie $\sum_{p,j\ge3}(\log p)p^{-2j/5}\le5\sum_{n\ge2}(\log n)n^{-6/5}\le130$ po wydzieleniu $n=2$ i porównaniu z całką. Sumy $G_l^{(i)}$ ogranicza pierwszy wyraz i całka, np. przez $2(1+a)e^{-kv/2}$ dla dużych $k$.

W $R_l$ można wydzielić $p^{-5/4}$, ponieważ $x=a\log p>16k$ i $g_l(x)p^{3/4}\le e^{-x/4}x^{l-1}/(l-1)!$. Prawa strona jest malejąca dla $x\ge16k$ i w $16k$ jest najwyżej $e^{-k/6}$ dla $k\ge 1000$ przez $(k-1)!\ge k^k e^{-k}/k$ i $\log16<2.78$. Tak samo dla odcięcia z XIII. Stąd $R_l\le17a e^{-k/6}$ w obu wersjach.

Otrzymujemy zatem dla pewnego $c>0$ jednostajnie

$$
 U_l=\frac12+\sum_\rho\lambda_\rho^l+O(k^{2/3}e^{-c k^{1/3}}).
 \tag{11}
$$

Na każdym stałym przedziale oddalonym od zera reszta jest $O(e^{-c'k})$. To pozwala widzieć zmiany masy rzędu $1/k$ i znacznie mniejsze. Przy RH część z $\lambda_\rho$ ma również taki zanik jak błąd w (11), przez $|\lambda_\rho|^{-2}=1+\gamma^2v^2$. Wynika stąd pierwszy przypadek §2.

**Związek z blokiem Deficytu I.** Z XIII (5) i (14) wynika też $U_l=\widehat d_l-1/2+O(k^{2/3}e^{-c k^{1/3}})$. Dowód obcięcia w XIII §5 wymagał tylko $1\le a\le k^{1/3}$. Zachowuje więc ważność na ciągłym przedziale. Dokładną stacjonarność w (7) definiujemy dla (2), a nie przez zaokrąglenie wpisów bloku.

## 4. Pierwszy kontakt i remis modułów

Załóżmy, że istnieje zero z $\delta>0$. Ponieważ $2\delta/|y_\rho|^2$ dąży do zera przy rosnącej wysokości, maksimum $V>0$ jest osiągnięte przez skończenie wiele par. Mamy $V<1$ z $|y_\rho|>1$ oraz $2\delta<1$. Równość

$$
 |\lambda_\rho(v)|^{-2}=1+|y_\rho|^2 v\left(v-\frac{2\delta}{|y_\rho|^2}\right)
$$

pokazuje, że dla $v>V$ wszystkie moduły są mniejsze od jedności. W otoczeniu $V$ wszystkie poza parami kontaktowymi mają wspólne ograniczenie $<1$, gdyż wysokie zera dają moduły dążące jednostajnie do zera. Wśród par kontaktowych najmniejsza dodatnia $\delta$ wyznacza jedną parę, ponieważ $\gamma^2=2\delta/V-\delta^2$. Identyczne punkty liczymy przez krotność.

Dla wybranej pary mamy dokładnie

$$
 \lambda(V)=1-V\bar y=e^{i\theta},\qquad
 (\log\lambda)'(V)=y\lambda(V)=-\delta+i\gamma,\qquad
 w=\lambda(V)-1=V(-\delta+i\gamma).
$$

Stąd $\Re w=-d$ oraz $|w|^2=2d$. Ustawiamy **amplitudę** przez

$$
 v=V+\frac{\log k+x}{\delta k}
$$

z $x$ w dowolnym ustalonym przedziale ograniczonym. Wówczas jednostajnie

$$
 k\lambda(v)^k=e^{-x}e^{i\psi_k(x)}(1+O((\log k)^2/k)),\qquad
 \psi_k(x)=k\theta+r_*^{-1}(\log k+x).
 \tag{12}
$$

Każda inna para kontaktowa o $\delta'>\delta$ kosztuje po pomnożeniu przez $k$ co najwyżej $O(k^{1-\delta'/\delta})=o(1)$. Jest to powód wyboru najmniejszej $\delta$ przy remisie. Dla $s=0,1,2$ z (11) dostajemy, przy $\Delta^0 f=f$ i wyższych różnicach po indeksie $l$,

$$
 k\Delta^s f=2m e^{-x}\Re(e^{i\psi_k(x)}w^s)+o(1).
 \tag{13}
$$

Różnice dotyczą tego samego $v$ i tego samego odcięcia w całym bloku.

## 5. Strojenie fazy i wybór największego rozwiązania

Niech $\psi_0=-\arctan r_*$. W równaniu dla $s=1$ w (13) człon główny znika przy $\psi_k(x)=\psi_0\bmod\pi$. Dodatnią masę dają tylko rozwiązania $\psi_0\bmod 2\pi$. Wprowadźmy

$$
 A=2m\cos\psi_0>0,\quad b=\log A,\quad P=2\pi r_* .
$$

**Mały krok bez danych o zerach.** Już całka parzystej dodatniej theta z VI §1 daje $|\gamma|>6$. Istotnie $\xi''$ jest niemalejąca na $[1/2,1]$, przez rozwinięcie w parzyste potęgi wokół $1/2$ o dodatnich współczynnikach. Z wypukłości $\xi''$ na $[0,2]$ (lub z tego samego rozwinięcia wokół 1 dla parzystych pochodnych) mamy
$\xi''(1)\le \xi(2)+\xi(0)-2\xi(1)=\pi/6-1/2<1/40$.
Stąd $\xi(1/2)>1/2-1/320$ przez całkowanie dwukrotne od $1/2$. Dla $\sigma\in[0,1]$ nierówność $\cos t\ge1-t^2/2$ pod całką theta daje $\Re\xi(\sigma+i\gamma)\ge \xi(\sigma)-\gamma^2\xi''(\sigma)/2>0$ dla $|\gamma|\le6$. Zatem $r_*<1/12$, $P<\pi/6<\log2$. Dowód kryterium nie wymaga tu weryfikacji Platta i Trudgiana.

Rzeczywiste punkty $x$ spełniające $\psi_k(x)=\psi_0\bmod 2\pi$ tworzą siatkę o kroku $P$. W takim punkcie wyraz główny $kf$ jest równy $A e^{-x}$.

Ustalamy $\varepsilon>0$ tak małe, by $P+2\varepsilon<\log2$. W $[b-P-\varepsilon,b-\varepsilon]$ jest co najmniej jeden punkt tej siatki. Po jego dwóch stronach wyraz główny $k\Delta U_k$ ma przeciwne znaki, z niezerowym nachyleniem co do fazy, gdyż $w\ne0$. Jednostajne $o(1)$ w (13) i ciągłość dają dokładne zero w odległości $o(1)$ od wybranego punktu. Formalnie można wziąć otoczenie o promieniu pierwiastka z jednostajnego błędu powiększonego o $1/k$. W tym zerze $1<kf<2$. Zatem $E_k$ jest niepuste dla każdego dostatecznie dużego $k$.

**Dlaczego wystarczy pierwszy punkt.** Nie ma rozwiązań dalej w prawo niż $x=C$ dla pewnej stałej $C$. Wystarczy wybrać $C>b+1$ tak duże, by $2m e^{-C}<1/2$. W tym miejscu suma modułów po pomnożeniu przez $k$ jest mniejsza od 1 dla dużego $k$ przez §4. Dla wszystkich większych $v$ moduł każdego $\lambda_\rho$ maleje, a błąd (11) jest jednostajnie pomijalny. Warunek $kf\ge1$ przestaje być możliwy. Otrzymujemy (8) dla położenia $v_k$.

Niech $q_k=k f(v_k)$ i $x_k=\delta k(v_k-V)-\log k$. Z (13) oraz $\Delta U_k(v_k)=0$ wynika
$\psi_k(x_k)=\psi_0+o(1)\bmod 2\pi$, ponieważ $q_k\ge1$ odrzuca gałąź ujemną. W szczególności $q_k=A e^{-x_k}+o(1)$. Maksymalność $v_k$ i poprzednia konstrukcja, dla dowolnie małego ustalonego $\varepsilon$, dają

$$
 1\le q_k\le e^P+o(1),\qquad
 \log q_k\equiv b+\log k+r_*(k\theta-\psi_0)+o(1)\pmod P .
 \tag{14}
$$

W drugiej różnicy można teraz użyć $w^2=2\Re(w)w-|w|^2$. Wyraz z $w$ znika dzięki pierwszej różnicy. Dokładniej

$$
 k\Delta^2 U_k(v_k)=-2d q_k+o(1),\qquad
 J_k=\tfrac14-d q_k+o(1).
 \tag{15}
$$

Daje to drugą granicę w (8). Ponieważ $\Delta^2U_k<0$ od pewnego miejsca, (3) pokazuje, że wybrane punkty są ścisłymi maksimami lokalnymi $U_k$.

## 6. Dwa kolejne indeksy

Ciąg $b+\log k+r_*(k\theta-\psi_0)$ jest gęsty na okręgu długości $P$, również po odrzuceniu dowolnego początku. Jeśli $\theta/(2\pi)$ jest wymierne, bierzemy wielokrotności mianownika. Wtedy pozostaje logarytm rosnący bez ograniczenia z krokiem dążącym do zera. W przypadku niewymiernym dla dowolnej dokładności istnieje skończony blok wielokrotności $r_*\theta$ gęsty z tą dokładnością na okręgu. Wynika to np. z zasady szufladkowej, wybierając wielokrotność o małej niezerowej odległości od zera i powtarzając ją do pełnego obrotu. Przesunięcie bloku zachowuje własność, a zmiana logarytmu w bloku o ustalonej długości znika na ogonie.

Z (14) wynika więc, że zbiór granic częściowych $\log q_k$ to cały $[0,P]$. Wnętrze wynika z jednoznaczności reprezentanta, końce przez domknięcie. Co więcej,

$$
 \log q_{k+1}-\log q_k\equiv r_*\theta+o(1)\pmod P .
$$

Oznaczmy $h=r_*\theta$. Mamy $0<h<P/2$. Każda granica częściowa pary logarytmów ma różnicę $h$ albo $h-P$. Po eksponentacji w pierwszym przypadku moduł różnicy jest co najmniej $e^h-1$, w drugim co najmniej $e^{P-h}-1$. Dolna granica $e^h-1$ jest osiągana w granicy wzdłuż podciągu z $\log q_k\to0$, bo wtedy $\log q_{k+1}\to h$. Z (15) wynikają wszystkie równości (9).

## 7. Ograniczenia bez porównania tensorowego

Z [XIV b](LAMBDA_XIVb.md) i weryfikacji Platta i Trudgiana dostajemy $r_*<0.98436/(2H)$ dla $H=3\,000\,175\,332\,800$. W szczególności $d\le2r_*^2$, $r_*\theta\le2r_*^2$ i $P=2\pi r_*$. Podstawienie w (9) daje w obu przypadkach

$$
 \begin{aligned}
 \tfrac14-5.383\cdot10^{-26}&\le\liminf J_k\le\limsup J_k\le\tfrac14,\\
 0&\le\limsup J_k-\liminf J_k<5.55\cdot10^{-38},\\
 0&\le\liminf |J_{k+1}-J_k|<3\cdot10^{-51}.
 \end{aligned}
 \tag{16}
$$

To inny ciąg niż $S_k$ z XIII. Tam jedna para daje wzrost wykładniczy modułu ujemnej części. Tutaj obserwujemy pierwsze wyrównanie momentów jeszcze przed możliwą utratą znaku. Przy tej normalizacji rzeczywista przeszkoda to wykluczenie stałej, choćby dowolnie małej, różnicy między sąsiednimi krzywiznami. Małość górnej granicy nie daje równości (1).

**Prostszy wystarczający warunek.** W punkcie (7) przy niepustym $E_k$ wystarczy pokazać, choćby na jednym nieograniczonym ciągu indeksów, że
$U_{k+2}(v_k)\ge U_k(v_k)-o(1/k)$.
Wtedy (15) przy $q_k\ge1$ wyklucza $d>0$. Ogólnie można przyjąć warunek „$E_k$ jest pusty albo zachodzi ta nierówność” na tym podciągu. Nie uzyskaliśmy takiego porównania z samych znaków Deficytu I.

## 8. Zakres jawny także między punktami siatki

Niech $V_0=0.98436/H^2$. Bez przyjmowania RH dla wszystkich całkowitych $k\ge10^{12}$ oraz

$$
 \max(k^{-1/3},V_0)\le v\le1
$$

mamy $|U_l-1/2|<k^{-3}$ dla trzech indeksów, także ze starszym odcięciem XIII. W szczególności dla

$$
 10^{12}\le k\le\left\lfloor(H^2/0.98436)^3\right\rfloor
$$

cała badana ciągła skala spełnia $\det C_k>0.24$, zbiór $E_k$ jest pusty, a pełna stara średnia spełnia $S_k(u)>0.24$.

**Dowód.** Dla $v\ge V_0$ zachodzi $|\lambda_\rho|^{-2}\ge1+v^2/8$. Dla $\delta\le0$ to natychmiastowe. Dla $H<|\gamma|\le Y=3\,050\,000\,000\,000$ i $0<\delta\le b_0/2$, $b_0=0.98436$, mamy
$\gamma^2+\delta^2-2\delta/v\ge H^2(1-2\delta/b_0)+\delta^2\ge b_0^2/4>1/8$,
bo prawa funkcja jest malejąca na rozważanym przedziale. Powyżej $Y$ wystarcza $Y^2-H^2/b_0>1$. Korzystamy tu z dwóch zakresów dowodu [XIV b](LAMBDA_XIVb.md), a nie tylko z globalnej granicy stosunku.

Piszemy $X=k^{1/3}\ge10^4$. Obie sumy po zerach w (10) razem w module są ograniczone przez
$30X^2\exp(-X/64)<k^{-4}$,
przez oszacowania sum kwadratów, $\log(1+t)\ge t/2$ dla $0\le t\le1$ i $k-2\ge k/2$. Nierówność skalarna wynika z $X/64>\log30+14\log X$ w $10^4$ i porównania pochodnych. Pozostałe wyrazy z §3 łącznie kosztują mniej niż $200X\exp(-X^2/40)<k^{-4}$. W (4) oba wpisy diagonalne różnią się więc od $1/2$ o mniej niż $6/k^2$, a pozadiagonalny o mniej niż $2k^{-5/2}$. To wystarcza do podanej nierówności i wykluczenia $kf\ge1$. Powyżej tej skończonej granicy pozostaje do kontroli tylko $k^{-1/3}\le v<V_0$.

## 9. Test samych przesunięć i związek z kątem DNR

Istnieje wersja wniosku, która nie wymaga liczenia wyznacznika w punkcie (7). Definiujemy zdarzenie przez $v_{k+1}>v_k$. Przy RH od pewnego miejsca $v_k=1$, więc zdarzeń jest skończenie wiele. W przypadku hipotetycznego kontaktu oznaczmy ich liczbę dla $A\le k<B$ przez $N(A,B)$. Dla dostatecznie dużego $A$ oraz wszystkich całkowitych $B>A$ mamy

$$
 \boxed{N(A,B)=\frac{\theta}{2\pi}(B-A)+\frac{\log(B/A)}{P}
                  -\frac{\log(q_B/q_A)}{P}+o(1).}
 \tag{17}
$$

Błąd dąży do zera jednostajnie w $B>A$ dla ustalonej hipotetycznej konfiguracji zer. Stąd gęstość naturalna przesunięć w górę wynosi $\theta/(2\pi)$. Kąt $\theta=2\arctan(\delta/\gamma)$ jest dokładnie modułem argumentu litery $1/(4(\gamma-i\delta)^2)$ z [XIII c §7](LAMBDA_XIIIc.md) odpowiadającej wybranej parze. Nie zakładamy, że ta para ma największy kąt spośród wszystkich zer.

**Dowód.** Rozwijamy kongruencję (14) do równości
$\log q_k=b+\log k+k h-r_*\psi_0-P m_k+\epsilon_k$,
gdzie $m_k$ jest całkowite i $\epsilon_k\to0$. Z ograniczenia $\log q_k\in[0,P+o(1)]$ i $0<h<P/2$ wynika $m_{k+1}-m_k\in\{0,1\}$ dla dużych $k$. Przy różnicy zero mamy $\log(q_{k+1}/q_k)=h+o(1)>0$, przy różnicy jeden otrzymujemy $h-P+o(1)<0$. Ponieważ $x_k=b-\log q_k+o(1)$,

$$
 \delta k(v_{k+1}-v_k)=-\log(q_{k+1}/q_k)+o(1).
$$

Stąd na ogonie zdarzenia są dokładnie przyrostami $m_k$ o 1. Również $J_{k+1}-J_k$ ma wtedy znak dodatni z (15). Sumujemy różnice liczb całkowitych. W (17) koszt błędów to $(\epsilon_B-\epsilon_A)/P$, więc nie mnoży się przez długość przedziału. To wyjaśnia znaczenie strojenia przy przechodzeniu o jeden rząd.

**Konsekwencja bezwarunkowa.** Z XIV b

$$
 \frac{\theta}{2\pi}<\frac{0.98436}{2\pi H}<5.222\cdot10^{-14}.
$$

W dowolnym bloku $19\,150\,166\,168\,893$ kolejnych porównań dostatecznie daleko na ogonie jest co najwyżej jedno przesunięcie w górę. Istotnie dla tej ustalonej długości $L$ mamy $L\theta/(2\pi)<1$, a dwa ostatnie składniki przed błędem w (17) dają razem co najwyżej $1+o(1)$. Zatem $N(A,A+L)<2$ od pewnego miejsca. Próg początkowy nie jest jawny.

**Czego jeszcze potrzeba.** Jeżeli istnieje choć jedna para poza prostą, to dla dowolnej ustalonej długości $L>2\pi/\theta$ z (17) mamy $N(A,A+L)>0$ od pewnego miejsca. W szczególności równoważne RH jest istnienie dowolnie długich bloków kolejnych porównań bez przesunięcia w górę, czyli z $v_{k+1}\le v_k$. Ograniczenie na jedną stałą długość tego nie gwarantuje. Nie wykazaliśmy jeszcze istnienia takich bloków o długościach nieograniczonych dla właściwego szeregu po liczbach pierwszych.

## 10. Wariant skończony bez szukania dokładnego zera

Kryterium z §9 można oprzeć na skończonych porównaniach liczb wymiernych dla każdego $k$. Pozwala to też zastąpić dane po liczbach pierwszych blokiem brzegowym z Deficytu I.

1. Bierzemy punkty $v=j/k^2$ z $1\le j\le k^2$ i $j^3\ge k^5$.
2. Dla $l=k,k+1,k+2$ obliczamy wymierne przybliżenia $\widetilde U_l$ z błędem bezwzględnym co najwyżej $k^{-4}$. Możemy liczyć (2) z odcięciem $p\le 2^{24k}$ zamiast $\log p\le16k$ albo przybliżać $\widehat d_l-1/2$ z XIII §5. Tolerancja dotyczy odpowiedniego wybranego wyrażenia. Przy pierwszej wersji odcięcie jest co najmniej tak wysokie jak w (2), a przy drugiej przeniesienie błędu zapewniają (11) i XIII (14). Zatem w obu wersjach różnica względem (2) wynosi co najwyżej $2k^{-4}$ dla dużych $k$. Wersję pierwszą można obliczać przez arytmetykę przedziałową z rosnącą precyzją aż do osiągnięcia zadanej szerokości. Czas obliczeń nie jest tu ograniczony praktycznym wielomianem.
3. Zostawiamy punkty spełniające $1\le k(\widetilde U_k-1/2)\le2$ oraz $k^3(\widetilde U_{k+1}-\widetilde U_k)^2\le1$. Wybieramy największy z nich lub 1 przy braku takich punktów. Oznaczamy wynik przez $\widetilde v_k$. W wersji z samymi przesunięciami trzeci moment można pominąć.

**Uzasadnienie.** Przy RH oba warianty od pewnego miejsca odrzucają całą siatkę. Przy hipotetycznym kontakcie bierzemy dokładny punkt z wnętrza przedziału masy z dowodu §5 i zaokrąglamy go do najbliższego węzła. W tym otoczeniu z (13) mamy $\Delta U_k,\Delta^2U_k=O(1/k)$. Z (3) i $v\to V>0$ wynika $U_k'=O(1)$ oraz $(\Delta U_k)'=O(1)$, jednostajnie w tym otoczeniu, gdyż $v(\Delta U_k)'=(k+1)\Delta^2U_k+\Delta U_k$. Koszt zaokrąglenia w obu wielkościach po pomnożeniu przez $k$ wynosi $O(1/k)$, mniej niż tolerancja $k^{-1/2}$ dla pierwszej różnicy. Mamy więc kandydata z takim samym ograniczeniem dolnym na $x_k$ jak uprzednio, z błędem $o(1)$. Wykluczenie $x>C$ działa z zapasem. Dla wybranego węzła $k\Delta U_k=o(1)$, a to wystarcza do (14) i (15), gdyż w (4) koszt $k(\Delta U_k)^2$ znika. Wnioski (8), (9), (17) i kryterium dowolnie długich bloków działają zatem również dla tej reguły, z $q_k$ i $J_k$ liczonymi w wybranych węzłach. Nie wymaga to, żeby obie wersje wybierały identyczne węzły.

W szczególności do domknięcia wystarczy wykazać dowolnie długie bloki nierówności całkowitoliczbowych $k^2 j_{k+1}\le(k+1)^2 j_k$, gdzie $j_k=k^2\widetilde v_k$. To wciąż warunek równoważny, a nie dowód jego spełnienia.
