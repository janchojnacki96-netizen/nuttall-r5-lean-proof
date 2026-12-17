# Alfa XXII · błąd testu przy zerze z dokładnością do stałej

16 grudnia 2026 · [G07](STATUS.md) · [H2 i H3](ALFA_XXI.md) · [Testy](check_alfa_xix_xxii.py)

**Wynik XXII.1 do audytu.** Dla tej samej pełnej theta i tego samego ustalonego $k=3/2,5/2,\ldots$ co w XXI piszemy $M_r=m_f(r)$,

$$
b_r=\max\big(\{0\}\cup\{m+1:\exists\,p\le r,\ \exists\,a>0,\
 T_{p,m}(t)<0\text{ dla wszystkich }0<t<a\}\big),\qquad g(r)=M_r-b_r .
$$

Jest to koszt zastąpienia pełnego testu sprawdzeniem dowolnie blisko zera po prawej. Dopuszczamy, że sama wartość w zerze znika. Mamy $0\le b_r\le M_r$ przez XXI §1 i dziedziczenie $SR_r$. Wszystkie poniższe wnioski zależą od dowodów XVIII–XXI. Kontrolujemy rozkład jednej zmiennej z XVII, bez korzystania z dwuwymiarowego twierdzenia o rozkładzie faz.

Niech $e_N=e(q_0(N))$, $Y=\pi/\log4$ i $F_Y(x)=\min(1,\max(0,x/(2Y)))$. Wtedy

$$
\sup_{x\in\mathbb R}
\left|\frac1N\#\{N\le r<2N:e_N g(r)\le x\}-F_Y(x)\right|
 = O_k(e_N). \tag{22.1}
$$

W szczególności

$$
\begin{aligned}
\frac1N\sum_{N\le r<2N}g(r)&=\frac{Y}{e_N}+O_k(1),\\
\max_{N\le r<2N}g(r)&=\frac{2Y}{e_N}+O_k(1),\\
\frac1R\sum_{1\le r\le R}g(r)&= kY(\log R-\log\log R)+O_k(1).
\end{aligned} \tag{22.2}
$$

Zatem $g(r)/(k\log r)$ ma graniczny rozkład jednostajny na $[0,2Y]$ w sensie częstości naturalnej, a $\limsup g(r)/\log r=2kY$. Formuły (22.1)–(22.2) dają również ilościową resztę. Dla $k=3/2$ współczynniki $kY,2kY$ wynoszą około $3.39927$ i $6.79854$. Nie znamy stałych w $O_k(1)$ ani progu stosowalności.

## 1. Każde przejście fazy ma świadka brzegowego

Odtwarzamy argument z XVII (cross.tex) z dokładnym znakiem tożsamości i wspólnym czasem. Niech $s(r)=\Theta_0(r)/(2\pi)$ z XVIII §1. Dla dużego rzeczywistego $c$ z $s(c)\in\mathbb Z+1/2$ istnieją całkowite $p,m$ z

$$
|p-c|\le2,\qquad |m-X(c)|\le2,\qquad |m-X(p)|\le2,
\qquad T_{p,m}(t)<0 \quad (0<t<a) \tag{22.3}
$$

dla pewnego $a>0$. Kluczowe jest pokrycie przypadku, gdy pierwszy model w zerze daje cztery zera.

Przy $p=c+O(1)$, $n=X(c)+O(1)$ mamy dla $T_{p,n}$ współrzędne

$$
d=n-X(c)-2(p-c),\qquad v=X(c)-n .
$$

Dla $y=e_c w$ i ograniczonego $w\ge0$ znak po dodatnim normowaniu wyznacza

$$
d^2+(v-2w)^2-1+O(e_c). \tag{22.4}
$$

Istotnie $X'=2+O(e)$ i $\Theta_0'=-2Be+O(e^2)$ z H1. W (21.5) stosujemy rząd odniesienia $p$ i poziom $n$. Na pierwszej współrzędnej mamy $d+O(e_c)$. Na drugiej w zerze dostajemy $-2(p-c)-d+O(e_c)=v+O(e_c)$, a ruch fazy kosztuje $-2w+O(e_c)$. Przy zmianie poziomu o stałą trzymamy ten sam fizyczny $t$ i używamy osłony zmiany $y$ z XXI §5. Zmiana $e_p/e_c$ na 1 kosztuje $O(e_c/c)$ na ograniczonym zakresie przesunięć.

Dostępne $(d,v)$ są przesunięciem kraty o prostopadłych generatorach $(1,-1),(1,1)$. Promień pokrycia wynosi 1. Gdy najbliższy punkt ma odległość $\le1-\delta$ dla stałego $\delta>0$, (22.4) daje ujemny znak w zerze i po prawej. Granice w (22.3) wynikają z $p-c=-(d+v)/2$, $n-X(c)=-v$, $n-X(p)=d+O(e_c)$.

Gdyby (22.3) zawodziło na ciągu, odległość musiałaby więc dążyć do 1. Po przejściu do granicy w kwadracie podstawowym zero jest środkiem kwadratu czterech najbliższych węzłów. Wybieramy $(p,n)$ o współrzędnych $(0,-1)+o(1)$ i stosujemy tabelę, w której wpis oznacza $T_{\text{kolumna},\text{wiersz}}$.

| Poziom | $p-2$ | $p-1$ | $p$ | $p+1$ |
|---|---|---|---|---|
| $n-2$ | $E_0$ | $D$ | | |
| $n-1$ | $E$ | $F$ | $C$ | |
| $n$ | | $Y_0$ | $A$ | $P$ |
| $n+1$ | | | $Z$ | $U$ |

Na wspólnym odcinku $0\le w\le1/2$ cztery wpisy $E_0,E,Y_0,P$ mają w granicy $|d|\ge2$. Dla $Z,U$ jest $|d|=1,v=-2$. Te sześć funkcji jest ściśle dodatnich na odcinku. W jego prawym końcu $D$ ma $d=0+o(1)$, $v-2w=0+o(1)$, czyli jest ściśle ujemny.

Tam, gdzie mianownik nie znika, mamy

$$
\left(\frac{T_{i,l}}{T_{i,l+1}}\right)'
=\frac{T_{i-1,l}T_{i+1,l+1}}{T_{i,l+1}^2}. \tag{22.5}
$$

Dla sprawdzenia znaku niech $W$ oznacza wrońskian z kolumnami funkcji i wierszami kolejnych pochodnych. W tożsamości Desnanota i Jacobiego
$W(H,F)W(H,G)'-W(H,F)'W(H,G)=W(H)W(H,F,G)$
bierzemy $H=(g_l,\ldots,g_l^{(i-2)})$, $F=g_{l+1}$, $G=g_l^{(i-1)}$. Ponieważ $F'=-g_l$, przeniesienie $F$ na początek i zmiana znaków dają $W(H,F)=W_i(g_{l+1})$, $W(H,F,G)=-W_{i+1}(g_{l+1})$, gdzie $W_j(h)$ ma kolumny $h,\ldots,h^{(j-1)}$. Minus znika po uwzględnieniu $(-1)^{j(j-1)/2}$ w sąsiednich rzędach. Dla $i=1$ używamy pustego $H$.

Każdy z czterech wpisów $A,F,C,D$ jest rzeczywiście analityczny przy zerze przez parzystość i $2k$ całkowite. Żaden nie znika tożsamościowo przez dodatni daleki ogon z XVIII §2 i analityczność na całej półosi. Każdy ma zatem stały niezerowy znak dostatecznie blisko zera po prawej. Gdyby wszystkie cztery były tam dodatnie, od wspólnego małego dodatniego $t_0$ stosowalibyśmy po kolei

$$
(A/Z)'=UY_0/Z^2,\quad (F/Y_0)'=AE/Y_0^2,\quad
(C/A)'=PF/A^2,\quad (D/F)'=CE_0/F^2 .
$$

Kolejne mianowniki są dodatnie na całym dalszym odcinku na podstawie poprzednich kroków. Dostajemy dodatniość $D$ w prawym końcu, sprzeczność. Jeden z czterech wpisów ma więc ujemny znak przy brzegu. Ich graniczne współrzędne to $(0,-1),(1,0),(-1,0),(0,1)$, więc spełniają (22.3) we własnych indeksach. To kończy argument także w przypadku granicznym.

## 2. Które poziomy mogą wyznaczać rzeczywisty brzeg

Z XVIII §1, $s'=-e/Y+O(e^2)$, $|e'|=O(e^2/r)$. Kolejne przejścia przez $\mathbb Z+1/2$ w otoczeniu $r$ dzieli $Y/e_r+O(1)$, bo na odległości $O(1/e_r)$ zmiana $e$ jest $O(e_r/r)$. Ostatnie przejście $c\le r-2$ daje przez (22.3) dozwolone $p\le r$. Zatem z (21.1)

$$
0\le g(r)\le 2Y/e_r+O(1). \tag{22.6}
$$

Teraz bierzemy punkt realizujący $b_r=m+1$. Dla dużych $r$ istnieje przez (22.3). Zachodzi $m\ge X(r)-2Y/e_r-O(1)$, a $m<M_p$ przez ujemny test. Stąd $p\to\infty$ i z (21.1) oraz $X'\to2$ mamy $r-p=O(1/e_r)$, $1/e_p=1/e_r+o(1)$. Ponieważ $X$ rośnie, $m\ge X(p)-(2Y+0.01)/e_p$ dla dużych $r$. H3 z XXI §5 wyklucza $m<X(p)-2$. Od góry $m\le M_p-1<X(p)+2$ dla dużych $p$. Zatem rzeczywiste maksimum w definicji $b_r$ jest osiągane przy $|m-X(p)|\le2$. Tutaj potrzebny jest zakres H3 szerszy niż stała liczba poziomów.

Z H2 przy $r=p$ i ciągłości w zerze wynika $\operatorname{dist}(s(p),\mathbb Z+1/2)=O(e_p)$. Taki $p$ dzieli od jakiegoś przejścia najwyżej stała liczba rzędów. Na bloku $[N,2N)$ odrzucamy stałe, dostatecznie duże otoczenia wszystkich przejść, również najbliższych spoza bloku. Jest to $O(N e_N)$ indeksów. Dla pozostałych $r$ ostatnie przejście $c<r$ zapewnia przez (22.3) dolną granicę $b_r\ge X(c)-O(1)$, a żadne następne nie może dostarczyć punktu maksymalizującego z $p\le r$. Z monotoniczności $X$ otrzymujemy $b_r=X(c)+O(1)$. Ponieważ $s(c)-s(r)=\{1/2-s(r)\}$, gdzie klamry oznaczają część ułamkową,

$$
g(r)=\frac{2Y}{e_r}\{1/2-s(r)\}+O(1). \tag{22.7}
$$

## 3. Jednostajna reszta bez dwuwymiarowego zliczania

Na $[N,2N]$ mamy $e_r=e_N+O(e_N^2)$ i $(-s)'=e_N/Y+O(e_N^2)$. Dla dowolnego przedziału $I\subset[0,1)$ miara przeciwobrazu $I$ w każdym pełnym okresie części ułamkowej $1/2-s$ jest $|I|Y/e_N+O(1)$ przez twierdzenie o wartości średniej. Przejście do liczby punktów całkowitych kosztuje najwyżej 2 na okres. Mamy $Ne_N/Y+O(Ne_N^2+1)$ pełnych okresów i dwa niepełne o łącznej długości $O(1/e_N)$. Po podzieleniu przez $N$ błąd wynosi $O(e_N)$ jednostajnie po $I$. W (22.7) zamiana $e_r$ na $e_N$ kosztuje $O(1)$ przed normalizacją. Pogrubienie przedziału o $O(e_N)$ i przywrócenie wyjątków dają (22.1).

Nośnik $e_N g(r)$ mieści się w $[0,2Y+O(e_N)]$ przez (22.6). Całkowanie dystrybuant daje pierwszą linię (22.2). Dla $x=2Y-C e_N$ z $C$ większym od iloczynu $2Y$ i stałej w (22.1) istnieje wynik powyżej $x$, co wraz z (22.6) daje drugą linię. Z równania na $L$ mamy
$1/e_N=k\log N-k\log\log N-k\log(\pi k)+o(1)$.
Sumując bloki od $R$ w dół przez kolejne dzielenie przez dwa, zmiana $\log N$ na $\log R$ ma ważony koszt $O(\sum_{j\ge0}(j+1)2^{-j})=O(1)$, a dla $\log\log N$ nie większy po pominięciu skończonego początku. Zaokrąglenia końców kosztują łącznie $O(\log^2 R/R)$ w średniej z (22.6). To daje trzecią linię. Ten sam podział i jednostajna zbieżność $k e_r\log r\to1$ na dużych blokach dają podany rozkład w sensie częstości naturalnej.

Oszacowanie dystrybuanty z błędem $O(e_N)$ samo nie określa stałej w częstości zdarzenia $g(r)=0$, które ma właśnie tę skalę. Do audytu dokładnych częstości i wspólnego rozkładu z położeniem minimum pozostają odrębne argumenty z XVII.
