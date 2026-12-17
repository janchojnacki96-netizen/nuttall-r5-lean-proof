# Alfa XXIX · skończone sumy i potęgi niecałkowite

16 grudnia 2026 · [G06](README.md#g06) · [Stan G07](STATUS.md) · [Zmiany znaku](ALFA_XXVII.md) · [Interpolacja](ALFA_XXVIII.md) · [Testy](check_alfa_xxvii_xxix.py)

**Twierdzenie XXIX.1 do audytu.** Niech $k>0$, $k\ne1$, $b>0$, $c\in\mathbb R$, $0<a_1<\cdots<a_J$, przy czym $J\ge1$ jest skończone. Niech $P_j$ będą niezerowymi wielomianami rzeczywistymi. Zakładamy dodatniość na $[0,\infty)$ funkcji

$$
f(t)=e^{ct^k}\sum_{j=1}^J P_j(e^{bt^k})\exp(-a_j e^{bt^k}).
$$

Wówczas dla ustalonych danych i wszystkich dostatecznie dużych całkowitych $r$

$$
m_f(r)\ge r-O_f(r/\log\log r). \tag{29.1}
$$

To wyłącznie dolna granica. Nie potrzeba jednostajnej osłony żadnego odwróconego wyznacznika. Nie zakładamy analityczności w zerze ani dodatniości wszystkich wag. Najwyższy współczynnik $P_1$ jest dodatni przez dominację pierwszej wagi przy $t\to\infty$ i dodatniość $f$. Nie wyciągamy stąd wniosku o skończoności minimów ani o wartości granicy dla całej klasy. Tam, gdzie działają mocniejsze oszacowania dwustronne, (29.1) pełni rolę niezależnej kontroli jednej strony.

## 1. Dwie różne części dowodu

Bierzemy oznaczenia XXVII z $a=a_1$, $P=P_1$, $\nu=c/b$, $L=\log(n/a_1)$, $T=(L/b)^{1/k}$, $\sqrt r\le n<r$. Teraz

$$
F(x)=f(Tx)=W(L x^k),\qquad
W(v)=e^{\nu v}D_0(e^v),\qquad
D_0(Y)=\sum_{j=1}^J P_j(Y)e^{-a_jY}.
$$

Obie funkcje $W,D_0$ są całkowite. Przy niecałkowitym $k$ zmienna $x^k$ jest brana na wskazanej gałęzi, wyjściowo dodatniej na półosi. Potrzebujemy dwóch faktów.

1. Na odcinku $I=[1/8,1/4]$ obowiązuje (28.1) dla obecnej funkcji $F$.
2. Na odcinku przy $x=1$ zachodzi (27.5) z co najmniej $n/5$ zmianami znaku.

Wtedy argument XXVII §§1–2, 4 pozostaje w mocy, bo przy zlewaniu węzłów argumenty funkcji pozostają dodatnie, a wszystkie funkcje są analityczne na otwartej półosi. W szczególności nie używamy wysokich pochodnych w samym zerze.

**Wspólne osłony.** W dowodzie XXVIII §1 zastępujemy 2 w rozcięciu rzeczywistej całki przez stałą $X_0>2$ takie, że $X_0^k>2$. Wtedy $a_1\exp(L x^k)\ge4rx$ dla $x\ge X_0$ i dużego $r$, bo $L\ge(\log r)/2-O(1)$ i pochodna logarytmiczna ilorazu przez $x$ jest dodatnia w tym zakresie. Osłony wszystkich $J^lF$ na rzeczywistej półosi pozostają prawdziwe. Na zwartych zbiorach z $\Re x^k\le1-\epsilon$ każda z ustalonej liczby wag ma moduł $\le\exp(o(r))$. Poza zerem możemy stosować osłony Cauchy'ego na jednej gałęzi. Daje to prawą stronę (28.1).

**Całkowite $k\ge2$.** W dowodzie lewej strony (28.1) zmieniają się tylko współczynniki $d_l$ w XXVIII §2. Mamy
$d_l=\sum_j (-a_j)^l R_j(l)/l!$, gdzie $R_j$ to niezerowy wielomian stopnia $\deg P_j$ z tego samego wzoru na iloczyny opadające. Największe $a_J$ dominuje wykładniczo nad wszystkimi wcześniejszymi, zatem $|d_l|\asymp a_J^l l^{\deg P_J}/l!$ dla dużych $l$. W szczególności (28.6) nadal obowiązuje. Ponieważ $L=\log(n/a_1)$, osłony zliczające wyrazy w XXVIII §4 pozostają niezmienione co do rzędu. To dowodzi punktu 1 dla wykładników całkowitych.

## 2. Niecałkowite $k$ i przejście na następną gałąź

Niech $\omega=e^{2\pi i k}\ne1$. Istnieje najmniejsza liczba całkowita $j_0\ge1$ taka, że

$$
d=(\omega^{j_0}-1)[v^{j_0}]W(v)\ne0. \tag{29.2}
$$

W przeciwnym razie mielibyśmy $W(\omega v)=W(v)$ na całej płaszczyźnie. Można dobrać dodatnie całkowite $l$ z $\Re\omega^l<0$. Istotnie dla $\vartheta=|\arg\omega|\in(0,\pi]$ wystarczy pierwszy mnożnik dający $l\vartheta>\pi/2$ i $l\vartheta<3\pi/2$ (dla $\vartheta=\pi$ bierzemy 1). Ponieważ $D_0$ jest niezerową funkcją całkowitą, ma w zerze skończony rząd zera $j_*$, być może 0. Dla $t\to+\infty$ mamy zatem $|W(\omega^l t)|\sim C\exp((\nu+j_*) t\Re\omega^l)$ z $C>0$. Tymczasem $W(t)$ zanika szybciej niż każda funkcja $\exp(-A t)$. To daje sprzeczność i dowodzi (29.2).

**Dziedzina przejścia.** Przypuśćmy jak w XXVIII §1, że istnieje ciąg z $\|B\|_I^{1/r}\to0$ przy $\max |u_j|=1$ dla $B=\sum_{j=-m}^n u_j b_j$. Współrzędna $w=\log x$ pozwala śledzić $x^k=e^{kw}$ w półpłaszczyźnie $\Re w<0$. Na jej zwartych zbiorach $\Re e^{kw}\le1-\epsilon$. Używamy przedłużenia z $x=1/4$. Funkcje $b_{-l}$ przedłużamy przez całkowanie z danymi początkowymi w tym punkcie. Dokładniej wzór Taylora do stopnia $l-1$ z resztą całkową ma wyrazy początkowe $b_{-l+j}(1/4)r^j/j!$ oraz resztę

$$
\frac{r^l}{(l-1)!}\int_{1/4}^{x}(x-z)^{l-1}F(z)\,dz .
$$

Drogi wybieramy jako obrazy odcinków w półpłaszczyźnie $w$ od $\log(1/4)$ do jej ustalonego zbioru zwartego. Są zawarte w obrazie większego zbioru zwartego i mają wspólnie ograniczoną długość. Całkę liczymy na odpowiednich gałęziach. Otrzymujemy $\exp(C_K r)$ jak w XXVIII §1. To samo zachodzi dla $b_j$ z $j\ge0$ przez lokalne dyski w zmiennej $x$ o promieniu jednostajnie dodatnim na rozważanym zbiorze. Wobec tego argument półdysku i trzech okręgów daje (28.2) na każdym zwartym podzbiorze tej półpłaszczyzny. Przez lokalny wzór Cauchy'ego również $Q(D)F=D^mB$ jest tam nadwykładniczo małe. Wciąż $D=r^{-1}d/dx$.

**Jeden obrót.** Ustalamy $\rho=1/2$ i okrąg $\gamma$ od $x=\rho$ do $x=\rho$ przeciwnie do ruchu wskazówek zegara z ciągłą zmianą argumentu od 0 do $2\pi$. Dla stałego $S\ge1$ i $S\le s\le 2S$ mamy dla dowolnego $A>0$

$$
\int_\gamma e^{-rsx} Q(D)F(x)\,dx=O_{S,A}(e^{-Ar})
$$

przez poprzedni akapit. Po całkowaniu przez części jest to

$$
Q(s)\int_\gamma e^{-rsx} F(x)\,dx+
O\left(\exp\left(r(C+\log(2S)-S\rho)+o(r)\right)\right). \tag{29.3}
$$

Oba końce leżą w dodatnim punkcie $\rho$, na różnych gałęziach. Dyski stałego promienia $<\rho/2$ dają tam $|D^jF|\le\exp(Cr+o(r))$ dla $j\le r$, z $C$ niezależnym od $S$. To wraz z potęgami $s$ i liczbą składników jak w (28.3) daje podaną resztę.

Teraz można zwinąć okrąg dla samego $F$ do dwóch brzegów dodatniego odcinka. Łuk o promieniu schodzącym do zera daje zero dla ustalonego $r$. Pierwszy odcinek biegnie do zera, ostatni z powrotem do $\rho$. Dostajemy

$$
\begin{aligned}
\int_\gamma e^{-rsx}F(x)\,dx
 &=\int_0^\rho e^{-rsx}\big(W(\omega Lx^k)-W(Lx^k)\big)\,dx\\
 &=d\,L^{j_0}\frac{\Gamma(1+kj_0)}{(rs)^{1+kj_0}}
    \left(1+O_S(Lr^{-k})\right).
\end{aligned}
\tag{29.4}
$$

W drugim przejściu dla $0\le x\le r^{-1/2}$ rozwijamy różnicę w (29.2), z resztą $O((Lx^k)^{j_0+1})$, po czym stosujemy całkę gamma. Przedłużenie głównej potęgi do nieskończoności kosztuje wykładniczo mało w $\sqrt r$. Na $[r^{-1/2},\rho]$ nie wystarcza sam globalny koszt $\exp(o(r))$. Na obu brzegach logarytm dodatniej majoranty modułu $W$ jest najwyżej $C'(1+L+\exp(L x^k))$. Tymczasem

$$
\sup_{r^{-1/2}\le x\le\rho}\frac{\exp(L x^k)}{rx}
\le\max\left(\frac{\exp(Lr^{-k/2})}{\sqrt r},
             \frac{\exp(L\rho^k)}{r\rho}\right)=o(1).
$$

Pochodna logarytmu ilorazu ma znak $kL x^k-1$, więc maksimum jest w końcu. Dostajemy spadek co najmniej $rsx/2$ w wykładniku. Dowodzi to (29.4) jednostajnie po $s$ w podanym przedziale.

**Oszacowanie wielomianu.** Dla $s_i=S(1+i/r)$ z całkowitym indeksem $0\le i\le r$ stała wykładnicza w (28.7) jest niezależna od $S\ge1$. Rzeczywiście iloczyn w liczniku ma osłonę $(1+2S)^r$, a w mianowniku $(S/r)^r i!(r-i)!$. Koszt wynosi najwyżej $(6e)^r$. Ustalamy $S$ tak duże, by $S\rho>C+\log(2S)+\log(6e)+4$. Z (29.3)–(29.4) wynika wtedy $\max_i|Q(s_i)|\le e^{-r}(6e)^{-r}$ od pewnego miejsca, bo odwrotność (29.4) kosztuje najwyżej potęgę $r$. To przeczy normowaniu współczynników i dowodzi punktu 1.

## 3. Oscylacja pierwszej wagi przy dowolnym ustalonym $k>0$

Dla pierwszego składnika stosujemy XXVII §3. Wzór na $h_L$ oraz zbieżność z pochodnymi na stałych dyskach obowiązują dla każdej ustalonej dodatniej potęgi. Używane dyski w $x$ mają środek bliski 1 i promień $O(1/L)$, więc są oddzielone od zera. Aby otrzymać dodatni zapas dla kolejnych wag, skracamy zakres $u$ do $[\pi/4,\pi/2-\delta]$ z małym ustalonym $\delta>0$. Można tak dobrać $\delta$, by różnica końcowych faz granicznych nadal przekraczała $\pi/5$, przez ciągłość i wartość $\pi/4$ dla pełnego przedziału.

Dla skróconego przedziału $R=u/\sin u$ jest jednostajnie mniejsze od $\pi/2$. Wobec tego na **całym** dokładnym okręgu z (27.6)

$$
\Re\exp(h_L(y+R_L e^{i\theta}))\ge c_\delta>0
$$

przez zbieżność do odpowiedniego wyrażenia granicznego. Dla każdego $j>1$ wykładnik rzeczywisty ma więc względem pierwszego składnika dodatkowy spadek co najmniej $n(a_j/a_1-1)c_\delta$. Pozostałe czynniki mają co najwyżej wzrost wielomianowy w $n$, a na okręgu amplituda wiodąca pierwszego składnika jest oddzielona od zera po podzieleniu przez $c_P e^{\lambda L}$. Ten zapas wystarcza także po uwzględnieniu szerokości $1/\sqrt n$ przy dwóch maksimach. Zatem wszystkie trafienia w wielokrotności $\pi$ z XXVII dają te same znaki i (27.5) po zmianie stałej. Osłona niższych pochodnych na dysku promienia 1 w zmiennej $y$ również zostaje, bo liczba wag jest stała.

To dowodzi punktu 2 i kończy (29.1). W dowodzie dla całkowitych $k\ge2$ współczynniki interpolacji kontroluje **ostatnia** waga, a oscylację przy $x=1$ **pierwsza**. Dla niecałkowitych $k$ rolę ostatniej wagi w interpolacji zastępuje niezerowa różnica po jednym obrocie. Skończoność sumy jest używana w obu wersjach. Nie stosujemy tego argumentu do pełnego szeregu theta.

**Test granicy zakresu.** Przy $k=1$ znika różnica (29.2), a dowód XXVIII z dwoma promieniami wymaga $k\ge2$. Wyłączenie tego przypadku jest konieczne dla tezy o całej klasie. Przykład $P_1=1$, $J=1$, $k=1$ z G01 ma $m_f(r)=0$ dla wszystkich $r$. Osobno pozostają pytania o współczynnik 2 w przypadkach nieanalitycznych i o istnienie granicy z (27.2).
