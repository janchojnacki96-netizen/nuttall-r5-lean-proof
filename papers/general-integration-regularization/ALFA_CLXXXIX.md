# Alfa CLXXXIX · niecałkowita potęga dla rzadkiego szeregu

17 grudnia 2026 · A i B · [Dane](ALFA_XCIX.md) · [Odzyskanie grupy](ALFA_XCI.md) · [Kontrola](check_alfa_clxxxix.py)

**Drugi dowód wyniku [CII](ALFA_CII.md)–[CIII](ALFA_CIII.md) dla (91.5).** Przy XXXV i (91.5) zachodzi (35.2) dla każdego $k>0$ z $2k\notin\mathbb Z$. Nie potrzeba $\Gamma>1$ z XCIX. W szczególności w klasie (91.5) przy $0<k<1/2$ nie ma wyjątku w (93.2) na ciągach o zerowym profilu. Twierdzenie o potędze nie korzysta z analizy macierzowej. Tu zachowujemy podział (99.1) i operujemy na pochodnych w zmiennej $Y$. Zmiana skali i podziału w [CXCIII](ALFA_CXCIII.md) pozwoli następnie poprawić (103.2).

## 1. Prosta zbieżności dla całych grup

Niech $G_n(Y)=e^{-A_nY} B_n(A_nY)$ oznacza grupę z (99.1), z kosztem $D_n$ z (78.2). Piszemy $g(Y)=P_1(Y)e^{-a_1Y}+\sum G_n(Y)$ i
$$
 s=-\liminf D_n/A_n\in[-\infty,0].
$$
Dla każdego stałego zwartego zbioru zmiennej $Y$ mamy
$$
 |e^{A_n Y}G_n(Y)|\le \exp(-D_n+o(A_n)).\tag{189.1}
$$
To wynika z (91.1) od zera do $A_nY$ przy liczności $A_n^{o(1)}$, szerokości $o(1)$ i koszcie silni $\exp(o(A_n))$. Przy $D_n=0$ używamy też wielomianowych osłon XXXV na początkowe współczynniki, wprost z (78.2). Stąd zbieżność normalna grup dla $\Re Y>s$.

## 2. Żadna część skończonej prostej nie daje przedłużenia

Załóżmy, że $s$ jest skończone i $g$ przedłuża się przez $s+i y$. Wybieramy małe ustalone $\delta>0$ tak, by $g$ była holomorficzna na domkniętym dysku promienia $2\delta$ wokół $Y_0=s+\delta+iy$. Bierzemy ciąg grup z $A=A_n\to\infty$, $D_n/A\to-s$, oraz $m=\lfloor\delta A\rfloor$. Oznaczamy $H=(-\partial_Y/A)^m g$. Dla każdego $j\le N$, gdzie $N$ to liczba danych z krotnościami grup zaczynających się w $[A/2,2A]$, mamy $N=A^{o(1)}$ i
$$
 |H^{(j)}(Y_0)|\le C\frac{(m+j)!}{A^m(2\delta)^{m+j}}
 \le \exp(-\delta A(1+\log2)+o(A)).
$$
Poza tym przedziałem oszacujemy sumę modułów **po grupowaniu**. Dla grupy o początku $B$ stosujemy (189.1) na dysku promienia $L_0>10(1+\delta)$ wokół $Y_0$. W regule Leibniza dla $m+j=M$ czynnik przy pochodnych po wyłączeniu $e^{-B Y}$ kosztuje najwyżej
$$
 \sum_{l=0}^M\binom Ml B^{M-l}l!L_0^{-l}\le
 (M+1)\max(B,M/L_0)^M .
$$
Po podzieleniu przez $A^m$ i użyciu $-D_B-B\Re Y_0\le-(\delta-o(1))B$ logarytm osłony w skali $A$ dla $x=B/A$ ma główną część
$$
 \delta\big(\log\max(x,\delta/L_0)-x\big).
$$
Na $x\le1/2$ lub $x\ge2$ ta funkcja jest oddzielona w dół od $-\delta$. Dla pełnej jednostajności można wziąć $\delta/L_0$ z małym dodatnim zapasem, a współczynnik przy $-x$ zmniejszyć o małą stałą. Przy $x\ge2$ wyraz $j\log B$ pochłania $o(B)$ jednostajnie, bo $j\le A^{o(1)}$. Zostawiamy dodatkowo czynnik $e^{-cB}$ na sumowanie w tej części. Skończony początek uwzględniamy osobno tą samą nierównością Leibniza. Przy $B<A/2$ liczba grup jest wielomianowa. Dostajemy $\exp(-(\delta+c_1)A)$ z pewnym $c_1>0$ dla całego zewnętrznego wkładu.

## 3. Odwrócenie dużej pochodnej

Zatem pierwsze $N$ danych przekształconej sumy środkowej w $Y_0$ są $\le \exp(-(\delta+c_2)A)$ dla pewnego $c_2>0$. Odstęp rzeczywistych wag grupy $n$ od innych z tej listy jest co najmniej $A^{-O(1)}$ przez (99.1). Z (91.2) odzyskujemy dane $(-\partial_Y/A)^m G_n$ z kosztem $\exp(o(A))$. W bazie $b_i$ z XCI §1 dla samych wag grupy $n$ operator $-\partial_Y/A$ jest dwudiagonalny z przekątną $a_j/A\ge1$ i nadprzekątną $-1/A$. Norma maksimum odwrotności jest najwyżej $(1-1/A)^{-1}$. Cofnięcie $m$ kroków kosztuje $O_\delta(1)$, a dwie zmiany bazy $\exp(o(A))$.

Wracamy od $Y_0$ do 0 przez (91.1). Koszt w logarytmie wynosi $A\Re Y_0+o(A)$, również przy ujemnej części rzeczywistej, bo wszystkie $a_j=A+o(A)$. Pomnożenie przez $e^{AY}$, przeliczenie na $AY$ i przejście do współczynników początkowych kosztują najwyżej $\exp(o(A))$. Wynikałoby $E_n^*\le\exp((s-c_2)A+o(A))$ w (78.2), sprzecznie z wyborem grup. To dowodzi braku przedłużenia w każdym punkcie prostej.

## 4. Obrót w zerze

Dla niewymiernego $k$ wystarcza niestałość $F(v)=e^{cv}g(e^{b_0v})$. Dla wymiernego o mianowniku $b\ge3$ brak (35.2) daje $F(\omega v)=F(v)$ w otoczeniu zera dla wszystkich $\omega^b=1$. Jeśli $s=-\infty$, działa argument z końca XCIX §2 przez całkowitość $g$. Przy $s=-d$ skończonym skonstruujemy zabronione przedłużenie. Piszemy $z=b_0 v$.

- Dla $0\le d<1$ wybieramy $z_*=i\arccos(-d)$ i pierwiastek z $|\Re\omega|\le1/2$. Istnieje, bo najbliższy kąt do $\pi/2$ jest w odległości $\le\pi/b$ dla $b\ge6$, a dla $b=3,4,5$ sprawdzamy bezpośrednio. Dla $0\le t\le1$ mamy $\Re\exp(t\omega z_*)>0$, a $\Re\exp(t z_*)>-d$ aż do ostatniego punktu.
- Dla $d\ge1$ bierzemy $z_*=\log d+i\pi$ i pierwiastek o $\Re\omega\le0$, $\Im\omega>0$. Dla $t>0$ mamy $|\exp(t\omega z_*)|<1$, a $\Re\exp(tz_*)>-d$ dla $0\le t<1$.

W obu przypadkach tożsamość z zera utrzymuje się wzdłuż odcinka do $z_*$ przez jednoznaczność. Prawa strona po obrocie jest holomorficzna także w otoczeniu końca. Lokalna odwrotność wykładniczej i niezerowy czynnik $e^{cv}$ dają przedłużenie $g$ przez $\exp z_*$ o części rzeczywistej $s$. To przeczy §2–3. Dla sum skończonych wystarcza od razu przypadek całkowity.
