# Λ.H5. Kontrola rozdziałów VIII i IX

26 grudnia 2026 · kontrola wewnętrzna po poprawkach

**Werdykt.** [VIII, twierdzenie 1](LAMBDA_VIII.md) daje dodatnią określoność macierzy $M_r(H)(t)=[H^{(i+j)}(t)]_{0\le i,j<r}$ dla $r\le300\,000\,000\,000$ i $t\ge10^{-11}$. Liczba ta oznacza wymiar bloku. Zakres kolumn $D(n,r)$ wymaga osobnego dowodu. W [IX](LAMBDA_IX.md) doprecyzowano założenie o znaku $f(t)$. Po poprawkach nie znaleziono błędu w obu argumentacjach. Dodatnia półokreśloność we wszystkich wymiarach dla ustalonego czasu dodatniego nadal czeka na dowód.

## 1. Sprawdzenie VIII

Dla pary $p,\bar p$ rachunek w §1 daje licznik $2((x-u)^2+y^2-v^2)$ po podzieleniu przez $y$ i zmianie znaku. Maksimum funkcji $4(1-u)-(x-u)^2$ przy $u\le U$ wypada w $\min(x-2,U)$. Istnienie przynajmniej jednego rzeczywistego punktu zapewnia ścisłość znaku.

W §2 obowiązują te same dwa wyniki o zerach co w [audycie VII §3](AUDYT_VII.md). Wartość $8G'(10^{11})$ przekracza $29.90$. Prawy koniec ostatniego przedziału to $2.8\cdot10^{12}-1$. Różnica rzędnych jest większa niż 1, więc po przejściu do $p=-4\gamma^2$ odstęp przekracza $8\cdot10^{11}$. Nawet przy wielokrotnościach mamy dostatecznie wiele różnych węzłów. Dla $T=3\cdot10^{12}$, $A=2.8\cdot10^{12}$, $N=3\cdot10^{11}$ bezpośrednio sprawdzono

$$
\frac{10T^2}{8\cdot10^{11}}=112\,500\,000\,000\,000<10^{15},
\qquad 4T^2-1-4A^2>4\cdot10^{24}.
$$

W logarytmie majoranty dodatnie składniki po podzieleniu przez $k^2$ są ograniczone przez $2(1+30)+2\cdot27+2(N-1)(35+2)=22\,200\,000\,000\,042<3\cdot10^{13}$. Pozostaje margines $10^{13}k^2$ w wykładniku. Interpolacja w przeciwnym kierunku zachowuje rzeczywiste współczynniki dzięki sprzężeniu danych. Dla stałego zbioru węzłów współczynniki są jednostajnie ograniczone, co pozwala pominąć ogon po podzieleniu przez $e^{ut}$.

W §3 częstości przy remisie są różne, gdyż mnożenie przez $1+ib$ jest odwracalne. Dodatnia średnia kwadratu modułu gwarantuje ciąg argumentów, na którym moduł sumy wiodącej jest oddzielony od zera. W §4 używa się założenia [VI §4](LAMBDA_VI.md) o jednej parze bez remisu z rzeczywistym punktem. Dla kąta wymiernego $\lfloor(q-1)/2\rfloor/q\ge1/2-1/q$. To ogranicza częstość każdego znaku w jednej kolumnie.

## 2. Dlaczego w kryterium ciągowym kontrolujemy czasy od dołu

W VIII §2 do wywnioskowania RH wystarczy dodatnia półokreśloność $M_{r_l}(H)(t_l)$ przy $r_l\to\infty$ i $\inf_l t_l>0$. Granica skończona dodatnia na podciągu pozwala zastosować [IV (9)](LAMBDA_IV.md) do wszystkich ustalonych bloków. Na podciągu dążącym do nieskończoności działa interpolacja z VIII.

**Dodatkowy wniosek.** Bez założenia RH dla każdego ustalonego $r$ macierz $M_r(H)(t)$ jest dodatnio określona dla wszystkich dostatecznie małych $t>0$. Można więc dobrać $r_l=l$ i $t_l\downarrow0$ spełniające ten test.

Istotnie niech $X=t^{-1/2}$ i niech $N_0$ liczy zera z dodatnią rzędną, z krotnościami. Z oszacowania w [VII §3](LAMBDA_VII.md) wynika

$$
\frac{N_0(Xs)}{X\log X}\longrightarrow\frac{s}{2\pi}\qquad(s\ge0).
$$

Stąd miary $dN_0(Xs)/(X\log X)$ zbiegają na odcinkach zwartych do $ds/(2\pi)$, co widać przez aproksymację ciągłych funkcji funkcjami schodkowymi. Dla $X\ge3$ masa przedziału $[k,k+1]$ jest co najwyżej $C(k+1)^2$, przez $N_0(y)=O(y\log y)$ dla $y\ge3$. Przy $s=\gamma/X$ mamy $tp=-4s^2+O(s/X+X^{-2})$ oraz $\Re(tp)\le -4s^2+X^{-2}$. Zatem dla ustalonego $j\ge0$ wyrażenia $(tp)^j e^{tp}$ zbiegają na zwartych przedziałach jednostajnie do $(-4s^2)^j e^{-4s^2}$. Na kolejnych przedziałach ich moduł ogranicza $C_j(1+k)^{2j}e^{-4k^2}$. To uzasadnia przejście do granicy

$$
\frac{t^j H^{(j)}(t)}{X\log X}\longrightarrow
\frac1{2\pi}\int_0^\infty (-4s^2)^j e^{-4s^2}\,ds.
$$

Po kongruencji przez $\operatorname{diag}(t^i)_{i<r}$ i podzieleniu przez $X\log X$ dostajemy graniczną formę $\frac1{2\pi}\int_0^\infty Q(-4s^2)^2 e^{-4s^2}\,ds$. Jest ściśle dodatnia dla każdego niezerowego rzeczywistego $Q$ stopnia poniżej $r$. Otwartość dodatniej określoności w ustalonym wymiarze kończy dowód. Próg czasu może zależeć od $r$.

## 3. Sprawdzenie IX

- W (1) przekątna ma postać $g(0)h'(0)^i$. W (2) tożsamość $b(h(u))h'(0)=-u$ usuwa wszystkie zbędne wyrazy liniowe względem jednej zmiennej. Do wniosku o znakach przy ujemnej krzywiźnie potrzebujemy $f(t)>0$, co dodano w §1. Funkcja $-e^{-t^2}$ ma tę samą krzywiznę logarytmu co $e^{-t^2}$, a zmienia znaki nieparzystych rzędów.
- W oszacowaniu operatorowym przesunięcie współczynników o jeden indeks mnoży normę najwyżej przez $\sqrt{r-1}$. W rozwinięciu Fredholma każdy jednomian z permutacji minoru rzędu $k$ występuje w potędze sumy modułów co najmniej $k!$ razy. Uzasadnia to podaną majorantę.
- W §2 założenie o nieparzystym mianowniku zapewnia odwracalność podstawienia w kwadracie modułu sumy Gaussa. Wyraz rzędu $\epsilon^{-5/2}$ ma niezerowy współczynnik. Związek $\Psi_1'=-\Theta$ przenosi przeszkodę na całkę.
- Dla (3) warunek $\Re(\nu s)>0$ zapewnia zanikanie wszystkich wyrazów dolnego końca, ponieważ $\Re\nu>0$. Porównano przesłanki i oba kierunki [Alfa LXVII (67.1)](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXVII.md). Ścisłość niższych rzędów obowiązuje we wnętrzu.
- W §4 czynnik Bernoulliego o indeksie $m$ zeruje moment $m\nu$, gdyż $e^{i b d}=-1$. Ograniczenie drugich momentów modułów uzasadnia przejście do granicy. Splot z rozkładem normalnym zachowuje te zera i daje dodatnią gęstość. Wniosek dotyczy końca spirali.

Dodatkowo sprawdzono symbolicznie rozkład na ułamki proste w (3) dla $1\le m\le14$ oraz (1) i współczynniki wyznacznika Fredholma dla bloków $1\le r\le5$ przy $\sigma=1$, $g(u)=2+5u+u^2$, $h(u)=3u+2u^2-u^3$ i $A_{ij}=(2i+1)(j^2-3i)+4\mathbf1_{i=j}-2$ dla $0\le i,j<5$. Wszystkie równości zachodziły dokładnie. Kontrole skończone uzupełniają analizę dowodów.
