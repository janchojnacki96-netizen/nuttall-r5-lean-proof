# Alfa LXIX · audyt macierzy odniesienia i dokładny czynnik przesunięcia

17 grudnia 2026 · [Kontur](ALFA_LXVIII.md) · [XX.2](ALFA_XX.md) · [Pierwsza kolumna](ALFA_XXIII.md) · [Testy](check_alfa_lxvii_lxix.py)

**Wersja do audytu.** Pracujemy w (63.3) z $H=H_k$ i w danych skalarnych LXIII przy $\theta=0$. Dopuszczamy mnożenie wagi macierzy odniesienia przez $e^{-v w}$ z **zespolonym** $|v|\le C B$, dla dowolnej ustalonej stałej $C$. Litera $v$ jest tu przesunięciem, nie wektorem jednomianów $v_p$. Piszemy $O_{\log}(q^{-a})$ dla osłony $O(q^{-a}(\log q)^M)$ z pewnym stałym $M$, zależnym także od $C$ i funkcji. Mamy $B=\log(1/\varepsilon)$, $1/b=O_{\log}(1)$, $b^2\sim8h$, $hB/\varepsilon\to H_k$.

Zakładamy drogę i fazę z [LXVIII](ALFA_LXVIII.md), warunki brzegowe z XX.2 i analityczną amplitudę $f^\circ=f_0+O_{\log}(q^{-1/5})$ w rurze grubości porównywalnej z $b^6$ wokół $K$ i dwóch wyjść długości $b^4$. Tu $f_0$ jest dokładną amplitudą z XXXI §1. Konstrukcja $f^\circ$ z rzeczywistej transformaty należy do [LVI §3](ALFA_LVI.md) i [LXIII §1](ALFA_LXIII.md). Poniższe argumenty dotyczą przejścia **od tych danych** do odwracalności, jądra i zmiany wyznacznika.

## 1. Dwie dokładne tożsamości Szegő

Niech $D[f]$ oznacza wykładnik całki z logarytmem w XX §3, $T^2=(w-a)^2+b^2$, $T\sim w$ w nieskończoności, z cięciem po $K$. Mamy $D_+D_-=f$. Dla zadanych logarytmów wystarcza równanie sumy brzegów z rozwiązaniem ograniczonym w końcach i nieskończoności. Różnica rozwiązań podzielona przez $T$ ma zgodne brzegi, co najwyżej odwrotne pierwiastki w końcach i znika w nieskończoności. Jest więc zerowa. W szczególności
$$
 D[e^{-v w}](w)=\exp\left(-\tfrac v2(w-T(w))\right),\qquad
 d(w):=D[w](w)=\frac{w+R-T(w)}{2\sqrt{D_1}}
           =\frac{2\sqrt{D_1}\,w}{w+R+T(w)},
\tag{69.1}
$$
gdzie $R=\sqrt{a^2+b^2}$ i $D_1=(R+a)/2$. Pierwsza równość wynika z $T_+=-T_-$. W drugiej $(w+R)^2-T^2=4D_1 w$, $T(0)=-R$ przez kontynuację od ujemnej nieskończoności. W zerze używamy pierwszego ilorazu. Funkcja $d$ nie ma zer ani biegunów poza $K$ na sferze, $d(\infty)=\sqrt{D_1}>0$. Jej logarytm istnieje na dopełnieniu prostego łuku na sferze. Suma logarytmów na brzegach to $\log w$, bo iloczyn to $w$, a przy dodatnim przecięciu oba logarytmy są sprzężone. W obu końcach $d$ ma skończone niezerowe granice dla każdego $b>0$. To ustala gałąź także dla rzeczywistych potęg.

**Osłona globalna.** Mamy $|d|+|1/d|\le C'/b$ z obu ilorazów na stałym pierścieniu. W małym dysku przy zerze i przy nieskończoności stosujemy zasadę maksimum. Tutaj $D_1\asymp b^2$, a $K$ leży w stałym pierścieniu. Piszmy $\mathcal D=D[f_0]$, $\nu=c/b_0+\deg P_1$. Z definicji $z_0,H_L$ z XXXI
$$
 \log f_0(w)=(\nu-1/2)\log w+E(w),\qquad E,E'=O(\varepsilon)
$$
na pierścieniu aż do obu brzegów ujemnego cięcia osobno, przez $1/L=O(\varepsilon)$. Całka z $|ds/T_+(s)|$ po $K$ wynosi $O(1+|\log b|)=O(B)$ przez bloki LXVIII. Gdy $w$ jest do $c b$ od $K$, mały dysk o promieniu $2c b$ omija cięcie logarytmu. Odejmujemy $E(w)$ pod całką, dodając $E(w)/2$ na zewnątrz. Do odległości $c b$ używamy pochodnej, na reszcie wystarcza mianownik $\gtrsim b$. Dalej od $K$ stosujemy bezpośrednio całkę, przy nieskończoności $T(w)/(s-w)$ jest ograniczone. Stąd
$$
 \mathcal D=d^{\,\nu-1/2}\exp(O(\varepsilon B/b)),\qquad
 D[f^\circ e^{-v w}]=\mathcal D e^{-v(w-T)/2}
                 \left(1+O_{\log}(q^{-1/5})\right).
\tag{69.2}
$$
Druga osłona wynika z tego samego odejmowania dla $\log(f^\circ/f_0)=O_{\log}(q^{-1/5})$ na promieniu $c b^6$, przy użyciu Cauchy'ego na mniejszym dysku. Ponieważ $\varepsilon B/b=o(1)$ i $w-T$ jest ograniczone, wszystkie te czynniki oraz odwrotności kosztują tylko potęgę $\log q$. Na stałych dyskach przy $w_c=2e^{i\phi}$ i jego sprzężeniu błąd w pierwszym wykładniku to nawet $O(\varepsilon B)$.

## 2. Kontrola skoków i odwracalność

Niech $M^\circ(v)$ oznacza macierz momentów dla $f=f^\circ e^{-v w}$ razy $e^{-qV}$ na $\Sigma$ z LXVIII. Weryfikujemy kroki XX.2 z tą amplitudą.

1. Przy osobliwości wiersz z wielomianu stopnia $<p$ i jego całki Cauchy'ego po normalizacji z XX zanika w nieskończoności. Z orientacją od dołu do góry skok na $K$ rozkłada się na $L(f^{-1}e^{-q\varphi_-})J_f L(f^{-1}e^{-q\varphi_+})$. Wpis $(2,1)$ jest zerowy przez $e^{q(\varphi_-+\varphi_+)}=1$. Na wyjściach pozostaje $U(fe^{q\varphi})$. W modelu zewnętrznym $N$ skok $g_+-g_-=i\pi/2$ i suma logarytmów z §1 dają $N_+=N_-J_f$, $\det N=1$.
2. Dla górnej karty macierze z tabeli XX spełniają $\mathcal A_1=\mathcal A_4U(1)=\mathcal A_2L(1)$, $\mathcal A_2=\mathcal A_3J_1$, $\mathcal A_3=\mathcal A_4L(1)$ przez [DLMF 9.2.12](https://dlmf.nist.gov/9.2.E12). Po obrocie każdy argument Airy'ego w użytej kolumnie ma moduł kąta $\le2\pi/3$. Stosujemy [9.7.5 i 9.7.6](https://dlmf.nist.gov/9.7#ii) z zapasem do ujemnej półosi. Potęga na $K$ znika w $E_A$ dzięki $B_A J_1=\operatorname{diag}(-i,i)B_A$. Czynnik po usunięciu skoku ma wzrost co najwyżej $O_q(|w-A|^{-1/2})$, więc osobliwość jest usuwalna. Zmiana promienia skoku $U$ jest w klinie zaniku z LXVIII.
3. Dla zespolonego $v$ na dole używamy $\overline{P_A(\bar w;\bar v)}$. Sprzęgamy **także parametr**. Odbicie z odwróceniem drogi zachowuje stronę plus. Używamy lokalnie zerowej fazy dolnej z XXIII §2, oba czynniki $(-1)^p$ w normalizacji znoszą się. Dla zespolonego $v$ nie jest potrzebna dodatniość $f$ na osi. Logarytm ustalamy przez $\log f^\circ-vw$, a odbicie wiąże dwa różne parametry. Przy rzeczywistym $v$ odzyskujemy symetrię.
4. W (20.4) na okręgach $|\zeta|=q^{2/3}b^{12}$ błąd Airy'ego wynosi $O(1/(q b^{18}))$ przed sprzężeniem. Macierze $N,N^{-1}$ na tych okręgach oraz brzegach soczewki i wyjściach poza nimi są $O_{\log}(1)$ przez (69.2) i odległość $\gtrsim b^{35/3}$ od końców. Tak samo $f^{\pm1}$ na konturze lokalnym. Z LXVIII §2 wykładniki na pozostałych skokach mają osłonę $e^{-c q b^{18}}$. Zatem na całym konturze błędu
$$
 \|\mathcal E\|_1+\|\mathcal E\|_2+\|\mathcal E\|_\infty=O_{\log}(q^{-1}).
\tag{69.3}
$$

Po podziale wiersza przez model węzły wewnętrzne mają ograniczone wartości sektorowe dla ustalonego $q$. Na połączeniu łuku z wyjściem logarytmy stałej części tej samej gęstości kasują się. W końcu obcięcia zostaje logarytm całkowalny z kwadratem. Małe okręgi pomocnicze dają więc zero w granicy. Wzór Cauchy'ego dla wiersza daje $R_-=\mathcal C_-(R_-\mathcal E)$, a (68.2) i (69.3) wymuszają $R_-=0$, zatem cały wiersz jest zerem. Sprzeczność daje odwracalność bez założenia o mniejszych minorach. Dla macierzy z ortogonalnym monicznym wielomianem $P_p$ i $S_0$ z XX §3 analogicznie
$$
 R-I=\mathcal C(R_-\mathcal E),\qquad
 \|R_--I\|_2+\|R_-\mathcal E\|_1=O_{\log}(q^{-1}).
$$
W szczególności pierwszy współczynnik $1/w$ macierzy $R-I$ ma osłonę $O_{\log}(q^{-1})$.

## 3. Jądro również na przedłużeniach wyjść

Przy $\operatorname{dist}(w,K),\operatorname{dist}(z,K)\ge d_0=c b^9$ mamy dla dowolnego ustalonego rzędu pochodnych w tych zmiennych
$$
 K_{q,v}(w,z)=e^{v(w-T(w)+z-T(z))/2}K_*(w,z)+O_{\log}(q^{-1/5}),
\tag{69.4}
$$
gdzie $K_{q,v}$ oznacza lewą stronę (20.3) z $M^\circ(v)$, a $K_*$ model z $f_0$ przy $v=0$. Wystarczy powtórzyć argument pierwszej kolumny XXIII §4. Jeżeli $|s-w|<d_0/2$, tylko wyjście może wystąpić w całce błędu, bo $b^{35/3}=o(d_0)$. Dla $n=N e_1$ mamy tam $\mathcal E(s)n(s)=0$ przez $U(t)e_1=e_1$. Zastępujemy $n(w)$ przez $n(w)-n(s)$, co usuwa mianownik z kosztem potęgi $1/b$ przez Cauchy'ego. Na pozostałej części wystarcza $2/d_0$. Pierwsza kolumna wielomianowa po normalizacji przedłuża się przez koniec obcięcia. Otrzymujemy błąd $O_{\log}(q^{-1})$ względem kolumny z dokładną amplitudą. W ilorazie dwóch kolumn blisko przekątnej stosujemy pochodną na dysku z $d_0/2$. Czynniki stałe o wyznaczniku jeden znikają. (69.2) daje (69.4). Na obszarach nieograniczonych pracujemy z ograniczonym $w-T(w)$, więc nie ma utraty od $e^{v w}$.

## 4. Amplituda w kierunku dominującym

Dla $c_\phi=\cos(\phi/2)$ w (64.7) zachodzi
$$
 D_*= \frac{2^{3\nu-5}}{\sqrt\pi}\, c_\phi^{2\nu-3}
 h^{1-\nu}\exp\left(i\big[\pi(\nu+1)-(\nu+1/2)\phi\big]\right)
 (1+o(1)).
\tag{69.5}
$$
Istotnie $T(w_*)=2+2e^{i\phi}+O(\varepsilon B)$, $d(w_*)=\sqrt h\,e^{i\phi/2}(1+o(1))/(2c_\phi)$ przez (69.1) i $D_1\sim h$. Gałąź śledzimy po łuku z 2 do $2e^{i\phi}$. Mnożymy $-b/(2T(w_*)^2)$ przez $\mathcal D(w_*)^{-2}$ oraz $A_*\sim2^\nu e^{i\pi\nu}/\sqrt{2\pi}$ z LXIV, przy $b\sim\sqrt{8h}$. W teście blisko zera cosinusa zachowujemy dokładne $D_*$ z (65.1).

**Co obejmuje audyt.** Otrzymaliśmy wersję XX.2 i XXIII dla rzeczywistych i zespolonych przesunięć przy podanych wejściach. Zależność od $b$ jest wielomianowa, co wzmacnia osłonę $q^{o(1)}$ w XL. Osobno do recenzji pozostają dane skalarne XXXIX–XLV i LVI–LXIV. [LXX](ALFA_LXX.md) wiąże (69.4) z rzeczywistym przesunięciem czasu.
