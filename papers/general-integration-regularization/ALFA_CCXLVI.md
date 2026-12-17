# Alfa CCXLVI · dwie niezależne relacje przy styku i ostrzejsza liczba wyjątków

17 grudnia 2026 · [C4–C5](PLAN_ABC_PO_CXCVIII.md) · [Niezależność funkcji E](ALFA_CCXXVIII.md) · [Test](check_alfa_ccxlvi.py) · [Program](ALFA_CCXLIII.md)

**Wyniki do audytu.** Dla jednej wagi i wymiernego wielomianu Laurenta po wyłączeniu wspólnego czynnika test dowolnego poziomu z rzeczywistymi momentami jest nierozkładalny jako wielomian formalny. Pokazujemy, że dalszy styk wewnętrzny wymaga dwóch niezależnych w sensie algebraicznym warunków na argument i momenty. Dla ustalonej liczby momentów $M\ge2$ wśród **wszystkich** dodatnich argumentów algebraicznych najwyżej $\lfloor(M+1)/2\rfloor$ może dać ubytek stopnia przestępności momentów o co najmniej dwa. Przy $M=2$ zostaje najwyżej jeden taki argument. Stwierdzenie o liczbie wyjątków jest bezwarunkowe w zakresie dowodu [CCXXVIII](ALFA_CCXXVIII.md). §5 wyraźnie oddziela od niego hipotezę wystarczającą do zakończenia C w tej klasie.

## 1. Nierozkładalność części zależnej od momentów

Jak w CCXXXVIII piszemy $s=Ae^t$, $f=e^{-s}P(s)$, $P\in\mathbb Q[s,s^{-1}]$, a $R_j=R_{j,0}$ z CCXLII. Dla ustalonego poziomu najpierw całkujemy elementarnie tak długo, jak się da, najwyżej do badanego poziomu. Jeżeli osiągniemy go w ten sposób, używamy wyłącznie testu wielomianowego. Inaczej oznaczamy ostatnią otrzymaną funkcję elementarną znowu przez $f$, a liczbę pozostałych całek przez $m\ge1$. Wtedy $e^sIf=Q_1+cR_1$ z $c\ne0$. Stała $c$ jest obliczalna z CCXXXVIII §1. Zmiana numeracji dotyczy tylko tej notatki.

Dla $i\ge0$ niech $H_i=e^s I^i f$, dla $i<0$ niech $H_i=e^s(-D)^{-i}f$, gdzie $D=s\partial_s$. W szczególności $H_i$, $i>0$, jest sumą $cR_i$, kombinacji niższych momentów i wielomianu Laurenta. W ciele $K=\mathbb Q(s)$ rozpatrujemy wielomiany formalne
$$
 F_{p,m}=\epsilon_p\det[H_{m-i-j}]_{0\le i,j<p},\qquad F_{0,m}=1.
$$
Niezerowość na poziomach elementarnych, także ujemnych, wynika z dominującego wyrazu dodatniego na ogonie i odcięcia CLXXX. Dla $m\ge1$ i $p\ge2$ współczynnik przy $R_m$ ma postać
$$
 [R_m]F_{p,m}=(-1)^{p-1} c F_{p-1,m-2}.
$$
Dla $m\ge2$ ponadto
$$
 [R_{m-1}^2]F_{p,m}=c^2 F_{p-2,m-4}. \tag{246.1}
$$
Istotnie aby wybrać dwa czynniki $R_{m-1}$, trzeba użyć pozycji $(0,1)$ i $(1,0)$. Znak zamiany znosi stosunek $\epsilon_p/\epsilon_{p-2}=-1$.

Dowód prowadzimy indukcyjnie po $m$. Przy $p=1$ mamy wielomian liniowy w ostatniej zmiennej ze stałym niezerowym współczynnikiem. Przy $m=1,2$ współczynnik ostatniej zmiennej jest jednostką w $K$. Przy $m\ge3$ jest nierozkładalny z indukcji i zależy od $R_{m-2}$. Nie może dzielić wyrazu wolnego względem $R_m$, bo musiałby dzielić niezerowy współczynnik (246.1), niezależny od $R_{m-2}$. Zatem liniowy wielomian w $R_m$ jest pierwotny i nierozkładalny. Argument działa też przy zastąpieniu $\mathbb Q$ przez $\overline{\mathbb Q}$.

Po oczyszczeniu potęg $s$ i wyłączeniu $C(s)$ z (238.1) pozostaje zatem nierozkładalny $V\in\overline{\mathbb Q}[s,R_1,\dots,R_m]$. Współczynniki po momentach nie mają wspólnego zera nawet po rozszerzeniu ciała stałych, przez tożsamość Bézouta w jednej zmiennej.

## 2. Pochodna nie ma wspólnego czynnika z resztą

Przyjmijmy
$$
 \mathcal D=s\partial_s+\sum_{j=1}^m(sR_j-R_{j-1})\partial_{R_j},\qquad R_0=1.
$$
Na rzeczywistych wartościach jest to pochodna po czasie. Twierdzimy, że $V,\mathcal D V$ są względnie pierwsze. Wystarczy wykluczyć podzielność przez $F=F_{p,m}$ w $K[R_1,\ldots,R_m]$. Dla $A_0=F_{p-1,m-2}$ z porównania współczynnika przy $R_m$ podzielność wymusza
$$
 A_0\mathcal D F-(\mathcal D A_0+s A_0)F=0 .
$$
Jednak lewa strona po podstawieniu rzeczywistych momentów wynosi $-F_{p,m-1}F_{p-1,m-1}$ przez [CCXXII (222.1)](ALFA_CCXXII.md) po wyłączeniu wykładniczych. Przy $m=1$ ten sam wzór wynika z identycznej relacji minorów z $g_1''=-Df$ w roli poziomu $-1$. Przy $p=1$ jest to po prostu równanie $H_m$. Prawa strona jest niezerowa na ogonie. Sprzeczność. W tym kroku nie zakładamy algebraicznej niezależności wartości momentów.

## 3. Gdzie mogą wystąpić dalsze zera

Niech $v(s)=V(s,R_1(s),\ldots,R_m(s))$. Jeśli $v$ ma wielokrotne zero w $s>0$, to
$$
 \operatorname{trdeg}_{\mathbb Q}\mathbb Q(s,R_1(s),\ldots,R_m(s))\le m-1 .\tag{246.2}
$$
Dwie względnie pierwsze relacje w $m+1$ zmiennych nie mogą zostać obie spełnione przy stopniu przestępności $m$. Gdyby tak było, wybieramy $m$ algebraicznie niezależnych współrzędnych. Nad ich ciałem ułamków obydwie relacje jako wielomiany w ostatniej współrzędnej dzieliłby ten sam wielomian minimalny. Po usunięciu mianowników daje to wspólny czynnik przez lemat Gaussa. Większy stopień przestępności wyklucza już jedna relacja.

Dla $s$ przestępnego (246.2) oznacza ubytek o co najmniej dwa w samych momentach nad $\mathbb Q(s)$. W szczególności dla $m=1$ nie ma takiego wielokrotnego zera przy przestępnym $s$. Dla $s$ algebraicznego w (246.2) koszt jednej relacji może przypadać na sam argument. Rozdzielamy tę możliwość efektywnie.

Piszemy $a=\deg_R V$, $b=\deg_R\mathcal D V$. Przy $b>0$ bierzemy macierz mapy
$$
 (L,M)\longmapsto LV+M\mathcal D V,\qquad
 \deg_R L<b,\quad\deg_R M<a .
$$
Nad $\mathbb Q(s)$ jest ona różnowartościowa przez §2. Wybieramy dowolny niezerowy maksymalny minor oraz po jednym niezerowym współczynniku wiodącego stopnia każdej z obu relacji. Ich iloczyn to niezerowy $\Lambda(s)\in\mathbb Q[s]$. Poza zerami $\Lambda$ stopnie i różnowartościowość zostają zachowane. Gdyby po podstawieniu $s$ dwa wielomiany miały wspólny niestały dzielnik, ilorazy przez ten dzielnik w odwrotnej kolejności z jednym zmienionym znakiem dawałyby niezerowe jądro. Dla $b=0$ wystarczy $\Lambda=\mathcal D V$.

Zatem przy algebraicznym $s$ poza tą skończoną listą wielokrotne zero reszty wymaga co najmniej dwóch relacji w momentach w sensie ubytku stopnia przestępności. Zera samego $C$ rozpatrujemy osobno. Przy $C(s)=0$ oraz $v(s)=0$ styczność całego wyznacznika może wynikać z dwóch zer prostych, więc nie wolno wówczas stosować (246.2) do $v$ bez sprawdzenia jego pochodnej.

## 4. Wspólne stałe w momentach

Dla $M\ge1$ i różnych dodatnich algebraicznych $a_1,\ldots,a_N$, $N\ge1$, oznaczmy
$$
 h_M(a)=M-\operatorname{trdeg}_{\overline{\mathbb Q}}
             \overline{\mathbb Q}(R_1(a),\ldots,R_M(a)),\qquad
 d_*=\dim_{\mathbb Q}\operatorname{span}\{\log(a_i/a_1):1\le i\le N\}.
$$
Niech $\kappa_1=0$ oraz $\kappa_M=\lfloor(M+1)/2\rfloor$ dla $M\ge2$. Wtedy
$$
 \boxed{\quad \sum_i h_M(a_i)\le 1+d_*+\kappa_M.\quad} \tag{246.3}
$$
Uściślamy rachunek stałych w (228.2). Dla $|z|<1$ z całkowania przez części i rozwinięcia $e^{-x}$ w całce od 0 do $a$ mamy
$$
 \sum_{j\ge0}e^{-a}R_j(a)z^j
 =a^{-z}\int_a^\infty e^{-x}x^z\,dx
 =a^{-z}\Gamma(1+z)+\sum_{n\ge1}\frac{(-a)^n}{n!}\frac{n}{n+z}.
$$
Wyraz $j=0$ wynosi $e^{-a}$. Zbieżność lokalnie jednostajna uprawnia do brania współczynników. Logarytm $a^{-z}\Gamma(1+z)$ z wartością 0 w zerze wynosi
$$
 -(\gamma+\log a)z+\sum_{j\ge2}(-1)^j\zeta(j)z^j/j .
$$
Używamy [DLMF 5.7.3](https://dlmf.nist.gov/5.7.E3) i [DLMF 25.6.2](https://dlmf.nist.gov/25.6.E2). Do stopnia $M$ dla wszystkich argumentów łącznie wystarczy jedna liczba $\gamma+\log a_1$, $d_*$ logarytmów ilorazów oraz, przy $M\ge2$, liczba $\pi^2$ i wartości $\zeta(j)$ dla nieparzystych $3\le j\le M$. Te ostatnie wraz z $\pi^2$ kosztują najwyżej $\kappa_M$. Nie zakładamy niezależności tych stałych.

Współczynniki drugiego składnika dla $1\le j\le M$ to $(-1)^j\sum_{n\ge1}(-a)^n/(n!\,n^j)$. Z [CCXXVIII §§1–2](ALFA_CCXXVIII.md) mamy $NM$ takich wartości algebraicznie niezależnych nad ciałem z dołączonymi wykładniczymi. Wszystkie leżą w jego rozszerzeniu przez momenty oraz powyższą wspólną listę. Porównanie stopni przestępności daje (246.3).

Ponieważ $d_*\le N-1$, dla listy argumentów z $h_M\ge2$ zachodzi $2N\le N+\kappa_M$. Dowolny skończony podzbiór ma więc liczność najwyżej $\kappa_M$. To ograniczenie jest wspólne dla wszystkich testów zależnych od najwyżej $M$ kolejnych momentów. Przy $M=2$ w najwyżej jednym dodatnim punkcie algebraicznym obie liczby $R_1,R_2$ mogą być algebraiczne. Przy $M=3,4$ budżet wynosi 2, przy $M=5,6$ wynosi 3. Dla dowolnego $M$ nie wolno pomijać zależnej od danych listy $\Lambda=0$ z §3.

## 5. Co dokładnie wystarczyłoby do zakończenia

Dla tej klasy jednowagowej następująca **hipoteza wystarczająca** ujednoliciłaby C4 i C5 we wszystkich rzędach i na wszystkich poziomach. Przy dowolnym $s>0$ i $m\ge1$ załóżmy, że zachodzi
$$
 \operatorname{trdeg}_{\mathbb Q}\mathbb Q(s,R_1(s),\dots,R_m(s))\ge m
 \qquad(s>0,\ m\ge1). \tag{246.4}
$$
Nie twierdzimy, że jest konieczna ani że jest dowiedziona. Dla algebraicznego $s$ wymusza algebraiczną niezależność wszystkich $m$ momentów. Z §1 daje wtedy $v(s)\ne0$, także na brzegu i przy zerach $C$. W dowolnym pozostałym punkcie z §3 wyklucza jednoczesne zerowanie $v$ i pochodnej. Przy sukcesie wszystkie zera wewnętrzne reszty musiałyby być wielokrotne, więc ich nie ma. Stąd (243.2) działa na poziomie minimum. Odmowy na poprzednim poziomie wyszukujemy według CCXLIII §1 i CXCIX, a istnienie minimum daje CCI.

Bez (246.4) wciąż pozostają pojedyncze relacje brzegowe oraz możliwe styki w (246.2). W szczególności ograniczenie do jednego argumentu przy $M=2$ nie rozstrzyga nawet pytania o $R_1(1)$ z wymiernym kandydatem, bo tu występuje tylko jeden moment. Dla pierwszej całki dokładną równoważność, bez przyjmowania (246.4), daje [CCXLIV](ALFA_CCXLIV.md).
