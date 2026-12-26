# Lambda XIII. Jeden test Tody ze skończonych sum po liczbach pierwszych

26 grudnia 2026 · F9 i H6 · projekt dowodu do recenzji

[Co dają same znaki Deficytu I](LAMBDA_XIIIb.md) · [Dodatnie wiersze DNR](LAMBDA_XIIIc.md) · [Kontrola](check_lambda_XIII.py) · [Wariant z tensorami](LAMBDA_XIIb.md)

**Wynik.** Omijamy oba twierdzenia tensorowe w redukcji. Potrzeba dolnego ograniczenia jednej średniej rzeczywistych wyznaczników rozmiaru dwa, choćby na podciągu. Wyznaczniki mają trzy równoważne dla tego celu realizacje. Pierwszą liczymy z jednego bloku pochodnych Deficytu I, drugą z sum po potęgach liczb pierwszych, trzecią ze skończonych sum po samych liczbach pierwszych. W ostatniej wersji osobno kontrolujemy kwadraty i wszystkie wyższe potęgi, także po wzięciu dwóch różnic.

**Status.** Dowodzimy równoważności i wyznaczamy dokładny wykładnik straty. Brak dowodu dolnego ograniczenia na całej drodze do zera. W szczególności nie dowodzimy tu bezwarunkowo RH. W §6 wskazujemy część skali, na której ograniczenie już zachodzi.

## 1. Test arytmetyczny

Parametr $k\ge 3$ jest rzędem momentu, odrębnym od indeksów $n,r$ wykresu. Połóżmy

$$
 M=\lfloor k^{1/3}\rfloor,\quad v_j=j/M,\quad a_j=1/v_j\quad(1\le j\le M),
 \qquad g_l(x)=e^{-x}\frac{x^{l-1}}{(l-1)!}\quad(x\ge0).
$$

Na każdej skali $a=a_j$ liczymy **przy tym samym odcięciu** dla $l=k,k+1,k+2$

$$
 u_l(a)=\left(1-\frac1{2a}\right)^{-l}-
 a\sum_{p\ \mathrm{pierwsza},\ a\log p\le16k}
 \frac{\log p}{\sqrt p}\,g_l(a\log p).
 \tag{1}
$$

Pierwszy wyraz to dokładnie $a\int_0^\infty g_l(ax)e^{x/2}\,dx$. Dla dowolnej rodziny $b_l(a)$ oznaczamy

$$
 B_k(b)=\begin{pmatrix}b_k&b_{k+1}\\ b_{k+1}&(1+1/k)b_{k+2}\end{pmatrix},
 \qquad T_k(b)=\det B_k(b),\qquad
 S_k(b)=\frac{k}{M}\sum_{j=1}^M T_k(b)(a_j).
 \tag{2}
$$

Siatkę i $a$ zamrażamy przy przejściu od $k$ do $k+1,k+2$. Nie trzeba szukać zer, wybierać fazy ani znać rzędu ich krotności, aby zdefiniować (1)–(2). Liczba wyrazów w (1) jest bardzo duża. Skończoność ma tu znaczenie teoretyczne.

**Twierdzenie.** Dla nietrywialnych zer $\rho=1/2+\delta+i\gamma$ oznaczmy $b_*=\sup_\rho|\delta/\gamma|$. Wtedy

$$
 \boxed{\displaystyle
 \lim_{k\to\infty}\frac1k\log(1+\max(0,-S_k(u)))=\log(1+b_*^2).}
 \tag{3}
$$

Przy $b_*=0$ mamy $S_k(u)\to1/4$. Przy $b_*>0$ zachodzi $S_k(u)<0$ dla **wszystkich** dostatecznie dużych $k$. W szczególności wystarczyłoby wykazać

$$
 \boxed{ S_k(u)\ge -1\quad\text{dla nieskończenie wielu }k.}
 \tag{4}
$$

Stałą 1 można zastąpić dowolnym wielomianem dodatnim na ogonie, nawet przez $\exp(o(k))$. Z (4) wynika $b_*=0$, a wtedy [VI §1](LAMBDA_VI.md) daje $D(n,r)>0$ dla wszystkich $n\ge0,r\ge1$. Również granica Lambda z [VIII](LAMBDA_VIII.md) znika. Twierdzenie nie zakłada żadnego z wniosków z [XII b §5](LAMBDA_XIIb.md).

## 2. Skąd biorą się dwa wiersze

Dla $a\ge1$ połóżmy $s=1/2+a(1-z)$ oraz

$$
 Q_a(z)=(1-z)\frac{\xi(s)}{\xi(1/2+a)},\qquad
 L_a(z)=-\frac{Q_a'(z)}{Q_a(z)}
 =\frac1{1-z}+a\frac{\xi'}{\xi}(s)=\sum_{l\ge1}d_l(a)z^{l-1}.
$$

Wprowadzony biegun przy $1$ ma znaną wagę. Z faktoryzacji Hadamarda funkcji $\xi$ rzędu jeden, dla $l\ge2$,

$$
 d_l(a)=1+\sum_\rho\lambda_\rho(v)^l,\qquad
 \lambda_\rho(v)=\frac1{1-v(\rho-1/2)},\qquad v=1/a.
 \tag{5}
$$

Pochodna logarytmiczna ma wyrazy stałe z regularyzacji, które znikają od $l=2$. Suma jest bezwzględnie zbieżna, bo $\sum_\rho|\gamma|^{-2}<\infty$. Uwzględniamy krotności. Brak zer rzeczywistych wynika np. z szeregu dla eta i symetrii.

Niech $h(z)=L_a^{(k-1)}(z)$. Licznik krzywizny Tody to
$hh''-(h')^2$. Dla $\tau_i=\det[h^{(p+q)}]_{p,q<i}$, $\tau_0=1$, zachodzi $\tau_i\tau_i''-(\tau_i')^2=\tau_{i-1}\tau_{i+1}$ przez różniczkowanie skrajnego wiersza i kolumny oraz kondensację Desnanota i Jacobiego. Przy $i=1$ w zerze, po podzieleniu macierzy przez $(k-1)!$ i drugiego wiersza oraz kolumny przez $k$, otrzymujemy dokładnie $B_k(d)$. Nigdzie nie dzielimy przez $h(0)$.

Kongruencja przez $\left(\begin{smallmatrix}1&0\\-1&1\end{smallmatrix}\right)$ daje dla każdej rodziny $b$, przy $\Delta b_l=b_{l+1}-b_l$,

$$
 T_k(b)=b_k\left(\Delta^2 b_k+\frac{b_{k+2}}k\right)-(\Delta b_k)^2.
 \tag{6}
$$

Właśnie dlatego w §4 trzeba kontrolować dwie różnice reszty. Samo oszacowanie jej wartości przez wielkość dążącą do zera byłoby za słabe.

## 3. Odwrócenie skali i rozdzielenie wszystkich maksimów

Mamy

$$
 |\lambda_\rho(v)|^{-2}=1-2\delta v+(\delta^2+\gamma^2)v^2 .
$$

Dla $\delta>0$ maksimum modułu wynosi $\sqrt{1+\delta^2/\gamma^2}$ i wypada w
$v_\rho=\delta/(\delta^2+\gamma^2)$. Punkt leży w $(0,1)$, co wymaga tylko elementarnego oddalenia zer od środka. Dla jasności, dla $|s-1/2|\le1$ klasyczna całka theta daje

$$
 \xi(s)=\frac12+\frac{s(s-1)}2\int_1^\infty
 (x^{s/2}+x^{(1-s)/2})\sum_{m\ge1}e^{-\pi m^2x}\frac{dx}{x}.
$$

Moduł całki jest najwyżej $2\int_1^\infty e^{-\pi x}dx/(1-e^{-3\pi})<0.03$, a $|s(s-1)|\le5/4$. Zatem $|\rho-1/2|>1$. Dla $\delta\le0$ mamy $|\lambda|\le1$.

**Przypadek wszystkich zer na prostej.** Na siatce $v\ge1/M$ mamy
$\sum|\lambda|^2\le C M^2$ oraz $\sup|\lambda|\le(1+c/M^2)^{-1/2}$ dla pewnego $c>0$. Stąd
$d_l=1+O(M^2 e^{-c' k/M^2})$ dla $l=k,k+1,k+2$, jednostajnie. Z (2) dostajemy $kT_k(d)\to1$ jednostajnie i $S_k(d)\to1$.

**Przypadek co najmniej jednej pary poza prostą.** Niech $R=\sqrt{1+b_*^2}>1$. Ponieważ $|\delta|<1/2$ i wysokości zer uciekają do nieskończoności, maksimum jest osiągnięte przez skończenie wiele par po prawej stronie. Każda ma własny punkt maksimum. Istotnie, przy ustalonym $b_*>0$ mamy $v_\rho=b_*/((1+b_*^2)|\gamma|)$, co wyznacza $|\gamma|$ i $\delta$. Identyczne zera łączymy w jedną krotność.

Wybieramy rozłączne małe domknięte przedziały wokół tych punktów. W każdym jedna para ma moduł $r(v)>1$ z jednostajną przewagą nad wszystkimi innymi i nad 1. Jest to możliwe, bo na przedziałach oddalonych od zera $\lambda_\rho\to0$ jednostajnie przy $|\gamma|\to\infty$. Poza wnętrzami przedziałów wszystkie moduły są co najwyżej $R_0<R$, gdzie można przyjąć $R_0>1$. Dotyczy to także otoczenia zera, gdyż maksima wszystkich dostatecznie wysokich zer są jednostajnie bliskie 1.

Dla pary krotności $m$ piszemy $\lambda=r e^{i\theta}$. W jej przedziale dla pewnego $\kappa<1$ mamy $d_l=m(\lambda^l+\bar\lambda^l)+O(r^l\kappa^l)$, przez jednostajną sumowalność kwadratów. Tożsamość

$$
 (\lambda^k+\bar\lambda^k)(\lambda^{k+2}+\bar\lambda^{k+2})
 -(\lambda^{k+1}+\bar\lambda^{k+1})^2
 =(\lambda\bar\lambda)^k(\lambda-\bar\lambda)^2
$$

usuwa obie szybko obracające się fazy. Dostajemy

$$
 T_k(d)=r^{2k+2}\left(-4m^2\sin^2\theta+O(1/k)+O(\kappa^k)\right).
 \tag{7}
$$

Na każdym z tych przedziałów $|\sin\theta|$ ma dodatnie minimum. Wszystkie ich wkłady są zatem ujemne od pewnego miejsca.

Najbliższy punkt siatki leży w odległości co najwyżej $1/M$ od ustalonego maksimum, więc wnosi do $-S_k$ przynajmniej $c(k/M)(R-o(1))^{2k}$. Poza przedziałami mamy $\sum|\lambda|^2\le C M^2$, zatem całkowity moduł tej części jest najwyżej $C k M^4 R_0^{2k}$. Analogiczne oszacowanie z $R$ działa globalnie. To dowodzi (3) dla $d$. Dowód pozostaje ważny w przypadku $R>1$ po dodaniu do trzech współczynników dowolnych błędów ograniczonych wielomianowo w $k$, bo na przedziałach $r$ ma minimum większe od 1. Poza nimi wystarczy zwiększyć czynnik wielomianowy.

## 4. Od potęg do samych liczb pierwszych

Dla $l\ge2$ z iloczynu Eulera i pochodnej logarytmicznej gammy wynika dokładnie

$$
 \begin{aligned}
 d_l={}&1+\left(1-\frac{1}{2a}\right)^{-l}-G_l
 -a\sum_{p,\nu\ge1}\frac{\log p}{p^{\nu/2}}g_l(a\nu\log p),\\
 G_l={}&\sum_{h\ge1}\left(\frac a{a+1/2+2h}\right)^l .
 \end{aligned}
 \tag{8}
$$

Suma po $p$ przebiega liczby pierwsze. W $\xi'/\xi$ wyraz $1/s$ skraca się z pierwszym biegunem $\tfrac12\psi(s/2)$, stąd $h=1$ jako początek sumy. Pozostałe stałe odpadają. Tu $\Re s>1$ w otoczeniu zera zmiennej $z$. Oszacowanie przez pierwszy wyraz i całkę daje $G_l\le C(1+a)\exp(-c k/a)$ na naszej siatce.

**Wyższe potęgi.** Niech $\mu$ ma atomy masy $(\log p)p^{-\nu/2}$ w $\nu\log p$ dla $\nu\ge2$. Wtedy

$$
 \mu([0,x])=x/2+O(1).
 \tag{9}
$$

Istotnie potęgi od trzeciej wzwyż mają skończoną masę, a kwadraty dają $\sum_{p\le e^{x/2}}\log p/p$. Dla kompletności, z $\log {2n\choose n}\le2n\log 2$ dostajemy $\sum_{n<p\le2n}\log p\le2n\log2$. Sumowanie na przedziałach dwójkowych daje $\sum_{p\le X}\log p=O(X)$, a po dodaniu potęg $\sum_{m\le X}\Lambda_{\rm vM}(m)=O(X)$, gdyż reszta kosztuje $O(\sqrt X\log X)$. Teraz
$\log(\lfloor X\rfloor!)=\sum_{m\le X}\Lambda_{\rm vM}(m)\lfloor X/m\rfloor$
daje po podzieleniu przez $X$ sumę $\sum_{m\le X}\Lambda_{\rm vM}(m)/m=\log X+O(1)$. Usunięcie potęg od drugiej kosztuje $O(1)$.

Zdefiniujmy $E_l=a\int g_l(ax)\,d\mu(x)-1/2$. Dla $s=0,1,2$ mamy

$$
 |\Delta^s E_k|\le C_s a k^{-(s+1)/2}.
 \tag{10}
$$

Rzeczywiście, $\Delta^s g_k=(-1)^s g_{k+s}^{(s)}$. Odejmujemy w (9) miarę $dx/2$ i całkujemy przez części. Funkcja pierwotna różnicy jest ograniczona, więc koszt wynosi najwyżej $Ca\|g_{k+s}^{(s+1)}\|_1$. Rozdzielamy $k+s$ na $s+1$ niemal równych dodatnich części. Rozkłady gamma o tych parametrach splatają się do $g_{k+s}$, co wynika z całki beta. Na każdy czynnik przenosimy jedną pochodną. Dla dużego indeksu $n$ przedłużenie zerem na ujemną półoś nie daje skoku, a $\|g_n'\|_1=2\max g_n=O(n^{-1/2})$ przez wzór Stirlinga. Nierówność dla normy splotu kończy dowód.

**Odcięcie pierwszych.** Dla $a\log p>16k$ dzielimy sumę na przedziały $m\le a\log p<m+1$, $m\ge16k$. W każdym jest najwyżej $e^{(m+1)/a}$ liczb całkowitych. Wkład jest najwyżej $C(m+1)^l e^{-m/2}/(l-1)!$. Stosunek kolejnych majorant jest mniejszy od $e^{-1/3}$ dla dużych $k$, a pierwszy wyraz jest wykładniczo mały przez Stirlinga. Dotyczy to wszystkich trzech indeksów z (1).

W konsekwencji, jednostajnie na siatce,

$$
 u_l=d_l-\tfrac12+E_l+O((1+a)e^{-c k/a}).
 \tag{11}
$$

Dla $R>1$ końcówka §3 dowodzi (3). Dla $R=1$ mamy z (10)–(11)

$$
 u_k=\tfrac12+O(k^{-1/6}),\quad
 \sqrt k\,\Delta u_k=O(k^{-1/6}),\quad
 k\Delta^2 u_k=O(k^{-1/6}).
$$

Zatem (6) daje jednostajnie $kT_k(u)=1/4+O(k^{-1/6})$, co kończy dowód twierdzenia. Wartość $1/4$ pochodzi od kwadratów liczb pierwszych. Rozpoznanie ich masy i oszacowanie różnic eliminuje potrzebę osobnej hipotezy o wyższych potęgach.

## 5. Jeden skończony blok Deficytu I

Piszemy $\Psi_m=I^m\Theta$ i $q=k-\lfloor k/(2\log k)\rfloor$. Bierzemy

$$
 W=[(-1)^{i+j}\Psi_{2q}^{(i+j)}(0)]_{0\le i,j< k+2}.
$$

Dla $0\le j<q$ mamy
$\beta_j=W_{q-j,q-j-1}$, bo $2q-(2q-2j-1)=2j+1$.
Z [Deficytu I, twierdzenie 1](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8a5e821aca448afb6df0efe987ed2c0c1dc8505/papers/deficit-asymptotics/Dowod_deficytu.tex) przy $\kappa=3/4$ dostajemy dla dużych $k$ ścisłe znaki wszystkich wiodących minorów $W$, gdyż $k+2\le q+3q/(4\log q)$. Stąd istnieje rozkład trójkątny

$$
 W=U\operatorname{diag}((-1)^i h_i)U^{\mathsf T},\qquad
 h_i=\left|\det W_{i+1}/\det W_i\right|>0,
$$

gdzie $W_i$ to początkowy blok rozmiaru $i$, $\det W_0=1$, a $U$ ma jedynki na przekątnej i zera powyżej. W szczególności dla $m=q-j$ odzyskujemy
$\beta_j=\sum_{i<m}(-1)^i h_i U_{m,i} U_{m-1,i}$.

**Dokładne zadanie na danych brzegowych.** Z tych $\beta_j$ tworzymy

$$
 E_q(w)=\sum_{j=0}^{q-1}\beta_j (2w)^{2j},\quad
 \widehat Q_a(z)=(1-z)\frac{E_q(a(1-z))}{E_q(a)}
 =\sum_{j\ge0}q_j z^j,\quad q_0=1.
$$

Skończone dzielenie trójkątne daje współczynniki $-\widehat Q'_a/\widehat Q_a$ bez obliczania pierwiastków wielomianu,

$$
 \widehat d_l=-l q_l-\sum_{i=1}^{l-1} q_i\widehat d_{l-i},
 \qquad 1\le l\le k+2 .
 \tag{12}
$$

Na macierzy $H=[\widehat d_{i+j+1}]_{i,j<N}$ kongruencja przez dolną macierz $V=[q_{i-j}]_{i,j<N}$ z $q_j=0$ dla $j<0$ ma postać

$$
 (VHV^{\mathsf T})_{ij}=[z^iw^j]\,
 \frac{w\widehat Q'_a(w)\widehat Q_a(z)-z\widehat Q'_a(z)\widehat Q_a(w)}{z-w}.
 \tag{13}
$$

Wystarczy rozwinąć różnicę podzieloną i zsumować antyprzekątne. W (13) bierzemy tyle współczynników z (12), ile potrzeba, tj. do $2N-1$. Do samego testu (2) wystarcza $k+2$. Różnicowa kongruencja (6) działa już na znormalizowanej macierzy pochodnych.

**Błąd obcięcia.** Z [VI §1](LAMBDA_VI.md) mamy $E_\infty(w)=\xi(1/2+w)/8$. Dla $|w|=q^{2/3}$ jej moduł jest co najwyżej $\exp(C q^{2/3}\log q)$, przez całkę theta z §3 i wzór Stirlinga dla rzeczywistej całki gamma. Na $|z|\le1/3$ mamy $|a(1-z)|\le 4k^{1/3}/3$. Z oszacowania Cauchy’ego dla współczynników i szeregu geometrycznego od stopnia $2q$ błąd $E_q$ jest więc najwyżej $\exp(-c k\log k)$. Na $|z|\le1/4$ tak samo ograniczamy pochodną błędu względem $z$ z mniejszym $c$.

Na większym dysku mamy $\Re s\ge7/6$. Z iloczynu Eulera $|1/\zeta(s)|\le\zeta(7/6)$, a ze wzoru Stirlinga w prawym sektorze i ciągłości na części zwartej mamy $|1/E_\infty(a(1-z))|\le\exp(C k^{1/3}\log k)$. Takie samo oszacowanie z inną stałą działa dla odwrotności obcięcia przy dużym $k$, jak również dla modułu pełnej funkcji i jej pochodnej na mniejszym dysku. W różnicy pochodnych logarytmicznych pozostaje błąd $\exp(-c' k\log k)$. Kolejne wydobycie współczynników kosztuje najwyżej $4^{k+1}$. Ostatecznie dla pewnego $c''>0$

$$
 \max_{j\le M,\,l\le k+2}|\widehat d_l(a_j)-d_l(a_j)|
 \le e^{-c'' k\log k}.
 \tag{14}
$$

W szczególności (3) i (4) działają również dla $S_k(\widehat d)$, przy czym w przypadku $b_*=0$ granica tej średniej wynosi 1. Błąd w samej średniej jest nadal superwykładniczo mały, przez (5) i $\sum|\lambda|^2\le CM^2$.

**Której informacji brakuje.** Do (12)–(14) wystarczają wartości wpisów $W$. Znaki z Deficytu I uzasadniają możliwość odtworzenia ich przez określone wyżej ilorazy i kongruencję. Nie dają jeszcze oszacowania różnic w (6) po nieliniowym dzieleniu (12). W szczególności $W$ i $B_k$ nie są tą samą formą w dwóch bazach. [XIII b](LAMBDA_XIIIb.md) dowodzi, dlaczego samo rozszerzenie pasa znaków nie uzasadniłoby takiego wniosku.

## 6. Jak małe otoczenie zera pozostaje

Zewnętrzne dane o skończonym zakresie zer wykorzystujemy **dopiero tutaj**. Niech

$$
 H=3\,000\,175\,332\,800,\qquad
 b=0.9847,\qquad V=\frac b{H^2}.
$$

Podstawy liczbowe i źródła są w [XIII c §2](LAMBDA_XIIIc.md). Dla $\delta>0$ mamy $2\delta/(\delta^2+\gamma^2)< V$. Dlatego przy $V\le v\le1$ każdy składnik (5) ma moduł podstawy ściśle poniżej 1. Nierówność jest jednostajna, bo dla $|\gamma|\to\infty$ moduły zanikają jednostajnie na tym przedziale. W konsekwencji bez założenia RH na tej części siatki mamy $kT_k(\widehat d)\to1$ oraz $kT_k(u)\to1/4$ jednostajnie.

Wystarczy zatem w (4) zachować **wyłącznie** punkty

$$
 0<v_j<V<1.094\cdot10^{-25},
$$

pozostawiając mianownik $M$. Istotnie, pozostałe wyrazy są na ogonie dodatnie. W drugą stronę przy RH wszystkie wyrazy są na ogonie dodatnie. Dla $b_*>0$ maksima z §3 leżą jeszcze bliżej zera, w $0<v_\rho<V/2$. Zmniejszenie progu do $V/2$ też wystarcza przez ten sam argument o dominacji z §3, choć wówczas nie twierdzimy, że wszystkie pominięte składniki są dodatnie.

Otrzymujemy nawet bezwarunkowo

$$
 0\le\lim_{k\to\infty} k^{-1}\log(1+\max(0,-S_k(u)))
 \le\log\left(1+\frac{b^2}{4H^2}\right)<2.694\cdot10^{-26}.
$$

Mała stała nadal dopuszcza wzrost wykładniczy. Odcinek $0<v<V/2$ rozpatrujemy w zmiennej odwrotnej skali, nie jako procent pokrycia DNR.

## 7. Interpretacja arytmetyczna brakującego porównania

Dla $x>0$ niech $y(x)=(1,ax/k)^{\mathsf T}$. Z definicji (1)–(2) mamy dokładnie

$$
 B_k(u)=
 a\int_0^\infty g_k(ax)e^{x/2}y(x)y(x)^{\mathsf T}dx
 -a\sum_{a\log p\le16k}\frac{\log p}{\sqrt p}\,
 g_k(a\log p)y(\log p)y(\log p)^{\mathsf T}.
 \tag{15}
$$

Każdy z dwóch członów jest dodatnią formą. Pierwszy odpowiada ciągłemu rozkładowi, drugi rozkładowi na liczbach pierwszych. Wystarczyłoby wykazać dolną granicę sumy wyznaczników ich różnic w (4). Nie trzeba porównywać tych miar na wszystkich funkcjach testowych. Szacowanie obu składników przez ich moduły osobno gubi kompensację wielkości $(1-1/(2a))^{-k}$. Właśnie tu kończy się zastąpienie zewnętrznego porównania nową redukcją.

Punktem wyjścia były noty projektu o teście faz Eulera i Tody, transferze krzywizny oraz DNR bez twierdzeń tensorowych. Nowy wybór środka rozwinięcia, zmienna $v$, czynnik $1-z$ i uśrednienie po siatce pozwalają zachować rozmiar dwa nawet przy remisach. Nie sprawdzaliśmy pierwszeństwa podobnych kryteriów w literaturze.

## 8. Bezpośredni zakres dodatniości testu po samych liczbach pierwszych

Możemy podać jawny przedział indeksów, na którym (4) jest spełnione z zapasem. Wynik używa (2) z XIII c, w tym skończonej weryfikacji zer. Dla każdej liczby całkowitej

$$
 \boxed{10^{36}\le k\le (9\cdot10^{24})^3
 \quad\Longrightarrow\quad kT_k(u)(a_j)>0.24\quad(1\le j\le M).}
 \tag{16}
$$

W szczególności $S_k(u)>0.24$. Indeks $k$ mierzy rząd testu, więc ten zakres nie oznacza tylu wierszy DNR. Poniżej podajemy stałe, aby odróżnić przedział rzeczywiście objęty dowodem od oszacowania asymptotycznego bez jawnego początku.

**Część po zerach.** Mamy $VM<0.99$ oraz $v\ge1/M$. Zatem

$$
 |1-v(\rho-1/2)|^2
 \ge 1+(1-VM)(\gamma^2+\delta^2)v^2
 \ge 1+1/(200M^2)
$$

z §3 i §6. Z $|\gamma|^2>3/4$ oraz rachunku z XIII c §3 mamy $\sum_\rho\gamma^{-2}<10$, bo $(2-\Re\rho)/|2-\rho|^2\ge 3/(19\gamma^2)$. W konsekwencji dla $k\le l\le k+2$

$$
 |d_l-1|\le 10M^2(1+1/(200M^2))^{-(k-2)/2}
 \le10 k^{2/3}e^{-k^{1/3}/1600}<k^{-4}.
$$

Ostatni krok widać po podstawieniu $x=k^{1/3}\ge10^{12}$, gdyż $x/1600>14\log x+\log10$ i różnica rośnie. Z porównania sumy z całką $G_l\le(1+a)e^{-k/(2a)}<k^{-4}$. W oszacowaniu odcięcia z §4 można wziąć stałą 3, a iloraz kolejnych wyrazów jest mniejszy niż $3/4$. Zatem koszt nie przekracza
$12(16k+1)^{k+2}e^{-8k}/(k-1)!<k^{-4}$.
Dla ostatniej nierówności wystarcza $(k-1)!\ge(k/e_{\rm nat})^k/k$ z $e_{\rm nat}=\exp(1)$ i $\log17<3$.

**Część arytmetyczna.** W (9) wystarcza stała 50. Rzeczywiście, sumowanie po przedziałach dwójkowych do najbliższej wyższej potęgi dwójki daje $\sum_{p\le X}\log p\le4X\log2<3X$. Następnie dla $X\ge1$ mamy
$\sum_{m\le X}\Lambda_{\rm vM}(m)\le3X+3\sqrt X\log_2 X\le9X$.
W tożsamości z silnią koszt usunięcia podłogi po podzieleniu przez $X$ wynosi zatem najwyżej 9. Porównanie całkowe daje $0\le \log X-X^{-1}\log(\lfloor X\rfloor!)\le2$. Odjęcie potęg od drugiej kosztuje najwyżej
$\sum_{n\ge2}\log n/(n(n-1))\le2\sum_{n\ge2}n^{-3/2}\le4$.
Wkład do $\mu$ od trzecich i wyższych potęg jest mniejszy niż
$4\sum_{n\ge2}\log n/n^{3/2}\le4(1+4)=20$. Wydzielamy $n=2$ i porównujemy pozostałą sumę z całką malejącej na $[2,\infty)$ funkcji, używając $\int_1^\infty (\log t)t^{-3/2}dt=4$.

W każdym z najwyżej trzech czynników splotu z §4 parametr $n$ spełnia $n-1\ge k/4$. Mamy $\|g_n'\|_1\le 2/\sqrt{n-1}\le4/\sqrt k$ z dolnego oszacowania Stirlinga. Stąd dla $s=0,1,2$

$$
 k^{s/2}|\Delta^s E_k|\le50\cdot4^{s+1} k^{-1/6}\le0.0032.
$$

Łącznie z trzema błędami mniejszymi niż $k^{-4}$ otrzymujemy
$|u_k-1/2|,\sqrt k|\Delta u_k|,k|\Delta^2u_k|<0.004$
oraz $|u_{k+2}-1/2|<0.004$ przez dwukrotne użycie różnic. Z (6)

$$
 kT_k(u)>0.496(0.496-0.004)-0.004^2>0.24,
$$

co dowodzi (16). W przedziale tym siatka jeszcze nie dochodzi do ewentualnego maksimum z §3. Przejście poza każdy skończony próg pozostaje otwarte.
