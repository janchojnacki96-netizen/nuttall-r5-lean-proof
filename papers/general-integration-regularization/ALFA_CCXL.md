# Alfa CCXL · ile danych może wymagać dokładnego testu zera

17 grudnia 2026 · [C4–C5 i C7](PLAN_ABC_PO_CXCVIII.md) · [Przedział](ALFA_CCIX.md) · [Zmienna zespolona](ALFA_CCXXIX.md) · [Dokładne styki](ALFA_CCXXXVIII.md)

**Twierdzenie lokalne do audytu.** Niech $f$ będzie dowolnym skończonym wymiernym wejściem [CLXXX](ALFA_CLXXX.md) z $k=u/v\in(0,1]$ i $f>0$ na domkniętej półosi. Niech $r\ge2$. Można efektywnie wybrać $n=2r$ składników $\phi_i$, wymierne $\delta>0$, niezerowy wektor całkowity $w$ i liczbę całkowitą $B$ o następującej własności. Piszemy
$$
 f_c=f+\sum_{i=1}^{n}c_i\phi_i,\qquad c\in[-\delta,\delta]^n .
$$
Na **każdym** odcinku równoległym do $w$ w tym pudełku najwyżej $B$ punktów może wymagać innych metod niż ścisłe osłony przedziałowe do znalezienia minimum. Dla każdej skończonej listy różnych punktów wymiernych na tym odcinku można zakończyć obliczenia z poprawnymi certyfikatami minimów poza co najwyżej $B$ punktami. Wymiar, kierunek, pudełko i ograniczenie są wspólne dla wszystkich list.

Na siatce $H^n$ punktów o jednakowym kroku w każdej współrzędnej można zatem zakończyć obliczenia, pozostawiając najwyżej
$$
 \min\{H^n,\ B\|w\|_1 H^{n-1}\} \tag{240.1}
$$
niewyjaśnionych punktów. Odsetek dąży do zera. Twierdzenie dotyczy siatki współczynników w określonym pudełku. Nie oznacza gęstości wśród wszystkich możliwych zapisów wejść CLXXX. W szczególności nie wolno przenosić wyniku z pobliskiego punktu do środka $c=0$.

## 1. Wspólny zakres testów

Niech $X(t)=\exp(b_0t^k)$ oraz $a_1,\nu_1$ opisują główny składnik CLXXX. Można wziąć $\phi_i=e^{-a_1 X}X^{\nu_1-i}$ dla $1\le i\le n$. Można też wybrać $n$ różnych wymiernych wykładników przy tej samej wadze poniżej $\nu_1$, w tym już obecne w danych. Nie zmieniamy wyrazu dominującego.

Dla $f$ szukamy poziomu $M\ge2r-2$ ze ścisłymi znakami wszystkich $T_{p,M}$ łącznie z zerem. [CCI](ALFA_CCI.md) i [CCII](ALFA_CCII.md) zapewniają zakończenie. Dla $0\le m\le M$, $1\le p\le r$ wybieramy wspólną całkowitą granicę $b>0$ w zmiennej $z=t^{1/v}$, za którą wszystkie znaki są dodatnie dla $|c_i|\le1$. W (180.1) używamy sumy osłon na moduły współczynników i niezmienionego dominującego składnika. Dowód ogona w CLXXX wymaga dodatniego pierwszego współczynnika, który tu znamy. Na zwartym $0\le z\le b$ zmniejszamy pudełko, aż potwierdzimy $f_c>0$ i sukces ze ścisłym zapasem na poziomie $M$. Jest to możliwe przez ciągłość i ścisłe znaki dla środka. Wystarczą testy dla $2\le p\le r$, $0\le m<M$.

## 2. Usunięcie tylko wymuszonej potęgi przy brzegu

Dla każdej pary $p,m$ z §1 skonstruujemy funkcję $W(c,z)$ całkowitą po $z$, wielomianową stopnia co najwyżej $p$ po $c$, o znaku $T_{p,m}(f_c)$ dla $z>0$. Przy $k=1$ bierzemy po prostu ten wyznacznik. Przy $k<1$ kładziemy
$$
 \alpha=m+k,\quad j=\min(p,\lfloor m/2\rfloor+1),\quad
 \rho=\sum_{i=j}^{p-1}(2i-\alpha),\qquad
 W(c,z)=z^{v\rho}T_{p,m}(f_c)(z^v).
 \tag{240.2}
$$
Potęga $v\rho$ jest nieujemna całkowita. Wskaźniki w wyznaczniku zaczynają się od zera. Wpis rzędu $l=i+h$ ma w zmiennej $t$ osobliwość co najwyżej $(l-\alpha)_+$ w sensie potęgi ujemnej. Istotnie po wielomianie stopnia $m$ w $I^m f_c$ pierwszą możliwą potęgą jest $t^{m+k}$ o współczynniku
$$
 \beta=\frac{(-1)^m [y]F_c(y)}{(k+1)\cdots(k+m)},\qquad f_c(t)=F_c(t^k).
$$
Dla $m=0$ iloczyn wynosi 1. Mamy
$$
 (i+h-\alpha)_+\le \tfrac12\big((2i-\alpha)_++(2h-\alpha)_+\big),
$$
ze ścisłością dla indeksów po przeciwnych stronach $\alpha/2$. Maksymalny koszt permutacji wynosi $\rho$ i wymaga zachowania obu bloków. Stąd dla $g=I^mf_c$ przy $k<1$
$$
 W(c,0)=\epsilon_p
 \det[g^{(i+h)}(0)]_{0\le i,h<j}\,
 \beta^{p-j}\det[(\alpha)_{\underline{i+h}}]_{j\le i,h<p}.
 \tag{240.3}
$$
Pusty wyznacznik wynosi 1. Ostatni czynnik jest niezerowy. Wyłączamy z wierszy $(\alpha)_{\underline{i+j}}$, a pozostałe kolumny to moniczne wielomiany kolejnych stopni w różnych liczbach $\alpha-i-j$. Niecałkowitość $\alpha$ wystarcza. Wpisy pierwszego bloku mają rzędy $\le m$. Konstrukcja [CCXXIX §1](ALFA_CCXXIX.md) daje analityczność poza 0 oraz efektywne szeregi po usunięciu biegunów. Powyższy rachunek potęg uzasadnia dokładnie, ile zer wolno pominąć bez znajomości momentów. Nie zakładamy, że (240.3) jest różne od zera dla danego $c$.

## 3. Niezależne wartości kolejnych pochodnych

Niech $h=\sum w_i\phi_i$ z chwilowo dowolnymi rzeczywistymi $w_i$. Dla każdego ustalonego $t_0>0$ i $d\le n$ mapa
$$
 w\longmapsto ((I^mh)^{(i)}(t_0))_{0\le i<d}
 \tag{240.4}
$$
jest surjekcją. To samo zachodzi w $t_0=0$ dla $k=1$, a dla $k<1$ przy $d\le m+1$.

Wystarczy użyć pierwszych $d$ składników. Każda ich niezerowa kombinacja ma najwyżej $d-1$ zer w zmiennej $X>0$ z krotnościami. Dzielimy przez dodatnią wagę i najmniejszą potęgę, różniczkujemy i stosujemy twierdzenie Rolle’a indukcyjnie. Zerowanie (240.4) wymaga zera krotności co najmniej $(d-m)_+$ w $X(t_0)$, gdy istnieją warunki lokalne. Przy $k<1$ i $t_0=0$ jest to najwyżej sam warunek wartości. Pozostałe warunki to znikanie całek $h$ z wagami
$$
 1,(t-t_0),\ldots,(t-t_0)^{\min(d,m)-1}
$$
na $t>t_0$, z pustą listą dla $m=0$. Wymaga to co najmniej $\min(d,m)$ zmian znaku we wnętrzu. Inaczej mnożymy $h$ przez wielomian z prostymi pierwiastkami w zmianach znaku, dobierając jego znak, i otrzymujemy ściśle dodatnią całkę równą 0. Łącznie potrzeba co najmniej $d$ zer, sprzeczność.

W konsekwencji dla każdego $z\in[0,b]$ współczynnik najwyższej możliwej potęgi $\lambda^p$ w $W(c+\lambda w,z)$ jest niezerowym **wielomianem w $w$**, niezależnym od $c$. Oznaczamy go $W_h(z)$. Na wnętrzu i dla $k=1$ korzystamy z (240.4) przy $d=2p-1$ i z niezerowego wyznacznika Hankela dla danych wyłącznie na antyprzekątnej. W (240.3) wystarczy $d=2j-1\le m+1$. Potrzebny ewentualnie czynnik $\beta(h)$ też jest niezerowym wielomianem, gdyż współczynniki liniowe składników są proporcjonalne do $\nu_1-i-a_1$ i nie znikają wszystkie. Iloczyn niezerowych wielomianów jest niezerowy nawet bez niezależności czynników.

## 4. Wybór jednego kierunku dla wszystkich testów

Dla każdej pary $p,m$ i kierunku $w$ bierzemy wynikant po $\lambda$ przy formalnych stopniach $p,p$
$$
 \mathcal R(c,z)=\operatorname{Res}_{\lambda}
 \big(W(c+\lambda w,z),\partial_z W(c+\lambda w,z)\big).
 \tag{240.5}
$$
Wybierzmy $z_*>b$. Wykażemy, że $\mathcal R(0,z_*)$ jest niezerowym wielomianem zmiennych kierunku. W punkcie $z_*$ macierz $A$ dla $f$ jest odwracalna przez §1. Z (240.4) można zadawać dowolnie $2p$ wartości $Y_0,\ldots,Y_{2p-1}$ dla $I^mh$ wraz z pochodnymi po czasie. Do czynnika niezależnego od $\lambda$ pierwszy wielomian to
$$
 P(\lambda)=\det(A+\lambda[Y_{i+j}]_{0\le i,j<p}).
$$

Wielomian $\det[Z_{i+j}]$ jest nierozkładalny nad $\mathbb C$. Indukcyjnie jest liniowy w $Z_{2p-2}$, a współczynnik to nierozkładalny poprzedni wyznacznik. Ten współczynnik nie dzieli wyrazu wolnego, bo przy samym $Z_{p-1}=1$ i pozostałych zerach mniejszy wyznacznik znika, a większy jest odwracalny. Start to $Z_0$. Ponieważ $A$ jest macierzą Hankela, po odwróceniu $\lambda$ podstawienie $Z_i=A_i+\lambda Y_i$ jest odwracalną zmianą zmiennych. Wielomian $P$ pozostaje nierozkładalny także przed odwróceniem, gdyż $P(0)\ne0$. Z lematu Gaussa jest nierozkładalny nad ciałem $\mathbb C(Y_0,\ldots,Y_{2p-2})$ jako wielomian w $\lambda$. Ma stopień $p$ i jest względnie pierwszy z $\lambda$ razy poprzedni wyznacznik, gdyż nie dzieli żadnego z tych czynników.

W pochodnej po $z$ współczynnik przy nowej zmiennej $Y_{2p-1}$ jest właśnie tym iloczynem razy niezerowy czynnik od zmiany czasu i normalizacji. Wobec tego drugi wielomian nie znika w żadnym pierwiastku pierwszego nad ciałem funkcji wymiernych z dołączoną niezależną zmienną $Y_{2p-1}$. To dowodzi żądanej niezerowości wynikantu. Stała normalizacja stopni nie przeszkadza, bo pierwszy stopień jest pełny.

Każde $W(0,z)$ ma na $[0,b]$ skończenie wiele zer przez analityczność i dodatni ogon. Wybieramy $w$ tak, by dla **każdej** pary $p,m$ zachodziły
$$
 W_h(0)\ne0,\qquad \mathcal R(0,z_*)\ne0,\qquad
 \min_{0\le z\le b}\big(|W(0,z)|+|W_h(z)|\big)>0 .
 \tag{240.6}
$$
Istnienie wynika z unikania skończenie wielu zer niezerowych wielomianów w $w$ przez §3 i początek §4. Można wybrać $w$ całkowity, gdyż niezerowy wielomian nie znika na całej kracie całkowitej, przez indukcję po liczbie zmiennych. Szukanie jest efektywne. Dla kolejnych wektorów równolegle próbujemy certyfikować trzy ścisłe warunki, ostatni przez pokrycie odcinka przedziałami. Nie obliczamy listy zer $W(0,z)$. Zmniejszamy wymierne pudełko, aby (240.6) nadal zachodziło z dowolnym $c$ zamiast środka w $W$ i $\mathcal R$. Czynnik $W_h$ pozostaje ten sam.

## 5. Obliczalny koszt wyjątków

Dla środka każda $\mathcal R(0,z)$ jest analityczna i niezerowa w $z_*$. W każdym punkcie $[0,b]$ ma więc jakąś niezerową pochodną skończonego rzędu, dopuszczając rząd 0. Wyliczamy skończone podziały wymierne i rzędy $q_i$ aż na każdym kawałku $J_i$ potwierdzimy
$$
 \inf_{z\in J_i,\ |c_j|\le\delta}|\partial_z^{q_i}\mathcal R(c,z)|>0.
$$
Wolno równolegle zmniejszać $\delta>0$. Taki podział istnieje przez zwartość dla środka, a skończona lista ścisłych warunków utrzymuje się w otoczeniu. Osłony wszystkich użytych pochodnych wynikają z CCXXIX §1, (240.2) oraz skończonych działań na współczynnikach. Z twierdzenia Rolle’a liczba różnych rzeczywistych zer wynikantu dla danego $c$ nie przekracza $N_{p,m}=\sum_i q_i$. Nie korzystamy tu z testu równości przy obliczaniu żadnego z $q_i$.

Na prostej $c+\lambda w$ zerowanie w $z=0$ wykluczamy kosztem co najwyżej $p$ wartości $\lambda$ przez $W_h(0)\ne0$. Każde wielokrotne zero w $0<z<b$ wymusza $\mathcal R(c,z)=0$. Dla takiego $z$ pierwszy wielomian w (240.5) nie jest tożsamościowo zerowy dzięki ostatniemu warunkowi (240.6), bo nie znikają jednocześnie wyraz stały i współczynnik $\lambda^p$. Wnosi więc najwyżej $p$ parametrów. Możemy przyjąć
$$
 \boxed{B=\sum_{m=0}^{M-1}\sum_{p=2}^r p(1+N_{p,m}).} \tag{240.7}
$$
Wynikant może mieć zera pozorne, co zwiększa osłonę i nie narusza wniosku.

Poza tym zbiorem wszystkie znormalizowane testy mają niezerowy brzeg i tylko proste zera wewnętrzne. Każda porażka ma świadka w postaci ściśle ujemnego wyznacznika, każdy sukces ma ścisłą dodatniość na zwartym odcinku po (240.2), bo proste zero wewnętrzne zmienia znak. Testy przedziałowe i ogon ustalają więc minimum ze świadectwem [CCIII](ALFA_CCIII.md). Dla listy uruchamiamy wszystkie próby równolegle i kończymy najpóźniej, gdy zostaje $B$ niewyjaśnionych punktów. Nie traktujemy ich jako dowiedzionych równości. Dodatkowe metody, np. [CCXXXVIII](ALFA_CCXXXVIII.md), mogą zmniejszyć tę liczbę.

Na siatce dzielimy indeksy na łańcuchy o kroku $w$. Pierwszy indeks łańcucha po odjęciu $w$ wychodzi przez co najmniej jedną ścianę. Dla współrzędnej $i$ jest najwyżej $|w_i|H^{n-1}$ takich indeksów. Stąd (240.1). W szczególności z dowolnych $B+1$ różnych wymiernych punktów na jednej takiej prostej znajdziemy przynajmniej jedno certyfikowane minimum.

## 6. Przykład, w którym oba wyjątki dają się rozpoznać

W prostszej rodzinie $s=(3/16)e^t$, $f_\lambda=e^{-s}(1+\lambda s)$, $\lambda\ge0$, $r=2$, wystarcza jeden kierunek. Możemy od razu pracować w zmiennej $s$, usuwając dodatni czynnik wykładniczy. Mamy
$$
 W=e^{2s}T_2(f_\lambda)=s((1+\lambda s)^2-\lambda),
 \qquad \operatorname{Res}_\lambda(W,\partial_s W)=4s^5 .
$$
Równoczesnych zer wewnętrznych nie ma. Nawias rośnie dla $\lambda>0$, a przy $\lambda=0$ wynosi 1. Na brzegu zeruje się dla $\lambda=16/9$ i $16$. W obu wyjątkach jest dodatni we wnętrzu. Ponadto $If_\lambda=e^{-s}(R_1+\lambda)$ i
$$
 e^{2s}T_2(If_\lambda)=(1+\lambda s)^2+s(\lambda-1-\lambda s)(R_1+\lambda)>0.
$$
Przy ujemnym współczynniku momentu podstawienie $1/s>R_1$ daje ścisłą dolną granicę $\lambda(1+\lambda s)\ge0$. Przy współczynniku nieujemnym znak jest bezpośredni. Tak więc minimum wynosi 1 dokładnie dla $16/9<\lambda<16$, poza tym wynosi 0. [Test](check_alfa_c45.py) odtwarza obie tożsamości i wartości kandydatów. Jest to przykład działania wynikantu na konkretnej prostej. Nie używamy go do ustalania kosztu (240.7) dla innych funkcji.

## 7. Co pozostaje do rozstrzygnięcia

Dla ustalonej wymiernej prostej w pudełku i ustalonego $r$ istnieje również niejednostajny program dla wszystkich jej wymiernych punktów. Można dołączyć skończoną tabelę wymiernych wyjątków i ich minimów. Powyższy dowód daje obliczalne ograniczenie długości tabeli, lecz nie wyznacza jej treści. Nie jest to metoda uzyskania certyfikatów w wyjątkach.

Dla zadanej funkcji $f$ w punkcie $c=0$ po usunięciu rozpoznanych czynników pozostaje pytanie o zerowy współczynnik brzegowy lub o wielokrotne zero we wnętrzu. [CCXXI](ALFA_CCXXI.md) pokazuje, że już dla $r=2$ ogólna odpowiedź wymagałaby rozpoznawania $R_1(a)=q$ dla zmiennych wymiernych $a>0,q$. Nie wykazaliśmy ani takiej procedury, ani jej niemożliwości. Nie można odrzucić właśnie tego punktu, nawet jeżeli udział nieustalonych punktów na siatce jest dowolnie mały.
