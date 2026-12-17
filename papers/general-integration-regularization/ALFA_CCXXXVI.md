# Alfa CCXXXVI · obliczalny koszt macierzy i pięciu pochodnych

17 grudnia 2026 · [Reguły Z, T, W](ALFA_CCXXXIII.md) · [XX](ALFA_XX.md) · [XXIII](ALFA_XXIII.md) · [CXIII](ALFA_CXIII.md) · [Wynik](ALFA_CCXXXVII.md)

**Zakres.** Wykorzystujemy dokładne tożsamości macierzy, skoków i orientacji XX §3 oraz XXIII §§2,4. Poniżej pokazujemy jak ustalić początek wymaganych osłon na drogach [CCXXXIV](ALFA_CCXXXIV.md) i [CCXXXV](ALFA_CCXXXV.md). Przyjmujemy $X=\log q$. Wszystkie stałe w $O_{\rm pol}$ liczymy przed użyciem W.

## 1. Skończona droga, również z parametrem czasu

Oznaczmy przez $f_q$ dokładną amplitudę po wyłączeniu $e^{-qV[0]}$ i przez $f_0$ jej model z (36.8). Mamy grubość rury $H\ge c/(1+X)$, zapas kąta $\chi\ge c/(1+X)$ i $\eta=\sup|f_q-f_0|=O_{\rm pol}(q^{-1/5})$. W modelu trzech okien wymuszamy też $p\ge3$ przez $p/q\ge\lambda_0$. Wybieramy
$$
 d_0=(1+X)^{-8},\qquad \rho_A=(1+X)^{-12}.
$$
Przez W wymuszamy $10 C\rho_A<\min(H,\chi,d_0)$ ze stałą $C$ większą od osłon kart i ich odwrotności, $10d_0$ mniejsze od odstępów dróg perturbacji od $K$, oraz $\eta\sup |1/f_0|<1/4$. Te odstępy to co najmniej stała razy $\varepsilon^6$ w CCXXXV i stała na odrzuconych wysokich pionach. W razie potrzeby powiększamy $C$ o stałe poniższych konstrukcji. Na osi rzeczywistej $f_q$ jest rzeczywiste przez symetrię i dodatnie przez ostatnią nierówność.

**Czynnik skalarny.** Stosujemy na skończonej drodze $f_q e^{-vw}$. W modelu ruchomym wystarczy $v=0$. W modelu przy zerze dopuszczamy $\operatorname{dist}(v,[0,D/h])\le1$ przy stałym $D$. Z (69.1), przez rozwiązanie skalarnego skoku dla funkcji liniowej,
$$
 D_v=D[f_q]\exp(-v(w-T(w))/2).
$$
Zakres zespolony dotyczy tu jedynie macierzy odniesienia. Z Z otrzymujemy osłony $f_0,1/f_0$ na stałym otoczeniu. Logarytm kontynuujemy z przecięcia z dodatnią osią. Wzór XX §3 po odjęciu wartości w punkcie daje
$$
 \|\log(D[f_q]/\mathcal D)\|_\infty\le C_D\eta/H .
$$
Istotnie logarytm $f_q/f_0$ ma moduł $\le2\eta\sup|1/f_0|$. Na odległościach do $H/4$ dzieloną różnicę ograniczamy przez $4/H$ razy tę osłonę z Cauchy'ego na mniejszej rurze, dalej przez $8/H$ razy osłonę. Mnożymy przez ograniczenie $|T|$ na podwojonym obszarze i $\int_K |ds/T_+(s)|/\pi$ z Z, powiększając o składnik lokalny. Na zewnątrz wystarcza osłona $T(w)/(s-w)$, regularna w $1/w$. Tak samo z ustaloną rurą dla $f_0$ otrzymujemy obie osłony $\mathcal D^{\pm1}$. Czynniki $e^{\pm g}$ kosztują co najwyżej stałą razy odwrotność pierwiastka czwartego stopnia z odległości od bliższego końca.

**Skok w skali Airy'ego.** Zdejmujemy stałą diagonalną $D_v(\infty)^{\sigma_3}$ jak w CXIII §2. W dopasowaniu na $|L_A|=\rho_A$ występuje iloraz $f_q^{1/2}D[f_q]^{-1}e^{-vT/2}$ i odwrotność. Z T mamy $|T|\le C_T\sqrt{\rho_A}$. Wymuszamy $(D/h+1)C_T\sqrt{\rho_A}<1$, zatem obie osłony mnożymy najwyżej przez 2. Dolną kartę odbijamy z parametrem $\bar v$.

W tabeli XX każda obrócona funkcja Airy'ego ma argument $z$ o $|\arg z|\le2\pi/3$. Dla $\xi=2 z^{3/2}/3$ w rozwinięciach [DLMF 9.7.5–6](https://dlmf.nist.gov/9.7#ii) po wyłączeniu czynników wiodących błąd po wyrazie 1 dla funkcji i pochodnej jest co najwyżej $4/|\xi|$. Istotnie [9.7.17](https://dlmf.nist.gov/9.7.E17) przy $n=1$ daje mnożnik najwyżej $1+\chi_{\rm DLMF}(1+\sigma)$, $\sigma=0,1/6$, a $|u_1|=5/72$, $|v_1|=7/72$ według [9.7.2–3](https://dlmf.nist.gov/9.7#i). Wystarcza nawet $\chi_{\rm DLMF}(1+\sigma)<5$ przez całkę gamma lub Z. Przy $|z|=q^{2/3}\rho_A$ wstawiamy $6/(q\rho_A^{3/2})$ w każdy z czterech wpisów po wyłączeniu potęg i wykładników. Mnożymy przez osłony $B_A^{\pm1}$, czynników skalarnych i dwóch macierzy hiperbolicznych, każda kosztem $\le C\rho_A^{-1/4}$. Otrzymujemy $C_1/(q\rho_A^2)$ w (20.4). Przy odwrotnym skoku wymagamy błędu $<1/2$ i podwajamy osłonę. W klinie przeniesienia skoku i na pozostałych drogach dochodzi osłona
$$
 C_2 \rho_A^{-1/2}\exp(C_3(1+D/h)-c q\chi\rho_A^{3/2}).
$$
Wynika z osłon $\Re\varphi$ w CCXXXIII, $\Re\varphi\ge c\rho_A^{3/2}$ na brzegach soczewki i ograniczoności $w,T$ na skończonej drodze. Stałą $C_3$ wystarczy wziąć większą od $4\sup(1+|w|+|T|)$ na tych drogach. Pierwszej osłony nie mnożymy przez ten rosnący czynnik.

**Norma operatora.** Wystarcza osłona wielomianowa. Podajemy sposób wyliczenia stałej bez potrzeby optymalnej (23.1). Bierzemy brzegi z XXIII §3. W karcie po wyjściu z okręgu są to odcinki $-x\pm i\sqrt3\rho_A/2$. W środku przechodzimy do odległości normalnej $\pm\rho_A$ przy pomocy interpolacji wypukłej z funkcją $10t^3-15t^4+6t^5$ na stałym odcinku $[0,1]$ po przeskalowaniu. Dolne granice na odsunięcie podzielone przez $\rho_A$ wynikają z niezerowej pochodnej odwrotnej karty na ujemnej osi i T. Kąty okrąg–brzeg i okrąg–wyjście są poprzeczne, z modułem składowej promieniowej co najmniej $1/3$ w karcie po zmniejszeniu $\rho_A$. Kąt pomiędzy wyjściem i brzegiem na zewnątrz okręgu jest oddzielony od zera przez sektory z XXIII. Daje to następujący rachunek.

- Tniemy w węzłach oraz na łuki długości w skali $\rho_A$ między $b_1$ a $2b_1$ na dłuższych odcinkach, rozkładając długość równomiernie. Na okręgach odległości między węzłami w tej skali są oddzielone od 0. Z i T dla kart dają ograniczenie krzywizny $C_b$ w skali $\rho_A$. Wybieramy $b_1$ mniejsze od $1/(20(1+C_b))$ i od stałej poprzeczności podzielonej przez $20(1+C_b)$. Liczba części wynosi najwyżej $C_4/\rho_A$ z długości i liczby węzłów.
- Po przeskalowaniu i parametryzacji długością na jednej części moduł różnicy jądra i $1/(t-s)$ jest $\le 2 C_b$ przez rozwinięcie Taylora. Dla części stykających się odległość jest $\ge c_b(s+t)$ od wspólnego węzła w tych parametrach, przez osłonę kąta i krzywizny. Na pozostałych parach mamy odstęp $\ge c'_b$ w tej skali. Na tym samym wykresie używamy dolnej granicy cięciwy i długości pominiętego kawałka. Dla przeciwległych brzegów używamy różnicy odległości normalnych i dolnej granicy w (23.2) przed odjęciem jąder. W kartach końcowych wystarczają odległości promieni i prostych w skali 1, po podziale przy węzłach, oraz osłona odwrotnego przekształcenia. Poza wspólnymi kartami używamy Z na rozdzielonych częściach. Stałe można zmniejszać, aż na krótkich odcinkach błąd Taylora będzie mniejszy niż połowa granicy liniowej, a na pozostałych Z potwierdzi zapas.
- Z normy $\pi$ nieznormalizowanej transformaty Hilberta i testu Schura z $\int_0^\infty t^{-1/2}/(s+t)\,dt=\pi s^{-1/2}$ wynika osłona na każdy blok przez $2+\pi+4b_1 C_b+\pi/c_b+2b_1/c'_b$ po ewentualnym dalszym podziale. Sumujemy po wszystkich parach i dodajemy $1/2$ na wartość brzegową. Otrzymujemy $C_5/\rho_A^2$.

Niech $J$ oznacza sumę obu osłon skoku, z uwzględnieniem odwrotności. W wymusza $C_5 J/\rho_A^2<1/2$. Teraz argument wiersza jednorodnego XXIII §4 daje nieosobliwość. Dla macierzy znormalizowanej przez $I$ norma $L^2$ odchylenia wartości brzegowej od $I$ jest $\le2 C_5\sqrt{\operatorname{length}} J/\rho_A^2$. W pierwszej kolumnie na wyjściach skok pomniejszony o $I$ anuluje dokładnie kolumnę zewnętrzną. Po odjęciu wartości w punkcie osłona w odległości $\ge d_0$ od $K$ kosztuje co najwyżej $C d_0^{-5/4}$ razy normę $L^1$ gęstości, jak w XXIII §4. Stałą liczymy przez koszt $4/d_0$ pochodnej na mniejszym dysku i $2/d_0$ poza nim. Dla jądra po odjęciu kolumn przy przekątnej dochodzi czynnik $\le C d_0^{-5/4}$. Wszystkie straty są wielomianowe w $1+X$.

To dowodzi z obliczalnymi stałymi
$$
 e^{-v(w+z)/2}K_{q,v}(w,z)
 = e^{-v(T(w)+T(z))/2}
 \left[K_*(w,z)+O_{\rm pol}(q^{-1/5})\right]. \tag{236.1}
$$
Na osi czasu do $D/h$ pochodna rzędu $j\le5$ błędu **wewnątrz nawiasu** kosztuje $\le 2^j j!$ przez Cauchy'ego w $v$. Pochodna przestrzenna w oknach kosztuje $4/d_0$ przy odpowiednim zmniejszeniu odstępu. Dla CCXXXIV zostaje tylko ogon o wariacji $R$ mniejszej od dowolnej zadanej potęgi odwrotnej. Przy osłonie jądra $L_*$ z (236.1) wymuszamy $L_*R<1/4$. Suma od rzędu 1 jest najwyżej $1/3$ przez rozwinięcie po permutacjach. To wystarcza do wykluczenia zera.

## 2. Trzy okna i skończona reszta

Stosujemy CCXXXV przy $|z_J|\le2$, $Z\le h^{-M}$ i zaniedbywalnych wcześniejszych wagach. W modelu ruchomym przyjmujemy $v=0$. W modelu zamrożonym wszystkie drogi są z $\theta=0$. Mnożymy miary przed normalizacją przez $e^{-vw}$ dla rzeczywistego $0\le v\le D/h$. Odwrócenie daje $(x-v/q)_+^{m-1-i-j}$, czyli dokładnie czas $T_0(0)v/q$. Obrót CCXXXV zachowuje osłony dla $x\le0$, a pięć pochodnych w momentach jest legalnych przy $m\ge2r+4$.

W wyznaczniku z (236.1) wynosimy oba czynniki zewnętrzne do miary, dając **jeden** czynnik $e^{-v T(w)}$ na punkt. W oknach złożonych $\Re T=O_*(h^2)$ z karty i T, w oknie rzeczywistym $T>0$. Na reszcie $\Re w\ge0$ i $|T-w|$ jest ograniczone z Z i rozwinięcia w nieskończoności. Zatem poza oknami koszt pochodnych wynosi najwyżej $C q^{C'}(1+|w|)^5$, bo $1/h\le2 k_+ X$. Zwiększamy $N'$ w CCXXXV o $\lceil C'\rceil+2$. Nie używamy zespolonego czasu na nieograniczonych pionach.

Do kontroli wszystkich pochodnych jednocześnie używamy normy $\sum_{j=0}^5\sup|\partial_v^j|/j!$, z nierównością iloczynu przez Leibniza. Przy miarach koszt osłaniamy całką takiej normy gęstości. Niech $L_*\ge1$ ogranicza w tej normie jądro w nawiasie, jego pierwszą pochodną w oknach w każdej zmiennej i model. Niech $M_*\ge1$ ogranicza łączną wariację trzech okien po włączeniu czynnika czasu, $R_*$ wariację reszty. Można wziąć $L_*,M_*$ wielomianowe w $1+X$, $R_*\le q^{-2}$ po W. Przyjmijmy
$$
 W_*=4q^{-2/5},\quad A_*=4L_* M_*,\quad
 x_*=A_*\max(W_*,R_*),\quad x_*<1/2.
$$
W każdym obsadzonym oknie pozostawiamy jeden wiersz i odejmujemy go od pozostałych. Każdy dodatkowy wiersz kosztuje czynnik $W_*$ przez średnicę odcinka. Punkt spoza okien kosztuje $R_*$. Po rozwinięciu wyznacznika i skróceniu $n!$ jest co najwyżej $4^n$ wyborów etykiet. Dla $n\le3$ suma pominiętych wyrazów z co najmniej jednym takim czynnikiem kosztuje najwyżej $3 A_*^3\max(W_*,R_*)$. Dla $n\ge4$ dostajemy szereg $A_*^3\sum_{j\ge1}x_*^j$. Użycie sumy nieskończonej jest tylko osłoną dokładnego skończonego rozwinięcia.

Dla pozostałych składników zamrażamy oba argumenty jądra. Błąd na wpis to najwyżej $2L_* W_*+\eta_*$, z $\eta_*$ osłoną w nawiasie (236.1) w użytej normie. Po teleskopowaniu iloczynów błędy są ograniczone przez $9 A_*^3(2L_* W_*+\eta_*)$. W masach okien zamrażamy $e^{-vT(w)}$ przez jego pochodną przestrzenną z T na tym samym odcinku. Stosujemy następnie CCXXXV §§3–4. Przejście od błędu masy pomnożonej przez przekątną do błędu samej masy kosztuje $1/|K_{*,ii}|$, obliczalnie wielomianowe także przy $u_*$ przez $\kappa\asymp s^2$. Dla maksymalnego błędu masy $\Delta_*$ w tej normie powiększamy $M_*$ do osłony także mas zastępczych. Teleskopowanie w co najwyżej trzech czynnikach daje dodatkowy koszt $9 A_*^3\Delta_*$. Przywrócenie każdej z pięciu pochodnych kosztuje najwyżej $120$.

Zatem przy $\delta=\min(1/5,k_-/2)$ błąd wynosi $O_{\rm pol}(q^{-\delta})$. Obliczamy wspólną majorantę $C(1+X)^j$ według powyższych działań i wymuszamy $C(1+X)^j<e^{\delta X/2}$ przez W. Bierzemy
$$
 \alpha=\alpha_1=\delta/2 . \tag{236.2}
$$
Pozostały wyznacznik ma rozmiar trzy z iloczynami diagonalnymi $z_J e^{-v\zeta}$, jego sprzężeniem oraz $(-1)^p\sigma Z e^{-v\tau}$ w modelu zamrożonym, gdzie $\zeta=T(w_{*,J})$, $\tau=T(u_*)$. W ruchomym używamy $Z_\theta$ i $v=0$ z odpowiednimi węzłami. Dokładne dopełnienie Schura [XLVII §2](ALFA_XLVII.md) daje (47.5) i (113.1) z tymi wykładnikami. Przy braku skoku jego masę wstawiamy jako zero. Nie dzielimy przez blok dwóch siodeł. Obliczenie znaku odniesienia i wybór stałych dla parametrów zawiera [CCXXXVII](ALFA_CCXXXVII.md).
