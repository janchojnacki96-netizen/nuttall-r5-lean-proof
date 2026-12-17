# Alfa CCXXI · równość momentu z dwóch pytań o minimum

17 grudnia 2026 · [C4–C5](PLAN_ABC_PO_CXCVIII.md) · [Pierwsza redukcja](ALFA_CCX.md) · [Tożsamość](ALFA_CC.md) · [Test](check_alfa_ccxxii.py)

**Twierdzenie.** Dla wymiernych $a>0$, $q$ i ustalonego całkowitego $m\ge1$ można efektywnie skonstruować dwie dodatnie funkcje jednej wagi z wymiernymi danymi z CLXXX, dla których
$$
 m_{f_\sigma}(2)\in\{m,m+1\},\qquad
 m_{f_\sigma}(2)=m\ \Longleftrightarrow\
 \sigma(R(a)-q)\le0,\qquad \sigma\in\{1,-1\}. \tag{221.1}
$$
Tutaj $R$ jest z CCIV. Można wskazać z góry brzeg albo styk we wnętrzu. Dla $m=1$ wystarcza $f=e^{-s}P(s)$ bez dodatkowego czynnika, $s=Ae^t$. Dla ogólnego $m$ dopuścimy $s^{-N}$ z całkowitym $N>0$. Odpowiedź $(m,m)$ rozpoznaje równość, nawet jeśli procedura podaje wyłącznie minimum. Nie zakładamy, że jakakolwiek równość dla tych argumentów zachodzi.

## 1. Funkcja z dokładnie jednym zerem testu

Piszemy $D=s\partial_s$, $u=s-a$, $d=2$ na brzegu i $d=3$ we wnętrzu, $Q=\sum_{j=0}^d u^j/j!$. Zaczynamy od **poziomu docelowego** $g=e^{-s}s^{-N}Q$. Wówczas
$$
 H=-D\log g=N+\frac{s u^d}{d!\,Q},\qquad
 T_2(g)=(Dg)^2-gD^2g=g^2 s H_s .
$$
Dla $u>0$ mamy $dQ-uQ'>0$, więc $H_s>0$. W zerze $u$ mamy $H(a)=N$ i $H_s$ znika dokładnie do rzędu $d-1$. Przy $d=3$ po lewej $H_s>0$ w dostatecznie małym otoczeniu. Bierzemy $A=a$ dla brzegu lub wymierne $0<A<a$ bliskie $a$ dla wnętrza, z $Q>0$ na całej półosi $s\ge A$.

Można dobrać $N$ tak, by $f^0=(-D)^m g>0$ dla wszystkich $s\ge A$. Po wyłączeniu $e^{-s}s^{-N}$ otrzymujemy $(N+s-D)^m Q=(N+s)^m Q+O_m((N+s)^{m-1}Q)$ jednostajnie. Istotnie po rozwinięciu każdy wyraz poza głównym ma najwyżej $m-1$ czynników $N+s$ lub ich dodatnich pochodnych $D^j(N+s)=s$, a ilorazy $D^jQ/Q$ są ograniczone. Można szukać $N$ kolejno testując wielomiany. Po całkowaniu wstecz wszystkie pośrednie funkcje są dodatnie przez zanik w nieskończoności.

**Wariant wielomianowy dla $m=1$.** W tym wariancie w miejsce $s^{-N}Q$ bierzemy wielomian $Q_l(u)$ stopnia $d$, ucięcie Taylora $e^u(1+u/a)^{-l}$ do rzędu $d$, z małym dodatnim wymiernym $l$. Wszystkie współczynniki $q_j$ są dodatnie przez ciągłość przy $l=0$. Mamy dokładnie
$$
 H=l+\frac{u^d(C_l+q_d u)}{Q_l},\qquad
 C_l=q_{d-1}+(a-l-d)q_d>0
$$
przez równanie $(s-l)Q_l-sQ_l'$ i $C_0=a/d!$. Zatem znaki $H,H_s$ i rząd zera są jak wyżej. Dla $m=1$ wystarcza $H>0$.

## 2. Sterowanie z obu stron przy niezmienionych pochodnych

Oznaczmy $b^0=-Dg=Hg$. W punkcie $a$ mamy $b^0>0$, $Db^0=-H(a)^2g(a)<0$. Dla każdej orientacji bierzemy
$$
 P_\sigma(u)=\sigma u^4/a^4+(u+a)(c_\sigma u^4+u^5).
$$
Wybieramy wymierne $c_\sigma$ przez
$$
 \int_0^\infty \frac{e^{-v}P_\sigma(v)}{a+v}\,dv
 =\sigma(R(a)-q).
$$
Jest to jawny rachunek wymierny. Po podzieleniu $v^4$ przez $v+a$ zostaje reszta $a^4$, część wielomianowa całkuje się do $6-2a+a^2-a^3$, zatem
$$
 c_\sigma=\frac{-\sigma q-\sigma(6-2a+a^2-a^3)/a^4-120}{24}.
$$
Współczynnik najwyższej potęgi $P_\sigma$ jest dodatni dla obu znaków. Dla małego wymiernego $\epsilon>0$ kładziemy
$$
 b=b^0+\epsilon e^{-s}P_\sigma(u),\qquad f_\sigma=(-D)^{m-1}b,\qquad
 g_m=I b,\quad (I b)(s)=\int_s^\infty b(x)\frac{dx}{x}.
$$
Rzeczywiście $g_{m-1}=b$ przez zanik wszystkich pochodnych w nieskończoności. W $a$ wartości $b,Db,D^2b,D^3b$ nie zależą od $\epsilon$. Mamy dokładnie
$$
 T_{2,m}(a)=b(a)^2+(Db)(a)\,g_m(a)
     =\epsilon e^{-a}(Db^0)(a)\,\sigma(R(a)-q). \tag{221.2}
$$
Na brzegu używamy ciągłości. Przy styku we wnętrzu dodatkowo trzeba utrzymać położenie minimum dla **każdego** $\epsilon$.

Z (200.1)
$$
 D(T_{2,m}/b)=-T_2(b)g_m/b^2.
$$
Przy $\epsilon=0$ lewa strona ma w $a$ dodatnią wartość dla $d=2$, a dla $d=3$ proste zero z dodatnią pochodną. Zatem po prawej $T_2(b^0)$ jest ujemny tuż za $a$ i przy $d=3$ zmienia znak z plusa na minus w $a$. Wartość i pierwsza pochodna $T_2(b)$ w $a$ są zachowane. Iloraz zachowuje lokalne minimum w tym samym punkcie, łącznie z przypadkiem gdy (221.2) znika. Poziom $m-1$ zawodzi w obydwu konstrukcjach. Przy równości zero $T_{2,m}$ ma rząd 1 na brzegu i 2 we wnętrzu.

## 3. Zakończenie konstrukcji bez rozstrzygania równości

Wszystkie wybory można wykonywać poniższymi testami ścisłymi.

1. Dobieramy $N$ albo $l$ oraz $A$ według §1, testując znaki wymiernych wielomianów po wyłączeniu czynników dodatnich. Funkcje $f^0$ i $(-D)^{m-1}(e^{-s}P_\sigma)$ mają po wyłączeniu $e^{-s}s^{-N}$ wielomiany o dodatnich współczynnikach wiodących, w wersji wielomianowej $N=0$.
2. Istnieje obliczalne wspólne $S>a$ z $f_\sigma,T_2(f_\sigma)>0$ dla $s\ge S$ i $\epsilon\ge0$. Dla każdego z dwóch wielomianów $F_j$ z punktu 1 bierzemy $S$ tak duże, by $F_j>0$, $|D F_j|/F_j,|D^2 F_j|/F_j\le C$ przez porównanie wyrazów z najwyższym. Dla ich sumy $F_0+\epsilon F_1$ te same nierówności przechodzą przez dodatnie wagi. Wystarcza powiększyć $S>C$, bo $-D^2\log f_\sigma\ge s-C$. Z (196.2) wszystkie potrzebne poziomy są ścisłe na tym ogonie.
3. Na $[A,S]$ sprawdzamy ścisłą dodatniość $f_\sigma$ i znak $T_2(b)$ w małym stałym otoczeniu $a$ jak w §2. Przy $d=3$ po wyłączeniu znanych czynników dzielimy wielomian przez $a-s$. Wystarczy wybrać otoczenie najpierw dla $\epsilon=0$. Także dla wszystkich małych $\epsilon>0$ testy przejdą przez zwartość.
4. Na dopełnieniu otoczenia w $[A,S]$ wymagamy $T_{2,m}>0$, a na **całym** $[A,S]$ wymagamy $T_{2,m+1}>0$. Dla $\epsilon=0$ pierwsze wynika z §1, drugie z (196.2) i ścisłego znaku na ogonie. Są to dodatnie minima na zwartych zbiorach. Pozostają dodatnie po dostatecznie małej perturbacji przez liniowość całek i ciągłość. Ścisłe osłony można sprawdzić przedziałami. Po podstawieniu $x=s+v$ w $I$ oraz $I^2$ całkujemy na skończonym odcinku z jawnym ogonem przez $\log(1+v/s)\le v/A$ i wielomian razy $e^{-v}$. Na odcinku wystarczą sumy z przedziałami i podział również w $s$. Szukanie po $\epsilon=2^{-j}$ i precyzji prowadzimy po przekątnych, by nie czekać na test fałszywy lub nieścisły.

Dla obu znaków istnieją takie wybory, bez badania wartości (221.2) podczas konstrukcji. Pierwszy rozmiar jest ściśle dodatni, a (67.1) dopuszcza słaby znak ostatniego. Dziedziczenie przez całkowanie wyklucza wcześniejszy sukces. To kończy dowód (221.1).

**Znaczenie.** W CCX obie parametryzacje dawały ten sam kierunek porównania. Tutaj odwrócenie kierunku odbywa się wewnątrz tej samej klasy dodatnich funkcji. Dla $m=1$ nawet algorytm zwracający jedynie minimum dla dodatnich wielomianów jednej wagi rozstrzygałby równość $R(a)=q$. Dla $m>1$ zakodowaliśmy nadal pierwszy moment. Dla rzeczywistej drugiej całki z wielomianem dochodzi kolejny moment opisany w [CCXXII](ALFA_CCXXII.md).
## 4. Osiem certyfikatów wielomianowych

Dla $m=1,a=1,l=1/10,\epsilon=10^{-90}$ bierzemy $A=1$ dla $d=2$, $A=9/10$ dla $d=3$. We wszystkich przypadkach $f_\sigma=e^{-s}(s(Q_l-Q_l')+\epsilon P_\sigma)$ z $u=s-1$. [Weryfikator](check_alfa_ccxxii.py) korzysta z dokładnego rachunku wielomianowego oraz przedziału $59/100<R(1)<3/5$ wyznaczonego metodą CCX.

| $d$ | $q$ | $m_{f_+}(2)$ | $m_{f_-}(2)$ |
|---|---|---|---|
| 2 | $59/100$ | 2 | 1 |
| 2 | $3/5$ | 1 | 2 |
| 3 | $59/100$ | 2 | 1 |
| 3 | $3/5$ | 1 | 2 |

Wielomian znaku $T_{2,0}$ z CCX ma po prawej od $u=0$ dokładnie jedno różne zero, w $(0,3)$, i znak ujemny przy małych $u>0$. Na lewo dla $d=3$ ma znak dodatni z prostym zerem w 0. Zatem wystarcza (221.2) i (200.1). Dla poziomu 2 przy $s\ge4$ działa ścisłość na ogonie z (196.2). Dla $A\le s\le4$ najpierw kładziemy $\epsilon=0$ i ograniczamy w (196.2) całkę wyznaczającą $T_{2,2}$ do $4\le x\le5$. Mamy
$$
 T_{2,2}^0(s)\ge g_1^0(s)
 \int_4^5 \frac{T_{2,1}^0(x)g_2^0(x)}{g_1^0(x)^2}\,\frac{dx}{x}.
$$
Tu $g_1^0(s)\ge e^{-4}/100$, $T_{2,1}^0(x)\ge e^{-10}/10$ z $dQ_l-uQ_l'\ge d$ oraz $C_l>1/10$, a $g_2^0(x)\ge e^{-6}/6$ przez całkowanie od 5 do 6. Funkcje $f,g_1,g_2$ przy zerowym parametrze oraz ich pochodne po $\epsilon$ mają moduł $\le10^6$ na półosi. Dla $f$ wystarcza $20e^{-s}(1+s)^6$, dla całek całkujemy tę majorantę z mnożnikiem co najwyżej $10/9$ przez $1/x,\log(x/s)/x\le1/A$. Stąd
$$
 T_{2,2}^0(s)>(3^{26}100^2\cdot10\cdot6\cdot5\cdot10^{12})^{-1}
 >6\cdot10^{12}\epsilon .
$$
Ostatni wyraz ogranicza zmianę $g_1^2-fg_2$ przez liniowość poszczególnych funkcji. To kończy certyfikację obu możliwych wyników. Żaden z ośmiu przykładów nie zakłada równości momentów.
