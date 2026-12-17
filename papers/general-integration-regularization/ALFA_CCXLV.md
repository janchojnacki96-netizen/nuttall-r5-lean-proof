# Alfa CCXLV · jak zakodować równanie całkowe w dwóch minimach rzędu 2

17 grudnia 2026 · [Twierdzenie i oznaczenia](ALFA_CCXLIV.md) · [Test algebraiczny](check_alfa_ccxlvi.py) · [Plan](PLAN_ABC_PO_CXCVIII.md)

**Wynik do audytu.** Udowodnimy implikację $2\Rightarrow3$ z CCXLIV. Algorytm minimum potrzebny jest tylko dla dodatnich wymiernych wejść $k=1$ w rzędzie 2, z obietnicą odpowiedzi 1 albo 2. Rozszerzamy [CCXXI](ALFA_CCXXI.md) na niewymierne punkty styku i niewymierne wartości porównawcze. Na jeden dodatni pierwiastek wystarczają najwyżej dwa pytania o minimum. Zakończenie w przypadku dokładnej równości jest częścią redukcji. Wszystkie pytania o minimum w tym twierdzeniu są założoną operacją.

## 1. Plan algorytmu i testy ścisłe

Używamy $\mathcal A,D,P,h,J,B$ z (244.1). Dla wygody zapewniamy $h\in Y^2\mathcal A$. W razie potrzeby zastępujemy $b$ przez $b/2$, a stare $Y$ przez $Y^2$, wybierając z rozkładu $P(X,Y^2)$ właściwy czynnik przez izolację z CCXLIV §2. Wystarczy rozpatrzyć listę pierwiastków tego czynnika. Wartości $J,B$ na rzeczywistym wykresie się nie zmieniają.

Niech $\alpha_1<\cdots<\alpha_N$ będą wszystkimi dodatnimi pierwiastkami $P$ na wykresie. Rozpatrujemy je od prawej do lewej, aż do szukanego punktu. Przy $\alpha_i$ znamy już wszystkie trafienia wśród $j>i$. Wybieramy wymierne $A$ poniżej $\alpha_i$ i powyżej $\alpha_{i-1}$, dla $i=1$ wystarczy $0<A<\alpha_1$. Ustawiamy $x=Ae^t$.

Równolegle szukamy ścisłego rozdzielenia $J(\alpha_i)$ od $B(\alpha_i)$ oraz dwóch konstrukcji dla $c=1,-1$. Każda ma postać
$$
 G=V+cJ,\qquad f=-DG=-DV+ch,\qquad V\in Y\mathcal A .
$$
Przez zanik w nieskończoności $G=If$. Piszemy $F_0=V+B c$, gdzie $B$ jest funkcją wymierną, i wymagamy w każdym pierwiastku $P$ na wykresie
$$
 f^2+(Df)F_0=0,\qquad fD^2f-(Df)^2=0. \tag{245.1}
$$
Sprawdzamy to dokładnie przez podzielność po usunięciu mianowników. Przy $j=i$ oraz w znanych trafieniach po prawej wymagamy ponadto $Df<0$ w punkcie i $D T_2(f)<0$ w jego małym otoczeniu. Tu $T_2(f)=(Df)^2-fD^2f$. Wybieramy rozłączne otoczenia we wnętrzu półosi. Na pozostałej części wymagamy $T_2(G)>0$. Na całej półosi żądamy $f>0$ oraz $T_2(IG)>0$.

Są to testy efektywnie potwierdzalne przy ścisłych znakach. Wystarczą odcięcia CLXXX, izolacja CCXLIV §2, obliczalne całki i osłony przedziałowe na zwartych przedziałach. Do kontroli $f$ można też użyć CXCIV. Szukamy równolegle po wymiernych wielomianach Laurenta, wymiernych końcach otoczeń i dokładnościach. Z (245.1) oraz $D T_2(f)<0$ wynika, że $T_2(f)$ przechodzi z plusa na minus w tych punktach. W szczególności poziom 0 zawodzi. Wzór
$$
 D\big(T_2(G)/f\big)=-T_2(f)G/f^2
$$
daje minimum ilorazu w każdym z tych otoczeń. W znanych trafieniach wynosi ono 0. W badanym punkcie
$$
 T_2(G)(\alpha_i)=c(Df)(\alpha_i)\big(J(\alpha_i)-B(\alpha_i)\big). \tag{245.2}
$$
Zatem obie funkcje spełniają obietnicę, a obydwa minima są równe 1 dokładnie przy równości w (244.1). Jeżeli odpowiedzi są różne, znak wynika z (245.2). Dla faktycznej nierówności wystarcza też pierwsza równoległa próba rozdzielenia. Pozostaje wykazać istnienie obu konstrukcji, gdy $J(\alpha_i)=B(\alpha_i)$. **Tylko w tym dowodzie istnienia** zakładamy równość w badanym punkcie.

## 2. Jak uzyskać swobodę czterech pochodnych przy wymiernych współczynnikach

Niech $\mathcal S=\mathcal A/(P)$, kreska oznacza obraz w $\mathcal S$. Jest to dziedzina, bo lokalizujemy pierścień wielomianów i $P$ jest nierozkładalny oraz nie jest $X$. Nie różniczkujemy klas modulo $P$. Najpierw różniczkujemy w $\mathcal A$, potem redukujemy. Oznaczamy
$$
 \Delta=DP,\qquad H=Y^2\Delta^{40},\qquad
 \mathcal J(V)=(\overline{D^j V})_{j=0}^4 .
$$
Z CCXLIV §2 mamy $P\nmid H$ i $H\ne0$ we wszystkich rozpatrywanych punktach. Zachodzą dwa fakty.

**Lemat A.** Obraz $\mathcal J(Y^2\mathcal A)$ zawiera $(\bar H\mathcal S)^5$.

Przepisujemy zadane pięć współrzędnych kolejno od 0 do 4. Przed krokiem $j$ pozostające błędy są podzielne w $\mathcal S$ przez $\overline{Y^2\Delta^{40-8j}}$. Korygujemy przez
$$
 Y^2 P^j\Delta^{40-8j-j}W_j,\qquad W_j\in\mathcal A .
$$
Pierwsze $j$ wpisów nie zmienią się. Wpis numer $j$, licząc od 0, zmieni się o $j!\overline{Y^2\Delta^{40-8j}W_j}$, więc można go ustawić dokładnie. W pochodnych do czwartego rzędu nie tracimy $Y^2$, bo $DY$ jest wielokrotnością $Y$. Z wyłączonej potęgi $\Delta$ tracimy najwyżej 4 dalsze czynniki, a $j+4\le8$. Utrzymuje to warunek następnego kroku. W ostatnim kroku wykładnik przy $W_4$ jest nieujemny.

**Lemat B.** Istnieje $V_b\in Y^2\mathcal A$ takie, że
$$
 \overline{D^j V_b+cD^jJ}\in\bar H\mathcal S\qquad (1\le j\le4).
$$
W tym wzorze $D^jJ=-D^{j-1}h$ jest wielomianem Laurenta. Ideał $(P,H)$ ma skończenie wymiarowy iloraz nad $\mathbb Q$. Istotnie po usunięciu ujemnych potęg nie ma wspólnej składowej krzywych dla $X\ne0$, co wynika z braku wspólnego czynnika. Można to też zobaczyć przez eliminację każdej ze zmiennych wynikantem, po usunięciu czynników $X$. Jeśli ideał jest jednostkowy, wystarcza $V_b=0$.

Nad $\mathbb C$ w każdym z tych skończenie wielu punktów można lokalnie rozwiązać
$$
 D(Y^2 W)=ch,\qquad\text{czyli}\qquad
 DW-2bd X^d W=ch/Y^2.
$$
Prawa strona jest regularna także przy $Y=0$. W lokalnych współrzędnych $X,\ Z=Y\exp(bX^d)$ mamy $D=X\partial_X$ przy stałym $Z$, a $X\ne0$. Wystarczy zwykłe liniowe równanie z parametrem. W skończenie wymiarowym ilorazie iloczyn dostatecznie wysokich potęg maksymalnych ideałów tych punktów znika. Wynika to z rozkładu algebry artinowskiej na czynniki lokalne z nilpotentnymi ideałami maksymalnymi. Wybieramy w każdym punkcie rozwinięcie lokalnego $W$ do rzędu wyższego o co najmniej 4 od potrzebnego wykładnika. Chińskie twierdzenie o resztach daje jeden wielomian realizujący wszystkie te rozwinięcia. Do czterech różniczkowań zachowuje wymagane kongruencje dla $V_b=Y^2W$.

Otrzymane warunki są skończonym układem liniowym nad $\mathbb Q$ dla współczynników wielomianu o pewnym skończonym stopniu. Jeżeli ma rozwiązanie zespolone, ma też wymierne przez eliminację liniową. Nie potrzeba efektywnego wyboru lokalnych rozwiązań analitycznych. Można zwiększać stopień i sprawdzać warunki w ilorazie.

## 3. Równania wymuszone na wszystkich pierwiastkach

Niech $B=B_1/B_2$, przy czym $\bar B_2\ne0$. W ciele ułamków $\mathcal S$ wybieramy
$$
 U=\bar V_b+c\bar B+\bar H W_0,\qquad
 L=\bar H\bar B_2 W_1,\qquad W_0,W_1,W_4\in\mathcal S .
$$
Przepisujemy $\bar V=U-c\bar B$ oraz cztery rzeczywiste pochodne $G$ przez warunki
$$
 \overline{D^j V+cD^j J}=(-L)^j U\quad(1\le j\le3),\qquad
 \overline{D^4 V+cD^4 J}=\bar H W_4. \tag{245.3}
$$
Mianownik znika w iloczynach $L^j U$. Każda współrzędna różni się od odpowiedniej dla $V_b$ o element $\bar H\mathcal S$ przez lemat B. Lemat A daje więc $V_0\in Y^2\mathcal A$ realizujące warunki. Wynika z nich (245.1) identycznie po usunięciu mianowników, także przy $U=0$. Symbol $U$ jest formalną wartością $V+cB$, a prawdziwa wartość $G$ w danym węźle wynosi $U+c(J-B)$.

W skończonej liście dodatnich węzłów można niezależnie przybliżać dowolne rzeczywiste wartości $U,L,D^4G$. Istotnie mnożniki $\bar H,\bar B_2$ są tam niezerowe, a wielomiany w $X$ o współczynnikach wymiernych mają gęste obrazy w przestrzeni wartości na liście różnych rzeczywistych punktów. Wystarczy interpolacja rzeczywista i przybliżenie współczynników. Równania (245.1) nadal są dokładne. To uzasadnia pracę również przy kilku dodatnich pierwiastkach jednego czynnika, bez możliwości wyboru każdego z nich osobnym wymiernym warunkiem.

## 4. Rzeczywista funkcja wzorcowa

Ustalamy $c$ i piszemy $\delta_j=c(J-B)(\alpha_j)$ dla $j\ge i$. Przyjmujemy $G_*(x)=\rho y$ poza małymi rozłącznymi otoczeniami węzłów. W samych węzłach zachowujemy wartości $G_j=\rho y_j$ i logarytmiczne nachylenia $a_j=bd\alpha_j^d>0$. Wybieramy $\rho>0$ tak małe, by $G_j<\delta_j$ przy każdym $\delta_j>0$. Wówczas $U_j=G_j-\delta_j\ne0$. Dla docelowych danych (245.3) bierzemy $L_j=a_j G_j/U_j$, dzięki czemu $-DG_*(\alpha_j)=a_j G_j$.

Niech $a=-D\log G_*$. Z zadanej drugiej pochodnej $D^2G_*=L_j^2 U_j$ otrzymujemy w węźle
$$
 Da=a_j^2(1-G_j/U_j).
$$
Przy $\delta_j\ne0$ jest to liczba dodatnia dla **obu znaków** $\delta_j$. Trzecia pochodna wyznacza $D^2a$. Przy $\delta_j=0$ mamy $Da=D^2a=0$. W takich punktach wybieramy czwartą pochodną $G_*$ tak, by $D^3a>0$. Wtedy $T_2(G_*)=G_*^2 Da$ ma dokładne minimum zerowe, a przy $f_*=-DG_*$ zachodzi $Df_*<0$ i $D T_2(f_*)=-G_*^2 a D^3 a<0$ w samym węźle. Wynika to z $f_*=aG_*$ i $T_2(f_*)=f_*^2(Da-D^2\log a)$.

Opisane dane można zrealizować przez funkcję gładką, zachowując $a>0$ i $Da>0$ poza węzłami równości. W zmiennej $t=\log(x/A)$ zmieniamy najpierw dodatnią funkcję $Da$ wzorca $\rho y$. Na małym rdzeniu węzła wstawiamy wielomian Taylora stopnia 2 dla zadanych wartości $Da,D^2a,D^3a$ i łączymy go gładką kombinacją wypukłą z dawną funkcją. Jest on dodatni w dostatecznie małym otoczeniu poza ewentualnym zerem kwadratowym. Po każdej stronie węzła korygujemy osobno całkę ze zmiany i jej pierwszy moment do zera przez dwie ustalone gładkie funkcje o małych rozłącznych nośnikach poza rdzeniem. Macierz dwóch momentów jest odwracalna przez różne środki mas tych nieujemnych funkcji. Współczynniki korekty dążą do 0 przy zwężaniu rdzenia. Zachowujemy dodatniość poza dopuszczonymi zerami. Całkując dwukrotnie, odzyskujemy dokładne $a$ i $\log G_*$ w węźle oraz poza otoczeniem, bo oba momenty zmiany z każdej strony wynoszą 0. Zmiana samego $a$ jest jednostajnie mała. Przy $j=i$ rdzeń mieści się na prawo od $A$.

## 5. Powrót do danych wymiernych na całej półosi

Piszemy $z=1/x\in[0,1/A]$. Funkcja $(G_*-cJ)/y$ jest gładka łącznie z 0. Istotnie $G_*/y=\rho$ przy 0, a $J/y$ i wszystkie potrzebne pochodne zanikają tam szybciej niż dowolna potęga przez $h\in Y^2\mathcal A$. To samo dotyczy $V_0/y$.

Za pomocą §3 wybieramy dopuszczalne dane przy węzłach dowolnie blisko wzorcowych. Zmieniamy $(G_*-cJ)/y$ o dowolnie małą poprawkę w normie $C^4$ na skończonym przedziale, aby jej wartości i pochodne do rzędu 4 w węzłach były dokładnie takie jak dla $V_0/y$. Służą do tego lokalne wielomiany Taylora z gładkimi obcięciami. Zmiana z pochodnych $D$ na $\partial_z$ po podzieleniu przez $y$ jest w każdym węźle odwracalna i liniowa.

Połóżmy $\widetilde P=X^{-\deg_X P(X,0)}P$. Współczynnik $P(X,0)$ jest niezerowy jako wielomian, a $\widetilde P$ na wykresie ma gładkie przedłużenie z niezerową granicą przy $z=0$. W pozostałej części przedziału ma tylko proste zera w wymienionych węzłach. Różnicę poprawionej funkcji i $V_0/y$ możemy więc podzielić przez $\widetilde P^5$, otrzymując funkcję gładką. Przybliżamy iloraz w $C^4$ wielomianem wymiernym $p(z)$. Wystarczy przybliżyć czwartą pochodną wielomianem, scałkować cztery razy i przybliżyć stałe. Ostatecznie
$$
 V=V_0+Y\widetilde P^5 p(1/X)\in Y\mathcal A
$$
zachowuje (245.3), a $G/y$ jest dowolnie bliskie $G_*/y$ w $C^4$.

Na zwartym odcinku w $x$ ścisłe testy §1 dla $f,G$ poza otoczeniami i dla $Df,D T_2(f)$ przy trafieniach utrzymują się. Przy $z=0$ piszemy $G=yW(z)$, a wtedy
$$
 f=y z^{-d} Q(z),\qquad Q=bd W+z^{d+1}W'.
$$
Na stałym małym przedziale $W$ jest bliskie $\rho$ w $C^4$, więc $W,Q$ są ograniczone od dołu przez dodatnie stałe. W obu wyrażeniach $-D^2\log G$ i $-D^2\log f$ składnik $bd^2 z^{-d}$ dominuje nad jednostajnie ograniczonymi poprawkami. Mamy dodatni ogon. Ponieważ w rozważanym dowodzie istnienia wszystkie wskazane trafienia są rzeczywiste, (245.1) i monotoniczność z §1 dają $T_2(G)\ge0$ wszędzie. Stąd $T_2(IG)>0$ na całej domkniętej półosi przez [CXCVI (196.2)](ALFA_CXCVI.md) z dodatnim ogonem. Nie trzeba zachowywać tej nierówności przez osobne przybliżenie całek funkcji wzorcowej.

To kończy uzasadnienie istnienia. W samym algorytmie wyliczamy wymierne kandydatury i sprawdzamy tylko warunki §1. Nie trzeba znać żadnego nieobliczalnego współczynnika interpolacji ani z góry zakładać odpowiedzi, aby wykonać zapytanie. Dla każdej prawdziwej równości to właśnie gałąź dwóch konstrukcji kończy obliczenie.

## 6. Szczególne wersje

**Początek w węźle wymiernym.** Przy $P=X-\alpha$, $A=\alpha$ używamy w §4 wyłącznie prawej strony węzła. Kontrola ilorazu pozostaje ważna z prawej. Jeśli chodzi tylko o równość brzegową, wystarczy jeden skonstruowany kandydat i sprawdzenie zerowania (245.2) z $Df(\alpha)<0$.

**Jedna waga w (244.3).** Piszemy $x=s$, $y=e^{-s}$, $J=I(e^{-s})=yR_1(s)$, $B=y\beta(s)$, gdzie $\beta(s)$ jest wielomianowym reprezentantem wartości w $\mathbb Q(\alpha)$. Bierzemy wielomian minimalny $\alpha$. Używamy $V=y p(1/s)$, więc $f$ jest jednej wagi z wielomianem Laurenta. W §3 po wyjęciu $y$ wybieramy wartości $U/y,L,D^4G/y$ w ciele $\mathbb Q(\alpha)$, a warunki na pochodne $V$ są już w tym ciele, bo $D^jJ/y$ są wielomianami dla $j\ge1$. Pięć kolejnych wartości można zadać dokładnie przez interpolację Hermite’a w $1/s$ modulo piątej potęgi wielomianu minimalnego $1/\alpha$. Mapa z pochodnych wielomianu na $D^j V/y$ jest trójkątna z niezerową przekątną. Wartości przy wszystkich rzeczywistych sprzężeniach można przybliżać równocześnie przez interpolację jak w §3. W §5 gładkość $J/y$ przy $z=0$ wynika z $\int_0^\infty e^{-w}z/(1+wz)\,dw$ przez różniczkowanie pod całką. Przybliżenie z zachowaniem pięciu danych wykonujemy tak samo, bez zmiany wagi.

**Status.** Dowód sprowadza problem podany w CCXLIV do minimum i wprost ujawnia potrzebną operację arytmetyczną. Sam nie rozpoznaje wszystkich trafień bez tej operacji. [Test](check_alfa_ccxlvi.py) sprawdza rachunek lokalny, nie dowodzi ogólnej rozstrzygalności.
