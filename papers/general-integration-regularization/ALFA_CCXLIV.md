# Alfa CCXLIV · dokładna równoważność dla pierwszej całki i wielu wag

17 grudnia 2026 · [C4–C5](PLAN_ABC_PO_CXCVIII.md) · [Konstrukcja odwrotna](ALFA_CCXLV.md) · [Poprzednia konieczność](ALFA_CCXXI.md) · [Kontrola](check_alfa_ccxlvi.py)

**Twierdzenie o redukcji w obu kierunkach, do audytu.** Dla skończonych danych wymiernych CLXXX z $k=1$ następujące trzy zadania są równoważne w sensie algorytmicznym, z możliwością wykonania skończenie wielu zapytań do drugiej procedury.

1. Rozstrzygnąć, czy $m_f(r)\le1$ przy dowolnym $r$ i obiecanej dodatniości $f$.
2. Przy samym $r=2$ i obietnicy $m_f(2)\in\{1,2\}$ rozstrzygnąć, która z tych liczb jest minimum.
3. Rozstrzygnąć równość jednej całki (244.1) w punkcie określonym przez **jedno równanie bez całek**.

W szczególności nie wystarczy do pierwszego zadania zastosować lepszy test minimum, który nigdy nie rozwiązywałby w sensie redukcji tych równości. W przeciwną stronę nie potrzeba ogólnego testu wyrażeń z całkami konturowymi (229.1) dla tego poziomu. Twierdzenie nie zakłada ani nie dowodzi rozstrzygalności zadania 3.

## 1. Dokładna treść zadania 3

Niech $x>0$, $y=\exp(-b x^d)$ z dodatnim wymiernym $b$ i dodatnim całkowitym $d$. Piszemy
$$
 \mathcal A=\mathbb Q[X,X^{-1},Y],\quad
 D=X\partial_X-bd X^dY\partial_Y .
$$
Na wykresie $(x,y)$ operator $D$ jest pochodną po $\log x$. Dla $h\in Y\mathcal A$, bez warunku znaku, kładziemy
$$
 J(x)=\int_x^\infty h(u,\exp(-bu^d))\,\frac{du}{u}.
$$
Dane to także wielomian nierozkładalny $P\in\mathbb Q[X,Y]$ różny od $X,Y$, wskazany dodatni pierwiastek $\alpha$ równania $P(x,y)=0$ na wykresie oraz $B\in\mathbb Q(X,Y)$ z mianownikiem niezerowym w tym punkcie. Pytanie brzmi
$$
 \boxed{J(\alpha)=B(\alpha,\exp(-b\alpha^d))\ ?} \tag{244.1}
$$
Pierwiastek można wskazać przez numer w uporządkowanej liście. Ujemność lub dodatniość przy braku równości ustalają przedziały. Na każdym zwartym odcinku dodatnim $J$ można obliczać przez kwadraturę. Po podstawieniu $v=bu^d$ na ogonie wystarcza osłona przez iloczyn wielomianu i malejącej funkcji wykładniczej.

Wymierne dane CLXXX przy $k=1$ sprowadzamy do $\mathcal A$ przez $x=e^{b_0t/d}$ ze wspólnym mianownikiem $d$ wykładników $\nu_j$, a $b$ dobieramy tak, by $a_j/b$ były dodatnimi liczbami całkowitymi. Dodatnia stała zmiana czasu mnoży całki i podpisane wyznaczniki przez dodatnie czynniki. W drugą stronę $x=Ae^t$ dla dowolnego wymiernego $A>0$ zamienia $Y^lX^i$ na $A^i\exp(i\,t-lb A^d e^{dt})$ z całkowitym wykładnikiem $i$ i $l\ge1$. Są to dozwolone dane wymierne. Nie trzeba przesuwać początku do niewymiernego $\alpha$.

## 2. Operacje bez całek

Korzystamy z [CXCIV](ALFA_CXCIV.md). Każdy dodatni pierwiastek czynnika nierozkładalnego $P$ na wykresie jest prosty. Dwa różne takie czynniki nie mają wspólnego dodatniego pierwiastka. Dla $P$ zależnego tylko od $X$ stosujemy rozdzielność w charakterystyce 0 i przestępność $e^{-b\alpha^d}$ dla dodatniego algebraicznego $\alpha$. Dla czynnika zależnego od $Y$ i mającego dodatnie zera korzystamy z niezerowych wynikantów z innym czynnikiem lub z $DP$. Ten drugi nie znika tożsamościowo jako wynikant, bo $P\nmid DP$ przez porównanie logarytmicznych pochodnych dwóch współczynników po $Y$ z CXCIV §1.

Wystarczy rozłożyć wielomian nad $\mathbb Q$, pozbywając się wcześniej ujemnych potęg $X$. Do pełnego wypisania zer czynnika na dodatniej osi stosujemy odcięcia przy zerze i w nieskończoności z CXCIV §2. Na odcinku zwartym szukamy podziału, gdzie na każdym kawałku wykluczono zero albo pochodna ma ustalony ścisły znak i znane są niezerowe znaki na końcach. Końce można brać wymierne omijające zera. Zwartość i prostota zapewniają zakończenie. Korzenie różnych czynników można rozdzielić i uporządkować. Wartość dowolnego elementu $\mathcal A$ zeruje się w takim punkcie dokładnie wtedy, gdy jest podzielny przez $P$. Stąd w (244.1) mianownik nie znika w **żadnym** dodatnim pierwiastku tego samego czynnika.

## 3. Od (244.1) do decyzji dla wszystkich rozmiarów na poziomie 1

Po normalizacji $G=If=J$, $DJ=-f$. W wyznaczniku $T_p(G)$ tylko lewy górny róg zawiera całkę, zatem
$$
 T_p(G)=a+cJ,\qquad a,c\in\mathcal A .
$$
Przy $c=0$ działa §2. W pozostałych przypadkach na przedziałach $c\ne0$
$$
 D\left(\frac{a+cJ}{c}\right)=\frac{K}{c^2},\qquad
 K=cDa-aDc-c^2 f . \tag{244.2}
$$
Jeżeli $K$ znika identycznie, $a+cJ$ jest stałą razy $c$ na całej półosi przez analityczność. Stała jest niezerowa i jej znak wynika z porównania znaków na ogonie przez CLXXX. Gdy $K\ne0$, punktami podziału są początek $x=1$ i wszystkie zera $Kc$ na prawo od niego. Można je wskazać jak w §2. Punkt początkowy opisuje $P=X-1$.

W punkcie podziału dzielimy $a,c$ przez największą wspólną potęgę odpowiedniego $P$ w $\mathcal A$. Jeśli współczynnik całki teraz znika, drugi jest niezerowy. W przeciwnym razie (244.1) z $B$ równym ujemnemu ilorazowi współczynników rozstrzyga zerowanie pozostałej wartości. Przy równości zastępujemy w kolejnych pochodnych $J$ przez tę znaną wartość po użyciu $DJ=-f$. Porównania pozostałych wyrażeń są rozstrzygalne przez §2. Po skończonej liczbie kroków pierwszy niezerowy współczynnik musi wystąpić przez analityczność i dodatni ogon. Przywracamy wspólną potęgę i znamy znaki jednostronne oraz krotność.

Na każdej otwartej części iloraz w (244.2) jest ściśle monotoniczny z niezerową pochodną. Znaki tuż przy końcach wystarczają do wykrycia zera prostego. Po prawej od ostatniego punktu używamy dodatniego ogona CLXXX. Sprawdzamy (67.1), w szczególności w niższych rozmiarach wykluczamy wszelkie zera wewnętrzne, także parzyste. Wystarcza najwyżej jedno pytanie (244.1) na punkt podziału i rozmiar. To dowodzi $3\Rightarrow1$. Implikacja $1\Rightarrow2$ wynika z obietnicy. [CCXLV](ALFA_CCXLV.md) daje $2\Rightarrow3$.

## 4. Dwie dokładniejsze wersje

**Brzeg C4 przy $k=1$, poziom 1.** Dla zerowania współczynników brzegowych wszystkich rozmiarów wystarcza (244.1) w punktach wymiernych, gdyż pochodne nadal są afiniczne w $J$. Odwrotnie, dla wymiernego $\alpha$ w konstrukcji CCXLV bierzemy $P=X-\alpha$ i początek $A=\alpha$. Wystarczy nawet jeden test zerowania $T_2(If)$ na brzegu pod warunkiem $Df(\alpha)\ne0$ zagwarantowanym przez konstrukcję. Przy nierówności dojście do wyniku zapewnia dodatkowa próba przedziałowa z CCXLV. Otrzymujemy zatem także równoważność dla samego testu brzegowego.

**Jedna waga i potęgi całkowite.** Przy $s=Ae^t$ i $f=e^{-s}Q(s)$ z wymiernym wielomianem Laurenta $Q$ równoważnym pytaniem jest
$$
 \boxed{R_1(\alpha)=\beta,\qquad
 \alpha>0\ \text{algebraiczna},\quad \beta\in\mathbb Q(\alpha).} \tag{244.3}
$$
Dla wystarczalności wystarczy CCIV §3 i redukcja ujemnych potęg z CCXXXVIII. Wielomiany punktów podziału są teraz w samym $s$, a ilorazy należą do $\mathbb Q(\alpha)$. Dla konieczności CCXLV §6 zachowuje jedną wagę nawet przy kilku dodatnich sprzężeniach. Dotychczas [CCXXI](ALFA_CCXXI.md) dowodziła konieczności dla argumentów i kandydatów wymiernych. Sama procedura dla wymiernych par nie została tutaj rozszerzona automatycznie na algebraiczne.

**Granica wyniku.** Przejście od C4 do C5 rozszerza zbiór argumentów w jednym konkretnym pytaniu. Nie wykazaliśmy, że odpowiedź w punkcie wymiernym wyznacza odpowiedź w każdym pierwiastku równania z §1. Wyższe całki wymagają ponadto wielu momentów i w ogólności innych równań położenia styku.
