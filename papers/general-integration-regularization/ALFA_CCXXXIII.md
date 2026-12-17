# Alfa CCXXXIII · od danych funkcji do stałych w C6

17 grudnia 2026 · [Plan](PLAN_ABC_PO_CXCVIII.md) · [Warunki liczbowe](ALFA_CCXXXI.md) · [Złożenie i wynik](ALFA_CCXXXVII.md)

**Cel i dane.** Rozpatrujemy [XXXIV](ALFA_XXXIV.md) z $J\ge2$ oraz [XLVII](ALFA_XLVII.md) i [L](ALFA_L.md). Funkcja ma postać
$$
 f_k(t)=F(t^k),\qquad F(v)=e^{cv}\sum_{j=1}^J P_j(e^{b_0v})\exp(-a_j e^{b_0v}).
$$
Zakładamy dodatniość na półosi, $0<a_1<\cdots<a_J$, $b_0>0$, niezerowe wielomiany o podanych stopniach. Dane liczbowe muszą być obliczalne. Przy danych algebraicznych wystarczają ich dokładne zapisy. Dla ogólnych obliczalnych współczynników przekazujemy też indeks $n$ pierwszego niezerowego wyrazu dodatniego stopnia w $F$, czyli indeks już używany w definicji $X_b$. Dla danych algebraicznych współczynnik rzędu $j$ jest sumą $e^{-a_i}$ razy liczby algebraiczne obliczalne przez mnożenie szeregów uciętych. [Twierdzenie Lindemanna–Weierstrassa](https://arxiv.org/pdf/2112.05004) pozwala rozpoznać zero przez zerowanie wszystkich tych mnożników. Pętla kończy się, bo $F$ jest niezerowa i zanika.

Wybieramy zamknięty przedział $I=[k_-,k_+]\subset(0,1/2)$ zawierający $k_c=1-2/\pi$ we wnętrzu, z $nI$ oddzielonym od liczb całkowitych. Można szukać wymiernych końców i dodatniego odstępu, gdyż $nk_c$ jest niewymierne. Dopuszczamy też zadane $I$ z tymi własnościami. Wymagamy $K,A_0\ge0$, zastępując je większymi całkowitymi ograniczeniami. Piszemy
$$
 m=2q,\quad s=1-p/q,\quad h=e(q)=1/(kL(0)),\quad
 \varepsilon=1/(kL(\theta)(1-\theta)),\quad a_1 e^{L(\theta)}=q\varepsilon,
 \quad B_j=\log(a_j/a_1),\quad B=B_J .
$$
Używamy dokładnych progów skalarnych $X_J,X_b$ z XLVII §1. Warunkiem zadania jest $|X_J-X_b|\le K$, $|m-X_J|\le A_0$ przy $p=r$ dla progów. Nie trzeba testować przynależności do tego pasa na podstawie przybliżeń.

## 1. Sposób podawania obliczalnego progu

Poniższe notatki podają algorytm matematyczny z arytmetyką przedziałową. Rezultatem jest wystarczający rząd, który może być bardzo duży. Liczymy stałe w dowodach nierówności. Szukanie ostatniego złego rzędu przez przegląd kolejnych wyznaczników nie byłoby uzasadnione.

Wprowadzamy $X=\log q\ge1$. Zapis $O_*(b)$ oznacza osłonę z **wyznaczalną** parą liczb wymiernych $C,X_0$ taką, że moduł wynosi co najwyżej $C b$ dla $X\ge X_0$. W $O_{\rm pol}(b)$ dochodzi mnożnik $(1+X)^j$ z wyznaczalnym całkowitym $j\ge0$. Przy działaniach na osłonach bierzemy maksimum progów, sumujemy lub mnożymy majoranty. Ujemne potęgi wymagają dolnej granicy. Stosujemy następujące procedury, oznaczane dalej przez Z, T i W.

1. **Z · osłona na zbiorze zwartym.** Na wymiernych pudełkach zawierających parametry prowadzimy obliczenia przedziałowe z zaokrągleniem na zewnątrz. Zwiększamy precyzję i dzielimy pudełka do uzyskania żądanych ścisłych nierówności. Wystarczą dowolne wymierne ograniczenia z zapasem. Przy warunku zamkniętym na parametry wolno odrzucić pudełko dopiero po stwierdzeniu ścisłego naruszenia warunku. Stałe dodatnie, których wartości jeszcze nie znamy, próbujemy jako $2^{-j}$, górne jako $2^j$. Prowadzimy próby równolegle po skończonych etapach. Dodatnia luka na zbiorze zwartym i zbieżność osłon na kurczących się pudełkach dowodzą zakończenia. Gdy wybór zależy od kilku wielkości, przeszukujemy razem ich wymierne wartości oraz skończone podziały. W szczególności nie czekamy na rozstrzygnięcie próby trafiającej w równość.
2. **T · rozwinięcia.** Dla funkcji analitycznej ograniczonej przez $M$ na dysku $R$ błąd po stopniu $j$ na $|x|\le R/2$ jest najwyżej $2M(|x|/R)^{j+1}$. Pochodna rzędu $i$ na mniejszym dysku kosztuje $i!$ przez $i$-tą potęgę odstępu. Dla kilku zmiennych stosujemy to kolejno lub na prostej promieniowej. Dla równania $H(x,y)=0$ certyfikujemy na pudełku w $x$ i kuli w $y$ o środku $y_0$, promieniu $R$, z wymierną macierzą $U$, warunki
$$
 \|I-UH_y\|<1/2,\qquad \|UH(x,y_0)\|<R/2 .
$$
Dają rozwiązanie przez kontrakcję, z osłoną $R$ na przyrost, również na zespolonym otoczeniu parametrów. Przy nieosobliwym jakobianie takie kule istnieją przez przybliżenie odwrotności, zmniejszenie promienia i zagęszczanie środków. Gałęzie identyfikujemy przez jednoznaczność w większej wspólnej kuli na zakładce albo przez jednoznaczny znak i przedział izolujący na osi. Rzeczywiste i urojone części funkcji analitycznych stosowane na rzeczywistych parametrach rozwijamy współczynnikowo. Zera usuwalne i wskazane zerowe współczynniki wyłączamy symbolicznie przed Z.
3. **W · wzrost.** Przy $x\ge1$ i wymiernych $C,d>0$ do wymuszenia $C(1+x)^j e^{-dx}<\eta$ wystarczy całkowite $x>C\,2^j(j+1)!/(\eta d^{j+1})$ przez jeden wyraz szeregu. Można też podwajać $x$ od $x>j/d$ aż do ścisłej nierówności. Dla $C q^a(1+X)^j\exp(-d q^b/(1+X)^l)$ przy $b>0$ najpierw wymuszamy $d e^{bX}>(1+X)^{l+1}(|a|+N+2)$, potem stosujemy regułę pierwszą. Tak otrzymujemy dowolne zadane $q^{-N}$, również z dodatkowymi stałymi potęgami. Dla potęg logarytmów stosujemy tę samą regułę do $x=\log X$ lub $x=\log(1/h)$. W porównaniach ze stosunkiem $\log x/x$ wystarcza $\log x\le2\sqrt{x}$. Wszystkie końcowe nierówności mają utrzymywać się na całej półprostej.

W Z obliczenia funkcji elementarnych można realizować przez szeregi z resztą i redukcję argumentu. Dla całek na skończonych łukach sumujemy osłony przedziałowe po parametryzacji. Punkt pierwiastkowy usuwamy przez podstawienie kwadratowe. Dla całek gamma w zwartym przedziale $1\le x\le M$ ogon za $R>1$ jest ograniczony przez całkę z $(1+t^{\lceil M\rceil})e^{-t}$, obliczaną przez części. Dolna granica wynika z odcinka $[1,2]$. Zbiory i funkcje, do których stosujemy Z, będą niezależne od nieograniczonego rzędu po wyłączeniu wskazanych potęg i faz.

## 2. Usunięcie ograniczeń skali

Gdy $\varepsilon\le E$ dla ustalonego $E\ge1$, z równania na $L$ wynika po W
$$
 X/2\le L(0)\le L(\theta)\le 2X,\qquad
 (2k_+ X)^{-1}\le h\le\varepsilon .
$$
Dla dolnej granicy podstawiamy $L=X/2$ w $a_1 k L e^L=q$ przy $\theta=0$. Dla górnej używamy $L(\theta)\le X+\log(E/a_1)$. Przy $\theta\le\theta_1<1$ mamy ponadto $h\le\varepsilon\le h/(1-\theta_1)$ i $0\le L(\theta)-L(0)\le-\log(1-\theta_1)$. Dla $t=\theta T_0(\theta)$, $T_0(\theta)=(L(\theta)/b_0)^{1/k}$, $v=qt/T_0(0)$, $y=qh\theta$ otrzymujemy
$$
 v\ge D/h,\quad \theta\le\theta_1\quad\Longrightarrow\quad y\ge D/2 \tag{233.1}
$$
po wymuszeniu $(1+2|\log(1-\theta_1)|/X)^{1/k_-}<2$. Mapa czasu jest rosnąca, bo $L$ rośnie z $\theta$.

## 3. Wspólne karty dla dodatniego zakresu rozmiarów

Dla ustalonych $\lambda_0>0,E\ge1$ pracujemy na prostokącie $\lambda=p/q\in[\lambda_0,1]$, $\varepsilon\in[0,E]$, najpierw przy $1/L=0$. Używamy konstrukcji [XXI §2](ALFA_XXI.md) i [XIX §2](ALFA_XIX.md). Wyjaśniamy, jak uzyskać jej stałe.

- Równanie $2/R=1+\varepsilon\log(R-\lambda R/(2+\varepsilon R))$ ma pierwiastek w $[1,2]$ przez monotoniczność i znaki na końcach. Pochodna różnicy jest $\le-1/2$ na tym przedziale. W szczególności dokładne trafienie w koniec nie szkodzi T. Dostajemy $a_0=R(\varepsilon R+2s)/(2+\varepsilon R)$ i $b^2=R^2-a_0^2$ z dodatnią dolną granicą na $b$. Zatem $a_0/(\varepsilon+s)$ ma jawne dodatnie ograniczenia przez ograniczenie czynników osobno.
- W (19.2) całkę od 0 do nieskończoności można przeliczyć na odcinek jednostkowy przez $t=u/(1-u)$. Mianowniki nie znikają na stosowanych zwartych otoczeniach. Na pionowym cięciu przy $0<\Im w<b$ faza rośnie w części rzeczywistej do 0, po prawej ma dodatnią pochodną poziomą i rośnie do nieskończoności, jak w XXI. Daje to izolację wykresu przez ścisłe znaki po obu stronach. W szczególnym przypadku $a_0=0$ używamy [XIX §2](ALFA_XIX.md), z lewym końcem wyszukiwania na osi rzeczywistej dobranym **dodatnio**. Pracujemy na wysokości względnej $\Im w/b$. W końcach stosujemy kartę $(-3\varphi/4)^{2/3}$ po wyjęciu potęgi $3/2$. Jej pochodna jest niezerowa przez (19.2). Wybieramy małe otoczenia, w których T daje odwrotności, a wykres ma dodatnie nachylenie w kierunku środka mierzone od końca, z granicą $\tan(-2\arg M(A)/3)>0$. Na reszcie Z i T dają skończoną liczbę przedziałów izolujących wykres. To daje też dolną granicę na odległość od rozcięcia logarytmu oraz na moduł $w$.
- Wybieramy lokalnie proste wielokątne obwody wokół wykresu w dziedzinie logarytmu z zerem na zewnątrz, używając jego osłon przedziałowych. Wzory XXXVI §2 obliczają $G'$ poza obwodem. Wewnątrz używamy regularnego czynnika w $\varphi'=TM$ i całkowania od końca z ustalonym arkuszem. Na zewnątrz stałą wyznacza $G-\lambda\log w=0$ w nieskończoności, gdzie stosujemy zmienną $1/w$. Przy przejściu między obwodami korzystamy z residuum jak w XVIII §1. Logarytm pierwiastka wzdłuż drogi kontynuujemy przez nakładające się dyski niewchodzące w zero.
- Dla $1/L>0$ rozwiązujemy równanie siodła $z_j+B_j=\log w+\log H'(z_j)$ z (36.1) i równania końców $J_0=0,J_1=2\lambda$. Pierwszy jakobian wynosi w granicy 1, drugi ma kolumny proporcjonalne do $(1,A)$ i $(1,\bar A)$ z niezerowymi współczynnikami przez (19.2) i XXI §2. T działa przy **niezależnym** parametrze $1/L$. Korekta potencjału i końców zawiera czynnik $\varepsilon/L$, bo znika dla obu zerowych parametrów oddzielnie. Koszt ilorazu ogranicza mieszana pochodna. Kurczymy zakres $1/L$ tak, by $c_a(\varepsilon+s)<a<C_a(\varepsilon+s)$ dla $\varepsilon+s>0$, z wymiernymi stałymi. Wykres utrzymuje się przez te same karty, $x_K\ge a$.
- Na wyjściu $w=a+iV'$ do dowolnej ustalonej wysokości $V$ mamy $T=i\sqrt{V'^2-b^2}$. Pierwszy składnik (19.2) daje $\Re M\ge 2a/(|A|\,|w|^2)$ przed błędem $O_*(\varepsilon/L)$, drugi jest nieujemny. Wymuszamy koszt błędu mniejszy niż połowa pierwszej granicy. Po całkowaniu dostajemy $\Re\varphi\le-c_V a(V'-b)^{3/2}$. Kąt w karcie ma zapas co najmniej $c'_V a$ przez tę samą granicę w $A$ i górną osłonę $|M|$. Wysokość wybieramy **po** obwodach, a następnie ewentualnie zmniejszamy dopuszczalne $1/L$.
- Z $D=\Re(2G-\ell)-2\log|w|$ dostajemy dla $V'\ge V_0$ na tym pionie i na jego przesunięciu w prawo o $\varepsilon^5$ przy małym $\varepsilon$
$$
 D\le C_\infty(\varepsilon+s)-2s\log V'. \tag{233.2}
$$
Bierzemy $V_0$ większe od dwukrotności promieni wszystkich obwodów oraz $2\sup a+2$. Po wyłączeniu logarytmu reszta jest regularna w $1/w$ i parametrach. Przy $\varepsilon=s=0$ znika w części rzeczywistej na osi urojonej przez (36.3). Na małym pudełku wystarczy ograniczyć jej pierwsze pochodne, poza nim dzielimy osłonę przez dodatnią dolną granicę $\varepsilon+s$. Nie ma zależności $C_\infty$ od przyszłej wysokości użycia.

W ten sposób każdy wybór lokalnych kart, obwodów i zapasów jest wyszukiwaniem otwartego pokrycia zwartego prostokąta. Przy doborze siatki uwzględniamy także $k\in I$. Karty służą do oszacowania tych samych gałęzi z XVIII–XXI. Osobno pozostają osłony całek na nieograniczonych drogach i macierzy rosnącego rozmiaru. Podają je [CCXXXIV](ALFA_CCXXXIV.md)–[CCXXXVI](ALFA_CCXXXVI.md).
