# Alfa CLXXXI · skończona eliminacja na odcinku również przy zerach wielokrotnych

17 grudnia 2026 · C · [Ogon](ALFA_CLXXX.md) · [Kryterium](ALFA_LXVII.md) · [Granica obliczalności](ALFA_CLXXXII.md)

**Twierdzenie w modelu dokładnych porównań.** Dla skończonej listy z CLXXX, przy ustalonych $r,m$ można sprowadzić $SR_r(g_m)$ do skończonej liczby porównań skalarnych na ograniczonym odcinku. Nie jest potrzebny znany znak na poziomie $m+1$ ani dolna granica na $r$. Podajemy dokładnie model danych wejściowych, aby oddzielić to od algorytmu na samych przybliżeniach.

Dopuszczamy porównania z zerem wartości podanych niżej wyrażeń w punktach stałych i w punktach zadanych jako jedyne zera na wcześniejszych odcinkach ścisłej monotoniczności. Dopuszczamy dokładne uporządkowanie takich punktów, porównanie wykładników rzeczywistych oraz porównania współczynników rozwinięć, w tym momentów $g_i(0)$. Punkty wewnętrzne można przybliżać przez bisekcję przy tych porównaniach. Nie zakładamy operacji liczenia wszystkich zer funkcji ani sprawdzania jej znaku na przedziale.

## 1. Łańcuch funkcji

Na $(0,t_0]$ z CLXXX bazą są skończone sumy $c_\gamma t^\gamma$ z rzeczywistymi wykładnikami, także ujemnymi. Dołączamy kolejno
$$
 e^{ct^k},\quad Y=e^{b_0 t^k},\quad e^{-a_jY}\ (j=1,\ldots,J),\quad
 g_1,\ldots,g_m.
$$
Każdy element $y$ ma równanie $y'=a y+b$, gdzie $a,b$ są wielomianami w poprzednich elementach nad bazą. W części wykładniczej $b=0$, a $a$ jest odpowiednio $ck t^{k-1}, b_0 k t^{k-1},-a_j b_0 k t^{k-1}Y$. W części całkowej $a=0$, $b=-g_{i-1}$, $g_0=f$. Dla każdego kroku mamy dodatni czynnik $U$ spełniający $U'=aU$, $0<U(0)<\infty$. Jest to odpowiednio sam element wykładniczy albo 1. Łańcuch jest zamknięty na różniczkowanie w pierścieniu wielomianów. W szczególności należą do niego wszystkie $T_{p,m}$.

## 2. Redukcja stopnia

Niech $P=\sum_{i=0}^n p_i y^i$ z $p_n$ nietożsamościowo zerowym, $n>0$. Współczynniki zerowe rozpoznajemy rekurencyjnie w krótszym łańcuchu. Tworzymy
$$
 Q=p_n P'-(p_n'+na p_n)P,\qquad
 \left(\frac{P}{p_n U^n}\right)'=\frac{Q}{p_n^2 U^n}.\tag{181.1}
$$
Stopień $Q$ w $y$ wynosi co najwyżej $n-1$, ponieważ wyrazy najwyższe kasują się dokładnie. Miarą indukcji jest para długości łańcucha i stopnia w ostatniej zmiennej w porządku leksykograficznym. W bazie łączymy równe potęgi. Dzielimy przez najniższą potęgę i różniczkujemy, zmniejszając liczbę wyrazów. Dla pojedynczego wyrazu wynik jest bezpośredni.

Jeśli $Q\equiv0$, iloraz jest stały na każdej składowej. Wystarcza jeden punkt z $p_n\ne0$, bo równość $P=c_0p_n U^n$ przedłuża się przez analityczność na całe wnętrze. W ten sposób rozstrzygamy też tożsamościowe zero, zanim zaczniemy szukać niezerowego wyrazu w szeregu. Gdy $Q\not\equiv0$, również $P\not\equiv0$. Dzielimy odcinek zerami $p_n,Q$ znalezionymi wcześniej. Na każdej otwartej części iloraz jest ściśle monotoniczny. Ma jedno zero wtedy i tylko wtedy, gdy jego granice na końcach mają ściśle przeciwne znaki. Wszystkie dodatnie punkty podziału, w tym $t_0$, sprawdzamy osobno w $P$.

**Liczba zer.** Dla nietożsamościowego $P$ oznaczmy przez $Z$ liczbę różnych zer wewnętrznych na $(0,t_0)$. Przy $Q\not\equiv0$ mamy
$$
 Z(P)\le 2Z(p_n)+Z(Q)+1 .
$$
Na każdej składowej dopełnienia zer $p_n$ stosujemy Rolle'a do ilorazu, w punktach wyłączonych dodajemy najwyżej $Z(p_n)$. Gdy $Q\equiv0$ i $P\not\equiv0$, mamy $Z(P)=Z(p_n)$. W bazie wystarcza liczba niezerowych wyrazów minus 1. Dla górnej granicy bez testowania identyczności można brać maksimum po wszystkich możliwych obcięciach stopnia w każdym kroku i po obu gałęziach rekurencji. To daje skończone drzewo, zwykle bardzo duże.

## 3. Granice ilorazu bez porównywania granic funkcji

We wnętrzu wystarczają pierwsze niezerowe wyrazy Taylora $P,p_n$ i dodatniość $U$. W zerze elementy wykładnicze mają szeregi w $t^k$, a $g_i$ rozwinięcie CLIII. Po przemnożeniu przez skończone potęgi rzeczywiste wykładniki są ograniczone z dołu i lokalnie skończone, szeregi bezwzględnie zbieżne w prawym otoczeniu zera. Wystarczy pierwszy niezerowy wyraz licznika i mianownika. Poszukiwanie się kończy, bo tożsamościowe zera już usunięto. Równe wykładniki sumujemy przed porównaniem. Dla $Q\not\equiv0$ mamy nawet ograniczenie możliwych rzędów. Jeżeli $\nu$ oznacza pierwszy wykładnik przy zerze, to
$$
 \nu(P)\in\{\nu(p_n),\,1+\nu(Q)-\nu(p_n)\}.
$$
Gdy wykładnik ilorazu jest różny od zera, różniczkowanie zmniejsza go dokładnie o 1, więc wzór wynika z (181.1). W przypadku wykładnika 0 działa pierwszy wariant. Analogicznie w punktach dodatnich.

## 4. Minimum

Dla $p<r$ odrzucamy każdy przypadek z zerem wewnętrznym, dla $p=r$ dopuszczamy dotknięcia bez ujemnego przedziału. Sprawdzamy znaki między zerami i używamy (67.1) oraz CLXXX. Zaczynając od $m=0$ można kończyć przy pierwszym sukcesie. Zakończenie tego przeszukiwania dla każdego $r$ wynika przy przyjęciu (34.2) z zastosowania go przy dostatecznie dużym $q$ i ustalonym $p\le r$. Sama weryfikacja jednego poziomu nie używa (34.2).

To alternatywa dla nieznanego początku zakresu asymptotycznego w C. W pasie CLXII tamte redukcje mogą znacznie ograniczyć liczbę dużych wyznaczników. Tu nie wyznaczamy progu ważności CLXII ani nie zastępujemy dokładnych porównań obliczeniami przedziałowymi przy zerach.
