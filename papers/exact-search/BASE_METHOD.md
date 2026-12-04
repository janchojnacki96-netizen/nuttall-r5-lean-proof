# Certyfikat minimalnej liczby całkowań

## Znaczenie wyniku

Dla funkcji $\Phi(t)=e^t\sum_{n\ge1}(2x_n^2-3x_n)e^{-x_n}$, $x_n=\pi n^2e^{4t}$, definiujemy $\Psi_0=\Phi$ i $\Psi_{m+1}(t)=\int_t^\infty\Psi_m(v)\,dv$. Liczba $m(r)$ jest najmniejszym nieujemnym $m$, dla którego wszystkie minory jądra $\Psi_m(x+y)$ do rzędu $r$ mają słaby znak odwrotny, czyli znak $\epsilon_p=(-1)^{p(p-1)/2}$ lub zero. Oznaczamy $P_{p,m}(t)=\epsilon_p\det[\Psi_m^{(i+j)}(t)]_{0\le i,j<p}$.

Ścisła dodatniość wszystkich $P_{p,m}$, $1\le p\le r$, na rzeczywistej półosi wystarcza do $m(r)\le m$ na mocy kryterium wrońskianowego Nuttalla. Ujemny $P_{p,m-1}(t)$ dla jakiegoś $p\le r$ daje $m(r)\ge m$. Istotnie, w granicy zlewania węzłów minora podzielonego przez dodatnie czynniki Vandermonde'a pozostaje podpisany wrońskian z dodatnią stałą. Ujemność w zerze przechodzi przez ciągłość na małe dodatnie argumenty. Słaba regularność znakowa jest zachowywana przez kolejne całkowania, więc porażka poziomu $m-1$ wyklucza także wszystkie niższe poziomy. Monotoniczność $m(r)$ względem $r$ wynika wprost z definicji.

Dla $t\ge1$ mamy $X=\pi e^{4t}>144$. Wszystkie rozmiary, dla których podajemy dokładne minimum, spełniają $r+2\le144$. Lemat o ogonie w preprincie daje ścisłe znaki dla $\Phi$ w tym zakresie $t$. Lemat o zachowaniu ścisłych znaków przez całkowanie przechodzi na dowolny badany poziom $m$. Wystarczy zatem ścisły dowód na $[0,1]$. Dla późniejszych rzędów skróciliśmy obliczenia do $[0,3/4]$ za pomocą poniższego jawnego oszacowania. Oba lematy, kryterium i definicja są w [preprincie, ustalona wersja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/5630f672d20f595cc178eed5708ec485cab2788c/papers/linear-bounds/EN/main.tex). [Nuttall, §4.7](https://publish.uwo.ca/~jnuttall/det3CAEXP_2.pdf) opisuje wcześniejszą metodę numeryczną z odstępem 0,0025. [Tabela 2](https://publish.uwo.ca/~jnuttall/wronskRH.pdf) podaje jego wartości liczbowe.

## Krótszy ogon dla dowolnego rzędu

W oszacowaniu z lematu o ogonie można zastąpić $144$ liczbą $25$ pod warunkiem zachowania ograniczenia $X\ge r+2$. W istocie, dla $X\ge r$ dowód cytowanego lematu daje dla zaburzenia od wyrazów theta o $n\ge2$ górną granicę $27X\sum_{n\ge2}n^4e^{-n^2X/12}$, a dla części symetrycznej pierwszego wyrazu margines $2X-2p-1$. Każdy wyraz oszacowania maleje przy $X\ge25$. Pierwszy przy $X=25$ wynosi $10800e^{-25/3}<2.7$, gdyż $\sum_{j=0}^{18}(25/3)^j/j!>4000$. Ilorazy kolejnych wyrazów są mniejsze niż $(3/2)^4e^{-125/12}<1/100$. Przykładowo $e^{125/12}>e^8>1024$. Zatem cały błąd jest mniejszy niż $2.7/(1-1/100)<3$. Dla $p\le r$ i $X\ge r+2$ margines wynosi co najmniej 3. Pozostała część argumentu o dodatniej części symetrycznej i przejściu do kolejnych całek pozostaje dokładnie taka jak w cytowanym lemacie. Dostajemy właściwy ścisły znak wszystkich $P_{p,m}$, gdy $X\ge\max(25,r+2)$. Przy $t\ge3/4$ mamy $X\ge\pi e^3>63$ (np. $\pi>3.14$, $e^3>20.08$, których iloczyn przekracza 63). To wystarcza dla $r\le61$. Jest to wniosek z już opublikowanego w preprincie oszacowania normy.

## Wpisy macierzy i ich przedziały

Ustalamy $L=256$. Dla $s\ge0$ kładziemy $b_s=L^s\Psi_{s+1}$, zaś $b_{-1-j}=(-1)^j L^{-1-j}\Phi^{(j)}$ dla $j\ge0$. Zachodzi $b'_s=-L b_{s-1}$. Macierz $H(t)_{ij}=b_{m-1-i-j}(t)$ ma te same znaki początkowych minorów co macierz pochodnych, gdyż skale wierszy i kolumn są dodatnie, a sparowane znaki $(-1)^i$ znoszą się w wyznaczniku. Należy uwzględnić czynnik $\epsilon_p$ przy przejściu do $P_{p,m}$.

Weryfikator `niezalezny.cpp` odtwarza dane dla dokładnych minimów bez wczytywania plików momentowych. W 129 punktach $j/64$, $0\le j\le128$, funkcja `negative` wyznacza przedziały dla $b_{-470},\ldots,b_{-1}$. Dla jednego składnika $(-1)^h\Phi_n^{(h)}=e^{t-y}Q_h(y)$, gdzie $Q_0=2y^2-3y$, $Q_{h+1}=(4y-1)Q_h-4yQ'_h$. Współczynniki są całkowite. Dla orientacji odcięcia, na okręgu o promieniu $1/8$ moduł pojedynczego składnika nie przekracza $5000e^{-y/4}$ dla rzeczywistego $0\le t\le2$ i $y=\pi n^2e^{4t}$. Stąd oszacowanie Cauchy'ego $5000 h!8^h e^{-y/4}$. Kod urywa sumę po przekroczeniu $y>16[P+100+(K+1)(\lceil\log_2(8(K+1))\rceil+2)]$, gdzie $K=469$, $P=1600$. Dalsze $y$ rosną co najmniej o $\pi$ na krok. Do wpisów dodano błąd $2^{-P}$. Nieparzyste pochodne w zerze znikają dzięki parzystości jądra. Potęgi, iloczyny o obu znakach i funkcje elementarne są obejmowane przedziałami MPFR, z zaokrągleniem skierowanym na zewnątrz. W generatorze dodatnich sum funkcje mnożenia i dzielenia dla argumentów nieujemnych stosuje się tylko do takich argumentów.

W $t=2$ każdy $b_s$ dla $0\le s\le60$ mieści się w $[-2^{-6000},2^{-6000}]$. Rzeczywiście, dla $v\ge0$ mamy $\pi n^2e^{4(2+v)}>9000n^2e^{4v}$. Używając $(2y^2+3y)e^{-y/2}<16$ i sumując $e^{-y/2}$, dostajemy $|\Phi(2+v)|\le 2^{14}e^{-4500}e^{-256v}$. Całkowanie z wagą $256^s v^s/s!$ daje żądaną granicę. Weryfikator przenosi dodatnie momenty z $2$ do $0$ krokiem $1/64$. Wyszukiwanie paneli prowadzone było niezależnie w przeciwnym kierunku, od opublikowanych przedziałów w zerze. Ostateczne pokrycie sprawdzamy jeszcze raz pierwszą metodą.

## Jawne błędy Taylora

W dysku $|z-c|\le1/4$ dla $0\le c\le2$ i $v\ge0$ mamy dla $w=\pi n^2 e^{4(z+v)}$ liczby $Y=\Re w>n^2e^{4v}/2$ i $|w|\le2Y$. Ponieważ $(8Y^2+6Y)e^{-Y/2}<64$, a $\sum_{n\ge1}e^{-n^2/8}<3$, wynika kolejno

$$|\Phi(z+v)|\le 2^{12}e^{v-e^{4v}/8}\le 2^{24}e^{-v},\qquad |\Phi(z+v)|\le 2^{110} e^{-64v}.$$

Drugie oszacowanie wynika z maksymalizacji $65v-e^{4v}/8$, której maksimum jest mniejsze niż 64. Dla $s\ge0$ całkujemy z wagą $256^s v^s/s!$. W dysku $|z-c|\le1/8$ otrzymujemy $|b_s(z)|\le 2^{\min(24+8s,110+2s)}$. Dla $s=-1-j$ stosujemy wzór Cauchy'ego na dodatkowym okręgu o promieniu $1/8$. Wtedy $|b_s(z)|\le 2^{24}j!/32^j$ (pominięto korzystny czynnik $1/256$). Dla $0\le j\le165$ mamy $j!/32^j<2^{158}$, a dla $0\le j\le64$ ta wielkość nie przekracza 1. W pierwszej nierówności wystarczy porównać wartości na końcach, gdyż iloraz kolejnych wyrazów wynosi $(j+1)/32$. Ograniczenie na prawym końcu można sprawdzić jako nierówność między liczbami całkowitymi. Stąd $2^{250}$ jest wspólnym ograniczeniem dla indeksów od $-166$ do 60 na dysku o promieniu $1/8$.

Przesunięcie o rzeczywistą dyadyczną odległość $h$ obliczamy za pomocą współczynników $(-L)^q b_{s-q}(c)/q!$. Dla $|h|\le1/64$ błąd po stopniu $D$ nie przekracza $2^{251}(8|h|)^{D+1}$. W kodzie $|h|$ w tym oszacowaniu może zostać zaokrąglone w górę do potęgi dwójki. Stopień 430 służy do przeniesienia momentów między węzłami $j/64$, a stopień 260 do obliczenia wartości i pochodnych w środku panelu z najbliższego węzła. Suma jest liczona schematem Hornera na przedziałach.

## Ścisły znak na całym panelu

Dla środka $c$ wybieramy dolnotrójkątną całkowitą macierz $C$ o dodatniej przekątnej, zbudowaną z przybliżonych wielomianów ortogonalnych dla momentów w środku. Przybliżenie służy tylko do wyboru $C$. Dowód wykorzystuje faktyczne współczynniki całkowite po zaokrągleniu i wymaga dodatniej przekątnej. Skoro $C$ jest dolnotrójkątna, początkowy blok $CHC^T$ jest kongruentny z odpowiednim początkowym blokiem $H$. Znak każdego z ich wyznaczników jest ten sam.

Dla pary indeksów $i,j$ powstają dokładne współczynniki $a_w=\sum_{u+v=w} C_{iu}C_{jv}$. Wpis przekształconej macierzy to $g=\sum_w a_w b_{m-1-w}$. Każdy współczynnik Taylora wyliczamy **po zsumowaniu ze znakami**. Dla promienia panelu $d$ zmienność ograniczamy przez

$$\sum_{h=1}^{78}\frac{(Ld)^h}{h!}\left|\sum_w a_w b_{m-1-w-h}(c)\right|+\left(\sum_w |a_w|\right) 2M(8d)^{79},$$

gdzie $M=2^{\min(24+8(m-1),110+2(m-1))}$ dla użytych wpisów. Ujemne indeksy surowej macierzy mają $j\le64$. Ich ograniczenie $2^{24}$ jest uwzględnione w $M$. Promień panelu jest najwyżej $1/128$. Kod przechodzi na siatkę $2^{-1050}$, zaokrąglając końce na zewnątrz. Sumy po $w$, iloczyny i porównania są wykonywane na liczbach całkowitych. Otrzymujemy przedziały ważne jednocześnie dla wszystkich rzeczywistych $t\in[c-d,c+d]$.

Dzielimy indeksy na parzyste i nieparzyste, zaczynając od zera. W bloku parzystym dolny koniec wpisu diagonalnego musi być większy od sumy ograniczeń górnych modułów pozostałych wpisów w tym samym wierszu tego bloku. W bloku nieparzystym taką samą kontrolę stosujemy do macierzy z przeciwnym znakiem. Symetria i ścisła dominacja przekątniowa dają dodatnią określoność obu sprawdzanych macierzy. Dla każdego początkowego bloku możemy zatem przegrupować indeksy do postaci

$$\begin{pmatrix}A&V\\ V^T&-B\end{pmatrix},\qquad A>0,\quad B>0.$$

Dopełnienie Schura $-B-V^T A^{-1}V$ jest ujemnie określone dla każdego $V$. Liczba kierunków ujemnych w bloku rozmiaru $p$ wynosi więc $\lfloor p/2\rfloor$, a znak wyznacznika to $(-1)^{\lfloor p/2\rfloor}=\epsilon_p$. Ten argument kontroluje wszystkie początkowe minory na całym panelu. Program odrzuca osobliwe lub nierozstrzygnięte podstawy oraz każdy brak ścisłej dominacji. Przed wykorzystaniem listy paneli niezależny weryfikator sprawdza dokładnie, czy sąsiednie końce są równe i czy suma rozłącznych wnętrz wraz z końcami obejmuje $[0,1]$ albo $[0,3/4]$ w dopuszczonym zakresie rzędów.

## Świadkowie dolnych granic

Weryfikator dolnych granic `residual.inc` wybiera całkowitą macierz trójkątną i weryfikuje jej kongruencję na całych wejściowych przedziałach. Dokładne iloczyny GMP i ścisła dominacja przekątniowa dają pierwszy rząd o niewłaściwym znaku. W tym zastosowaniu przyjmujemy jedynie zwrot równy żądanemu, dodatniemu numerowi rzędu. Opis kontroli jest w `dane/certyfikacja.md`. Dla dokładnych minimów `niezalezny.cpp` wylicza wejścia wyłącznie z szeregu theta i oszacowań podanych powyżej. Skan ze zmiennym $t$ i skany sąsiednich poziomów mogły jedynie zaproponować świadków.

Większe jednostronne oszacowania wykorzystują archiwalne przedziały momentów o $L=256$ z [pakietu preprintu](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/5630f672d20f595cc178eed5708ec485cab2788c/papers/linear-bounds/certificates.zip). Dla $t=15/8192$ wykorzystujemy je bez przesuwania. Dla mniejszych rzędów poza tabelą dokładną wejścia przesuwamy z zera. Dodatnie momenty otrzymujemy przez całkowanie szeregu $\Phi$ do stopnia 299. Dla $|h|\le1/8$ błąd $b_s$ ma moduł najwyżej $2^{22}(4|h|)^{300}|h|(256|h|)^s/(s+1)!$, korzystając z promienia $1/4$ przy wykorzystywanym środku blisko zera, gdzie $|\Phi|<2^{20}$. Ujemne indeksy liczymy bezpośrednio w przesuniętym punkcie. Część sprawdzająca większe rzędy nie uczestniczy w certyfikacji dokładnej tabeli.
