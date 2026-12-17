# Alfa CIII · brakujące założenie o potędze w zerze

17 grudnia 2026 · [Punkty 2, 4 i 5](STATUS.md#kolejnosc) · [Prosta osobliwości](ALFA_CII.md) · [Punkt wyjścia](ALFA_XXXV.md) · [Profil](ALFA_XCIX.md)

**Wniosek analityczny.** W obu klasach XCIX warunek (35.2) jest automatyczny przy $2k\notin\mathbb Z$. Dotyczy to również szeregów z $\Gamma\le1$ i dowolnie długimi lukami. Poniżej rozszerzamy sam wniosek o potędze na większą klasę. Wniosek o minimum w §3 wykorzystuje odrębne projekty dowodów o znaku.

## 1. Obrót i pierwszy kontakt

Niech $F(v)=e^{cv}g(e^{b_0v})$ z XXXV i $R$ z (102.1). Funkcja jest niestała. Na dodatniej osi $F(t)>0$ i
$$
 \log F(t)=-a_1e^{b_0t}+O(1+t)
\tag{103.1}
$$
przez dominację pierwszej wagi. Przy $k$ niewymiernym wystarcza dowolny niezerowy współczynnik dodatniego stopnia. Niech zatem $k=a/b$ w postaci nieskracalnej, $b\ge3$. Gdyby nie było (35.2), wszystkie niezerowe stopnie byłyby podzielne przez $b$. W otoczeniu zera mielibyśmy $F(v)=F(\omega v)$ dla każdego $\omega^b=1$.

Gdy $R=0$, wybieramy pierwiastek z $\Im\omega\ne0$. Na promieniu $v=t\ge0$ pierwszy kontakt $e^{b_0\omega t}$ z prostą $\Re Y=0$ następuje w skończonym czasie $\pi/(2b_0|\Im\omega|)$. Do tego czasu obie strony są holomorficzne w otoczeniu odcinka i równe przez kontynuację. W punkcie kontaktu $t_0$ funkcja $F(t)$ jest nadal holomorficzna. Mapa $t\mapsto e^{b_0\omega t}$ ma tam niezerową pochodną. Jej lokalna odwrotność $\psi$ daje przedłużenie
$$
 Y\longmapsto e^{-c\omega\psi(Y)}F(\psi(Y))
$$
przez punkt kontaktu. Zgadza się ono z $g$ po stronie $\Re Y>0$ przez tożsamość w dysku przeciętym z półpłaszczyzną. To przeczy CII.

Gdy $0<R\le\infty$, wybieramy pierwiastek z $\Re\omega<0$. Jeśli jest pierwszy kontakt z prostą $\Re Y=-R$, stosujemy poprzedni argument. Działa on też przy styczności. Jeśli kontaktu nie ma, to $F(t)=F(\omega t)$ dla wszystkich $t>0$. Teraz $g$ jest analityczna w 0 i ma tam skończony rząd $j$ z niezerowym współczynnikiem $g_j$, gdyż nie jest tożsamościowo zerowa. Dostajemy
$$
 \log|F(\omega t)|=(c+b_0j)t\Re\omega+\log|g_j|+o(1),
$$
co przeczy (103.1). Argument nie zakłada, że cały obrócony promień pozostaje w dziedzinie pierwotnego szeregu. Gdy $b=2$, $R=0$, jedyny nietrywialny obrót pozostaje na osi i ten dowód nie działa. Jest to ważne dla parzystej funkcji theta.

## 2. Więcej wag w paśmie

Dla samego (35.2) wystarcza także XXXV i warunek
$$
 \#\{j:A/3\le a_j\le 3A\}=o(A/\log A)\quad(A\to\infty).
\tag{103.2}
$$
Nie zakładamy odstępów. Pokazujemy, jak dostosować CII. W tym paragrafie grupujemy parametry $a_j$ przy każdym odstępie $a_{j+1}-a_j\ge a_j^{-2}$, nadal trzymając pierwszą wagę osobno. Grupa zaczynająca się przy $A_i$ kończy się przed $2A_i$ dla dużego $i$, bo suma kroków aż do ewentualnego przekroczenia wyniosłaby $o(A_i^{-1})$. Stąd $w_i=o(A_i^{-2})$. Używamy definicji (78.2) bez ograniczenia wykładnika liczności i piszemy $N_i=(d_0+1)\#\{j:j\in i\}$. Mamy $N_i\log A_i=o(A_i)$. W szczególności $\log E_i\le O(1+\log A_i)$ bezpośrednio z sumy współczynników z (78.2).

Zamiast kosztu $N_i u_i^2$ w (102.2) używamy bazy z dowodu (102.3). W normie maksimum na danych początkowych koszt przejścia od $E_i$ to co najwyżej $N_i!(1+w_i)^{N_i}$. W bazie trójkątnej moduły wpisów $(I-D)^m$ są ograniczone przez wpisy $((1+w_i)I+S)^m$, więc norma jest $\le e^{mw_i}N_i(1+m)^{N_i}$. Przesunięcie do $|z|\le K A_i$ kosztuje $\exp(O_K(w_i A_i+N_i\log(2+A_i)))$ przez (91.1). Zatem
$$
 |Q_{i,m}(A_iY)|\le E_i\exp\left(O_K\big(
 w_i(A_i+m)+N_i\log(2+A_i+m)\big)\right).
$$
Błąd w wykładniku to $o(A_i+m)$ jednostajnie w $m\ge0$ przy $i\to\infty$ przez malejący iloraz $\log(2+x)/x$. To wystarcza do zbieżności oraz do (102.4). Odwrotna osłona (102.3) jest bez zmian.

Trzeba jeszcze poprawić kwadrat w koszcie (91.2). Dla $N$ danych łącznie, $n$ wewnątrz i $l=N-n\ge1$ na zewnątrz, niech $0<g_0\le1$ oddziela węzły wewnętrzne od zewnętrznych. Przy $|h_j|\le3$ zachodzi
$$
 J(B_I,z)\le (C/g_0)^N J(B,z).
\tag{103.3}
$$
Istotnie po zastosowaniu operatora usuwającego zewnętrzne węzły w XCI §2 odwracamy w bazie wewnętrznej $l$ macierzy dwudiagonalnych. Każda odwrotność ma na $d$-tej nadprzekątnej moduły $\le g_0^{-1-d}$. W iloczynie łączne przesunięcie jest co najwyżej $n-1$, a suma liczby sposobów jego rozłożenia wynosi
$$
 \sum_{d=0}^{n-1}{l+d-1\choose d}={l+n-1\choose n-1}\le 2^N.
$$
Łączna potęga $1/g_0$ nie przekracza $N-1$. Operator usuwający i zmiany bazy kosztują $C^N$. To dowodzi (103.3). Dla $l=0$ niczego nie odwracamy.

W (102.4) mamy teraz $N=o(A/\log A)$ i $g_0\ge cA^{-3}$, dlatego zarówno $N!$ jak i (103.3) kosztują $\exp(o(A))$. Sprzeczność z (102.3) pozostaje. Dowodzi to twierdzenia CII dla nowego podziału, a §1 daje (35.2) w klasie (103.2). Przykładowo $a_j=\pi j^2$ spełnia (103.2). Sam warunek (103.2) nie daje jeszcze oszacowań amplitud w dwóch siodłach ani wyboru z XCII.

## 3. Skutek dla oscylacji

Dla $0<k<1/2$ i obu klas XCIX otrzymujemy z (93.1), (93.2), (99.2) oraz §1 projekt
$$
 \boxed{E_r=M(r)+o(1),\qquad \liminf E_r=\liminf M(r).}
\tag{103.4}
$$
Używamy stałych grup XCIX. Na każdym ciągu z $M(r)\to c>0$ mamy (93.1). Na ciągu z $M(r)\to0$ możemy już stosować LXXXI §4 w wersji XCIII. Zwartość przedziału wartości profilu daje (103.4). Znika zastrzeżenie o podciągach zerowych z końca XCIX. Kryterium istnienia granicy (99.7) pozostaje bez zmian. Nie wynika stąd jeszcze tempo zbieżności na każdym podciągu zerowym.

Dla samego (103.2), przy $2k\notin\mathbb Z$, XXXV daje projekt $m_f(r)=2r+O_f(r/\log r)$. Przejścia od znaku do minimum pozostają zależne od wcześniejszej analizy. Dowód (35.2) i (103.3) można czytać bez niej.
