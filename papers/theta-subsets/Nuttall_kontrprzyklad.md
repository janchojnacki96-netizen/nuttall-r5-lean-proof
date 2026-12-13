# Jedno dodatkowe całkowanie nie zawsze wystarcza

**Projekt Zrozumienie · 13 grudnia 2026 · dowód wspomagany komputerowo do niezależnego audytu**

## Wynik

Niech $m_S(r)$ oznacza najmniejszą liczbę całkowań ogonowych, po której suma składników theta o indeksach z $S$ jest regularna znakowo do rzędu $r$. Badamy zdanie, że dla każdego rzędu i każdej pary pierwszych zachowanych indeksów $a<b$ zawsze zachodzi $m_S(r)\le m_{\{a,b\}}(r)+1$.

**To zdanie jest fałszywe.** Wystarcza jeden dodatkowy składnik o wadze 1, by je obalić. Dla $a=6$, $b=7$ i $r=159$ otrzymujemy
\[
 m_{\{6,7\}}(159)=31,\qquad m_{\{6,7,8\}}(159)=36,\qquad
 m_{\{6,7,8,9\}}(159)=35.
\]

| Rząd | Para | Minimum pary | Trójka | Minimum trójki | Różnica |
|---:|:---:|---:|:---:|---:|---:|
| 81 | 4, 5 | 21 | 4, 5, 6 | 23 | +2 |
| 97 | 5, 6 | 7 | 5, 6, 7 | 9 | +2 |
| 117 | 5, 6 | 26 | 5, 6, 7 | 29 | +3 |
| 159 | 6, 7 | 31 | 6, 7, 8 | 36 | +5 |

W ostatnim wierszu po 32 całkowaniach trójki wszystkie testy w zerze do rozmiaru 159 są dodatnie. Przy $t=1/512$ test rozmiaru 157 jest ujemny. W pierwszych trzech wierszach porażkę po jednym dodatkowym całkowaniu widać już w zerze.

W każdym z czterech przykładów porównanie z dokładnością do jednego kroku zawodzi także po dopisaniu do trójki dowolnego zbioru dalszych indeksów, w tym całego nieskończonego ogona. Dopuszczamy niezależne wagi od 0 do 1. Dla jądra zaczynającego się od $6,7,8$ potrzeba zawsze co najmniej 35 całkowań przy rzędzie 159.

**Zakres.** Kontrprzykłady dotyczą uogólnienia na dowolną parę i każdy rząd. Pozostawiają otwartą pierwotną hipotezę o parze $1,2$ i pełnej theta, jak również pytanie o wszystkie dostatecznie duże rzędy dla ustalonej pary. Nie wynika z nich nieograniczoność różnic.

## 1. Precyzyjne sformułowanie i najkrótszy kontrprzykład

Piszemy
\[
 X_j(t)=\pi j^2e^{4t},\qquad \phi_j(t)=e^t X_j(t)(2X_j(t)-3)e^{-X_j(t)},\qquad
 IF(t)=\int_t^\infty F(u)\,du .
\]
Niech $D=-\partial_t$, $I^0F=F$ i $\sigma_p=(-1)^{p(p-1)/2}$. Dla dodatnich, ściśle rosnących list $x_1,\ldots,x_p$ oraz $y_1,\ldots,y_p$ wymagamy
\[
       \sigma_p\det[(I^n F)(x_i+y_j)]_{1\le i,j\le p}\ge0
       \qquad(1\le p\le r).                                           \tag{1}
\]
Minimum $m_F(r)$ liczymy po całkowitych $n\ge0$, z umową $+\infty$ dla pustego zbioru. Dla $F=\sum_{j\in S}\phi_j$ używamy zapisu $m_S(r)$. Wszystkie ustalone pochodne i całki sum z wagami w $[0,1]$ zbiegają lokalnie jednostajnie przez wykładniczy zanik w $j^2e^{4t}$.

Kładziemy $M_k(F;t)=I^kF(t)$ dla $k\ge0$ oraz $M_{-k}(F;t)=D^kF(t)$ dla $k>0$. Oznaczamy
\[
 W_p^n(F;t)=\sigma_p\det[M_{n-i-j}(F;t)]_{0\le i,j<p},
 \qquad W_0^n=1,\qquad h_p^n=W_p^n/W_{p-1}^n.                           \tag{2}
\]
Ilorazu używamy przy dodatnim mianowniku. Definicja $W$ zgadza się z $D_p^n$ we wcześniejszych notach. Liczba $p$ oznacza rozmiar pojedynczego wyznacznika i może być mniejsza od badanego rzędu $r$.

**Do obalenia twierdzenia wystarczą dwa testy.** Niech $H=\phi_4+\phi_5$, $G=H+\phi_6$. Poniżej wykazujemy
\[
 \begin{aligned}
 W_p^{21}(H;t)&>0 &&(p\le81,\ t\ge0),\\
 W_{81}^{22}(G;0)&<0 .
 \end{aligned}                                                        \tag{3}
\]
Pierwszy test daje $m_H(81)\le21$, drugi $m_G(81)\ge23$, czyli $m_G(81)>m_H(81)+1$. W pierwszym teście potrzeba 81 przedziałów oraz kontroli prawej półosi. Drugi wymaga jednego punktu. Pozostałe obliczenia służą wyznaczeniu dokładnych minimów, mocniejszych przykładów i osłon nieskończonych ogonów.

**Dlaczego te testy wystarczają?** Po zlaniu obu list w (1) i podzieleniu przez dodatnie iloczyny różnic dostajemy konieczne słabe znaki w (2). Dwa zestawy znaków od $D$ w wierszach i kolumnach się znoszą. Ujemność w zerze przechodzi przez ciągłość na małe dodatnie argumenty. Całkowanie zachowuje (1), gdyż po odjęciu od każdej kolumny następnej pierwotnej kolumny otrzymujemy całki po uporządkowanych przedziałach, ostatnim do nieskończoności. Wieloliniowość daje żądany znak. Porażka na danym poziomie wyklucza zatem wszystkie niższe poziomy.

Ścisłe znaki $W_p^n>0$ dla $p\le r$, $t>0$ wystarczają. Dla układu funkcji o niezerowych początkowych wrońskianach wyznaczniki wartości w rosnących węzłach mają znak odpowiedniego wrońskianu. Istotnie po podzieleniu przez pierwszą funkcję, odjęciu sąsiednich wierszy i rozwinięciu względem pierwszej kolumny pozostają całki z pochodnych ilorazów na uporządkowanych przedziałach. Wrońskian pierwszych $j$ takich pochodnych to wrońskian pierwszych $j+1$ funkcji podzielony przez pierwszą funkcję w potędze $j+1$. Indukcja daje niezerowość, zlanie ustala znak. Stosujemy ten fakt najpierw do kolejnych pochodnych $f=I^nF$, następnie do przesunięć $f(\,\cdot\,+y_j)$. Otrzymujemy (1).

## 2. Dane rozstrzygające

### 2.1. Poziomy wystarczające

W każdym wierszu mamy $W_p^n>0$ dla wszystkich $1\le p\le r$ i wszystkich $t\ge0$. Kolumna $T$ podaje granicę pomiędzy obliczeniami przedziałowymi (§§3–4) i dowodem na całej prawej części półosi (§5). Numer służy do odszukania plików certyfikatu.
\[
\begin{array}{c|c|r|r|c|r}
 \text{nr}&S&r&n&T&\text{liczba okien}\\ \hline
 0&4,5&81&21&5/32&81\\
 1&4,5,6&81&23&5/32&80\\
 2&5,6&97&7&3/32&59\\
 3&5,6,7&97&9&3/32&59\\
 4&5,6&117&26&5/32&122\\
 5&5,6,7&117&29&5/32&120\\
 6&6,7&159&31&4/32&130\\
 7&6,7,8&159&36&4/32&127\\
 8&6,7,8,9&159&35&4/32&129
\end{array}                                                            \tag{4}
\]

### 2.2. Poziomy konieczne

W każdym z dziewięciu testów przy $t=0$ w poniższej tabeli wszystkie $W_i^{n-1}$ dla $i<p$ są dodatnie, a $W_p^{n-1}$ jest ujemny. Numer odpowiada wierszowi (4).
\[
\begin{array}{c|rrrrrrrrr}
 \text{nr}&0&1&2&3&4&5&6&7&8\\\hline
 n-1&20&22&6&8&25&28&30&35&34\\
 p&81&81&97&97&116&117&157&159&158
\end{array}                                                            \tag{5}
\]
Z (4) i (5) otrzymujemy dokładnie podane minima. W szczególności czwarty zachowany składnik w przykładzie $6,7,8,9$ obniża minimum o jeden w stosunku do trójki.

### 2.3. Co dzieje się po dokładnie jednym dodatkowym całkowaniu

W tabeli $H=\phi_a+\phi_{a+1}$, $G=H+\phi_{a+2}$, $n=m_H(r)+1$. Wszystkie niższe znaki w podanych punktach są ścisłe i poprawne, $h_p^n(H;t)>0$. Ostatnia kolumna podaje iloraz z błędem poniżej $10^{-8}$.
\[
\begin{array}{r|r|r|r|c|r}
a&r&n&p&t&h_p^n(G;t)/h_p^n(H;t)\\\hline
4&81&22&81&0&-0{,}346498177\\
5&97&8&97&0&-0{,}114862045\\
5&117&27&116&0&-0{,}083786781\\
6&159&32&157&1/512&-0{,}039456242
\end{array}                                                            \tag{6}
\]
W pierwszym wierszu względny spadek $1-h(G)/h(H)$ przekracza $1{,}34649$. W ostatnim wierszu dla $G$ przy $t=0$ sprawdzono ściśle dodatnie znaki aż do $p=159$. Ujemność rozmiaru 157 przy $t=1/512$ pokazuje, że pominięcie wnętrza półosi na tym poziomie dałoby błędny wniosek.


## 3. Momenty i świadkowie ujemnego znaku

### 3.1. Osłony błędu

Dla $t_0,u\ge0$, zespolonego $|z|\le1/4$ oraz dowolnych rzeczywistych wag w $[0,1]$ mamy
\[
 |F(t_0+u+z)|\le 10^9 e^{-u},\qquad |I^lF(t_0+z)|\le10^9\quad(l\ge0).       \tag{7}
\]
Istotnie $y=|X_j(t_0+u+z)|\ge\pi j^2e^{4u-1}>1$ i $\Re X_j\ge y/2$. Składnik ma moduł najwyżej $5y^{9/4} e^{-y/2}\le1000 e^{-y/4}$. Sumujemy przez $y/4\ge\pi j^2/(4e)+u$. Całki bierzemy w kierunku rzeczywistym. W punkcie 2 dla $\phi_1$ wszystkie całki dodatniego rzędu są poniżej $10^{-3600}$, bo dla $y=\pi e^{8+4u}$ zachodzi $2y^{9/4}e^{-y}\le e^{-0{,}95y}<10^{-3600}e^{-u}$.

Program **blocks.py** wyznacza dane dla $\phi_1$ na siatce $i/32$ od 2 do 0. Używa szeregów Arb dla pochodnych od rzędu 0 do 1509. Całki rzędów 1 do 185 przenosi wstecz krokiem $-1/32$. W tej pracy potrzebne są jedynie rzędy całek do 36. Pliki pośrednie zawierają przedziały z błędami zaokrągleń.

Przy $N=1510$, $|x|\le1/32$ stosujemy
\[
 M_k(t_0+x)=\sum_{l=0}^{N-1+k} M_{k-l}(t_0)\frac{(-x)^l}{l!}
                   +\mathcal R_k .
\]
Przy $E_N(v)=10^9(4v)^N/(1-4v)$ reszta dla $k>0$ ma moduł najwyżej $E_N(|x|)|x|^k/k!$ przez całkowanie na odcinku. Dla $k=-l\le0$ osłona wynosi $E_N(|x|+1/32)32^l l!$ przez oszacowanie Cauchy'ego wokół $x$ zastosowane do reszty szeregu jądra z (7). Splot szeregu z ciągiem $(-x)^l/l!$ daje wszystkie sumy na raz.

Korzystamy z dokładnego przesunięcia
\[
 M_k(\phi_j;t)=j^{-1/2}M_k(\phi_1;t+\tfrac12\log j).
\]
Program **direct.py** wybiera najbliższy punkt siatki dla prawej strony i sprawdza jego odległość przedziałowo, zawsze poniżej $1/64$. Przybliżenia zmiennoprzecinkowe służą wyłącznie do proponowania punktu i wyświetlania danych pomocniczych.

### 3.2. Dwie metody sprawdzania znaków w wybranych punktach

Program **negative.py** oblicza (5)–(6) z tożsamości Desnanota i Jacobiego
\[
 W_{i+1}^k W_{i-1}^{k-2}=(W_i^{k-1})^2-W_i^k W_i^{k-2}.                  \tag{8}
\]
Poziomy pomocnicze o ujemnym indeksie rozumiemy przez wzór (2). W (8) używamy pierwszego i ostatniego wiersza oraz pierwszej i ostatniej kolumny. Znak wynika z $\sigma_{i+1}\sigma_{i-1}=-1$. Zaczynamy od rzędu 0 złożonego z jedynek i rzędu 1 złożonego z momentów. Przy każdym dzieleniu sprawdzamy, że przedział mianownika nie zawiera zera. W podanych testach sprawdzane są też wszystkie wcześniejsze rozmiary na docelowym poziomie.

Osobny program **crosscheck.py** odtwarza 18 rozstrzygających znaków bez przesunięcia do $\phi_1$, bez (8) i bez korzystania z jakichkolwiek danych pierwszego programu. Buduje pełną macierz (2) i oblicza jej wyznacznik funkcją **arb_mat.det**. Obie metody korzystają z arytmetyki Arb. Druga kontroluje świadków punktowych, a pokrycie odcinków sprawdza metoda z §4.

Dla drugiej metody pochodne obliczamy wprost z szeregu $\phi_j(t+z)$. Dla całki rzędu $l=1,\ldots,36$ liczymy
\[
 \int_0^\infty \frac{u^{l-1}}{(l-1)!}\,\phi_j(t+u)\,du.
\]
Na $[0,1]$ bierzemy osiem równych odcinków o środkach $c$ i promieniu $h=1/16$. W każdym odcinku rozwijamy $\phi_j(t+c+hx)$ do stopnia 1369, mnożymy przez $(c+hx)^{l-1}$ i całkujemy wielomian po $-1\le x\le1$ z czynnikiem $h/(l-1)!$. Łączny błąd obcięcia na $[0,1]$ jest co najwyżej $E_{1370}(h)$ przez (7). Dla $u\ge1$ i $j\ge4$ mamy $Y=X_j(t+u)\ge16\pi e^4(1+4(u-1))$. Użycie $2Y^{9/4}e^{-Y}\le e^{-0{,}95Y}$ oraz $u^{l-1}\le e^{35(u-1)}$ ogranicza resztę przez $10^{-1050}$.

Przykładowo druga metoda daje przy $p=81,n=22,t=0$
\[
 4{,}79\cdot10^{7917}<W_{81}^{22}(\phi_4+\phi_5;0)<4{,}80\cdot10^{7917},
\]
\[
 -8{,}00\cdot10^{7916}<W_{81}^{22}(\phi_4+\phi_5+\phi_6;0)<-7{,}99\cdot10^{7916}.
\]
Są to same podpisane wyznaczniki. W (6) porównujemy ich ilorazy z poprzednimi rozmiarami.

## 4. Jak sprawdzono całe przedziały

### 4.1. Baza w środku okna

W punkcie $t_0$ kładziemy $\mathcal L(z^k)=M_{n-k}(F;t_0)$ i rozszerzamy liniowo na wielomiany. Tworzymy moniczne wielomiany
\[
 \begin{aligned}
 P_{-1}&=0,\quad P_0=1,\quad f_i(k)=\mathcal L(z^kP_i),\quad H_i=f_i(i),\\
 c_i&=f_i(i+1)/H_i,\qquad a_i=c_i-c_{i-1},\qquad c_{-1}=0,\\
 b_i&=H_i/H_{i-1}\ \ (i>0),\qquad b_0=0,\\
 P_{i+1}&=(z-a_i)P_i-b_iP_{i-1}.
 \end{aligned}                                                         \tag{9}
\]
Indukcyjnie $P_i$ jest ortogonalny względem $\mathcal L$ do wszystkich wielomianów niższego stopnia. Dla $P_{i+1}$ w testach z $z^k$ do $k=i-2$ wyrazy znikają przez indukcję. W teście $k=i-1$ dla $i>0$ zostaje $H_i-b_iH_{i-1}=0$. Dla $k=i$ mamy $f_i(i+1)-a_iH_i-b_i f_{i-1}(i)=0$, z pominięciem ostatniego wyrazu przy $i=0$. Stąd $\mathcal L(P_i^2)=H_i$.

Sprawdzamy $(-1)^i H_i>0$ dla $i<r$. Przy $d_i=1/\sqrt{|H_i|}$ wielomiany $T_i=d_i P_i$ dają przez kongruencję diagonalną macierz $J$ z kolejnymi znakami $+1,-1,+1,\ldots$. Oznaczamy przez $T$ dolnotrójkątną macierz współczynników $T_i$. Każdy początkowy blok podlega takiej samej zmianie bazy. Rekurencję (9) stosujemy wprost do ciągów $f_i(k)$, wstawiając dokładne zera z ortogonalności.

### 4.2. Od środka do całego okna

Program **base.py** ogranicza normę maksymalnej sumy modułów w wierszu dla macierzy
\[
 K(x)=T[M_{n-i-j}(F;t_0+x)]_{0\le i,j<r}T^{\mathsf T}.
\]
Mamy $K(0)=J$. Kładziemy $L=215$ i
\[
 \begin{aligned}
 B_*&=\max_{i<r-1}(|a_i|+|b_i|d_i/d_{i-1}+d_i/d_{i+1}),\\
 q_k&=\frac{d_{r-1}}{k!}\sum_{j<r} d_j|\mathcal L(z^kP_{r-1}P_j)|,\\
 S_0&=1,\qquad S_k=\max(q_k,B_* S_{k-1}/k)\quad(1\le k<L).
 \end{aligned}
\]
W $B_*$ pomijamy wyraz z $b_0$. Współczynnik $x^k$ ma normę wierszową najwyżej $S_k$, bo ostatni wiersz daje $q_k$, a w pozostałych różniczkowanie odpowiada mnożeniu przez $-z$, więc działa (9). Do obliczenia $q_k$ powtarzamy rekurencję z czynnikiem $P_{r-1}$. Przy $j+k<r-1$ odpowiedni wpis jest zerem przez ortogonalność.

Niech $Z_j=8^{\max(j-n,0)}(\max(j-n,0))!$ oraz $C_*=\max_i\sum_j|T_{ij}|\sqrt{Z_{2j}}$, z dopuszczeniem majorant współczynników z (9) przez sumy modułów. Na okręgu promienia $1/8$ wokół $t_0$ stosujemy (7) i dodatkowy promień $1/8$ do różniczkowania. Daje to $|M_{n-i-j}|\le10^9 Z_{i+j}\le10^9\sqrt{Z_{2i}Z_{2j}}$ przez logarytmiczną wypukłość. Dla promienia $h$ okna sprawdzamy
\[
 \sum_{k=1}^{L-1} S_k h^k+
 10^9 r C_*^2\,\frac{(8h)^L}{1-8h}<0{,}9999 .                            \tag{10}
\]
Ostatni składnik ogranicza resztę przez wzór Cauchy'ego. Zatem $\|K(x)-J\|_\infty<1$ przy $|x|\le h$. Dla każdego początkowego bloku po pomnożeniu z lewej przez odpowiedni blok $J$ dostajemy identyczność plus macierz o normie mniejszej od jedności. Odwracalność na odcinku od identyczności daje dodatni wyznacznik. Przez trójkątność $T$ uzyskujemy wszystkie żądane znaki.

Program **domain.py** pokrywa kolejne bloki $[i/32,(i+1)/32]$. Plik o nazwie złożonej z numeru wiersza (4) oraz $i$ zawiera pary całkowite $(c,b)$. Oznaczają środek $i/32+c\,2^{-22}$ i promień $b\,2^{-22}$. Weryfikator wylicza ponownie dopuszczalny promień z (10), sprawdza, że jest co najmniej zapisany, i sprawdza brak przerw od lewego do prawego końca bloku. W dziewięciu wierszach (4) jest łącznie 907 okien. Obejmują one odcinki ciągłe.


## 5. Prawa część półosi

Podajemy argument dla dowolnego pierwszego indeksu $a$ i wszystkich dalszych wag w $[0,1]$. Dla $X=X_a(t)$, $q=(j/a)^2$, $s=\log q$ wprowadźmy współrzędne
\[
 u=\sqrt X(e^{4x}-1),\qquad v=-\sqrt X(e^{4y}-1).
\]
W $\phi_j(t+x+y)/2$ dzielimy przez wspólny rozdzielny czynnik
$e^{t+x+y}X(1+u/\sqrt X)(1-v/\sqrt X)e^{-X-\sqrt X(u-v)}$.
Pobieramy współczynniki $\sqrt{i!l!}[u^iv^l]$. Zmiany po obu stronach są trójkątne. Odwrócenie kierunku drugiej zmiennej daje dokładnie $\sigma_p$, więc dodatniość otrzymanego wyznacznika odpowiada dodatniości $W_p^0$. Przez podstawienie otrzymujemy jądro $M(qB_q)$, gdzie
\[
 B_q=\exp(-(q-1)X-(q-1)\sqrt X(u-v)+quv),\qquad
 M=X-\tfrac32-u\partial_u+\sqrt X(u-\partial_u).
\]
Macierz $B_1$ to identyczność. Przy $b_*=(q-1)\sqrt{X/q}$ mamy
\[
 B_q=e^{-X\sinh s}V_{b_*}(\sqrt q\,u,\sqrt q\,v),\qquad
 V_b(u,v)=\exp(-b^2/2-bu+bv+uv).
\]
Każdy skończony blok $V_b$ ma normę operatorową co najwyżej 1. Kolumny są współczynnikami obrazów $z^l/\sqrt{l!}$ pod izometrią $f(z)\mapsto e^{-b^2/2-bz}f(z+b)$ w normie z miarą $\pi^{-1}e^{-|z|^2}dA(z)$. Zmiana zmiennej daje izometrię. Całkowanie kątowe i radialne daje ortonormalność oraz odczyt współczynników, a nierówność Bessela daje granicę normy. Blok $qB_q$ o $p+1$ wierszach i $p$ kolumnach ma zatem normę co najwyżej $\exp((p+1/2)s-X\sinh s)\le q^{-(X-p-1/2)}$.

Przy $p\le r$ kładziemy $d_0=X-r-1/2>1/2$. W początkowym bloku $M_p$ część symetryczna jest diagonalna o wpisach $X-3/2-i\ge d_0$. Zatem $\det M_p>0$ przez połączenie z identycznością i $\|M_p^{-1}\|_2\le1/d_0$. W pierwszych $p$ wierszach jedynym dodatkowym wpisem jest $-\sqrt{Xp}$ w ostatnim wierszu w kolumnie o indeksie $p$ liczonym od zera. Po wyłączeniu $M_p$ z lewej zostaje identyczność plus zaburzenie o normie najwyżej
\[
 \sqrt{1+\frac{rX}{d_0^2}}\sum_{j>a}(j/a)^{-2d_0}
 \le
 \sqrt{1+\frac{rX}{d_0^2}}\left(1+\frac1a\right)^{-2d_0}
                       \left(1+\frac{a+1}{2d_0-1}\right). \tag{11}
\]

Pierwszy czynnik ogranicza normę identyczności z dodatkową kolumną. Użyliśmy testu całkowego od $a+1$. Przy prawej stronie mniejszej od 1 wszystkie znaki są ścisłe przez odwracalność na odcinku prostym. Osłona maleje po $X$. W punkcie $t=T$ program **domain.py** sprawdza (11) z górnymi granicami odpowiednio $0{,}034$, $0{,}017$, $0{,}00012$ i $0{,}0018$ dla kolejnych par $(a,r)$ z (4).

Pozostaje przeniesienie ścisłych znaków z poziomu 0 na poziom $n$. W macierzy zwykłych pochodnych $If$ pierwszy wiersz jest całką z listy $f,\ldots,f^{(p-1)}$. Pozostałe są minus kolejnymi wierszami pochodnych tej listy rzędów 0 do $p-2$. Po przeniesieniu pierwszego wiersza na koniec znaki minus się kasują. Wyznacznik pod całką ma właściwy ścisły znak przez kryterium z §1 z $p-1$ zlanymi węzłami i ostatnim większym. Niezerowość przy zlewaniu wynika z tej samej indukcji przez dzielenie i różniczkowanie, która przez twierdzenie Rolle'a liczy zera z krotnościami. Dla $p=1$ wystarcza dodatniość całki. Iteracja kończy dowód (4).

## 6. Czy dalsze składniki mogą uratować nierówność?

Rozważmy dowolne niezależne wagi $0\le\lambda_j\le1$ i jądro
\[
 G_a=\phi_a+\phi_{a+1}+\phi_{a+2}+\sum_{j\ge a+3}\lambda_j\phi_j .
\]
Poniższe ujemne znaki przy $t=0$ zachodzą jednocześnie dla wszystkich wyborów wag. Ostatnie dwie kolumny podają ścisłe osłony używane w dowodzie.
\[
 \begin{array}{r|r|r|r|r|c|c}
 a&r&n&p& m_{G_a}(r)\ \ge & E<& U<\\\hline
 4&81&22&81&23&0{,}037&10^{-210}\\
 5&97&8&97&9&0{,}185&10^{-167}\\
 5&117&27&116&28&0{,}250&10^{-148}\\
 5&117&28&117&29&0{,}072&10^{-148}\\
 6&159&34&158&35&0{,}334&10^{-75}
 \end{array}                                                            \tag{12}
\]
W ostatnim wierszu wykluczenie poziomu 34 wyklucza również 32. Ogon może zmienić minimum, lecz w tych czterech przykładach nie zmniejszy go do minimum pary plus jeden.

**Skończona część.** Ustalamy $K=18$. W punkcie 0 dla podanych $p,n$ bierzemy jako środek sumę trójki i połowy każdego składnika od $a+3$ do 17. W (9) wymagamy dla tego środka $(-1)^i H_i>0$ dla $i<p-1$ oraz $(-1)^{p-1}H_{p-1}<0$. Program sprawdza te warunki i wyznacza bazę $T_i$. Każda waga od $a+3$ do 17 zmienia się względem środka najwyżej o $1/2$. Przy $\mathcal B_j(z^l)=M_{n-l}(\phi_j;0)/2$ osłona perturbacji wynosi
\[
 E=\max_{i<p}\sum_{h<p}\sum_{j=a+3}^{17}|\mathcal B_j(T_iT_h)|.
\]
Program **negative.py** liczy $\mathcal B_j(z^lP_i)$ rekurencją (9), a następnie tą samą rekurencją $\mathcal B_j(z^lP_{p-1}P_i)$. Pozwala to odczytać pierwszą kolumnę i ostatni wiersz macierzy $F_{ih}=\mathcal B_j(P_iP_h)$. Pozostałe wpisy wynikają z symetrii i przeniesienia mnożenia przez $z$ między czynnikami,
\[
 F_{i,h+1}=F_{i+1,h}+(a_i-a_h)F_{ih}+b_i F_{i-1,h}-b_h F_{i,h-1},
 \qquad h+1\le i<p-1 .
\]
Wyraz z $b_0$ pomijamy. Do normalizacji mnożymy przez $d_i d_h$. Użycie sum modułów obejmuje wszystkie wagi pośrednie bez jakiegokolwiek założenia o znaku ich wpływu.

**Nieskończona część.** Niech $y=\pi K^2$, $\tau=3/50$ i $\sum_l w_lz^l=(\sum_j z^j\sum_i|T_{ij}|)^2$. Program **extra_bound.py** stosuje osłonę
\[
 U=100 y^{9/4}\left(
 e^{-y e^{-4\tau}}\sum_{l>n}w_l(l-n)!\tau^{n-l}
 +e^{-y}\sum_{l\le n} w_l(4y-9)^{l-n}\right).                            \tag{13}
\]
Współczynniki $w_l$ sumują osłony wszystkich iloczynów w bazie $T$. Na dysku $|v|\le\tau$ mamy $\Re e^{4v}\ge e^{-4\tau}$. Na okręgu funkcja $e^{d\cos\alpha}\cos(d\sin\alpha)$ dla $d=4\tau<1$ maleje od 0 do $\pi$ w zmiennej $\alpha$, gdyż pochodna ma znak $-\sin(\alpha+d\sin\alpha)$. Wewnątrz działa zasada minimum. Cauchy daje pierwszą część (13). Dla całek na osi rzeczywistej po przesunięciu o $u\ge0$ stosujemy $e^{4u}\ge1+4u$. Przy argumencie $Y=\pi j^2$ wykładnik po uwzględnieniu prefaktora jest najwyżej $-Y-(4Y-9)u$.

Dla $j\ge18$ przyrost argumentu do następnego indeksu przekracza 100. Funkcje $Y^{9/4}e^{-cY}$ dla $c=1$ oraz $c=e^{-4\tau}$ mają tam pochodną logarytmu poniżej $-0{,}7$. Suma majorant przy kolejnych indeksach jest mniejsza niż dwukrotność pierwszej. Zapas 100 wystarcza, bo na okręgu prefaktor ma moduł co najwyżej $5(e^{4\tau}Y)^{9/4}$.

Z tabeli (12) mamy $E+U<1$. Zachowanie znaków wszystkich początkowych bloków wynika z tego samego argumentu odwracalności co w §4. Tym razem ostatni znak jest ujemny. Dowodzi to podanych dolnych ograniczeń na minima także dla pełnych, nieskończonych ogonów.

## 7. Jak sprawdzić wynik

W archiwum **Nuttall_kontrprzyklad_kod.zip** znajdują się programy, 38 plików pokrycia, zapis odtworzenia oraz sumy kontrolne. Po instalacji zależności z **requirements.txt** można wybrać jeden z trzech przebiegów. Liczby na końcu poleceń oznaczają liczbę procesów. Asercje Pythona muszą pozostać włączone.

**Sam kontrprzykład.** Polecenie **python minimal.py 5** uruchamia oba testy (3). Wyznacza dane od początku i sprawdza 81 okien dla pary, osłonę (11) oraz jeden ujemny wyznacznik dla trójki. Wystarczy pięć plików pokrycia o pierwszym numerze 0. Pomija dokładne wyznaczanie minimów i testy dowolnych wag.

**Wszystkie wyniki.** Polecenie **bash replay.sh 8** przelicza momenty, sprawdza 907 okien, prawą część półosi, świadków i osłony dowolnych ogonów. Kontrola obejmuje dziewięć minimów z (4) i (5).

**Osobne przeliczenie punktowe.** Polecenie **python crosscheck.py 4** uruchamia drugą metodę dla 18 testów. Spośród plików obliczeniowych wystarczy sam plik **crosscheck.py**. W zapisie wyników kolumny oznaczają kolejno pierwszy indeks, rozmiar, poziom, liczbę kolejnych składników, wartość $512t$ i przedział wyznacznika ze znakiem $\sigma_p$.

Weryfikacja polega na dowodzie analitycznym i obliczeniach przedziałowych w Pythonie 3.12.16 z python-flint 0.9.0. Wszystkie znaki, których wymaga dowód, są ścisłe. Programy wykorzystują różne algorytmy, lecz wspólną bibliotekę arytmetyczną. Odtworzenie obliczeń nie zastępuje niezależnej recenzji ani formalizacji w Lean.

Dla dalszych badań istotne jest rozdzielenie kwantyfikatorów. Zdanie o każdym rzędzie i każdej parze obala już (3). Wersja dla ustalonej pary $1,2$ oraz wersja asymptotyczna dla dowolnej ustalonej pary wymagają odrębnych argumentów.

