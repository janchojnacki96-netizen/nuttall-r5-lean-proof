# Λ G6. Certyfikat dla rzeczywistego jądra dualnego i dwóch rodzin wyznaczników

**Zakres G6, G7 i H4.** Stosujemy jeden argument interpolacyjny w dwóch wersjach. Na pionie otrzymujemy oszacowanie dla jądra $K$ z [IV §2](LAMBDA_IV.md) i jego pochodnych. Na okręgu otrzymujemy niezależny test dla $D(n,r)$ w normalizacji [VI §1](LAMBDA_VI.md). Uwzględniamy nieskończony ogon z dopuszczeniem nierzeczywistych zer. Certyfikat opiera się na zewnętrznych wynikach o skończonym początkowym odcinku zer.

## 1. Wyniki i odtworzenie

Dla odwrotnej transformaty Laplace’a $1/F$ otrzymaliśmy

$$
0.004649<K(1/50)<0.004657 .
$$

W każdym wierszu poniżej dla każdego $1\le n\le m$ zachodzi $W_n(K)(t)>0$ przy $t\ge t_*$, a osobno $D(n,r)>0$ przy całkowitym $r\ge r_*$. Tu $W_n(K)=(-1)^{\binom n2}\det[K^{(i+j)}]_{0\le i,j<n}$. Progi są wystarczające, nie badano ich optymalności. Druga kolumna dotyczy całej ciągłej półosi od wskazanego progu.

| $m$ | $t_*$ | $r_*$ |
|---:|---:|---:|
| 1 | 0.004615 | 8 |
| 10 | 0.016621 | 158 |
| 25 | 0.018550 | 455 |
| 50 | 0.026342 | 944 |
| 100 | 0.032333 | 2799 |
| 150 | 0.147731 | 10291 |
| 199 | 0.493974 | 218313 |

[Skrypt](check_lambda_G6.py) uruchamia się poleceniem `python check_lambda_G6.py` bez dodatkowych bibliotek. Drukuje oddzielne progi dla każdego $n$, w kolejności $n$, $10^6t_n$, $r_n$. Weryfikuje wartość w punkcie oraz powyższe maksima asercjami. Z opcjonalnym argumentem w postaci ścieżki do [tabeli 200 zer LMFDB](https://www.lmfdb.org/zeros/zeta/list?N=1&limit=200) dodatkowo sprawdza każdą parę danych wejściowych. Nie wykonuje połączeń sieciowych. Test wykonano również z tą tabelą.

## 2. Zależności i ogon

Piszemy $a=-p$ dla zer $p$ funkcji $F$ z IV. W tym rozdziale $a$ oznacza **odwrotność** zmiennej Schura z VI. Liczymy z krotnościami. Dla $a=x+iv$ mamy

$$
x=4(\gamma^2-\delta^2),\qquad |a|-x=8\delta^2\le2,\qquad v^2\le4(x+1).
$$

Pierwsze 200 wartości $a_j=4\gamma_j^2$ w porządku dodatnich wysokości pochodzi z powyższej tabeli. Są rzeczywiste, dodatnie, proste. [Opis danych Platta w LMFDB](https://www.lmfdb.org/zeros/zeta/Source) podaje precyzję $2^{-102}$ i weryfikację kompletności metodą Turinga. W skrypcie zmniejszamy precyzję do przedziałów $q_j-1\le100a_j\le q_j+1$ sprawdzanych z marginesem $10^{-28}$ dla wydrukowanej wysokości. Dla wszystkich dalszych punktów $x\ge L=(q_{200}-1)/100-1$.

Z [Platta i Trudgiana](https://doi.org/10.1112/blms.12460) korzystamy tu jedynie do wysokości 1000. Dla $T=1000$ [Hasanalizade, Shen i Wong, wniosek 1.2](https://arxiv.org/abs/2107.06506) (z [korektą stałej do 9.4925, Bellotti–Wong, s. 2, przypis 1](https://arxiv.org/pdf/2412.15470#page=2)) dają

$$
N(T)\ge \frac{T}{2\pi}\log\frac{T}{2\pi e}-0.1038\log T-0.2573\log\log T-9.4925>400 .
$$

Wystarczą $2\pi<7$, $e<3$, $\log(1000/(2\pi e))>3$, $\log 1000<7$. Zatem do indeksu 400 mamy $a_j\le H=4\cdot1000^2$ i są to liczby rzeczywiste. Ewentualny nierzeczywisty punkt ma $x\ge H-1$. Nie korzystamy z RH powyżej granicy weryfikacji.

Z IV (1) i definicji $\xi$

$$
\sum_a\Re\frac1{a+1}=R(1)=\frac{2+\gamma_E-\log(4\pi)}8 <0.005775 .
$$

Istotnie $R(1)=\xi'(1)/(4\xi(1))$. W pochodnej logarytmicznej połączenie $(w-1)\zeta(w)$ daje $\gamma_E$, a $\psi(1/2)=-\gamma_E-2\log 2$ według [DLMF §25.2](https://dlmf.nist.gov/25.2), [§5.4](https://dlmf.nist.gov/5.4) i [§5.2](https://dlmf.nist.gov/5.2). Użyto $0.577215<\gamma_E<0.577216$ i $3.14159<\pi<3.14160$. Oznaczamy przez $\tau$ górne ograniczenie sumy poza pierwszymi 200 punktami, odejmując od 0.005775 dolne oszacowania pierwszych 200 składników. W kodzie wartość jest zapisana po przemnożeniu przez $S=10^{10}$.

## 3. Wspólna kongruencja

Weźmy $1\le n\le199$, $a_n<B<a_{n+1}$ oraz $B<L$. Zapiszmy

$$
C_i=1/F'(-a_i),\qquad
P_i(z)=\prod_{\substack{k\le n\\k\ne i}}\frac{z-a_k}{a_i-a_k}.
$$

Z iloczynu w IV znak $C_i$ to $(-1)^{i-1}$, bo dalsze rzeczywiste czynniki są dodatnie, a zespolone wchodzą parami sprzężonymi.

**Pion.** Dla $z=B+iy$ stosujemy IV (4) z $b=-B$ i kongruencję w bazie $P_i(-D)$ zamiast $D^{i-1}$, gdzie $D=d/dt$. Część od pierwszych $n$ residuów staje się diagonalna z wpisami $C_i e^{-a_i t}$. Dzielimy oba indeksy macierzy przez pierwiastki modułów tych wpisów. Zostaje diagonalna macierz znaków plus reszta. Normę spektralną reszty ogranicza suma po $i$ wyrażeń

$$
e^{-(B-a_i)t}\int_{\mathbb R}
J_i(B+iy)\frac{dy}{2\pi},
\qquad J_i(z)=\left|\frac{F'(-a_i)}{F(-z)}\right||P_i(z)|^2 .
\tag{1}
$$

Wynika to z nierówności trójkąta oraz $\|vv^{\mathsf T}\|_2=\sum |v_i|^2$ także dla wektora zespolonego.

**Okrąg.** Według VI (1) bierzemy macierz Hankela ze współczynnikami $h_{m+i+j}$, $m=r-n+1$, $0\le i,j<n$, dla $r\ge n$. Wzór Cauchy’ego dla $1/F(-z)$ po rozszerzeniu okręgu do $|z|=B$ daje

$$
h_k=\sum_{i=1}^n C_i a_i^{-k-1}+
\frac1{2\pi i}\int_{|z|=B}\frac{z^{-k-1}}{F(-z)}\,dz .
$$

Bazę wielomianową w zmiennej $1/z$ wybieramy jako $(a_i/z)^{n-1}P_i(z)$, co interpoluje w $1/a_j$. Przekątna wynosi teraz $C_i a_i^{-m-1}$. Ta sama normalizacja daje ograniczenie normy reszty przez sumę po $i$ wyrażeń

$$
B(a_i/B)^{r+n}\max_{|z|=B}J_i(z)
\tag{2}
$$

z wykładnikiem $m+1+2(n-1)=r+n$.

W obydwu przypadkach norma mniejsza niż 1 zachowuje znak wyznacznika przez ciągłe włączanie reszty. Kongruencje są rzeczywiste i odwracalne. Czynnik $(-1)^{\binom n2}$ z definicji $W_n$ lub z VI dokładnie znosi iloczyn znaków przekątnej.

## 4. Majoranty bez całkowania numerycznego

Z iloczynu kanonicznego wynika

$$
J_i(z)=\frac1{|z-a_i|}
\prod_{\substack{k\le n\\k\ne i}}\frac{|z-a_k|}{|a_i-a_k|}
\prod_{j>n}\frac{|a_j-a_i|}{|z-a_j|}.
\tag{3}
$$

Dla $j>200$ potrzebujemy majoranty logarytmu ostatniego ilorazu w (3). Na pionie stosujemy ją łącznie dla pary sprzężonej. Iloczyn kwadratów odległości od punktów pary wynosi $((x-B)^2+v^2)^2+2((x-B)^2-v^2)y^2+y^4$, z minimum w $y=0$, gdyż $x\ge H-1$ przy $v\ne0$ i $(H-1-B)^2>4H$. W punkcie minimum każdy iloraz jest co najwyżej $(x-a_i)/(x-B)$ przez porównanie kwadratów. Na okręgu $|z-a|\ge |a|-B$. Dla punktu nierzeczywistego $x\ge H-1>2a_i$, więc

$$
|a-a_i|-(|a|-a_i)
=\frac{2a_i(|a|-x)}{|a-a_i|+|a|-a_i}
\le\frac{2a_i}{x-a_i}\le2.
$$

Dla punktu rzeczywistego lewa strona znika. W obu wariantach otrzymujemy więc wspólne ograniczenie przez $1+(B-a_i+2)/(x-B)$, w razie par na pionie dla średniej geometrycznej obu ilorazów.

Mamy $\Re(1/(a+1))\ge1/(x+5)$. Dla $d=B-a_i+2$ funkcja $(x+5)\log(1+d/(x-B))$ jest malejąca dla $x>B$. Wynika to przez różniczkowanie, $\log(1+u)\le u$ i $x-B+d\le x+5$. Zatem cały logarytm ogona jest nie większy niż

$$
T_i=\tau(L+5)\log\frac{L-a_i+2}{L-B}.
$$

Wprowadźmy wspólną część obu oszacowań

$$
U_i=\frac{\exp(T_i)}{B-a_i}\prod_{j=n+1}^{200}\frac{a_j-a_i}{a_j-B}.
$$

**Pion.** Zachowujemy czynniki zaniku $(1+y^2/(a_l-B)^2)^{-1/2}$ dla $l=n+1,\ldots,2n$. Dla $l>200$ są one dozwolone, gdyż dla rzeczywistego $a_l$ powyżej oszacowaliśmy tylko część ilorazu w $y=0$. Dopasowujemy kolejno $k=n,\ldots,1$ z pominięciem $i$ do $l=n+1,\ldots,2n-1$. Iloczyn $|z-a_k|$ i dopasowanego czynnika zaniku jest nie większy niż $\max(B-a_k,a_l-B)$. Pozostają dwa czynniki zaniku o skalach $B-a_i$ i $a_{2n}-B$. Ich iloczyn ogranicza $(1+y^2/M^2)^{-1}$, gdzie $M=\max(B-a_i,a_{2n}-B)$. Otrzymujemy

$$
\int_{\mathbb R}J_i(B+iy)\frac{dy}{2\pi}
\le U_i\frac M2
\prod_{k\leftrightarrow l}
\frac{\max(B-a_k,a_l-B)}{|a_i-a_k|}.
\tag{4}
$$

Dla $l>200$ w każdym maksimum zastępujemy $a_l$ przez $H$.

**Okrąg.** Dla tego samego dopasowania, gdy $l\le200$, poprawiamy oszacowanie na $|z-a_k|$ przez zachowanie $(a_l-B)/|z-a_l|$. Ich iloczyn ma maksimum

$$
\max\left(B-a_k,\frac{(B+a_k)(a_l-B)}{B+a_l}\right),
$$

gdyż kwadrat ilorazu odległości jest funkcją homograficzną $\cos(\arg z)$, więc wystarczą końce przedziału. Przy $l>200$ używamy po prostu $B+a_k$. Mnożymy $U_i$ przez te oszacowania podzielone przez $|a_i-a_k|$, otrzymując majorantę maksimum z (2).

## 5. Arytmetyka i przedział wartości jądra

Dla każdej luki skrypt wybiera pięć możliwych $B$ wewnątrz niej. W (1) i (2) wystarczy wymagać, by każdy z $n$ składników miał górne ograniczenie ściśle mniejsze niż $1/n$. Kod rozwiązuje te nierówności w logarytmach i zaokrągla próg w górę z zachowaniem nierówności ostrej. Dla każdej metody wybiera najlepszy z pięciu ważnych progów.

Operacje dotyczą wyłącznie liczb całkowitych z jednostką $1/100$ dla argumentów geometrycznych. Skale skracają się w ilorazach. Dla dodatniego całkowitego $x$ piszemy $h=\lfloor\log_2 x\rfloor$ i

$$
\log x=h\log 2+2\operatorname{artanh}\frac{x-2^h}{x+2^h}.
$$

Także $\log 2=2\operatorname{artanh}(1/3)$. W obu szeregach argument jest co najwyżej $1/3$. Po przemnożeniu przez $S=10^{10}$ reszta po dwunastu składnikach jest mniejsza niż $2S/(25\cdot3^{25}(1-1/9))<1$. Każdy składnik zaokrąglamy w dół, zatem łączna jednostronna poprawka $13(h+1)$ wystarcza do otrzymania górnego ograniczenia logarytmu w tej skali. Używamy odpowiednich końców przedziałów we wszystkich sumach, iloczynach i różnicach.

Dodatkowo dla $i=1$ sprawdzamy

$$
40633<C_1=a_1\prod_{j>1}|a_j/(a_j-a_1)|<40682.
$$

Dla $2\le j\le200$ stosujemy monotoniczność rzeczywistych ilorazów. Dla pozostałych $a=x+iv$ logarytm modułu ilorazu to $\int_0^{a_1}\Re(1/(a-u))\,du$. Na $[-1,a_1]$ funkcja podcałkowa jest rosnąca, ponieważ $x-a_1>|v|$. Jej wartość leży między $\Re(1/(a+1))$ a $1/(x-a_1)\le ((L+5)/(L-a_1))\Re(1/(a+1))$. Do obu końców wykorzystujemy przedział dla $R(1)$ z §2 po odjęciu pierwszych 200 wkładów. Dla $n=1$ na pionie wybranym w $19/20$ luki po uwzględnieniu zaokrągleń (1) przy $t=1/50$ jest mniejsze od $10^{-5}$. Dokładniej, skrypt sprawdza to z dodatkowego zaniku $\exp(-(B-a_1)(1/50-t_1))$ liczonego od progu dla tego samego pionu. Stąd

$$
\left|K(1/50)/(C_1e^{-a_1/50})-1\right|<10^{-5}.
$$

Po wstawieniu przedziałów otrzymujemy wynik w §1. Certyfikat nie weryfikuje od nowa bazy zer ani przedziałowych obliczeń Platta. Nie daje jednostajności w nieograniczonym $n$.
