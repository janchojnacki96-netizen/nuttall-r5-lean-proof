# Stała graniczna deficytu Sry

[Wersja ze składem matematycznym (PDF)](Sra_etap69.pdf) · [Źródło (TeX)](Sra_etap69.tex) · [Kod i instrukcja](README.md)

**Etap 69**  ·  15 grudnia 2026  ·  Projekt dowodu do niezależnego audytu

**Twierdzenie warunkowe.** Przy oszacowaniach H+ z §3 i przy dolnej granicy z etapu 66 w postaci (2) otrzymujemy

```math
 \boxed{\displaystyle
 \lim_{r\to\infty}
 \frac{(2r-m_{\rm Sra}(r))\log r\,\log\log r}{r}
 =\sqrt2\,\pi-4=0{,}442882938158\ldots .} \tag{1}
```

W poprzednim etapie otrzymaliśmy warunkowo rząd wzrostu deficytu z niewyznaczoną stałą górną. Tu podajemy argument na jej dokładną wartość. W szczególności wykazujemy osobne ograniczenie dla możliwego zakresu znaków, niezależne od etapu 66.

**Trzy potrzebne liczby.** Oznaczamy

```math
 b=\pi/8,\qquad \sigma=2\sqrt2,\qquad
 d=\sigma b-1=\frac{\pi}{2\sqrt2}-1 .
```

Liczba $`b`$ jest wysokością brzegu pasa holomorficzności użytego w dowodzie. Wzrost przybliżeń w zmiennej zespolonej daje $`\sigma`$, a pierwszy wyraz wykładnika w normie centralnej daje odjętą jedynkę. Przejście od skali siodła do rzędu $`r`$ daje czynnik $`4`$ i stąd $`4d=\sqrt2\,\pi-4`$.

**Plan.** Paragrafy 1–8 sprawdzają argument znaków z etapu 68 i zachowują pierwszy wyraz wykładnika. Paragrafy 9–12 przenoszą oszacowanie na całe przybliżenie jądra. W §§13–17 wyprowadzamy dolną granicę z transformaty Fouriera i uzyskujemy sprzeczność. Paragraf 18 usuwa czynnik dwa przez wykorzystanie mniejszych rzędów. Na końcu opisujemy kontrole.

**Status.** Dowód nie zakłada hipotezy Riemanna. Korzysta z wyników analitycznych wcześniejszych prac projektu, które wymagają niezależnej recenzji. Ograniczenie metody konturowej z etapu 66 samo nie daje (1).

## Etap 69. Zależności i cel

### 1. Jądro, pochodne i deficyt

*Strona 2 w PDF*

Niech

```math
 \begin{aligned}
 x_k&=\pi k^2e^{4u},\quad
 \Phi(u)=e^u\sum_{k\ge1}x_k(2x_k-3)e^{-x_k},\\
 S(t)&=\Phi(\sqrt t),\quad If(t)=\int_t^\infty f(y)\,dy,\\
 a_l(t)&=I^lS(t)\quad(l\ge0),\quad a_{-l}(t)=(-1)^l S^{(l)}(t)\quad(l>0).
 \end{aligned}
```

Dla $`\Theta(Y)=\sum_{k\in\mathbb Z} e^{-\pi k^2Y}`$ wzór Poissona daje $`\Theta(Y)=Y^{-1/2}\Theta(1/Y)`$ w prawej półpłaszczyźnie. Stąd $`f(u)=e^u\Theta(e^{4u})`$ jest parzysta w $`|\Im u|<b`$. Ponieważ $`f''-f=16\Phi`$, również $`\Phi`$ jest parzysta. W szczególności $`S`$ jest analityczna w zerze.

Piszemy $`m(r)=m_{\rm Sra}(r)`$ dla najmniejszej całkowitej liczby $`m\ge0`$, przy której dla $`1\le j\le r`$ i dowolnych dwóch ściśle rosnących ciągów nieujemnych węzłów mamy

```math
 (-1)^{j(j-1)/2}\det[a_m(x_i+y_k)]_{i,k=1}^j\ge0 .
```

W razie braku takiego $`m`$ przyjmujemy $`+\infty`$. Niech

```math
 F_j(L;t)=(-1)^{j(j-1)/2}
 \det[a_{L-i-k}(t)]_{0\le i,k<j},\quad F_0=1 .
```

Jeżeli $`L\ge m(r)`$, to $`F_j(L;t)\ge0`$ dla $`j\le r,\ t\ge0`$. Rzeczywiście kolejne całkowanie zachowuje znaki po odjęciu od każdego wiersza poza ostatnim kolejnego wiersza i całkowaniu po uporządkowanych przedziałach. Następnie zlewamy obie grupy węzłów do $`t/2`$, dzieląc przez dodatnie czynniki Vandermonde’a.

Dla $`\Delta(r)=2r-m(r)`$ wejście globalne z etapu 66 brzmi

```math
 \liminf_{r\to\infty}
 \frac{\Delta(r)\log r\,\log\log r}{r}\ge 4d . \tag{2}
```

Użyjemy go dopiero przy końcowym przejściu od znaków do (1).

### 2. Mniejszy obszar wymaganych znaków

*Strona 3 w PDF*

Dla $`L>0`$ wprowadzamy

```math
 \pi A_L e^{2A_L}=L,\quad w_L=4L/A_L^2.
```

Bierzemy $`r=n+1,\ M=2n,\ A=A_M,\ \nu=M/A,\ w=w_M`$. Piszemy

```math
 H_n=\frac{\nu}{\log A}\sim\frac{4r}{\log r\,\log\log r},\qquad
 h=\lceil\lambda H_n\rceil,\quad H=h+1,
```

gdzie $`\lambda>d`$ jest dowolną stałą. Mamy $`w=4\nu/A=o(\nu)`$, $`h=o(\nu)`$, $`h\log A=\lambda\nu+o(\nu)`$. Logarytmy są naturalne. Wszystkie granice dotyczą $`n\to\infty`$, chyba że zaznaczono inaczej.

**Twierdzenie lokalne.** Przy H+ dla każdego $`\lambda>d`$ istnieje stałe $`T>0`$ takie, że dla wszystkich dostatecznie dużych $`n`$ nie mogą zachodzić jednocześnie znaki

```math
 \begin{aligned}
 &F_j(L;t)\ge0,\quad F_{j+1}(L;t)\ge0,\quad 0\le t\le T,\\
 &(j,L)\in{\cal C}_H=\{0\le j\le n,\ M-2H\le L\le M,\ L-j\ge n-H\}.
 \end{aligned} \tag{3}
```

W zbiorze $`{\cal C}_H`$ obie współrzędne są całkowite. To doprecyzowanie prostokąta z etapu 68. Gdy $`j=n-k`$, wystarczy $`L\ge M-H-k`$ w obrębie tamtego prostokąta. Przy $`j=n`$ schodzimy tylko o $`H`$ poziomów. Jeden poziom zapasu posłuży w §7. Pozwala to w §18 zastosować (2) dla mniejszych rzędów.

**Zera.** Przy ustalonym $`n`$ wystarczy prowadzić rachunek w gęstym zbiorze punktów ze ścisłymi znakami w (3). Każdy z tych wrońskianów jest analityczny i nie znika tożsamościowo. W przeciwnym razie przez eliminację pierwszych współczynników Taylora otrzymalibyśmy zależność liniową kolejnych pochodnych $`a_L`$. Równanie o stałych współczynnikach jest wykluczone przez szybszy niż wykładniczy zanik funkcji i jej pochodnych oraz $`a_L(0)>0`$.

## Etap 69. Audyt danych

### 3. Hipoteza H+ z poprawką pierwszego rzędu

*Strona 4 w PDF*

Używamy jednej skali $`w`$ przy zmianach poziomu. Piszemy $`v_l=w^l a_l`$, $`{\cal L}_L^t(X^i)=v_{L-i}(t)`$. Niech $`Q_j^{L,t}`$ oznacza moniczny wielomian stopnia $`j`$ ortogonalny względem $`{\cal L}_L^t`$ do potęg niższych stopni. Jest określony przy $`F_j\ne0`$. Pomijamy niezmienne indeksy. Z ilorazu wyznaczników i ortogonalności

```math
 \begin{aligned}
 {\cal L}_L^t(Q_j^2)&=(-1)^j P_j,\qquad P_j=w^{L-2j}F_{j+1}/F_j,\\
 XQ_i&=Q_{i+1}+D_i Q_i-B_i Q_{i-1},\\
 B_i&=P_i/P_{i-1},\qquad D_i=-w^{-1}\partial_t\log P_i .
 \end{aligned} \tag{4}
```

Mamy $`Q_0=1,\ B_0=0`$ i pomijamy $`Q_{-1}`$. Wzór na $`D_i`$ wynika z różniczkowania normy przy stałym $`w`$.

**H+.** Dla każdego ustalonego $`T>0`$ i $`q=\lfloor L/2\rfloor`$ zakładamy przy $`L\to\infty`$, jednostajnie po $`t\in[0,T]`$ i podanych niżej indeksach, ścisłe $`F_j(L;t)>0`$ do $`q+1`$ oraz, dla $`s=i/L`$,

```math
 \begin{aligned}
 B_i&=(w_L/w)^2 s(1-s)
 \left(1+\frac{\beta(s)-1}{A_L}+o(1/A_L)\right),\\
 D_i&=(w_L/w)\left(1-2s+\frac{\gamma(s)}{A_L}+o(1/A_L)\right),\\
 \log(w_L^La_L(0))&=L-L/A_L+o(L/A_L),\\
 \beta(s)&=\frac{s}{1-s}-2\log(1-s),\\
 \gamma(s)&=2s-(1-2s)\log(1-s).
 \end{aligned} \tag{5}
```

Pierwsza linia jest względna dla $`1\le i\le q`$, druga dotyczy $`0\le i<q`$. W porównaniu z H etapu 68 zachowujemy pierwszy wyraz poprawki i dopuszczamy każdy ustalony odcinek. Nie potrzebujemy oszacowań przy $`T`$ zależnym od $`n`$. Skala $`w>0`$ jest dowolna i stała względem $`t`$. Po wyłączeniu jawnych potęg $`w_L/w`$ pozostałe wyrazy nie zależą od $`w`$.

### 4. Przejście z części III etapu 65

*Strona 5 w PDF*

Podajemy, jak otrzymać H+ z asymptotyki i kontroli pochodnych w III §§2–4 i 16. Dla poziomu $`L`$ oznaczmy tamte parametry przez

```math
 \alpha_*=\frac{\ell^2-16t}{2\ell},\qquad
 \pi e^\ell\alpha_*=L,\quad k=8/\ell .
```

Jednostajnie dla ograniczonego $`t`$ mamy $`\ell=2A_L+O_T(A_L^{-1})`$, $`\alpha_*=A_L+O_T(A_L^{-1})`$, przez porównanie logarytmu drugiego równania przy $`\ell=2A_L`$. Zatem $`Lk/\alpha_*=w_L(1+O_T(A_L^{-2}))`$. Ta zmiana nie wpływa na pierwszy wyraz poprawki.

Niech $`W`$ będzie przesunięciem z III (3). Blisko $`x=0`$ mamy $`W_x=-\alpha_*e^x+e^x/2-1+O_T(1/\alpha_*)`$, a w zerze $`W_x=-\alpha_*-1/2+O_T(1/\alpha_*)`$. Z III (6), (8) i §16

```math
 B_i=w^{-2}iL k^2 W_x^{-2} Z_i,\qquad
 Z_i=(1-s)(1+\beta(s)/\alpha_*+O_T(\alpha_*^{-2})).
```

To daje pierwszą linię (5). Przy różniczkowaniu trzymamy parametry bazowe stałe. Z rozwinięcia $`\log(W_x^{-2}Z_i)`$ w III §4, które dla danych końcowych w zerze obowiązuje wraz z pierwszą pochodną,

```math
 \alpha_* \partial_W\log B_i
 =2+(\beta(s)-3)/\alpha_*+O_T(\alpha_*^{-2}).
```

Istotnie w zerze pochodna po $`x`$ tego logarytmu wynosi $`-2+(2-\beta(s))/\alpha_*+O_T(\alpha_*^{-2})`$. Mnożymy ją przez $`\alpha_*/W_x`$. Dla pierwszej całki $`D_0=(Lk/(w\alpha_*))(1+O_T(1/L))`$ przez III (5) i małe zmiany danych. Z $`\partial_t=k\partial_W`$ i sumowania po $`i`$ dostajemy drugą linię (5), ponieważ $`\int_0^s(3-\beta(x))\,dx=\gamma(s)`$.

W zerze logarytm pierwszej całki po normalizacji wynosi

```math
 L\log(L/A_L)-\log((L-1)!)+L\log A_L-L/A_L+O(\log L)
```

przez III §§2–3 i 14–16. To daje trzecią linię (5). Jest to kontrola przejścia z przyjętych wyników części III. Same oszacowania na zmiennych dyskach pozostają zależnością dowodu.

### 5. Skąd pochodzi jedynka w wykładniku

*Strona 6 w PDF*

Niech $`M-2H\le L\le M`$, $`q=\lfloor L/2\rfloor`$. Z (5) wyprowadzamy

```math
 P_i(L;t)\le \exp\{-\nu+o(\nu)+C(n-i)\}
 \qquad(0\le i\le q,\ 0\le t\le T). \tag{6}
```

Wszystkie wyrazy $`o(\nu)`$ w tym zakresie są jednostajne przy ustalonych $`T,\lambda`$. Ponieważ $`a_L(t)\le a_L(0)`$, w $`P_q=P_0\prod_{i=1}^q B_i`$ wystarcza początkowa wartość $`a_L(0)`$. Logarytm iloczynu $`i(L-i)/L^2`$ to $`-L+O(\log L)`$ przez wzór Stirlinga dla

```math
 \frac{q!(L-1)!}{(L-q-1)!L^{2q}}.
```

Przywrócenie skali zostawia $`(L-2q)\log(w/w_L)`$, co jest pomijalne. Pierwsza poprawka z $`B_i`$ znika w sumie do $`o(\nu)`$, gdyż

```math
 \int_0^{1/2}(\beta(s)-1)\,ds=0 .
```

Zostaje $`-L/A_L+o(\nu)=-\nu+o(\nu)`$. Przy $`t=0`$ dla $`i=q`$ mamy równość z tą dokładnością. Cofanie do $`i\ge L/4`$ kosztuje najwyżej stałą w logarytmie na krok, przez (5). Dla $`i<L/4`$ wystarcza $`P_i\le e^{CL}`$, gdyż $`n-i`$ jest wtedy rzędu $`L`$. To daje (6).

**Druga konsekwencja skali.** Mamy $`w_L/w=1+O(h/M)=1+o(1/A)`$ oraz $`A_L=A+O(h/M)`$. Dla $`i\le q`$ różnica $`i/L-i/M=O(h/M)`$. Względny błąd zamiany $`s(1-s)`$ na $`(i/M)(1-i/M)`$ to też $`O(h/M)`$ przy $`i\ge1`$. Zatem w całym zakresie wolno porównywać (5) z tymi samymi współczynnikami dla $`M,0`$, z błędem $`o(1/A)`$ względnym dla $`B_i`$ i bezwzględnym dla $`D_i`$.

## Etap 69. Audyt znaków

### 6. Porównanie w trójkącie indeksów

*Strona 7 w PDF*

Niech $`R_j(L;t)=(-1)^jQ_j^{L,t}(-1)`$, $`R_j^*=R_j(M;0)`$. Dla $`j\le q`$ mamy

```math
 R_0=1,\quad R_1=1+D_0,\quad
 R_{i+1}=(1+D_i)R_i+B_iR_{i-1}.
```

Współczynniki $`1+D_i`$ są co najmniej $`1/2`$ dla dużych $`M`$. Z §5 każdy dodatni współczynnik tej rekurencji zmienia się względem wzorca o czynnik $`e^{o(1/A)}`$. Przez indukcję

```math
 R_j(L;t)=e^{o(\nu)}R_j^*,\qquad
 1/2\le R_{j+1}^*/R_j^*\le C\quad(j<n).
```

Przyjmijmy (3) i ustalmy punkt ze ścisłymi znakami. Z $`{\cal L}_L(Xf)={\cal L}_{L-1}(f)`$ wynikają dwie tożsamości

```math
 \begin{aligned}
 Q_j^L&=XQ_{j-1}^{L-1}-y_jQ_{j-1}^L,
 & y_j&=P_{j-1}(L-1)/P_{j-1}(L),\\
 Q_j^L&=Q_j^{L-1}-\mu_jQ_{j-1}^{L-1},
 & \mu_j&=P_j(L)/P_{j-1}(L-1).
 \end{aligned} \tag{7}
```

Różnice wielomianów monicznych są ortogonalne do stopni poniżej $`j-1`$ odpowiednio na poziomie $`L`$ i $`L-1`$. Test przez $`X^{j-1}`$ ustala współczynniki.

Dla $`2j>L`$ używamy $`R_j(L)=R_{j-1}(L-1)+y_jR_{j-1}(L)`$. Oba punkty po prawej należą do $`{\cal C}_H`$ i mają mniejsze $`2j-L`$. Dochodzimy do dodatnich wartości z pierwszej części paragrafu. Druga linia (7) daje przy podnoszeniu poziomu $`R_j(L)\le R_j(M)`$. W każdym kroku do góry potrzebujemy $`P_j(L+1),P_{j-1}(L)`$, dostępnych w trójkącie. Przy najniższej krawędzi nie odwołujemy się do znaku dla $`F_{j+1}(L-1)`$.

### 7. Naprawa kroku brzegowego z etapu 68

*Strona 8 w PDF*

W §6 etapu 68 przy przejściu do ilorazu $`P_j/R_j`$ użyto niejawnie $`R_j(L-1)\ge0`$. Dla $`L-j=n-h`$ punkt $`(j,L-1)`$ jest już poza obszarem, na którym poprzedzająca indukcja dawała ten znak. Samo istnienie wielomianu dzięki $`F_j(L-1)>0`$ nie rozstrzyga znaku w $`-1`$.

**Poprawka.** W §6 powyżej udowodniliśmy dodatniość w większym $`{\cal C}_H`$. Dalsze porównanie wykonujemy w $`{\cal C}_h`$, zdefiniowanym jak w (3) z $`h`$ zamiast $`H=h+1`$. Teraz dla $`2j>L`$ punkt $`(j,L-1)`$ należy do $`{\cal C}_H`$, bo $`L-1-j\ge n-H`$ i $`L-1\ge M-2H`$. Druga linia (7) daje

```math
 R_j(L)\ge\mu_j R_{j-1}(L-1),\qquad
 \frac{P_j(L)}{R_j(L)}\le
 \frac{P_{j-1}(L-1)}{R_{j-1}(L-1)} .
```

Każdy krok $`(j,L)\mapsto(j-1,L-1)`$ zachowuje $`p=L-j`$. Kończymy w $`(p,2p)`$ z $`p\ge n-h`$. Pierwsza linia (7) i §6 dają

```math
 R_j(L)\ge R_p(2p),\qquad
 P_j(L)\le P_p(2p)R_j(M)/R_p(2p).
```

Ponieważ $`0<j-p\le h=o(\nu)`$, porównanie w §6 kosztuje $`e^{o(\nu)}`$. W rezultacie w całym $`{\cal C}_h`$, łącznie z przypadkiem $`2j\le L`$, mamy

```math
 R_j(L)\ge e^{-o(\nu)}R_j^*,\qquad
 P_j(L)\le e^{-\nu+o(\nu)+C(n-j)} . \tag{8}
```

W samym etapie 68 można zachować dawny prostokąt i ograniczyć liczbę pochodnych do $`h-1`$ dla $`h\ge2`$. Strata $`\log A=o(\nu)`$ nie zmienia tamtej sprzeczności. Dla $`h=1`$ teza (2) etapu 68 jest bezpośrednia.

### 8. Pochodne z zachowaniem wykładnika

*Strona 9 w PDF*

Dla $`0\le l\le h,\ L=M-l`$ rozwijamy

```math
 Q_i^{M,t}=\sum_j U_{ij}Q_j^{L,t},\qquad 0\le i\le n .
```

Przez drugą linię (7) jest $`0\le i-j\le l`$, a każdy wkład ma znak $`(-1)^{i-j}`$. Wszystkie kroki pozostają w $`{\cal C}_h`$, bo $`L\ge M-h`$. Podstawienie $`-1`$ daje $`\sum_j |U_{ij}|R_j(L)=R_i(M)`$. Przez (8) i §6 mamy $`|U_{ij}|\le e^{o(\nu)}`$.

Wybieramy raz $`Q=Q_n^{M,0}`$ i piszemy $`Q=\sum_i c_i(t)Q_i^{M,t}`$. Różniczkowanie ortogonalności przy stałej skali daje $`\partial_t Q_i^{M,t}=-wB_iQ_{i-1}^{M,t}`$ dla $`i\ge1`$. Testy do stopnia $`i-2`$ znikają, zaś ostatni daje iloraz norm z (4). Zatem $`c_n=1`$ oraz $`c_i(0)=0,\ c_i'=wB_{i+1}c_{i+1}`$ dla $`i<n`$. Z (5)

```math
 |c_i(t)|\le(CwT)^{n-i}/(n-i)! .
```

Niech $`g(t)={\cal L}_M^t(Q^2)`$. Ponieważ $`Q`$ jest ustalony, dostajemy

```math
 (-1)^l g^{(l)}(t)=w^l\sum_{j=0}^n(-1)^jP_j(L;t)
                   \left(\sum_i c_i(t)U_{ij}\right)^2 .
```

Dla stałej $`K`$ większej od $`C`$ z (8) zachodzi

```math
 \sum_j e^{K(n-j)}\left|\sum_i c_i U_{ij}\right|
 \le(h+1)e^{o(\nu)+Kh+CwTe^K}=e^{o(\nu)} .
```

Przez (8) i ciągłość lewej strony poniższej nierówności w punktach pominiętych w §2 otrzymujemy

```math
 \boxed{\quad |g^{(l)}(t)|\le w^l e^{-\nu+o(\nu)}
          \quad(0\le t\le T,\ 0\le l\le h).\quad} \tag{9}
```

## Etap 69. Odtwarzanie jądra

### 9. Przybliżenia wymierne i ustalona skala

*Strona 10 w PDF*

Dla $`q_0\le q\le n`$, ze stałym dostatecznie dużym $`q_0`$, używamy w tym paragrafie wielomianów na poziomie $`2q`$ w zerze, ze skalą $`1`$. Niech $`J_q`$ reprezentuje mnożenie przez $`X`$ modulo najwyższy wielomian moniczny stopnia $`q`$, w bazie wielomianów ortogonalnych stopni $`0,\ldots,q-1`$. Oznaczamy

```math
 \chi_q(z)=\det(1-zJ_q),\qquad
 {\cal T}_q(f)=a_{2q}(0)[f(J_q)]_{00}.
```

W skali $`w`$ z §8 dla tego samego $`n`$ mamy zatem $`\chi_n(z)=(wz)^n Q(1/(wz))`$. Wynika to ze zmiany $`X`$ na $`X/w`$ i zachowania współczynnika wiodącego.

Funkcjonał $`{\cal T}_q`$ oblicza wartość funkcjonału momentów na reszcie z dzielenia. Dla stopnia poniżej $`2q`$ iloraz jest ortogonalny do dzielnika. Przy stopniu $`2q`$ odejmujemy kwadrat dzielnika. Dostajemy

```math
 \begin{aligned}
 {\cal T}_q(X^k)&=a_{2q-k}(0)\quad (k<2q),\\
 \epsilon_q&=S(0)-{\cal T}_q(X^{2q})=(-1)^q P_q(2q;0).
 \end{aligned}
```

Norma centralna nie zależy od skali. Z §5 przy $`M=2q`$ i z (5), dla $`\nu_q=2q/A_{2q}`$,

```math
 \log|\epsilon_q|=-\nu_q+o(\nu_q),\qquad
 \operatorname{tr}J_q=\nu_q^2(1+o(1)).
```

W drugim wzorze używamy $`\sum_{i<q}(1-i/q)=q/2+O(1)`$. Każda wartość własna ma moduł $`O(w_{2q})`$. Wystarczy sprzęgnąć macierz przez $`G=\operatorname{diag}(w_{2q}^{-i})`$. W $`G^{-1}J_q G`$ wpisy pod przekątną to $`w_{2q}`$, a nad nią $`-B_i/w_{2q}`$ z (4) w skali $`1`$. Bez tego sprzężenia norma wierszowa może być rzędu $`w_{2q}^2`$.

### 10. Wzrost w zmiennej pierwiastkowej

*Strona 11 w PDF*

Niech $`t_{q,l}={\cal T}_q(X^{2q+l})`$, $`T_q(z)=\sum_{l\ge0} t_{q,l}z^l`$ i $`S_q(t)=\sum_{l\ge0} t_{q,l}(-t)^l/l!`$. Ostatni szereg daje funkcję całkowitą przez skończony rozmiar $`J_q`$. Mamy

```math
 W_q(z)=a_{2q}(0)[(1-zJ_q)^{-1}]_{00}
       =\sum_{i<2q}a_{2q-i}(0)z^i+z^{2q}T_q(z).
```

Różnica $`W_{q+1}-a_{2q+2}(0)-za_{2q+1}(0)-z^2W_q`$ ma po pomnożeniu przez $`\chi_q\chi_{q+1}`$ stopień co najwyżej $`2q+2`$, bo licznik $`W_q`$ ma stopień poniżej $`q`$. Znosi się do rzędu $`2q+2`$. Porównanie pierwszego możliwego współczynnika daje

```math
 T_{q+1}-T_q=(\epsilon_q-\epsilon_{q+1})/(\chi_q\chi_{q+1}).
```

Na $`|z|=a/\nu_q`$ przy ustalonym $`a>0`$ zachodzi

```math
 \log\frac1{\chi_q(z)\chi_{q+1}(z)}=2\nu_q^2z+o(\nu_q).
```

Logarytm wybieramy od zera. Przez §9 wyrazy od drugiego w sumie po wartościach własnych kosztują $`O_a(q/A_{2q}^2)=o(\nu_q)`$. Ten sam wzór obowiązuje dla $`\chi_q^2`$.

Wyraz stały po pomnożeniu różnicy $`T_{q+1}-T_q`$ przez $`e^{-u^2/z}`$ to $`S_{q+1}(u^2)-S_q(u^2)`$. Na okręgu maksymalna część rzeczywista wykładnika głównego wynosi

```math
 \nu_q |2a-\overline{u}^2/a|,\qquad
 \inf_{a>0}|2a-\overline{u}^2/a|=2\sqrt2\,|\Im u|.
```

Dla $`u\ne0`$ wybieramy $`a=|u|/\sqrt2`$, w zerze dowolnie małe $`a>0`$. Na każdym zwartym zbiorze wystarcza skończenie wiele promieni z dowolnie małym ustalonym błędem w ostatnim infimum.

### 11. Operator całkowania od zera

*Strona 12 w PDF*

Z §10 i osłony $`\epsilon_q`$ wynika na każdym zwartym zbiorze

```math
 |S_{q+1}(u^2)-S_q(u^2)|
 \le e^{(\sigma|\Im u|-1)\nu_q+o(\nu_q)} .
```

Sumujemy od stałego $`q_0`$ do $`n-1`$. Dla ustalonej tolerancji oddzielamy skończenie wiele początkowych składników. Następnie używamy $`\nu_q\le\nu`$ i $`\log n=o(\nu)`$, po czym zmniejszamy tolerancję. Stąd

```math
 |S_n(u^2)|\le e^{(\sigma|\Im u|-1)_+\nu+o(\nu)},
 \qquad x_+=\max(x,0). \tag{10}
```

Niech $`Vf(t)=-\int_0^t f(x)\,dx`$, $`p(z)=\chi_n(z)^2=\sum_{l=0}^M p_l z^l`$. Poprzez współczynniki odwróconego wielomianu z §9

```math
 g(t)=\sum_{l=0}^M p_l a_l(t)=p(V)(S-S_n)(t). \tag{11}
```

Aby sprawdzić drugą równość, obliczamy $`(-\partial_t)^j g(0)=\sum p_l a_{l-j}(0)`$. Odejmujemy zero

```math
 {\cal T}_n(X^j[w^n Q(X/w)]^2)=\sum_{l=0}^M p_l{\cal T}_n(X^{M+j-l}).
```

Dla $`l>j`$ wyrazy kasują się przez §9. Dla $`l\le j`$ pozostaje $`p_l(-\partial_t)^{j-l}(S-S_n)(0)`$. To pochodne drugiej strony (11). Analityczność daje tożsamość w zerze i wzdłuż całej dodatniej półosi.

Niech $`1/p(z)=\sum b_l z^l`$ przy zerze. Szereg $`{\cal B}=\sum b_l V^l`$ jest zbieżny w normie na każdym skończonym odcinku lub na funkcjach holomorficznych z normą supremum na dysku o środku zero, gdyż $`\|V^l\|\le R^l/l!`$ dla promienia $`R`$. Mamy $`{\cal B}p(V)=1`$ z iloczynu szeregów.

### 12. Błąd na osi i wzrost poza osią

*Strona 13 w PDF*

Definiujemy $`K(t)=\sum b_l(-t)^l/l!`$. Bezpośrednie całkowanie daje

```math
 ({\cal B}f)(t)=f(t)+\int_0^t K'(t-s)f(s)\,ds .
```

Funkcja $`K'(u^2)`$ jest wyrazem stałym $`-z^{-1}e^{-u^2/z}/\chi_n(z)^2`$. Przez §10 dodatkowy koszt to najwyżej $`\nu/a`$ na okręgu. Stąd na zwartych zbiorach

```math
 |K'(u^2)|\le e^{\sigma\nu|\Im u|+o(\nu)} . \tag{12}
```

Na odcinku rzeczywistym $`0\le t\le T`$ norma $`{\cal B}`$ wynosi więc co najwyżej $`e^{o(\nu)}`$. W etapie 68 oszacowanie przez same moduły współczynników nie dawało tej precyzji.

Weźmy wielomian Taylora $`P`$ funkcji $`g`$ w zerze do stopnia $`h-1`$. Z (9) na dowolnym ustalonym dysku promienia $`R`$ mamy $`|P|\le e^{-\nu+o(\nu)+wR}=e^{-\nu+o(\nu)}`$. Na odcinku $`[0,T]`$

```math
 \|g-P\|\le e^{-\nu+o(\nu)}\frac{(wT)^h}{h!}
 \le e^{-(1+\lambda)\nu+o(\nu)} .
```

Istotnie $`h\log(wT e/h)=-h\log A+h\log(4eT\nu/h)`$, a drugi składnik jest $`o(\nu)`$.

Zatem dla funkcji całkowitej $`E(u)=S_n(u^2)+({\cal B}P)(u^2)`$

```math
 \boxed{\begin{aligned}
 |\Phi(u)-E(u)|&\le e^{-(1+\lambda)\nu+o(\nu)}
                      &&(u\in[-\sqrt T,\sqrt T]),\\
 |E(u)|&\le e^{\sigma\nu|\Im u|+o(\nu)}
                      &&(u\text{ w ustalonym zbiorze zwartym}).
 \end{aligned}} \tag{13}
```

Pierwsza linia wynika z (11) i parzystości, druga z (10), (12) i całkowania po $`s=\tau u^2,\ 0\le\tau\le1`$, gdzie $`|\Im(\sqrt{1-\tau}\,u)|\le|\Im u|`$.

## Etap 69. Widmo szeregu theta

### 13. Masa w każdym przedziale częstotliwości

*Strona 14 w PDF*

W §§13–16 nie potrzebujemy H+ ani założenia o znakach. Parametr $`\nu\to\infty`$ może być dowolny. Przyjmujemy unitarną transformację

```math
 \widehat f(\xi)=(2\pi)^{-1/2}\int_{\mathbb R}
             e^{\mathrm{i}\xi x} f(x)\,dx .
```

Ustalmy $`\eta>0`$. Niech

```math
 \begin{aligned}
 f_\nu(u)&=e^{-\eta\nu u^2}\Phi(u),\qquad y=b-1/\nu,\\
 G_\nu(x)&=e^{-\eta\nu y^2} f_\nu(x+\mathrm{i} y)
      =e^{-\eta\nu x^2-2\mathrm{i}\eta\nu xy}\Phi(x+\mathrm{i} y).
 \end{aligned}
```

Przesunięcie prostej całkowania daje dokładnie

```math
 \widehat G_\nu(\xi)=e^{y\xi-\eta\nu y^2}\widehat f_\nu(\xi). \tag{14}
```

Znak przy $`y\xi`$ odpowiada dodatniemu znakowi w transformacji. Dla ustalonego $`\nu`$ przejście jest dozwolone przez zanik szeregu na domkniętym podpasie oraz parzystość.

**Lemat widmowy.** Dla dowolnego niepustego otwartego ograniczonego przedziału $`J\subset(2\eta b,\infty)`$ zachodzi

```math
 \liminf_{\nu\to\infty}\nu^{-4}
   \int_{\xi/\nu\in J}|\widehat G_\nu(\xi)|^2\,d\xi>0 . \tag{15}
```

Wykażemy dokładniejszy wzór na granicę po pomnożeniu przez gładką funkcję testową. Pozwoli on użyć przedziału dowolnie bliskiego liczbie $`\sigma`$, bez stałej straty przy wyborze jego szerokości.

**Skala.** Piszemy $`N=\sqrt\nu`$ i $`U_N(s)=\nu^{-9/4}G_\nu(s/N)`$. Zmiana zmiennej daje dla ograniczonej funkcji testowej $`\psi`$

```math
 \nu^{-4}\int\psi(\xi/\nu)|\widehat G_\nu(\xi)|^2 d\xi
   =\int \psi(\zeta/N)|\widehat U_N(\zeta)|^2d\zeta. \tag{16}
```

### 14. Rozwinięcie przy górnym brzegu pasa

*Strona 15 w PDF*

Niech $`u=x+\mathrm{i} y,\ Y=e^{4u}=\mathrm{i}+\delta`$. Z definicji

```math
 \Phi(u)=e^u(Y^2\Theta''(Y)+\tfrac32Y\Theta'(Y)).
```

Ponieważ $`e^{-\pi\mathrm{i} k^2}=(-1)^k`$, wzór Poissona dla Gaussa z przesunięciem częstotliwości o pół jednostki daje

```math
 \Theta(\mathrm{i}+\delta)=2\delta^{-1/2}
 \sum_{l\ge0} e^{-a_l^*/\delta},\qquad a_l^*=\pi(l+1/2)^2.
```

Gałąź jest dodatnia dla dodatniego $`\delta`$, a $`\Re\delta>0`$. Wyrazy o indeksach $`l`$ i $`-1-l`$ zostały połączone. Po wyłączeniu $`2\delta^{-9/2}e^{-a_l^*/\delta}`$ wkłady do drugiej i pierwszej pochodnej to odpowiednio

```math
 (a_l^*)^2-3a_l^*\delta+3\delta^2/4,\qquad
 a_l^*\delta^2-\delta^3/2 .
```

Przy $`x=s/N`$ oraz $`s`$ na zwartym podzbiorze $`\mathbb R\setminus\{0\}`$

```math
 \begin{aligned}
 \delta&=\mathrm{i}(\exp(4s/N-4\mathrm{i}/N^2)-1),\\
 1/\delta&=-\mathrm{i} N/(4s)+1/(4s^2)+\mathrm{i}/2+O(1/N).
 \end{aligned}
```

W konsekwencji dla każdego ustalonego wyrazu $`l`$ wkład do $`U_N(s)`$ ma postać $`A_l(s)\exp(\mathrm{i} N\phi_l(s))+o(1)`$, gdzie

```math
 \begin{aligned}
 \phi_l(s)&=a_l^*/(4s)-2\eta b s,\\
 A_l(s)&=-2e^{\mathrm{i} b}(a_l^*)^2(4\mathrm{i} s)^{-9/2}
 \exp\left(-\eta s^2-\frac{a_l^*}{4s^2}
                   -\frac{\mathrm{i} a_l^*}{2}\right).
 \end{aligned} \tag{17}
```

Granica potęgi jest brana od prawej półpłaszczyzny. Na rozważanym zbiorze $`\Re(1/\delta)`$ jest oddzielona od zera, zatem ogony sum po $`l`$ są jednostajnie małe przez zanik gaussowski.

### 15. Jednostajna kontrola i rozdzielenie faz

*Strona 16 w PDF*

Dla małego stałego $`x_0>0,\ |x|\le x_0`$ mamy

```math
 |\delta|\asymp |x|+1/\nu,\quad
 \Re\delta=e^{4x}\sin(4/\nu)\asymp1/\nu,\quad
 \Re(1/\delta)\asymp 1/(s^2+N^{-2}).
```

Przez wzory z §14, z $`v=s^2+N^{-2}`$,

```math
 |U_N(s)|\le C e^{-\eta s^2}v^{-9/4}(1+v^{5/2})e^{-c/v}. \tag{18}
```

Istotnie po wyłączeniu połowy tłumienia sumujemy $`(1+l)^4e^{-c(l+1)^2/v}`$ przez porównanie z całką. Prawa strona jest ograniczona przez stałą razy $`(1+|s|)e^{-\eta s^2}`$. Taką samą osłonę ma suma modułów amplitud w (17).

Poza tym zakresem wystarcza $`|\Phi(x+\mathrm{i} y)|\le C\nu^{5/2}`$. Dla $`x\ge0`$ stosujemy do pierwotnego szeregu $`\sum k^j e^{-a k^2}\le C_j a^{-(j+1)/2}`$ dla $`j=2,4`$ i $`a=\pi e^{4x}\sin(4/\nu)`$, a dla $`x<0`$ parzystość i sprzężenie. Część $`|s|>Nx_0`$ ma więc normę kwadratową dążącą do zera przez czynnik gaussowski.

**Przejście do widma.** Z tych osłon, przy dowolnie małym błędzie w $`L^2`$ dla dużych $`N`$, można zastąpić $`U_N`$ skończoną sumą z (17) z gładkim odcięciem do zwartego zbioru z dala od zera. Przez Plancherela zmiana w (16) jest ograniczona przez normę błędu razy sumę norm obu funkcji i $`\|\psi\|_\infty`$.

Dla ustalonego $`t`$ mnożenie transformaty przez $`e^{\mathrm{i} t\zeta/N}`$ odpowiada przesunięciu argumentu o $`-t/N`$. W iloczynie z funkcją sprzężoną ta sama faza daje w granicy $`e^{-\mathrm{i} t\phi_l'(s)}`$. Dla różnych faz pochodna ich różnicy wynosi $`-(a_l^*-a_j^*)/(4s^2)`$, więc wkład dąży do zera przez całkowanie przez części.

### 16. Dokładna gęstość graniczna

*Strona 17 w PDF*

Doprecyzujmy ostatnie przejście. Przy ustalonym $`t`$ czynnik

```math
 \exp\{\mathrm{i} N[\phi_l(s-t/N)-\phi_l(s)]\}
```

zbiega jednostajnie na użytym zbiorze i ma tam ograniczoną pierwszą pochodną. Pozwala to wykonać wspomniane całkowanie przez części. Dla $`\psi`$ gładkiej o zwartym nośniku stosujemy odwrócenie Fouriera, zapisując ją jako całkę z $`e^{\mathrm{i} t\zeta/N}`$ z całkowalną wagą. Wartości iloczynów skalarnych są jednostajnie ograniczone przez kwadrat normy, co pozwala przejść do granicy pod całką. Po zdjęciu odcięć przez §15 prawa strona (16) dąży do

```math
 \sum_{l\ge0}\int_{\mathbb R}|A_l(s)|^2
       \psi\left(2\eta b+\frac{a_l^*}{4s^2}\right)ds .
```

Podstawiamy $`k=a_l^*/(4s^2)`$ na obu półosiach. Mamy

```math
 |A_l(s)|^2=4(a_l^*)^4(4|s|)^{-9}
             e^{-2\eta s^2-a_l^*/(2s^2)}.
```

Suma modułów pochodnych dwóch gałęzi odwrotnych to $`\sqrt{a_l^*}/(2k^{3/2})`$. Ostatecznie

```math
 \boxed{\begin{aligned}
 &\lim_{\nu\to\infty}\nu^{-4}\int
          \psi(\xi/\nu)|\widehat G_\nu(\xi)|^2\,d\xi\\
 &\quad=\int_0^\infty \psi(2\eta b+k)\,
 \frac{k^3 e^{-2k}}{256}\sum_{l\ge0}
                 \exp\left(-\frac{\eta a_l^*}{2k}\right)dk .
 \end{aligned}} \tag{19}
```

Dla każdego $`k>0`$ gęstość jest dodatnia. Wybieramy $`0\le\psi\le1`$ z nośnikiem w $`J`$, dodatnią na mniejszym przedziale. To dowodzi (15). Wzór (19) dotyczy samego szeregu theta i jest niezależny od oszacowań siodłowych oraz znaku jakiegokolwiek wyznacznika.

## Etap 69. Złożenie

### 17. Sprzeczność powyżej częstotliwości granicznej

*Strona 18 w PDF*

Niech $`\lambda>d`$. Ponieważ $`1+\lambda>\sigma b`$, można wybrać

```math
 \sigma<p<q,\qquad bq<c<1+\lambda .
```

Ustalamy wysokość $`Y_0>0`$ tak dużą, by $`(p-\sigma)Y_0>c`$. Następnie wybieramy $`\eta>0`$ tak małe, by $`2\eta b<p`$ i $`(p-\sigma)Y_0-\eta Y_0^2>c`$. Na końcu bierzemy $`R`$ z $`\eta R^2>c`$ i w (3) kładziemy $`T=R^2`$. Wszystkie te liczby są ustalone przed przejściem do granicy.

Gdyby dla nieskończenie wielu $`n`$ zachodziło (3), mielibyśmy (13). Dla $`p\le \xi/\nu\le q`$ obliczamy $`\widehat f_\nu(\xi)`$. Na osi poza $`[-R,R]`$ wkład jest $`O(e^{-\eta R^2\nu})`$ przez całkowalność $`\Phi`$. W środku zastępujemy $`\Phi`$ przez $`E`$ z błędem co najwyżej $`e^{-(1+\lambda)\nu+o(\nu)}`$.

Całkę z $`E(u)e^{-\eta\nu u^2+\mathrm{i}\xi u}`$ przesuwamy po prostokącie na wysokość $`Y_0`$. Na górze moduł jest ograniczony przez

```math
 \exp\{\nu[-(p-\sigma)Y_0+\eta Y_0^2]+o(\nu)\}.
```

Na bokach przy $`0\le y\le Y_0`$ dodatkowo odejmujemy w wykładniku $`\eta R^2\nu`$, a $`-(p-\sigma)y+\eta y^2\le0`$. Cała transformata jest więc ograniczona przez $`e^{-c\nu+o(\nu)}`$, jednostajnie w tym przedziale.

Z (14) wynika $`|\widehat G_\nu(\xi)|\le e^{-(c-bq)\nu+o(\nu)}`$. Ponieważ przedział ma długość $`(q-p)\nu`$, dostajemy sprzeczność z (15). To dowodzi twierdzenia lokalnego z §2 nawet na dowolnie rzadkim podciągu. Kontur dla $`E`$ wolno podnieść poza pas, gdyż $`E`$ jest całkowita. Kontur dla $`\Phi`$ w (14) pozostawał wewnątrz pasa.

### 18. Usunięcie czynnika dwa

*Strona 19 w PDF*

Z §17 dla każdego dużego $`n`$ istnieje punkt $`(j,L)\in{\cal C}_H`$ z naruszeniem znaku w (3). Wtedy $`m(j+1)>L`$ przez §1. Niech $`k=n-j`$. Gdy $`k\ge H`$, mamy $`j\le n-H\le L/2`$, więc z H+ oba znaki są poprawne. Zatem $`0\le k<H`$. Ponieważ $`L\ge M-H-k`$, otrzymujemy

```math
 \Delta(r-k)<H+2-k,\qquad
 \Delta(r)\le\Delta(r-k)+2k<H+2+k. \tag{20}
```

Druga nierówność wynika z monotoniczności $`m`$. Użycie samego $`k<H`$ dałoby dwukrotną stratę.

**Suma dwóch deficytów.** Po dodaniu (20)

```math
 \Delta(r)+\Delta(r-k)<2H+4 .
```

Dla $`0\le k<H=o(r)`$ mamy jednostajnie

```math
 \frac{4(r-k)}{\log(r-k)\log\log(r-k)}\sim H_n .
```

Z (2) przy każdym $`\epsilon>0`$ dostajemy zatem dla dużych $`n`$

```math
 \Delta(r-k)\ge (d-\epsilon)H_n,\qquad
 \Delta(r)\le (2\lambda-d+\epsilon)H_n+O(1).
```

Najpierw przechodzimy do granicy górnej po $`n`$, następnie z $`\epsilon`$ do zera i $`\lambda`$ do $`d`$ od góry. Stąd $`\limsup\Delta(r)/H_n\le d`$, a przez (2) granica wynosi $`d`$. Ponieważ $`H_n\sim4r/(\log r\,\log\log r)`$, jest to dokładnie (1).

**Która część etapu 66 jest potrzebna?** Korzystamy z dolnej granicy jako granicy dolnej ciągu, dla każdego współczynnika mniejszego od $`4d`$. Sama konkretna liczba $`0{,}44`$ byłaby za słaba do identyfikacji stałej. Z samego H+ otrzymujemy lokalne wykluczenie znaków i (20) (z dopuszczeniem deficytu $`-\infty`$), bez używania całej półosi w oszacowaniach siodłowych.

## Etap 69. Kontrole

### 19. Sprawdzenia algebraiczne i audyt logiczny

*Strona 20 w PDF*

Program check69.py sprawdza rachunek symboliczny w (5), zanik pierwszej poprawki po sumowaniu, dwie pochodne szeregu po transformacji, rozwinięcie $`1/\delta`$, znak częstotliwości, jakobian w (19) i optymalizację okręgu w §10. Osobno sprawdza splot z pochodną $`K`$ na modelu wymiernym do stopnia 35. Arytmetyka przedziałowa przy 180 bitach daje

```math
 0{,}44288293815<4d<0{,}44288293816 .
```

**Zakres indeksów.** Test przechodzi 495 par rozmiaru i szerokości oraz 278 502 punkty większych trójkątów. Obejmuje przejścia do dwóch mniejszych stopni, w górę poziomów, do przekątnej i ścieżki zmiany bazy. Z 13 566 sprawdzonych odwołań do $`(j,L-1)`$ z mniejszego trójkąta 2754 wychodzą poza jego brzeg. Wszystkie mieszczą się w większym trójkącie.

**Niezależna kontrola wzorów.** W modelu $`a_l=1/l!`$ dla $`l\ge0`$, $`a_l=0`$ dla $`l<0`$, skrypt odtwarza wielomiany przez rozwiązanie układu równań na ułamkach przy $`w=7/3`$. Sprawdza (7) dla 62 par z dodatnimi normami $`P`$ i pięciu dodatkowych par z $`P_j(L-1)=0`$, które nie wymagają dzielenia przez tę wartość. Sprawdza również (11) do pochodnej rzędu 18 dla $`1\le n\le6`$. Model służy wyłącznie do kontroli algebry.

**Zakres audytu.** W §7 wskazano uzupełnienie argumentu z etapu 68. Do ustalenia stałej potrzebne są dodatkowo poprawki w (5) z błędem mniejszym niż $`1/A_L`$. Oszacowanie $`O(1/A_L)`$ bez znajomości pierwszego współczynnika pozwalało utracić stałą w wykładniku. Na osi rzeczywistej podobna strata grozi przy szacowaniu operatora $`{\cal B}`$ bez oscylacji. W §§10–12 zachowujemy te oscylacje.

Najważniejszą zależnością zewnętrzną pozostaje przenoszenie błędu na zmiennych dyskach w części III etapu 65, w tym kontrola pochodnej w zerze współrzędnej zespolonej. Druga zależność to pełna dolna granica (2) z etapu 66. Ten suplement nie jest niezależną recenzją tamtych prac ani formalizacją w Lean. Obliczenia skończone nie rozstrzygają jednolitości oszacowań asymptotycznych.

### 20. Kontrola numeryczna wzoru widmowego

*Strona 21 w PDF*

Skrypt spectrum69.py oblicza obie strony (19) dla $`\eta=0{,}2`$ i gładkiej funkcji testowej o nośniku $`[\sigma+0{,}01,\sigma+0{,}51]`$. Przy $`z=(x-\sigma-0{,}26)/0{,}25`$ bierzemy

```math
 \psi(x)=
 \begin{cases}
  \exp(1-1/(1-z^2)),& |z|<1,\\
  0,& |z|\ge1 .
 \end{cases}
```

Korzystamy z przeskalowania w (16) i dokładnego wzoru z §14 przed rozwinięciem asymptotycznym. Odwrotna dyskretna transformacja Fouriera realizuje dodatni znak w wykładniku. Używamy 100 składników po połączeniu równych par. Przybliżona wartość prawej strony to $`0{,}000228798794792`$.

W tabeli dzielimy wynik dyskretny z lewej strony przez tę wartość. Kolumny dotyczą dwóch zakresów całkowania w zmiennej $`s`$ i dwóch gęstości siatki.

```math
 \begin{array}{r|rr}
 \nu & [-12,12] & [-14,14]\\ \hline
 256&1{,}168822&1{,}168823\\
 1\,024&1{,}043013&1{,}043013\\
 4\,096&0{,}995967&0{,}995967\\
 16\,384&1{,}000991&1{,}000991\\
 65\,536&0{,}999909&0{,}999909\\
 262\,144&0{,}999998&0{,}999998\\
 1\,048\,576&1{,}000000&1{,}000000
 \end{array}
```

W próbie z ustaloną liczbą 16 384 punktów przy ostatnim parametrze górna częstotliwość siatki była poniżej badanego pasma. Program sprawdza teraz pokrycie pasma i zwiększa liczbę punktów wraz z $`\sqrt\nu`$. Dla ostatniego parametru obie siatki dały stosunek około $`0{,}99999971`$.

To ilustracja zmiennoprzecinkowa. Parametr $`\nu`$ w tej tabeli nie jest rzędem $`r`$. Nie wyznaczamy progu dla liczby całkowań ani błędu skończonego przybliżenia w (1).
