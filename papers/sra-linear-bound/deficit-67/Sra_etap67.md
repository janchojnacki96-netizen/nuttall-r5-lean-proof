# Górna granica deficytu Sry

[Wersja ze składem matematycznym (PDF)](Sra_etap67.pdf) · [Źródło (TeX)](Sra_etap67.tex) · [Kod i instrukcja](README.md)

**Etap 67**  ·  15 grudnia 2026  ·  Projekt dowodu do niezależnego audytu

Ile całkowań można zaoszczędzić względem $`2r`$? Oznaczamy tę liczbę przez $`\Delta(r)=2r-m_{\rm Sra}(r)`$. W etapie 66 szukaliśmy gwarancji od dołu. Tu badamy, jak duża może być oszczędność nawet w najlepszym przypadku.

**Proponowane twierdzenie.** Zakładając wyniki analityczne opisane w §§1 i 3, otrzymujemy, że istnieją stałe $`C,r_0>0`$ takie, że dla każdego całkowitego $`r\ge r_0`$

```math
 \boxed{\quad m_{\rm Sra}(r)\ge 2r-C\frac{r}{\log r}.\quad} \tag{1}
```

Zastępujemy mianownik $`\log\log r`$ z etapu 35 przez $`\log r`$. Łącznie z osobnym argumentem etapu 66 daje to dla dużych rzędów

```math
 0{,}44\,\frac{r}{\log r\,\log\log r}
 \le \Delta(r)\le C\frac{r}{\log r}.
```

Otwarte pozostaje usunięcie $`\log\log r`$ z lewej strony. Nie znamy progu $`r_0`$ ani optymalnej stałej. Logarytmy są naturalne. Nigdzie nie zakładamy hipotezy Riemanna.

**Co zmienia dowód.** Porównujemy dwie tablice. Pierwszą budujemy z rzeczywistych całek i pochodnych. Drugą odtwarzamy z samych całek za pomocą skończonej macierzy trójprzekątniowej. Kolejne przybliżenia wymierne różnią się o ułamek, którego licznik ma najwyżej jeden niezerowy wyraz. Pozwala to oszacować ich współczynniki bez sumowania modułów wszystkich wyrazów macierzy momentów.

Różnica tablic ma zera po jednej stronie drugiej przekątnej. Właśnie na tej różnicy wykonujemy zmianę skali. Dla fragmentu o szerokości $`h`$ moduł każdego minora ograniczamy przez $`e^{Ch^2}`$. W §13 porównujemy tę granicę z dużym minorem pochodnych szeregu theta. Paragraf 14 lokalizuje naruszenie znaku dowolnie blisko zera.

**Dodatkowy wynik.** W §§15–17 budujemy z samych całek przybliżenie jądra z błędem ograniczonym przez $`\exp(-cr/\log r)`$ na zwartych podzbiorach obszaru zawierającego całą dodatnią półoś. Pozwala ono kontrolować równocześnie około $`r/\log r`$ współczynników Taylora.

## Etap 67. Założenia i cel

### 1. Jądro, znaki i pochodne

*Strona 2 w PDF*

Niech

```math
 \begin{aligned}
 x_k&=\pi k^2 e^{4u},\qquad
 \Phi(u)=e^u\sum_{k\ge1}x_k(2x_k-3)e^{-x_k},\\
 S(t)&=\Phi(\sqrt t),\qquad If(t)=\int_t^\infty f(x)\,dx .
 \end{aligned}
```

Liczba $`m_{\rm Sra}(r)`$ jest najmniejszym całkowitym $`m\ge0`$, przy którym dla wszystkich $`j\le r`$ i dwóch ściśle rosnących ciągów nieujemnych węzłów zachodzi

```math
 (-1)^{j(j-1)/2}\det[I^m S(x_i+y_k)]_{i,k=1}^j\ge0.
```

Przy braku takiego $`m`$ przyjmujemy $`+\infty`$. Dla ustalonego $`t\ge0`$ piszemy

```math
 a_l=I^l S(t)\ (l\ge0),\qquad
 a_{-d}=(-1)^d S^{(d)}(t)\ (d>0),
```

```math
 F_j(L;t)=(-1)^{j(j-1)/2}
 \det[a_{L-i-k}]_{0\le i,k<j},\qquad F_0=1 .
```

Domyślnie pracujemy w $`t=0`$. Analityczność tam wynika z parzystości $`\Phi`$ przez sumowanie Poissona, jak w części III §3 etapu 65.

**Wejście A.** Używamy wyłącznie drugiej tezy twierdzenia 1 etapu 35, udowadnianej tam w §§1–5. Dla $`\rho=(\pi/8)^2`$ istnieją $`\eta>0`$ i $`C_0>0`$ takie, że dla każdego dużego $`p`$ można znaleźć $`E\subset\{0,\ldots,p-1\}`$, $`s=|E|\ge\eta p`$, spełniające

```math
 \left|\det\left[\frac{\rho^{i+j}}{i!j!}a_{-i-j}(0)
       \right]_{i,j\in E}\right|\ge e^{-C_0s^2}. \tag{2}
```

Indeksy nie muszą być kolejne. Właśnie z tego powodu będziemy kontrolowali wszystkie minory. Nie korzystamy z końcowego oszacowania liczby całkowań z etapu 35.

### 2. Skala i plan sprzeczności

*Strona 3 w PDF*

Bierzemy $`r=n+2`$, $`M=2n`$. Dla $`L>0`$ definiujemy

```math
 \pi A_L e^{2A_L}=L,\quad w_L=4L/A_L^2,\quad
 A=A_M,\quad w=w_M,\quad \nu=M/A .
```

Mamy $`2A\sim\log M`$ i $`Aw=4\nu`$. Przez cały dowód, również na mniejszych poziomach $`L`$, stosujemy wspólną normalizację $`v_l=w^l a_l`$. Dla dużego $`n`$ weźmy dowolną parzystą liczbę całkowitą $`h`$ taką, że

```math
 \nu\le h\le n/16,\qquad
 m_{\rm Sra}(n+2)\le M-6h . \tag{3}
```

Pokażemy, że wówczas $`h\le C\nu`$. Wszystkie stałe oznaczane dalej przez $`C`$ mogą się zmieniać, ale są niezależne od $`n,h`$ i od ilorazu $`h/\nu`$.

**Cel pośredni.** Dla macierzy o indeksach $`0,\ldots,h`$ wprowadźmy

```math
 V_{ij}=\begin{cases}
  v_{i+j-h}/A^{h-i-j},& i+j\le h,\\
  0,&i+j>h.
 \end{cases}
```

Chcemy uzyskać

```math
 \boxed{\quad |\det V[I,J]|\le e^{Ch^2}\quad} \tag{4}
```

dla każdych równolicznych zbiorów $`I,J`$. Wybór $`i=h/2-u,\ j=h/2-v`$ daje w tej macierzy dokładnie $`a_{-u-v}/(4\nu)^{u+v}`$. Z (2) wynika, że dla dużego $`h/\nu`$ pewien taki minor jest za duży.

**Dwa etapy oszacowania.** W §§3–7 wykorzystamy założenie o znakach w (3). W §§8–10 skonstruujemy przybliżenie korzystające tylko z danych przy $`L=2q`$, dla rzędów do $`q`$. W §§11–12 odejmiemy macierze i wrócimy do pochodnych. W pierwszym kroku omijamy możliwe zera wyznaczników w punkcie $`t=0`$.

## Etap 67. Dane na przekątnej

### 3. Wielomiany i drugie wejście analityczne

*Strona 4 w PDF*

Definiujemy funkcjonał $`{\cal L}_L(X^i)=v_{L-i}`$. Przy niezerowym $`F_j(L)`$ istnieje jedyny moniczny $`Q_j^L`$ stopnia $`j`$ ortogonalny względem $`{\cal L}_L`$ do potęg stopni mniejszych niż $`j`$. Piszemy $`Q_0^L=1`$. Z ilorazu wyznaczników

```math
 {\cal L}_L((Q_j^L)^2)=(-1)^j P_j(L),\qquad
 P_j(L)=w^{L-2j}\frac{F_{j+1}(L)}{F_j(L)}.
```

Ortogonalność daje trójwyrazową rekurencję

```math
 XQ_i^L=Q_{i+1}^L+D_i Q_i^L-B_i Q_{i-1}^L,\quad
 B_i=P_i/P_{i-1},\quad B_0=0. \tag{5}
```

Ostatni wyraz pomijamy dla $`i=0`$. Ponieważ $`\partial_t{\cal L}_L(f)=-w{\cal L}_L(Xf)`$ dla stałego wielomianu, po zróżniczkowaniu normy otrzymujemy $`D_i=-w^{-1}\partial_t\log P_i`$. Pochodna monicznego wielomianu ma mniejszy stopień.

**Wejście B.** Dla dużego parzystego $`L=2q`$, w zerze, potrzebujemy $`F_j(L)>0`$ dla $`j\le q+1`$ oraz

```math
 \begin{aligned}
 B_i&=\left(\frac{w_L}{w}\right)^2
 \frac iL\left(1-\frac iL\right)(1+O(A_L^{-1})), &&1\le i\le q,\\
 D_i&=\frac{w_L}{w}\left(1-2i/L+O(A_L^{-1})\right), &&0\le i<q .
 \end{aligned} \tag{6}
```

Błąd w pierwszej linii jest względny, także dla $`i=1`$. Są to konsekwencje oszacowań dla $`t=0`$ z części III §§2–4 i 16 etapu 65. W następnym paragrafie podajemy przejście. W całym argumencie nie korzystamy z przenoszenia znaków na rzędy powyżej połowy poziomu z części IV.

### 4. Przejście od siodła do norm

*Strona 5 w PDF*

W oznaczeniach części III etapu 65, przy $`m=L`$, użyjmy $`W`$ dla tamtejszego przesunięcia $`w`$. W punkcie zerowym $`k=4/A_L`$, $`W_x=-A_L+O(1)`$. Ze wzorów (6), (8) i §16 tej części

```math
 B_i=w^{-2}iL k^2 W_x^{-2}Z_i,\qquad
 Z_i=(1-i/L)(1+O(A_L^{-1})).
```

To daje pierwszy wzór (6) tej noty. Również $`\partial_x\log Z_i=O(A_L^{-1})`$ i $`W_{xx}/W_x=1+O(A_L^{-1})`$. Z $`\partial_t=k W_x^{-1}\partial_x`$ przy stałych parametrach bazowych wynika

```math
 w^{-1}\partial_t\log B_i=\frac{w_L}{wL}(2+O(A_L^{-1})).
```

Dla pierwszej całki $`D_0=(w_L/w)(1+O(1/L))`$ przez pochodną fazy $`-1/A_L`$ względem $`W`$ w (5) części III i wykładniczo małe poprawki z §§14–16. Sumując po $`i`$, otrzymujemy drugi wzór (6).

**Rozmiar normy centralnej.** Dla $`w=w_L`$ zachodzi

```math
 \log(w_L^L a_L)=L+O(L/A_L).
```

Istotnie, w całce z §2 części III czynnik skali to $`(L/A_L)^L/(L-1)!`$ po normalizacji, a wartość wykładnika w siodle to $`L\log A_L-L/A_L`$. Logarytm pozostałych czynników jest $`O(\log L)`$ przez (5) tamtej części, w tym przez wyłączenie $`2\pi^2 e^{9A_L/2}`$ z jądra. Istotnie, wyłączenie to wynika z $`x_1=\pi e^{2A_L+p_*}`$ oraz $`e^u=e^{(2A_L+p_*)/4}`$. Stosujemy wzór Stirlinga.

W iloczynie $`P_q=P_0\prod_{i=1}^q B_i`$ skala $`w`$ znika, bo $`2q=L`$. Iloczyn samych $`i(L-i)/L^2`$ wynosi $`q!(L-1)!/((q-1)!L^{2q})`$. Jego logarytm to $`-L+O(\log L)`$, więc

```math
 |\log P_q(2q)|\le C L/A_L. \tag{7}
```

## Etap 67. Znaki i zmiana poziomu

### 5. Dwa dodatnie przyrosty

*Strona 6 w PDF*

Z (3) mamy słabe znaki $`F_j(L;t)\ge0`$ dla $`j\le n+2`$, $`M-6h\le L\le M+2`$. Całkowanie zachowuje znaki, bo odjęcie każdego następnego wiersza od poprzedniego daje całki po uporządkowanych przedziałach. Zlewamy węzły obu grup do $`t/2`$, dzieląc przez dodatnie czynniki Vandermonde’a. Znaki pochodnych w wierszach i kolumnach znoszą się.

Wybieramy $`t\downarrow0`$ ze ścisłymi znakami całej skończonej listy. Analityczny wrońskian znikający tożsamościowo oznacza zależność liniową funkcji, jak widać przez eliminację pierwszych współczynników Taylora. Tutaj oznaczałoby to równanie o stałych współczynnikach dla $`I^L S`$, niemożliwe przez szybszy niż wykładniczy zanik funkcji i jej pochodnych. Macierz wykładnicza przenosiłaby ich wartości z $`t`$ do zera kosztem co najwyżej $`e^{Ct}`$, mimo $`a_L(0)>0`$.

**Dwie tożsamości.** Z $`{\cal L}_L(Xf)={\cal L}_{L-1}(f)`$ wynika

```math
 \begin{aligned}
 Q_j^L&=XQ_{j-1}^{L-1}-y_j(L)Q_{j-1}^L,
 &y_j(L)&=\frac{P_{j-1}(L-1)}{P_{j-1}(L)},\\
 Q_j^L&=Q_j^{L-1}-\lambda_j(L)Q_{j-1}^{L-1},
 &\lambda_j(L)&=\frac{P_j(L)}{P_{j-1}(L-1)} .
 \end{aligned} \tag{8}
```

W obu przypadkach różnica wyrazów monicznych jest ortogonalna do stopni poniżej $`j-1`$ w odpowiednim funkcjonale. Test przez $`X^{j-1}`$ ustala współczynnik. Obydwa ilorazy są dodatnie.

Niech $`s(a,b)=-[X^{a-1}]Q_a^{a+b}`$, $`\Pi(a,b)=P_a(a+b)`$. Z (8) dla $`L=a+b`$

```math
 \begin{aligned}
 s(a,b)-s(a-1,b)&=y_a(L),\\
 s(a,b)-s(a,b-1)&=\lambda_a(L).
 \end{aligned} \tag{9}
```

W szczególności $`s`$ rośnie w obu współrzędnych.

### 6. Oszacowanie przez średnią po drogach

*Strona 7 w PDF*

W obszarze $`a,b\ge n-3h,\ a\le n+1,\ a+b\le M+2`$ mamy

```math
 |s(a,b)-n/2|\le Ch . \tag{10}
```

Istotnie, przez (9) wystarczy dół w $`(n-3h,n-3h)`$ i góra w $`(a,M+2-a)`$. Na tych brzegach $`s=\sum_{i<a}D_i`$ przez (5). W zerze (6) daje $`a-a(a-1)/L+O(h)=n/2+O(h)`$, bo $`w_L/w=1+O(h/n)`$ i $`\nu\le h`$. Przy ustalonym $`n`$ granice na brzegach przenosimy przez ciągłość na dostatecznie małe wybrane $`t`$, zwiększając stałą.

**Cel.** Dla $`n-2h\le a\le n,\ b=M-h-a`$ pokażemy $`\Pi(a,b)\le e^{Ch}`$. Gdy $`a\le b`$, cofamy się od połowy poziomu $`M-h`$ o najwyżej $`2h`$ czynników $`B_i`$ ograniczonych od dołu przez stałą dodatnią, stosując (6) i (7) oraz ciągłość. Mamy także tę granicę na całej potrzebnej przekątnej $`a=b`$.

Gdy $`d=a-b>0`$, po $`\ell<d\le h`$ krokach możemy być w punktach $`(u,v)=(a-i,b+\ell-i)`$, $`0\le i\le\ell`$. Idziemy w lewo lub w górę. Stosunek $`\Pi`$ w punkcie do $`\Pi`$ po kroku wynosi odpowiednio

```math
 \lambda_u(u+v),\qquad y_{u+1}(u+v+1).
```

Przez (9) suma obu wag po wszystkich punktach tej warstwy wynosi dokładnie

```math
 s(a+1,b+\ell)-s(a-\ell,b-1)\le Ch.
```

To suma teleskopowa, bo każdy składnik ma postać $`s(u+1,v)-s(u,v-1)`$. Wszystkie użyte punkty należą do obszaru (10), także gdy $`a=n`$. Właśnie dla dodatkowego indeksu $`n+1`$ zostawiliśmy zapas w wyborze $`r=n+2`$.

### 7. Kontrola wszystkich minorów

*Strona 8 w PDF*

Z punktu o numerze $`i`$ wybieramy krok w lewo z prawdopodobieństwem $`(i+1)/(\ell+2)`$, w górę z pozostałym. Rozkład na każdej warstwie jest jednostajny, co wynika przez dodanie prawdopodobieństw dopływu. Średnia wybranej wagi wynosi więc co najwyżej $`Ch/(\ell+1)`$. Iloczyn wag to stosunek początkowej $`\Pi`$ do końcowej na przekątnej. Z wklęsłości logarytmu

```math
 \log\Pi(a,b)\le Ch+\sum_{\ell=0}^{d-1}\log\frac{Ch}{\ell+1}
 \le C'h,
```

bo $`(Ch)^d/d!\le e^{Ch}`$. To kończy dowód oszacowania z §6.

**Pierwsza macierz.** W indeksach $`0\le i,j\le h`$ niech

```math
 H_{ij}={\cal L}_{M-h}(Q_{n-i}^{M}Q_{n-j}^{M}).
```

Rozwijamy te wielomiany w bazie poziomu $`M-h`$ przez $`h`$ kolejnych użyć drugiej równości (8). Macierz współczynników $`U`$ jest iloczynem prostokątnych macierzy dwudiagonalnych z wagami $`1,-\lambda_a(L)`$. Użyte stopnie należą do $`[n-2h,n]`$. Dla danego $`a`$ suma wszystkich użytych w kolejnych macierzach $`\lambda_a(L)`$ jest co najwyżej $`Ch`$ przez (9)–(10), po uzupełnieniu luk dodatnimi wyrazami.

Każdy minor pojedynczej macierzy dwudiagonalnej ma najwyżej jeden niezerowy wyraz, bo różne kolumny muszą zachować porządek wierszy. We wzorze Cauchy’ego–Bineta na minor $`U`$ każdy iloczyn jest ograniczony przez $`\exp(\sum_{a,L}\lambda_a(L))\le e^{Ch^2}`$. Wyborów zbiorów pośrednich jest najwyżej $`2^{(2h+1)h}`$. Ponieważ

```math
 H=U\operatorname{diag}_{a=n,\ldots,n-2h}((-1)^a P_a(M-h))U^{\mathsf T},
```

wszystkie minory $`H`$ są ograniczone w module przez $`e^{Ch^2}`$. Przechodzimy do $`t=0`$ po lewej stronie, gdzie potrzebne są jedynie $`Q^M`$ istniejące przez wejście B.

## Etap 67. Przybliżenie wymierne

### 8. Obcięcie macierzy trójprzekątniowej

*Strona 9 w PDF*

Od tej chwili $`t=0`$. Dla każdego $`q_0\le q\le n`$, z $`q_0`$ dostatecznie dużym, ale stałym, weźmy macierz $`J_q`$ mnożenia przez $`X`$ modulo $`Q_q^{2q}`$ w bazie $`Q_0^{2q},\ldots,Q_{q-1}^{2q}`$. Obrazy wektorów bazowych zapisujemy w kolumnach. Z (5) otrzymujemy na przekątnej $`D_i`$, poniżej niej $`1`$, powyżej niej $`-B_i`$ w kolumnie $`i`$. Z (6)

```math
 \|J_q\|_\infty\le C .
```

Istotnie $`w_{2q}/w\le1`$ dla tych $`q`$, bo $`w_L=4\pi e^{2A_L}/A_L`$ rośnie dla $`A_L>1/2`$. Norma jest maksymalną sumą modułów w wierszu.

Dla wielomianu $`f`$ wprowadźmy

```math
 {\cal T}_q(f)=v_{2q}\,[f(J_q)]_{00}.
```

Jest to wartość $`{\cal L}_{2q}`$ na reszcie z dzielenia $`f`$ przez $`Q_q^{2q}`$. Rzeczywiście $`f(J_q)e_0`$ podaje współczynniki reszty, a funkcjonał zeruje wszystkie elementy bazy poza $`Q_0`$. Dla $`\deg f<2q`$ iloraz ma stopień poniżej $`q`$. Ortogonalność daje więc

```math
 {\cal T}_q(X^k)=v_{2q-k}\quad(0\le k<2q).
```

Dla $`k=2q`$ odejmujemy kwadrat monicznego $`Q_q^{2q}`$. Reszta po tym odejmowaniu ma stopień mniejszy niż $`2q`$, stąd

```math
 v_0-{\cal T}_q(X^{2q})=(-1)^q P_q(2q)=:\varepsilon_q. \tag{11}
```

Dokładność do stopnia $`2q-1`$ i wyraz błędu nie wymagają dodatniej miary. Wystarcza powyższy argument algebraiczny.

Współczynniki dla stopni od $`2q`$ wzwyż oznaczamy $`t_{q,d}={\cal T}_q(X^{2q+d})`$, $`d\ge0`$. Następny krok usuwa z oszacowania duży czynnik $`v_{2q}`$.

### 9. Jednowyrazowy licznik różnicy

*Strona 10 w PDF*

Rozważmy funkcję wymierną

```math
 R_q(z)=v_{2q}[(1-zJ_q)^{-1}]_{00}
       =\frac{N_q(z)}{D_q^*(z)},\qquad D_q^*(z)=\det(1-zJ_q).
```

Jedynka oznacza tu macierz jednostkową. Mamy $`\deg N_q\le q-1`$, $`\deg D_q^*\le q`$, $`D_q^*(0)=1`$. Z §8, jako tożsamość szeregów w zerze,

```math
 R_q(z)=\sum_{k=0}^{2q-1}v_{2q-k}z^k+z^{2q}T_q(z),\qquad
 T_q(z)=\sum_{d\ge0} t_{q,d}z^d.
```

Wspólna skala $`w`$ jest tu konieczna. Po przesunięciu o dwa wyrazy współczynniki z dodatnimi indeksami są identyczne na obu poziomach. Zatem

```math
 R_{q+1}-v_{2q+2}-v_{2q+1}z-z^2R_q=z^{2q+2}(T_{q+1}-T_q).
```

Mnożymy przez $`D_q^*D_{q+1}^*`$. Stopnie trzech składników otrzymanego licznika są ograniczone odpowiednio przez

```math
 q+q,\qquad 1+q+(q+1),\qquad 2+(q-1)+(q+1).
```

Największa z tych liczb to $`2q+2`$. Z drugiej strony licznik znika w zerze do rzędu co najmniej $`2q+2`$. Jego współczynnik przy tej potędze znamy z (11). Dostajemy dokładnie

```math
 \boxed{\quad T_{q+1}-T_q=
 \frac{\varepsilon_q-\varepsilon_{q+1}}{D_q^*D_{q+1}^*}.\quad} \tag{12}
```

To główna korzyść z porównywania jednocześnie dwóch zmian. Zwiększamy liczbę całkowań o dwa, a rozmiar macierzy o jeden. Osobne oszacowanie wyrazów $`R_q`$ przez normę $`J_q`$ kosztowałoby w wykładniku wielkość rzędu $`n`$, zamiast potrzebnego $`n/A`$.

### 10. Wspólna osłona wszystkich współczynników

*Strona 11 w PDF*

Dla $`|z|\le 1/A`$ i dużego $`n`$ każdy czynnik $`1-z\mu`$ odpowiadający wartości własnej $`\mu`$ macierzy $`J_q`$ ma moduł co najmniej $`1-C/A`$. Dlatego, niezależnie od diagonalizowalności,

```math
 |D_q^*(z)|^{-1}\le(1-C/A)^{-q}\le e^{Cq/A}.
```

Z (7) mamy także $`|\varepsilon_q|\le e^{C\nu}`$, gdyż $`L/A_L=\pi e^{2A_L}`$ rośnie. Zaczynamy od $`q_0`$ i sumujemy (12) na tym samym dysku dla wszystkich $`q<n`$.

**Początek sumy.** Wystarczy tu stały rozmiar macierzy. Bezpośrednio

```math
 T_{q_0}(z)=v_{2q_0}
 [J_{q_0}^{2q_0}(1-zJ_{q_0})^{-1}]_{00}.
```

Szereg geometryczny ogranicza normę odwrotności przez 2. Współczynnik $`v_{2q_0}=w^{2q_0}a_{2q_0}(0)`$ rośnie najwyżej wielomianowo w $`n`$. Nie zakładamy niezerowości wyznaczników na małych poziomach poniżej $`2q_0`$.

Otrzymujemy zatem $`\sup_{|z|\le1/A}|T_n(z)|\le e^{C\nu}`$, bo także $`\log n=O(\nu)`$. Z nierówności Cauchy’ego

```math
 \boxed{\qquad |t_{n,d}|\, A^{-d}\le e^{C\nu}\quad (d\ge0).\qquad} \tag{13}
```

W tym oszacowaniu nie ma kosztu zależnego od $`d/\nu`$. W szczególności dowolnie duża ustalona wartość $`h/\nu`$ nie wymusza zmiany stałej.

**Znaczenie skali.** W jednostkach pochodnych osłona (13) ma postać $`|w^d t_{n,d}|\le e^{C\nu}(4\nu)^d`$. W dolnej granicy z (2) po cofnięciu normalizacji pojawiają się czynniki $`i!`$ i $`j!`$. Gdy $`d`$ jest duże względem $`\nu`$, właśnie porównanie tych dwóch szybkości wzrostu pozwala ograniczyć rozmiar obszaru prawidłowych znaków.

## Etap 67. Powrót do pochodnych

### 11. Odejmowanie w tej samej bazie

*Strona 12 w PDF*

Definiujemy drugą macierz, w tych samych indeksach $`0,\ldots,h`$, przez

```math
 H^{(0)}_{ij}={\cal T}_n(X^h Q_{n-i}^{M}Q_{n-j}^{M}).
```

Dla $`i=0`$ lub $`j=0`$ wpis znika modulo $`Q_n^M`$. W pozostałych przypadkach redukujemy $`X^h Q_{n-j}^M`$ modulo $`Q_n^M`$ i stosujemy ortogonalność po pomnożeniu przez $`Q_{n-i}^M`$. Po redukcji iloczyn ma stopień poniżej $`2n`$, więc

```math
 H^{(0)}_{ij}=(-1)^{n-i}P_{n-i}(M)(J_n^h)_{n-i,n-j}.
```

Z (6)–(7) normy $`P_{n-i}(M)`$ są co najwyżej $`e^{Ch}`$, bo cofamy się najwyżej o $`h`$ czynników ograniczonych od dołu. Z §8 mamy $`\|J_n^h\|_\infty\le C^h`$. Stąd każdy wpis $`H^{(0)}`$ ma moduł najwyżej $`e^{Ch}`$.

Wobec §7 wszystkie minory macierzy $`E_*=H-H^{(0)}`$ mają moduł najwyżej $`e^{Ch^2}`$. Istotnie, rozwijamy wyznacznik po kolumnach przez wieloliniowość, a następnie względem wybranych kolumn przez wzór Laplace’a. Powstaje najwyżej $`4^{h+1}`$ iloczynów minorów obu macierzy. Dla drugiej używamy rozwinięcia przez permutacje.

**Dokładne zera.** Niech $`C_{iu}=[X^{n-u}]Q_{n-i}^M`$ dla $`0\le i,u\le h`$. Ta macierz jest górnotrójkątna z jedynkami na przekątnej. Mamy

```math
 E_*=C R C^{\mathsf T},\qquad
 R_{uv}=\begin{cases}
 v_{u+v-h}-t_{n,h-u-v},&u+v\le h,\\
 0,&u+v>h .
 \end{cases} \tag{14}
```

Dla jednomianów stopień w $`{\cal T}_n`$ wynosi $`M+h-u-v`$. Poniżej $`M`$ mamy dokładną zgodność z §8, co usuwa również wszystkie indeksy $`u>h`$ lub $`v>h`$. W szczególności $`(E_*)_{ij}=0`$ dla $`i+j>h`$.

### 12. Zmiana skali i odwrócenie bazy

*Strona 13 w PDF*

Niech $`B=\operatorname{diag}(1,A,\ldots,A^h)`$, a dla macierzy $`Y`$ piszmy $`\widehat Y=A^{-h}BYB`$. Każdy minor rozmiaru $`k`$ macierzy $`E_*`$ zostaje pomnożony przez

```math
 A^{\sum_{i\in I} i+\sum_{j\in J}j-kh}.
```

Jeżeli minor jest niezerowy, przynajmniej jedna permutacja ma iloczyn niezerowy. Dla każdej dobranej pary $`i+j\le h`$ przez §11. Wykładnik jest więc niedodatni. Wszystkie minory $`\widehat E_*`$ zachowują górne ograniczenie $`e^{Ch^2}`$.

**Koszt powrotu do jednomianów.** Z (14)

```math
 \widehat R=(BC^{-1}B^{-1})\,\widehat E_*\,(BC^{-1}B^{-1})^{\mathsf T}.
```

Wpis $`(C^{-1})_{ij}`$, $`i\le j`$, jest współczynnikiem przy $`Q_{n-j}^M`$ w rozwinięciu $`X^{n-i}`$. Odrzucenie niższych stopni w macierzy $`C`$ nie zmienia tych wpisów dzięki trójkątności.

Stosujemy $`n-i`$ razy (5), począwszy od $`1`$. Względem ruchu o jeden stopień w górę każdy postój traci jeden stopień, a każdy ruch w dół traci dwa. Koszt w module to odpowiednio $`1,|D_l|,|B_l|`$ dla ruchu w górę, postoju i ruchu w dół. Po obciążeniu utraty stopnia czynnikiem $`A^{-1}`$ i użyciu (6) otrzymujemy

```math
 \sum_{j=i}^h |(C^{-1})_{ij}|\,A^{i-j}
 \le(1+C'/A+C'/A^2)^{n-i}\le e^{C''\nu}.
```

W trakcie mnożenia nie wychodzimy poza stopień $`n`$. Dwukrotny wzór Cauchy’ego–Bineta daje więc dla minorów $`\widehat R`$ granicę $`e^{Ch^2}`$, gdyż $`\nu\le h`$. Dodajemy do $`\widehat R`$ tablicę $`t_{n,h-i-j}/A^{h-i-j}`$ dla $`i+j\le h`$, z zerami poza tym zakresem. Przez (13) i ten sam argument Laplace’a co w §11 dostajemy (4).

## Etap 67. Wniosek

### 13. Porównanie z dolną granicą minora

*Strona 14 w PDF*

Przyjmijmy $`p=h/2`$ i wybierzmy $`E,s`$ z (2). W (4) bierzemy $`I=J=\{p-u:u\in E\}`$. Po równoczesnym odwróceniu porządku wierszy i kolumn dostajemy

```math
 e^{Ch^2}\ \ge\
 \left|\det\left[\frac{a_{-u-v}}{(4\nu)^{u+v}}\right]_{u,v\in E}\right|
 \ \ge\ e^{-C_0s^2}\prod_{u\in E}
 \left(\frac{u!}{(4\rho\nu)^u}\right)^2 . \tag{15}
```

Znaki w definicji $`a_{-d}`$ są identyczne po obu stronach.

Dla $`0\le u<p`$ z $`u!\ge(u/e)^u`$ i $`u\log(u/h)\ge-h/e`$, z umową $`0\log0=0`$, wynika

```math
 \log\frac{u!}{(4\rho\nu)^u}\ge u\log(h/\nu)-C h.
```

Mamy $`s\ge\eta h/2`$, więc z samej różności nieujemnych indeksów

```math
 \sum_{u\in E}u\ge s(s-1)/2\ge c h^2
```

dla dużego $`h`$. Ponieważ $`h\ge\nu`$, po zlogarytmowaniu (15) otrzymujemy

```math
 C h^2\ge 2c h^2\log(h/\nu)-C' h^2 .
```

Dowiedliśmy, że każde $`h`$ spełniające (3) ma $`h/\nu\le K_0`$ dla pewnej stałej niezależnej od $`n,h`$.

**Zakończenie.** Wybieramy najmniejsze parzyste $`h>(K_0+1)\nu`$. Dla dostatecznie dużego $`n`$ mamy $`h\le n/16`$. Zatem $`m_{\rm Sra}(n+2)>2n-6h`$. Po podstawieniu $`r=n+2`$ dostajemy

```math
 \Delta(r)<4+6h=O(r/\log r),
```

gdyż $`\nu=2n/A_{2n}\sim4n/\log n`$. To daje (1). Wyboru $`h`$ dokonaliśmy dopiero po uzyskaniu stałej $`K_0`$.

### 14. Gdzie musi załamać się znak

*Strona 15 w PDF*

Z tego samego dowodu wynika wniosek lokalny. Dla każdego dostatecznie dużego $`r=n+2`$ istnieją liczby całkowite $`L,j`$ i $`\delta_r>0`$ takie, że

```math
 \begin{gathered}
 2r-Cr/\log r\le L\le 2r-2,\qquad 1\le j\le r,\\
 \boxed{\quad F_j(L;t)<0\quad\text{dla każdego }0<t<\delta_r.\quad}
 \end{gathered}
```

Jeżeli korzystamy także z (1) w części III etapu 65 dla nieparzystych poziomów, to $`j\ge\lfloor L/2\rfloor+2`$, a więc $`j\ge r-C' r/\log r`$.

**Dowód.** Weźmy $`h`$ wybrane na końcu §13. Wykorzystanie warunku dotyczącego $`m_{\rm Sra}`$ w (3) kończy się w §5 na zapewnieniu ścisłych znaków dla ciągu $`t\downarrow0`$ i skończonej listy

```math
 M-6h\le L\le M+2,\qquad 1\le j\le n+2 .
```

Gdyby dla takiej listy istniał ciąg z samymi dodatnimi wartościami, bezpośrednio powtórzylibyśmy §§6–13 i doszli do sprzeczności. Każda z funkcji na liście jest rzeczywiście analityczna w zerze i nie znika tożsamościowo. Ma więc ustalony ścisły znak na dostatecznie krótkim otwartym przedziale na prawo od zera. Po wzięciu wspólnego przedziału co najmniej jedna z nich jest ujemna na nim całym. Dodatkowe ograniczenie na $`j`$ wynika z dodatniości do połowy poziomu wraz z jednym dodatkowym rzędem.

**Interpretacja.** Dla takiego $`L`$ istnieją również uporządkowane węzły dowolnie bliskie zera, na których odpowiedni minor ma zły znak. Wystarczy wybrać małe dodatnie $`t`$ i użyć ciągłości ilorazu przez oba czynniki Vandermonde’a przy zlewaniu węzłów do $`t/2`$. Sam $`F_j(L;0)`$ może być równy zeru. Argument nie wskazuje jednej konkretnej pary $`L,j`$ ani długości przedziału.

## Etap 67. Przybliżanie jądra

### 15. Od całek do funkcji całkowitych

*Strona 16 w PDF*

W §§15–17 badamy odwrotny kierunek. Niezależnie od (1), dla odpowiednio dużych $`q`$ używamy §§8–9 ze skalą $`w=1`$, również w symbolach $`J_q,D_q^*,t_{q,d}`$. Piszemy $`L=2q`$, $`\nu_q=L/A_L`$. Funkcja całkowita

```math
 S_q(t)=a_{2q}(0)[J_q^{2q}\exp(-tJ_q)]_{00}
       =\sum_{d\ge0} t_{q,d}\frac{(-t)^d}{d!}
```

jest wyznaczona przez $`a_1(0),\ldots,a_{2q}(0)`$. Dla każdego zwartego $`K`$ w obszarze

```math
 {\cal D}_*=\{t\in\mathbb C:|\Im\sqrt t|<1/(2\sqrt2)\}
```

i każdego $`0<c<1-2\sqrt2\max_{t\in K}|\Im\sqrt t|`$ pokażemy

```math
 \boxed{\quad \sup_{t\in K}|S(t)-S_q(t)|\le e^{-c\nu_q}
       \quad\text{dla dostatecznie dużego }q.\quad} \tag{16}
```

Potrzebujemy tu mocniejszej wersji wejścia B z części III §16 etapu 65, w tym asymptotyki po dowolnej ustalonej liczbie pochodnych. Nie wykorzystujemy (2) ani założenia (3).

**Dokładniejszy błąd centralny.** We wzorze (6) dla $`B_i`$ z §4 i części III mamy zamiast $`1+O(A_L^{-1})`$ czynnik

```math
 1+\frac{b(i/L)-1}{A_L}+O(A_L^{-2}),\qquad
 b(x)=x/(1-x)-2\log(1-x).
```

Istotnie $`W_x(0)=-A_L-1/2`$ i stosujemy (8) z części III. W §4 przed oszacowaniem przez duże O mamy $`\log(w_L^L a_L)=L-\nu_q+O(\log L)`$. Ponieważ $`\int_0^{1/2}(b(x)-1)\,dx=0`$, w sumie logarytmów pierwsza poprawka znika z dokładnością $`O(1/A_L)`$ przez sumę Riemanna. Wobec tego

```math
 \log|\varepsilon_q|=-\nu_q+O(\nu_q/A_L). \tag{17}
```

### 16. Granica każdego ustalonego współczynnika

*Strona 17 w PDF*

Wykażemy $`t_{q,d}\to a_{-d}(0)`$ dla każdego ustalonego $`d`$. W tym celu zaznaczamy argument bazowy $`s`$ funkcjonału przez $`{\cal L}_L^s`$. Niech $`Q_i(s)`$ oznacza odpowiedni wielomian, a $`Q=Q_q(0)`$. Przy $`w=1`$ w otoczeniu zera

```math
 \partial_s Q_i(s)=-B_i(s)Q_{i-1}(s),\qquad
 \partial_s P_i(s)=-D_i(s)P_i(s).
```

Pierwszą równość dla $`i\ge1`$ daje zróżniczkowanie ortogonalności. Testy stopni do $`i-2`$ znikają, a test przez $`Q_{i-1}`$ daje iloraz norm ze znakiem minus. Dla $`i=0`$ pochodna jest zerowa.

Każda ustalona pochodna $`B_i,D_i`$ w zerze dla $`i\le q`$ rośnie najwyżej wielomianowo w $`L`$. Istotnie we wzorach §4 czynniki $`W_x^{-1},Z_i^{-1}`$ i potrzebne pochodne w $`x`$ są ograniczone przez potęgi $`L`$, przez część III §§3–4 i 16. Logarytm pierwszej całki po odjęciu stałej ma tę samą własność. We wzorze dla $`D_q`$ sumujemy najwyżej $`q`$ pochodnych logarytmów $`B_i`$.

Rozwijamy $`Q=\sum_{i=0}^q c_i(s)Q_i(s)`$. Mamy $`c_i(0)=\mathbf{1}_{i=q}`$, $`c_q=1`$, $`c_i'=B_{i+1}c_{i+1}`$ dla $`i<q`$. Wobec tego w pochodnej ustalonego rzędu $`l`$ w zerze sumy

```math
 {\cal L}_L^s(Q^2)=\sum_{i=0}^q(-1)^i P_i(s)c_i(s)^2
```

występują tylko $`i\ge q-l`$. Dla tych indeksów $`P_i(0)\le L^{C_l}|\varepsilon_q|`$ przez (6). Stąd $`|{\cal L}_L^0(X^l Q^2)|\le L^{C_l}|\varepsilon_q|`$.

Dzielimy $`X^{2q+d}`$ przez $`Q^2`$. Współczynniki ilorazu są wielomianowo ograniczone dla ustalonego $`d`$, bo używamy tylko pierwszych $`d+1`$ współczynników od góry $`Q=\det(X-J_q)`$, a $`\|J_q\|_\infty=O(w_L^2)`$. Reszta jest dokładna przez §8. Błąd jest więc co najwyżej $`L^{C_d}|\varepsilon_q|\to0`$ przez (17).

### 17. Kontur i kontrola wielu pochodnych

*Strona 18 w PDF*

Z (12) przez wybranie wyrazu stałego otrzymujemy na okręgu $`|z|=a/\nu_q`$, ze stałym $`a>0`$,

```math
 S_{q+1}(t)-S_q(t)=\frac{\varepsilon_q-\varepsilon_{q+1}}{2\pi\mathrm{i}}
 \oint\frac{\exp(-t/z)}{D_q^*(z)D_{q+1}^*(z)}\frac{dz}{z}.
```

W skali $`w=1`$ z (6) mamy $`\operatorname{tr}J_q=\nu_q^2(1+O(1/A_L))`$, bo $`\sum_{i<q}(1-2i/L)=L/4+O(1)`$. Niech $`G=\operatorname{diag}(w_L^{-i})_{i<q}`$. Z (5)–(6) widać, że $`G^{-1}J_qG`$ ma pod przekątną $`w_L`$, nad nią $`-B_i/w_L`$. Zatem każda wartość własna $`\mu`$ spełnia $`|z\mu|=O_a(1/A_L)`$. Logarytm odwrotności iloczynu wyznaczników wynosi

```math
 2\nu_q^2 z+O_a(\nu_q/A_L).
```

Istotnie wyrazy od drugiego w sumie logarytmów kosztują $`O_a(L/A_L^2)`$, a $`\nu_{q+1}/\nu_q=1+O(1/q)`$. Maksymalna część rzeczywista wykładnika głównego na okręgu to

```math
 \nu_q |2a-\overline t/a|,\quad
 \inf_{a>0}|2a-\overline t/a|=2\sqrt2\,|\Im\sqrt t|.
```

Dla $`t\ne0`$ wystarcza $`a^2=|t|/2`$, w zerze bierzemy małe $`a>0`$. Przez ciągłość i zwartość wystarczy skończenie wiele promieni ze ścisłym zapasem dla danego $`c`$. Z (17) różnice są ograniczone przez $`e^{-c'\nu_q}`$ dla pewnego $`c'>c`$. Ogon od $`q`$ kosztuje najwyżej $`e^{-c\nu_q}`$ dla dużych $`q`$, gdyż $`\sum_j e^{-(c'-c)\nu_j}<\infty`$.

Granica holomorficzna ma przez §16 wszystkie pochodne $`S`$ w zerze. Obszar $`{\cal D}_*`$ jest spójny i leży w $`|\Im\sqrt t|<\pi/8`$, więc twierdzenie o identyczności daje (16). Na $`|t|\le1/16`$ wolno wybrać $`c=1/4`$. Stąd dla każdego $`0\le d\le\nu_q/32`$ jednocześnie

```math
 \frac{|S^{(d)}(0)-S_q^{(d)}(0)|}{d!}
 \le16^d e^{-\nu_q/4}\le e^{-0{,}16\nu_q}.
```

To błąd bezwzględny współczynników. Do znaku wyznacznika potrzebna jest jeszcze kontrola błędu względem jego własnej skali.

## Etap 67. Kontrola

### 18. Kontrola na pełnym jądrze Sry

*Strona 19 w PDF*

Program kernel67.py wyznacza przedziały dla błędów $`e_{q,d}=|S^{(d)}(0)-S_q^{(d)}(0)|/d!`$. Wybrane górne granice zaokrąglone na zewnątrz są następujące

```math
 \begin{array}{c|ccc}
 q &e_{q,0}&e_{q,1}&\max_{0\le d\le8} e_{q,d}\\ \hline
 8&5{,}64\cdot10^{-8}&6{,}64\cdot10^{-5}&3{,}71\cdot10^8\\
 16&2{,}30\cdot10^{-13}&6{,}60\cdot10^{-10}&1{,}13\cdot10^6\\
 24&3{,}18\cdot10^{-18}&1{,}59\cdot10^{-14}&1053\\
 32&9{,}04\cdot10^{-23}&6{,}72\cdot10^{-19}&0{,}673
 \end{array}
```

Dla $`q=32`$ maksimum jest również większe od $`0{,}672`$. Dokładność w samym zerze nie wystarcza do oceny wyższych współczynników.

**Całki.** Dla $`1\le l\le64`$ liczymy $`2\int_0^\infty u^{2l-1}\Phi(u)\,du`$ i dzielimy przez $`(l-1)!`$. Na $`[0,2]`$ bierzemy 32 równe odcinki i pierwsze 24 składniki. Na dyskach o promieniu $`1/4`$ wokół środków odcinków mamy $`\Re x_k\ge |x_k|/2`$, $`|e^u|\le e^3`$. Ponieważ $`(2y^2+3y)e^{-y/2}\le100`$ dla $`y\ge0`$, suma ma moduł poniżej $`10^5`$. Po stopniu 383 błąd Taylora na odcinku jest co najwyżej $`10^5\cdot8^{-384}\cdot8/7`$.

Na osi dla dużego $`x\ge100`$ mamy $`(2x^2+3x)e^{-x}\le e^{-x/2}`$. Suma pominięta na $`[0,2]`$ jest mniejsza niż $`2e^2 e^{-\pi25^2/2}<e^{-950}`$. Dla $`u\ge2`$ pełna funkcja jest ograniczona przez $`2e^{u-\pi e^{4u}/2}`$. Stosując $`u^{127}\le e^{127u}`$ i $`\pi e^{4u}/2\ge4000+16000(u-2)`$, dostajemy błąd ogona całki poniżej $`e^{-3000}`$. Łączny błąd obcięć przed podzieleniem jest mniejszy niż $`10^{-295}`$.

**Współczynniki.** Na $`|u|\le1/16`$ mamy $`\Re x_k\ge2k^2,\ |x_k|\le5k^2`$. Dla $`k\ge25`$ składnik ma moduł najwyżej $`e^{-k^2}`$. Ogon dla stopni do 16 kosztuje więc najwyżej $`2e^{-625}16^{16}<10^{-240}`$. Po stronie $`S_q`$ stosujemy rekurencję modulo $`Q_q^{2q}`$. Wszystkie operacje numeryczne wykonano w arytmetyce przedziałowej Arb.

### 19. Zakres weryfikacji i otwarty kierunek

*Strona 20 w PDF*

**Zależności.** W repozytorium nuttall-r5-lean-proof punktem odniesienia jest katalog papers/sra-linear-bound w wersji Git 3711364. Plik README w katalogu tego suplementu prowadzi do konkretnych źródeł.

**A.** Wystarcza minor z lukami z etapu 35, twierdzenie 1, część druga. Szczególnej weryfikacji wymagają oszacowania operatorowe dla szeregu theta i przeniesienie na skończoną macierz pochodnych. W §13 można użyć dowolnego zbioru dającego (2).

**B.** Wystarcza część III etapu 65 dla punktu zerowego, w tym kontrola zmian całki i pierwszych pochodnych. W §§3–4 spisano potrzebne konsekwencje. Nie potrzeba oszacowań na całej dodatniej półosi. W §§5–7 potrzebne są jedynie znaki wynikające z założenia (3) oraz ciągłość przy ustalonym $`n`$.

**Testy skończone.** Skrypt check67.py używa dokładnych ułamków. Bada pięć układów. W dwóch z nich łączy dwa ciągi. Sprawdza 54 kroki porównania funkcji wymiernych, obie tożsamości zmiany poziomu, sumy wag i rozkład prawdopodobieństwa, macierze z §§7 i 11 oraz skalowanie 1513 minorów, w tym 744 niezerowych. Małe rozmiary służą wyłącznie kontroli algebry. Dane programu check67.py są syntetyczne. Osobną kontrolę na właściwym jądrze opisuje §18. Testy nie potwierdzają założeń A i B ani stałych asymptotycznych. Tekst nie przeszedł niezależnej recenzji ani formalizacji w Lean.

**Co dalej.** Aby uzyskać dokładny rząd deficytu $`r/\log r`$, potrzeba jeszcze dodatniej stałej $`c`$, dla której przy $`m=2r-\lfloor cr/\log r\rfloor`$ zachodzą wymagane znaki na całej półosi. Tutaj wyprowadziliśmy konieczny warunek z założenia o znakach. Małość minorów w (4) sama w sobie nie wymusza ich znaków. W szczególności nie wolno odwracać implikacji z §7.
