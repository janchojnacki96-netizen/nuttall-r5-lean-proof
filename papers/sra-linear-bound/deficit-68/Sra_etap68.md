# Rząd deficytu Sry

[Wersja ze składem matematycznym (PDF)](Sra_etap68.pdf) · [Źródło (TeX)](Sra_etap68.tex) · [Kod i instrukcja](README.md)

**Etap 68**  ·  15 grudnia 2026  ·  Projekt dowodu do niezależnego audytu

Niech $`\Delta(r)=2r-m_{\rm Sra}(r)`$ oznacza liczbę całkowań zaoszczędzonych względem $`2r`$. Na końcu etapu 67 rozważaliśmy możliwość, że jest ona rzędu $`r/\log r`$. Poniższy argument prowadzi do mniejszej skali.

**Twierdzenie warunkowe.** Przy oszacowaniach z §3 dla rzędów do połowy liczby całkowań istnieje stała $`C>0`$ taka, że dla wszystkich dostatecznie dużych całkowitych $`r`$

```math
 \boxed{\quad m_{\rm Sra}(r)\ \ge\
  2r-C\,\frac{r}{\log r\,\log\log r}.\quad} \tag{1}
```

Po dołączeniu odrębnego oszacowania z etapu 65, a dla podanej stałej również wzmocnienia z etapu 66, otrzymujemy dla dużych $`r`$

```math
 0{,}44\le
 \frac{\Delta(r)\log r\,\log\log r}{r}\le C .
```

W szczególności przy tych wynikach $`\Delta(r)\log r/r\to0`$. Nie wyznaczamy optymalnej stałej ani granicy wyrażenia w środkowej części nierówności.

**Dlaczego dodatkowy logarytm wraca.** Z dostatecznie wielu prawidłowych znaków na krótkim odcinku rzeczywistym wyprowadzamy oszacowanie wysokiej pochodnej jednej funkcji. Wzór Taylora pozwalałby wtedy odtworzyć jądro z całek z bardzo małym błędem. Gdyby liczba zaoszczędzonych całkowań była zbyt duża, wszystkie współczynniki w pewnym długim przedziale stopni musiałyby być małe. Transformacja theta wyklucza taką lukę.

**Zakres.** W §§3–4 podajemy dokładnie, czego używamy z części III etapu 65. Od etapu 67 przejmujemy pomysł przybliżeń wymiernych i ponownie wyprowadzamy potrzebne tożsamości. Argument dla (1) nie korzysta z twierdzenia o dużych minorach z etapu 35, z etapu 66 ani z hipotezy Riemanna. Kontrole skończone opisano na końcu.

## Etap 68. Jądro i lokalny warunek

### 1. Definicje i znaki konieczne

*Strona 2 w PDF*

Ustalamy

```math
 \begin{aligned}
 x_k&=\pi k^2e^{4u},\qquad
 \Phi(u)=e^u\sum_{k\ge1}x_k(2x_k-3)e^{-x_k},\\
 S(t)&=\Phi(\sqrt t),\qquad If(t)=\int_t^\infty f(y)\,dy,\\
 a_l(t)&=I^lS(t)\quad(l\ge0),\qquad
 a_{-d}(t)=(-1)^dS^{(d)}(t)\quad(d>0).
 \end{aligned}
```

Liczba $`m_{\rm Sra}(r)`$ jest najmniejszą całkowitą liczbą $`m\ge0`$, dla której przy $`1\le j\le r`$ i dowolnych dwóch ściśle rosnących ciągach nieujemnych węzłów mamy

```math
 (-1)^{j(j-1)/2}\det[a_m(x_i+y_k)]_{i,k=1}^j\ge0 .
```

W razie braku takiej liczby przyjmujemy $`+\infty`$. Znak zachowuje się po kolejnym całkowaniu. Od każdego wiersza poza ostatnim odejmujemy kolejny, otrzymując całki po uporządkowanych przedziałach i po ostatniej półprostej. Stosujemy wieloliniowość.

Oznaczmy $`F_0=1`$ oraz

```math
 F_j(L;t)=(-1)^{j(j-1)/2}
 \det[a_{L-i-k}(t)]_{0\le i,k<j}.
```

Zlewając obie grupy węzłów do $`t/2`$ i dzieląc przez dodatnie czynniki Vandermonde’a, otrzymujemy $`F_j(L;t)\ge0`$ dla $`j\le r,\ L\ge m,\ t\ge0`$. Czynniki od silni są dodatnie, a znaki od różniczkowania w wierszach i kolumnach znoszą się.

**Regularność.** Wzór Poissona dla Gaussa daje $`\Theta(Y)=Y^{-1/2}\Theta(1/Y)`$, gdzie $`\Theta(Y)=\sum_{k\in\mathbb Z} e^{-\pi k^2Y}`$ dla $`\Re Y>0`$. Zatem $`f(u)=e^u\Theta(e^{4u})`$ jest parzysta w pasie $`|\Im u|<\pi/8`$, a $`f''-f=16\Phi`$. W szczególności $`S`$ jest holomorficzna w dysku $`|t|<\rho=(\pi/8)^2`$.

### 2. Ile znaków trzeba wykluczyć

*Strona 3 w PDF*

Ustalamy $`r=n+1,\ M=2n`$. Dla dodatniego $`L`$ piszemy

```math
 \pi A_L e^{2A_L}=L,\quad w_L=4L/A_L^2,\quad
 A=A_M,\quad \nu=M/A,\quad w=w_M=4\nu/A .
```

Mamy $`2A\sim\log M`$, $`\log A\sim\log\log M`$. Wszystkie logarytmy są naturalne. Niech $`a=\rho/16`$. Wystarczy następująca lokalna implikacja dla całkowitych $`1\le h\le\nu`$

```math
 \begin{gathered}
 F_j(L;t)\ge0\qquad
 (M-2h\le L\le M,\ 1\le j\le n+1,\ 0\le t\le a)\\
 \Longrightarrow\quad h\log A\le C\nu . \tag{2}
 \end{gathered}
```

Po jej ustaleniu wybierzemy $`h=\lceil(C+1)\nu/\log A\rceil`$. Wtedy na jednym z wymienionych poziomów musi być zły znak, co przez §1 da (1).

**Możliwe zera.** Przy ustalonych $`n,h`$ pracujemy poza zerami skończonej listy w (2). Żaden wyznacznik nie znika tożsamościowo. Jest on z dokładnością do znaku wrońskianem $`a_L`$ i kolejnych pochodnych. Dla analitycznych funkcji niezależnych liniowo eliminacja daje różne najniższe stopnie Taylora, a ich wrońskian ma niezerowy wyraz początkowy przez wzór Vandermonde’a.

Zależność liniowa oznaczałaby równanie liniowe o stałych współczynnikach. Wektor funkcji i kolejnych pochodnych do rzędu niższego od rzędu równania można byłoby odtworzyć w zerze z jego wartości w $`t`$ kosztem $`e^{Ct}`$. Jest to niemożliwe, gdyż przez szereg theta wszystkie te funkcje zanikają szybciej od każdej eksponenty na dodatniej półosi, a $`a_L(0)>0`$. Zatem punkty ze ścisłymi znakami są gęste. Do wszystkich punktów wrócimy przez ciągłość samej pochodnej w §8.

## Etap 68. Połowa poziomu

### 3. Dokładne założenia analityczne

*Strona 4 w PDF*

Przy wspólnym $`w`$ kładziemy $`v_l=w^l a_l`$, $`{\cal L}_L^t(X^i)=v_{L-i}(t)`$. Niech $`Q_j^{L,t}`$ będzie monicznym wielomianem stopnia $`j`$ ortogonalnym względem $`{\cal L}_L^t`$ do potęg niższych stopni. Istnieje i jest jedyny przy $`F_j(L;t)\ne0`$. Pomijamy niezmienne argumenty. Z ilorazu wyznaczników

```math
 {\cal L}_L^t(Q_j^2)=(-1)^jP_j(L;t),\qquad
 P_j=w^{L-2j}F_{j+1}/F_j .
```

W szczególności $`Q_0=1`$. Ortogonalność daje

```math
 XQ_i=Q_{i+1}+D_i Q_i-B_i Q_{i-1},\qquad
 B_i=P_i/P_{i-1},\quad B_0=0. \tag{3}
```

Pomijamy ostatni wyraz dla $`i=0`$. Dla ustalonego wielomianu $`p`$ zachodzi $`\partial_t{\cal L}_L^t(p)=-w{\cal L}_L^t(Xp)`$. Różniczkując normę dostajemy $`D_i=-w^{-1}\partial_t\log P_i`$, bo pochodna $`Q_i`$ ma niższy stopień.

**Założenie H.** Dla wszystkich dużych całkowitych $`L`$, $`q=\lfloor L/2\rfloor`$ oraz $`0\le t\le a`$ przyjmujemy $`F_j(L;t)>0`$ dla $`j\le q+1`$ oraz jednostajnie

```math
 \begin{aligned}
 B_i&=(w_L/w)^2(i/L)(1-i/L)(1+O(1/A_L)), &&1\le i\le q,\\
 D_i&=(w_L/w)(1-2i/L+O(1/A_L)), &&0\le i<q,\\
 \log(w_L^L a_L(0))&=L+O(L/A_L). &&
 \end{aligned} \tag{4}
```

Błąd w pierwszej linii jest względny. Wartość $`w`$ można zmieniać zgodnie z prawami skalowania w (4). Stałe w dalszych oszacowaniach są niezależne od $`n,h,t`$. Dla (1) wystarczy H. Na następnej stronie podajemy jej związek z pracą bazową.

### 4. Jak wyprowadzić H z etapu 65

*Strona 5 w PDF*

W części III etapu 65 wstawiamy $`m=L`$, a jej parametry siodła oznaczamy tu $`\ell,\alpha_*,k`$, gdzie

```math
 \alpha_*=(\ell^2-16t)/(2\ell),\qquad
 \pi e^\ell\alpha_*=L,\qquad k=8/\ell .
```

Dla ograniczonego $`t\ge0`$ mamy $`\ell=2A_L+O(1/A_L)`$ i $`\alpha_*=A_L+O(1/A_L)`$. Wynika to z monotoniczności oraz porównania logarytmu drugiego równania przy $`\ell=2A_L`$. W szczególności $`Lk/\alpha_*=w_L(1+O(1/A_L))`$. Warunek na duże $`z`$ w III §1 jest jednostajnie spełniony.

Współrzędną przesunięcia z III (3) oznaczmy $`W`$. W punkcie bazowym $`W_x=-\alpha_*+O(1)`$, $`W_{xx}/W_x=1+O(1/\alpha_*)`$. Z III (6), (8) oraz III §16

```math
 \begin{aligned}
 B_i&=w^{-2}iL k^2 W_x^{-2}Z_i,\\
 Z_i&=(1-i/L)(1+O(1/\alpha_*)),\qquad
 \partial_x\log Z_i=O(1/\alpha_*).
 \end{aligned}
```

Daje to pierwszą linię (4). Przy stałej skali punktu bazowego stosujemy $`\partial_t=k W_x^{-1}\partial_x`$, zatem $`w^{-1}\partial_t\log B_i=(w_L/(wL))(2+O(1/A_L))`$. W III (5) pochodna fazy względem $`W`$ wynosi $`-1/\alpha_*`$. Z kontrolą zmian w III §§14–16 mamy $`D_0=(w_L/w)(1+O(1/A_L))`$. Sumowanie po $`i`$ daje drugą linię (4).

W zerze logarytm $`w_L^L a_L`$ jest sumą

```math
 L\log(L/A_L)-\log((L-1)!)+L\log A_L-L/A_L+O(\log L)
```

przez III §§2–3 i 14–16. Pierwsze dwa wyrazy pochodzą ze skali całki, następne dwa z wartości fazy. Wzór Stirlinga daje ostatnią linię (4). Powyższe przejście wymaga poprawności wymienionych oszacowań zespolonych z III, łącznie z kontrolą pierwszej pochodnej.

### 5. Porównanie w jednym punkcie ujemnym

*Strona 6 w PDF*

Dla $`M-2h\le L\le M`$ mamy $`w_L/w=1+O(1/A)`$, gdyż $`h\le M/A`$ oraz $`A_L'=1/(L(2+1/A_L))`$. Niech $`q=\lfloor L/2\rfloor`$. Z H wynika

```math
 P_i(L;t)\le \exp(C(\nu+n-i)),\qquad 0\le i\le q . \tag{5}
```

Istotnie w $`t=0`$ używamy $`P_q=P_0\prod_{i=1}^q B_i`$. Logarytm iloczynu $`i(L-i)/L^2`$ to $`-L+O(\log L)`$ przez wzór Stirlinga dla $`q!(L-1)!/((L-q-1)!L^{2q})`$. Stąd $`|\log P_q|\le C\nu`$. Cofanie do $`i\ge L/4`$ kosztuje najwyżej stałą na krok. Dla niższych $`i`$ wystarcza $`P_0\le e^{CL}`$ i $`B_i\le C`$. W całym przedziale $`P_0(t)\le P_0(0)`$, więc ten sam rachunek z (4) daje (5) również dla $`t>0`$.

Zdefiniujmy $`R_i(L;t)=(-1)^iQ_i^{L,t}(-1)`$. Z (3)

```math
 R_0=1,\quad R_1=1+D_0,\quad
 R_{i+1}=(1+D_i)R_i+B_iR_{i-1}.
```

Dla $`0\le i\le q`$ mamy $`R_i>0`$. Wprowadzamy jeden ciąg porównawczy $`R_i^*`$ na poziomie $`M`$, podstawiając $`D_i^*=1-2i/M,\ B_i^*=(i/M)(1-i/M)`$. Każdy dodatni współczynnik $`1+D_i,B_i`$ różni się od odpowiedniego modelowego względnie o $`O(1/A)`$. Przez indukcję

```math
 e^{-C\nu} R_i^*\le R_i(L;t)\le e^{C\nu} R_i^* . \tag{6}
```

Istotnie każdy krok kosztuje najwyżej czynnik $`e^{C/A}`$. Ponadto $`1\le R_{i+1}^*/R_i^*\le3`$, co wynika od razu z modelowej rekurencji. W ten sposób porównujemy całe wielomiany w jednym punkcie bez osobnej oceny ich dużych współczynników.

## Etap 68. Korzystanie ze znaków

### 6. Przejście poza połowę poziomu

*Strona 7 w PDF*

Przyjmijmy teraz warunek o znakach z (2) i wybierzmy punkt $`t`$ ze ścisłymi znakami, jak w §2. Z $`{\cal L}_L(Xp)={\cal L}_{L-1}(p)`$ mamy dla $`j\ge1`$

```math
 \begin{aligned}
 Q_j^L&=XQ_{j-1}^{L-1}-y_j(L)Q_{j-1}^L,
 &y_j(L)&=\frac{P_{j-1}(L-1)}{P_{j-1}(L)},\\
 Q_j^L&=Q_j^{L-1}-\lambda_j(L)Q_{j-1}^{L-1},
 &\lambda_j(L)&=\frac{P_j(L)}{P_{j-1}(L-1)}.
 \end{aligned} \tag{7}
```

Różnice wielomianów monicznych są ortogonalne do stopni poniżej $`j-1`$ odpowiednio na poziomie $`L`$ i $`L-1`$. Test przez $`X^{j-1}`$ wyznacza współczynniki. Oba ilorazy są dodatnie.

Dla $`0\le j\le n`$, $`M-2h\le L\le M`$ i $`L-j\ge n-h`$ zachodzi $`R_j(L)>0`$. Gdy $`2j>L`$, stosujemy

```math
 R_j(L)=R_{j-1}(L-1)+y_j(L)R_{j-1}(L).
```

Oba składniki odwołują się do mniejszej wartości $`2j-L`$ i pozostają w podanym zakresie. Dochodzimy do §5. Druga tożsamość w (7) daje w tej samej dziedzinie $`R_j(L)\le R_j(M)`$ przez podnoszenie poziomu. Ponadto dla $`2j>L`$

```math
 \frac{P_j(L)}{R_j(L)}
 \le\frac{P_{j-1}(L-1)}{R_{j-1}(L-1)},
```

bo $`R_j(L)\ge\lambda_j(L)R_{j-1}(L-1)`$. Jeśli $`b=L-j<j`$, po $`j-b`$ krokach otrzymujemy

```math
 R_j(L)\ge R_b(2b),\qquad
 P_j(L)\le P_b(2b)\frac{R_j(M)}{R_b(2b)}. \tag{8}
```

Najniższy potrzebny poziom $`2b`$ jest co najmniej $`M-2h`$. Nie zakładamy jednostajnego oddzielenia od zera żadnego nieznanego wyznacznika.

### 7. Koszt zmiany poziomu i punktu

*Strona 8 w PDF*

Dla $`L=M-d,\ 0\le d\le h,\ 0\le j\le n`$ mamy $`b=L-j\ge n-h`$. Z (5)–(8) otrzymujemy

```math
 R_j(L;t)\ge e^{-C\nu} R_j^*,\qquad
 P_j(L;t)\le e^{C(\nu+n-j)}. \tag{9}
```

Dla $`2j>L`$ używamy tu $`j-b\le h`$, $`n-b\le h`$ i $`R_j^*/R_b^*\le3^h`$. Dla pozostałych $`j`$ stosujemy wprost §5.

**Zmiana poziomu.** Rozwijamy $`Q_i^{M,t}=\sum_j U_{ij}Q_j^{L,t}`$ za pomocą drugiej linii (7). Możliwe są tylko $`\max(0,i-d)\le j\le i`$. Każda droga do $`j`$ ma dokładnie $`i-j`$ czynników ujemnych. Przy stopniu zerowym pozostaje tylko wyraz stały. Podstawiając $`X=-1`$, dostajemy dokładnie

```math
 \sum_j |U_{ij}|R_j(L;t)=R_i(M;t).
```

Dlatego $`|U_{ij}|\le e^{C\nu}`$ przez (6), (9) oraz $`i-j\le h`$. Dowód nie wymaga osobnego ograniczania każdej $`\lambda_j`$.

**Zmiana punktu.** Ustalamy $`Q=Q_n^{M,0}`$ i rozwijamy $`Q=\sum_{i=0}^n c_i(t)Q_i^{M,t}`$. Na poziomie $`M`$ cały potrzebny zakres jest objęty H. Z różniczkowania ortogonalności

```math
 \partial_t Q_i^{M,t}=-w B_i Q_{i-1}^{M,t}\quad(i\ge1).
```

Testy stopni do $`i-2`$ znikają, zaś test przez $`Q_{i-1}`$ daje iloraz norm z czynnikiem $`w`$. Mamy zatem $`c_n=1`$, $`c_i(0)=0`$ i $`c_i'=w B_{i+1}c_{i+1}`$ dla $`i<n`$. Z (4) przez kolejne całkowania

```math
 |c_i(t)|\le \frac{(Cwt)^{n-i}}{(n-i)!}. \tag{10}
```

### 8. Pochodne jednej ustalonej funkcji

*Strona 9 w PDF*

Definiujemy

```math
 g(t)={\cal L}_M^t(Q^2),\qquad Q=Q_n^{M,0}.
```

Wielomian pozostaje ten sam przy każdym różniczkowaniu. Ponieważ $`a_l'=-a_{l-1}`$ dla wszystkich całkowitych $`l`$, mamy

```math
 (-1)^d g^{(d)}(t)=w^d{\cal L}_{M-d}^t(Q^2).
```

Wstawiając oba rozwinięcia z §7 przy $`L=M-d`$, dostajemy

```math
 {\cal L}_{M-d}^t(Q^2)=
 \sum_{j=0}^n(-1)^j P_j(L;t)
       \left(\sum_{i=j}^{\min(n,j+d)} c_i(t)U_{ij}\right)^2 .
```

Przy dowolnej ustalonej stałej $`\gamma>0`$ mamy

```math
 \sum_j e^{\gamma(n-j)}
 \left|\sum_i c_i(t)U_{ij}\right|
 \le (h+1)e^{C\nu+\gamma h}
 \sum_{l=0}^n\frac{(Cw a e^\gamma)^l}{l!}
 \le e^{C_\gamma\nu}.
```

Użyliśmy $`n-j\le n-i+h,\ w=4\nu/A`$ i $`h\le\nu`$. Wybieramy $`\gamma`$ tak, by $`2\gamma`$ było co najmniej równe stałej przy $`n-j`$ w (9). Suma kwadratów jest co najwyżej kwadratem sumy modułów. Otrzymujemy

```math
 \boxed{\quad |g^{(d)}(t)|\le e^{C\nu}w^d
 \quad(0\le d\le h,\ 0\le t\le a).\quad} \tag{11}
```

Przejście z punktów ze ścisłymi znakami na domknięty odcinek wynika z ciągłości lewej strony. Nie przechodzimy do granicy w ilorazach.

**Znaczenie odcinka.** Sama kontrola w $`t=0`$ nie wystarcza do zastosowania wzoru Taylora z oszacowaniem reszty na odcinku. Właśnie dlatego w (2) występuje cały krótki odcinek, a w (11) nie ma zależności stałej od $`t`$ ani od $`d`$.

## Etap 68. Odtwarzanie jądra

### 9. Przybliżenie z samych całek

*Strona 10 w PDF*

W §§9–11 przypominamy rachunek wymierny etapu 67 i dodajemy do niego dokładną tożsamość dla $`g`$. Wszystkie momenty w tych trzech paragrafach bez jawnego argumentu liczymy w zerze. Wspólna skala $`w=w_M`$ jest ustalona również dla poziomów mniejszych niż $`M`$.

Dla $`q_0\le q\le n`$, ze stałym $`q_0`$ dostatecznie dużym dla H, niech $`J_q`$ oznacza mnożenie przez $`X`$ modulo $`Q_q^{2q,0}`$ w bazie $`Q_0^{2q,0},\ldots,Q_{q-1}^{2q,0}`$. Obrazy wektorów bazowych zapisujemy w kolumnach. Z (3) na przekątnej mamy $`D_i`$, poniżej $`1`$, powyżej $`-B_i`$ w kolumnie $`i`$. Zatem

```math
 \|J_q\|_\infty\le C,\qquad
 \chi_q(z)=\det(1-zJ_q)=z^qQ_q^{2q,0}(1/z).
```

Pierwsza relacja wynika z (4) oraz monotoniczności $`w_L=4\pi e^{2A_L}/A_L`$ przy dużych $`L`$. Druga wynika z rekurencji wyznaczników trójprzekątniowych lub z postaci mnożenia w ilorazie.

Niech $`{\cal T}_q(f)=v_{2q}[f(J_q)]_{00}`$. Jest to wartość $`{\cal L}_{2q}^0`$ na reszcie z dzielenia $`f`$ przez $`Q_q^{2q,0}`$, gdyż pozostałe elementy bazy poza $`1`$ są ortogonalne do stałej. Przy stopniu $`f<2q`$ iloraz ma stopień poniżej $`q`$, więc

```math
 {\cal T}_q(X^k)=v_{2q-k},\qquad 0\le k<2q .
```

Dla $`k=2q`$ odejmujemy kwadrat monicznego wielomianu. Dostajemy

```math
 \varepsilon_q=v_0-{\cal T}_q(X^{2q})=(-1)^qP_q(2q;0),
 \qquad |\varepsilon_q|\le e^{C\nu}. \tag{12}
```

Rachunek z §5 na poziomie $`2q`$ daje tu $`e^{C\,2q/A_{2q}}`$, bo skala w normie centralnej znika. Funkcja $`L/A_L=\pi e^{2A_L}`$ jest rosnąca.

### 10. Wzrost przybliżenia na dowolnym dysku

*Strona 11 w PDF*

Niech $`t_{q,d}={\cal T}_q(X^{2q+d})`$ i $`T_q(z)=\sum_{d\ge0}t_{q,d}z^d`$. W zerze mamy tożsamość szeregów

```math
 W_q(z)=v_{2q}[(1-zJ_q)^{-1}]_{00}
       =\sum_{k=0}^{2q-1}v_{2q-k}z^k+z^{2q}T_q(z).
```

Mianownik można przyjąć równy $`\chi_q`$, a licznik ma stopień co najwyżej $`q-1`$. Odejmujemy od $`W_{q+1}`$ wyrażenie $`v_{2q+2}+v_{2q+1}z+z^2W_q`$. Po sprowadzeniu do wspólnego mianownika licznik ma stopień najwyżej $`2q+2`$ i znika co najmniej do tego rzędu. Z (12) jego jedyny możliwy współczynnik to $`\varepsilon_q-\varepsilon_{q+1}`$, więc

```math
 T_{q+1}-T_q=\frac{\varepsilon_q-\varepsilon_{q+1}}{\chi_q\chi_{q+1}} .
```

Na $`|z|\le1/A`$ mamy $`|\chi_q(z)|^{-1}\le(1-C/A)^{-q}\le e^{C\nu}`$ przez osłonę wartości własnych. Początkowe $`T_{q_0}=v_{2q_0}[J_{q_0}^{2q_0}(1-zJ_{q_0})^{-1}]_{00}`$ rośnie najwyżej wielomianowo w $`n`$, gdyż $`q_0`$ jest stałe. Po zsumowaniu i użyciu nierówności Cauchy’ego

```math
 |t_{n,d}|\le e^{C\nu} A^d,\qquad d\ge0 .
```

Otrzymujemy funkcję całkowitą zbudowaną wyłącznie z $`a_1,\ldots,a_M`$. Istotnie, wyznaczenie $`Q_n^{M,0}`$ przez ortogonalność wymaga momentów $`v_{M-k}`$ dla $`k\le 2n-1`$, a mnożenie modulo ten wielomian i zastosowanie funkcjonału do reszty nie wymaga dalszych danych. Mamy

```math
 S_n(t)=\sum_{d\ge0}w^dt_{n,d}\frac{(-t)^d}{d!},\qquad
 \max_{|t|\le R}|S_n(t)|\le e^{(C+4R)\nu}. \tag{13}
```

Użyliśmy $`wA=4\nu`$. Do tego oszacowania nie jest potrzebna zbieżność $`S_n\to S`$ z końcowej części etapu 67.

### 11. Dokładna tożsamość z całką od zera

*Strona 12 w PDF*

Niech $`Vf(t)=-\int_0^t f(x)\,dx`$, a

```math
 p(z)=\chi_n(wz)^2=\sum_{l=0}^{M}p_l z^l,\qquad p_0=1 .
```

Ujemny znak w $`V`$ odpowiada pochodnej $`-\partial_t`$. Z definicji $`g`$ i z odwrócenia współczynników $`Q`$

```math
 g(t)=\sum_{l=0}^M p_l a_l(t).
```

Twierdzimy, że na $`|t|<\rho`$ zachodzi

```math
 \boxed{\quad g=p(V)(S-S_n).\quad} \tag{14}
```

Sprawdzamy wszystkie pochodne w zerze. Z jednej strony

```math
 (-\partial_t)^d g(0)=\sum_{l=0}^M p_l a_{l-d}(0).
```

Z drugiej strony $`Q(J_n)=0`$, więc $`w^d{\cal T}_n(X^d Q^2)=0`$. Wyraz o indeksie $`l`$ w tym rozwinięciu to $`p_l w^{d-l}{\cal T}_n(X^{M+d-l})`$. Dla $`l>d`$ jest to dokładnie $`p_l a_{l-d}(0)`$ przez §9. Dla $`l\le d`$ wynosi $`p_l w^{d-l}t_{n,d-l}`$. Po odjęciu zera zostaje

```math
 \sum_{l=0}^{\min(M,d)}
 p_l(-\partial_t)^{d-l}(S-S_n)(0).
```

Są to pochodne prawej strony (14), gdyż pierwsze $`l`$ współczynników $`V^l f`$ znika. Analityczność daje tożsamość.

**Rola odjęcia.** Bez $`S_n`$ mielibyśmy dodatkowy wielomian zależny od wszystkich wartości całek w zerze. Oddzielne oszacowanie jego wyrazów mogłoby kosztować czynnik $`e^{Cn}`$. Tożsamość (14) pozwala odwrócić całkowanie z kosztem $`e^{C_R\nu}`$ na każdym ustalonym dysku.

### 12. Odtworzenie z błędem zależnym od liczby znaków

*Strona 13 w PDF*

Rozwijamy $`1/p(z)=\sum_{l\ge0} b_lz^l`$ w zerze. Na $`|z|\le1/\nu`$ mamy $`w|z|\le4/A`$. Tak jak w §10 otrzymujemy $`|1/p(z)|\le e^{C\nu}`$, a więc $`|b_l|\le e^{C\nu}\nu^l`$. Operator

```math
 {\cal B}f=\sum_{l\ge0} b_l V^l f
```

na dysku $`|t|\le R`$ lub odcinku $`[0,R]`$ ma normę w supremum najwyżej $`e^{(C+R)\nu}`$, bo $`\|V^l\|\le R^l/l!`$. Mnożenie szeregów jest dozwolone przez zbieżność bezwzględną i $`{\cal B}p(V)=1`$. Zatem na $`[0,a]`$ mamy $`S=S_n+{\cal B}g`$.

Niech $`T`$ będzie wielomianem Taylora $`g`$ w zerze stopnia co najwyżej $`h-1`$. Z (11) dostajemy $`\max_{|t|\le R}|T(t)|\le e^{C\nu+wR}`$ dla każdego ustalonego $`R`$. Na odcinku rzeczywistym

```math
 \|g-T\|_{[0,a]}\le e^{C\nu}\frac{(wa)^h}{h!}
       \le \exp(C'\nu-h\log A).
```

Istotnie $`h!\ge(h/e)^h`$, a $`h\log(4ea\nu/h)\le C\nu`$ dla $`0<h\le\nu`$. Tu pojawia się cały potrzebny czynnik $`\log A`$.

**Wniosek.** Funkcja $`E=S_n+{\cal B}T`$ jest całkowita. Z (13) i poprzednich oszacowań

```math
 \boxed{\begin{aligned}
 \|E\|_{|t|\le R}&\le e^{C_R\nu}\qquad (R>0\ \text{ustalone}),\\
 \|S-E\|_{[0,a]}&\le e^{C\nu-h\log A}.
 \end{aligned}} \tag{15}
```

Stałe nie zależą od $`h`$. Druga nierówność pochodzi z oszacowania na odcinku rzeczywistym. Jej przeniesienie do punktów zespolonych wymaga osobnego kroku.

## Etap 68. Przeniesienie małego błędu

### 13. Z odcinka na dysk

*Strona 14 w PDF*

Załóżmy, że (2) jest fałszywe. Istnieje wtedy ciąg $`n\to\infty`$ i $`1\le h\le\nu`$ ze wskazanymi znakami, dla którego $`h\log A/\nu\to\infty`$. Z (15) dla $`f=S-E`$ dostajemy

```math
 \|f\|_{|t|\le8a}\le e^{C_1\nu},\qquad
 \|f\|_{[0,a]}\le e^{-K_n\nu},\qquad K_n\to\infty,
```

bo $`8a=\rho/2`$. Dla każdego ustalonego $`D>0`$ wykażemy na tym ciągu

```math
 \|f\|_{|t|\le a}\le e^{-D\nu} \tag{16}
```

od pewnego miejsca zależnego od $`D`$.

Interpolujemy w $`N+1`$ punktach $`t_j=aj/N`$, $`0\le j\le N`$. Na $`|t|\le a`$ suma modułów wielomianów bazowych Lagrange’a jest najwyżej

```math
 \sum_{j=0}^N \frac{(2a)^N}{(a/N)^N j!(N-j)!}
 =\frac{(4N)^N}{N!}\le(4e)^N .
```

Niech $`\omega(t)=\prod_j(t-t_j)`$. Błąd interpolacji ma postać

```math
 \frac1{2\pi\mathrm{i}}\oint_{|\zeta|=8a}
 \frac{f(\zeta)\omega(t)}{(\zeta-t)\omega(\zeta)}\,d\zeta
```

przez obliczenie residuów, z przedłużeniem przez ciągłość w węzłach. Moduł jest co najwyżej $`(8/7)e^{C_1\nu}(2/7)^{N+1}`$. Bierzemy $`N=\lceil B\nu\rceil`$, gdzie $`B\log(7/2)>C_1+D+1`$. Błąd interpolacji jest wówczas poniżej połowy $`e^{-D\nu}`$. Wartość wielomianu jest co najwyżej $`(4e)^N e^{-K_n\nu}`$, więc druga połowa wystarczy dla dużego $`n`$.

Nie trzeba mieć $`N\le h`$. W §12 używaliśmy pochodnych do rzędu $`h`$. Tutaj korzystamy z wartości funkcji w dowolnie wielu punktach odcinka.

## Etap 68. Współczynniki theta

### 14. Zachowanie na brzegu dysku

*Strona 15 w PDF*

Udowodnimy teraz niezależny lemat dla $`F(z)=S(-\rho z)=\sum_{k\ge0}c_k z^k`$. Symbol $`F`$ bez indeksu oznacza wyłącznie tę funkcję. Dla małych $`\epsilon>0`$ zachodzi

```math
 \frac{1}{2\pi}\int_{-\pi}^\pi
 |F((1-\epsilon)e^{\mathrm{i}\theta})|^2\,d\theta
 \asymp \epsilon^{-4}. \tag{17}
```

Znak $`\asymp`$ oznacza obustronne oszacowanie przez dodatnie stałe razy podaną wielkość. Odtąd $`c_k`$ oznacza współczynniki $`F`$, niezależnie od funkcji $`c_i(t)`$ użytych w §7.

Na okręgu jednostkowym poza $`z=1`$ mamy $`|\Re\sqrt z|<1`$. Dlatego na domkniętych łukach z dala od $`1`$ funkcja jest ograniczona przez §1. W pobliżu $`1`$ przyjmijmy $`\sqrt1=1`$ i oznaczmy

```math
 u=\mathrm{i}(\pi/8)\sqrt z,\quad
 Y=e^{4u},\quad \delta=Y-\mathrm{i},\quad
 \lambda=\pi/4,\quad v=1-z .
```

Rozwinięcie daje

```math
 \delta=\lambda v+(\lambda/4-\mathrm{i}\lambda^2/2)v^2+O(|v|^3).
```

Dla $`z=(1-\epsilon)e^{\mathrm{i}\theta}`$ współczynnik przy $`\theta^2`$ w części rzeczywistej to $`\lambda/4>0`$. Dokładniej

```math
 \begin{aligned}
 \Re\delta&=\lambda\epsilon+\lambda\theta^2/4
     +O(\epsilon^2+\epsilon|\theta|+|\theta|^3),\\
 |\delta|&\asymp\epsilon+|\theta|,\quad
 \Re(1/\delta)\asymp\frac{\epsilon+\theta^2}{\epsilon^2+\theta^2}.
 \end{aligned} \tag{18}
```

W szczególności $`\Re(1/\delta)`$ jest oddzielona od zera. Z definicji szeregu theta

```math
 F(z)=e^u\left(Y^2\Theta''(Y)+\tfrac32Y\Theta'(Y)\right).
```

W obu pochodnych różniczkujemy względem $`Y`$.

### 15. Dwa dominujące wyrazy po transformacji

*Strona 16 w PDF*

Dla $`\Re\delta>0`$ wzór Poissona z czynnikiem $`(-1)^k`$ daje

```math
 \Theta(\mathrm{i}+\delta)=\sum_{k\in\mathbb Z}(-1)^k e^{-\pi k^2\delta}
   =\delta^{-1/2}\sum_{l\in\mathbb Z}e^{-b_l/\delta},
 \qquad b_l=\pi(l+1/2)^2.
```

To transformacja Fouriera Gaussa z przesunięciem o pół jednostki. Wzór dla dodatniej rzeczywistej $`\delta`$ przedłużamy analitycznie. W tym paragrafie $`b_l`$ oznacza wyłącznie powyższe liczby.

Po wyłączeniu $`\delta^{-9/2} e^{-b_l/\delta}`$ wkład do drugiej pochodnej to $`b_l^2-3b_l\delta+3\delta^2/4`$, a do pierwszej $`b_l\delta^2-\delta^3/2`$. Zatem dla $`B=\Re(1/\delta)`$ i $`b_*=\pi/4`$

```math
 |F(z)|\le C|\delta|^{-9/2} e^{-b_* B}.
```

Istotnie $`B\ge c>0`$, więc po wyłączeniu $`e^{-b_* B}`$ suma z wagą $`1+b_l^2`$ jest ograniczona. Kwadrat tej osłony z (18) całkujemy, podstawiając $`\theta=\sqrt\epsilon\,x`$. Wynik jest co najwyżej

```math
 C\epsilon^{-4}\int_{\mathbb R}
 (\epsilon+x^2)^{-9/2}e^{-c/(\epsilon+x^2)}\,dx
 \le C'\epsilon^{-4}.
```

**Dolna granica.** Wybieramy małe ustalone $`b>0`$ i $`b\sqrt\epsilon\le\theta\le2b\sqrt\epsilon`$. Wtedy $`B`$ leży między dwiema stałymi zależnymi od $`b`$, a dolną można uczynić dowolnie dużą. Dwa wyrazy $`l=0,-1`$ są identyczne. Po wyłączeniu $`e^u\delta^{-9/2}e^{-b_*/\delta}`$ ich suma dąży do $`-2b_*^2`$. Pozostałe wyrazy mają łączny moduł co najwyżej $`C\sum_{b_l>b_*}(1+b_l^2)e^{-(b_l-b_*)B}<b_*^2/2`$ przy właściwym wyborze $`b`$. Stąd $`|F|\ge c_b\epsilon^{-9/4}`$ na łuku długości $`b\sqrt\epsilon`$. To daje (17).

### 16. Brak długich luk i sprzeczność

*Strona 17 w PDF*

Z (17) i wzoru Parsevala dla dużych rzeczywistych $`N`$ mamy

```math
 c N^4\le\sum_{k\ge0}|c_k|^2(1-1/N)^{2k}\le C N^4.
```

Dla małego ustalonego $`\alpha>0`$ wkład z $`k<\alpha N`$ jest najwyżej $`e^4 C(\alpha N)^4`$, bo $`(1-1/(\alpha N))^{2k}\ge e^{-4}`$ w tym zakresie dla dużego $`N`$. Dla $`k>\beta N`$ iloraz wag dla $`N`$ i $`2N`$ jest co najwyżej $`e^{-k/N}`$, więc wkład nie przekracza $`16Ce^{-\beta}N^4`$. Wybieramy małe $`\alpha`$ i duże $`\beta`$, aby oba wkłady łącznie zajmowały najwyżej $`cN^4/2`$. Otrzymujemy

```math
 \max_{\alpha N\le k\le\beta N}|c_k|\ge c' N^{3/2}
 \quad\text{dla każdego dużego }N . \tag{19}
```

**Porównanie.** Na ciągu z §13 niech $`E(-\rho z)=\sum e_kz^k`$. Z (15) dla $`R=2\rho`$ i ze wzoru Cauchy’ego

```math
 |e_k|\le e^{C_2\nu}2^{-k}.
```

Wybieramy stałe $`B_0`$ tak duże, że $`\alpha B_0\log2>C_2+1`$, i $`N=B_0\nu`$. Dla wszystkich $`k`$ w (19) mamy wówczas $`|e_k|\le e^{-\nu}`$. Teraz wybieramy $`D>\beta B_0\log16+1`$. Z (16) na promieniu $`a/\rho=1/16`$ w zmiennej $`z`$ otrzymujemy

```math
 |c_k-e_k|\le e^{-D\nu}16^k\le e^{-\nu}
 \qquad(\alpha N\le k\le\beta N).
```

Przeczy to (19). Tym samym zachodzi (2). Istotne jest, że $`\alpha,\beta`$ dotyczą tylko jądra, a $`C_2`$ w (15) jest niezależna od $`h`$ i od wybranego później $`D`$. Nie potrzeba żadnej informacji o odstępach między kolejnymi $`n`$ w ciągu sprzeczności.

## Etap 68. Wniosek

### 17. Obie strony oszacowania

*Strona 18 w PDF*

Wybierając $`h`$ jak po (2), dostajemy z §1

```math
 m_{\rm Sra}(n+1)>2n-2h,\qquad
 \Delta(n+1)<2+2h .
```

Ponieważ $`\nu\sim4n/\log n`$ i $`\log A\sim\log\log n`$, daje to (1). Co więcej, przy tym $`h`$ istnieją $`M-2h\le L\le M`$, $`1\le j\le n+1`$ i $`0<t<a`$ z $`F_j(L;t)<0`$. Można wziąć punkt wewnętrzny przez ciągłość. Z H wynika $`j\ge\lfloor L/2\rfloor+2`$. Nie twierdzimy, że zły znak występuje w samym zerze.

**Druga strona.** Główny wynik etapu 65, jeśli poprawny, daje

```math
 \Delta(r)\ge
 \left\lfloor\frac{r}{16\log r\,\log\log r}\right\rfloor .
```

Już to wystarcza do ustalenia rzędu. Przy dodatkowym argumencie etapu 66 możemy pisać

```math
 \begin{aligned}
 \sqrt2\,\pi-4
 &\le\liminf_{r\to\infty}\frac{\Delta(r)\log r\,\log\log r}{r}\\
 &\le\limsup_{r\to\infty}\frac{\Delta(r)\log r\,\log\log r}{r}<\infty .
 \end{aligned}
```

Wartość $`\sqrt2\,\pi-4=0{,}4428829\ldots`$ pozwala użyć $`0{,}44`$ dla dostatecznie dużych rzędów. Część górna tej nierówności wynika z (1), niezależnie od ulepszenia stałej dolnej.

**Pozostałe pytanie.** Nie wiemy, czy powyższa granica dolna i górna są równe. W szczególności nie dowodzimy, że stała z ograniczenia metody konturowej w etapie 66 jest rzeczywistą stałą asymptotyczną. Straty w §13 oraz wybór szerokości przedziału w §16 nie pozwalają na taki wniosek.

## Etap 68. Kontrole skończone

### 18. Kontrola algebry i wartości w zerze

*Strona 19 w PDF*

**Dokładne ułamki.** Skrypt check68.py używa ośmiu modeli wielomianowych z $`n=4,6,8,10`$, $`h=n/2-1`$, skalą $`w=7/3`$, w punktach $`0,1/11`$. W modelach przyjmujemy $`k=l+2n+2`$ i

```math
 a_l(t)=\frac{(3-t)^k+\epsilon(5-t)^k}{k!}\quad(k\ge0),
 \qquad \epsilon=0\ \text{lub}\ 10^{-6n-4}.
```

Dla ujemnego $`k`$ wpis wynosi zero. Modele służą wyłącznie badaniu algebry przy $`a_l'=-a_{l-1}`$, niezależnie od definicji przez całkę do nieskończoności.

Program sprawdza 640 par przesunięć w (7) po podstawieniu $`-1`$, 488 wierszy rozwinięć z §7 oraz 184 pary tożsamości dla (14) i jej odwrotności. Sprawdza też pochodne $`g`$ na obu poziomach obliczeń z wielomianem ustalonym w zerze, również przy przesuniętym punkcie.

**Pełne jądro.** Program kernel68.py wykorzystuje przedziały z procedur etapu 67 §18. Przy $`n=8,12,\ldots,32`$ sprawdza $`F_j(L;0)`$ dla $`2n-8\le L\le2n`$, $`1\le j\le n+1`$. Wszystkie 1323 wyznaczniki ze znakiem są dodatnie. Dla $`0\le d\le8`$ niezależnie obliczone przedziały obu stron (14) po różniczkowaniu w zerze mają część wspólną. Przykładowe górne granice są następujące

```math
 \begin{array}{c|cc}
 n& |g(0)| & |g^{(4)}(0)|\\ \hline
 8& 5{,}64\cdot10^{-8}&1{,}60\\
 16&2{,}30\cdot10^{-13}&1{,}98\cdot10^{-5}\\
 24&3{,}18\cdot10^{-18}&5{,}26\cdot10^{-10}\\
 32&9{,}04\cdot10^{-23}&2{,}42\cdot10^{-14}
 \end{array}
```

To kontrola w pojedynczym punkcie. Nie potwierdza hipotezy o znakach na odcinku z (2) ani wartości $`m_{\rm Sra}(r)`$.

### 19. Kontrola współczynników i status

*Strona 20 w PDF*

Druga część obliczeń przedziałowych wyznacza współczynniki $`c_d`$ z §14 przez rozwinięcie $`\Phi(u)`$ w zerze i mnożenie wyrazu stopnia $`2d`$ przez $`(-\rho)^d`$. Przy 2304 bitach precyzji obliczamy 513 współczynników, biorąc 40 pierwszych składników szeregu.

Na $`|u|\le1/4`$ mamy $`\Re x_k\ge\pi e^{-1}\cos(1)k^2>0{,}62k^2`$ oraz $`|x_k|<9k^2`$. Dla $`k\ge41`$ moduł całego składnika jest najwyżej $`e^{-k^2/2}`$, bo $`e^{1/4}(162k^4+27k^2)\le e^{0{,}12k^2}`$. Przez oszacowanie Cauchy’ego błąd dla $`0\le d\le256`$ jest co najwyżej $`2e^{-41^2/2}(\pi/2)^{512}<10^{-250}`$.

W tabeli $`j`$ maksymalizuje $`|c_d|`$ dla $`k\le d<2k`$, a $`E_k=k^{-4}\sum_{d=k}^{2k-1}|c_d|^2`$. Podajemy przybliżenia do odczytu. Pełne przedziały zawiera dziennik kernel68.log.

```math
 \begin{array}{r|rrr}
 k& j & |c_j|& E_k\\ \hline
 4&7&27{,}91&4{,}879\\
 8&11&55{,}19&3{,}171\\
 16&24&172{,}45&3{,}698\\
 32&63&719{,}42&5{,}632\\
 64&126&2000{,}16&5{,}548\\
 128&254&5708{,}13&5{,}314
 \end{array}
```

Lemat (19) dopuszcza ogólny przedział $`[\alpha N,\beta N]`$. Tabela nie dowodzi, że zawsze można wybrać $`\alpha=1,\ \beta=2`$.

**Status.** Dowód (1) jest warunkowy względem H. Główne punkty do niezależnego audytu to jednostajność (4) na odcinku, nierówności (8)–(11), tożsamość (14) i kolejność wyboru stałych w §§13–16. Kontrole skończone nie rozstrzygają tych oszacowań asymptotycznych. Argument nie został sformalizowany w Lean.
