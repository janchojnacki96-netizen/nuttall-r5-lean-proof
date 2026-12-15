# Poprawka dyskretna i stała w logarytmie normy

[Wersja ze składem matematycznym (PDF)](Sra_etap89.pdf) · [Źródło (TeX)](Sra_etap89.tex) · [Kod i instrukcja](README.md)

**Etap 89**  ·  15 grudnia 2026  ·  Uzupełnienie §§4–5 etapu 81

Niech $`m=\pi a e^L,\ 16s=L^2-2La,\ s\ge0,\ \alpha=a/L`$. Przyjmujemy $`a\to\infty`$, jednostajnie w $`0<\alpha\le1/2`$. Dla dodatnich norm $`P_i`$ w skali $`w_s=8m/(La)`$ z etapów 75 i 81 oraz $`h=i/m`$ bliskiego $`1/2`$ uzyskujemy

```math
 \boxed{\begin{aligned}
 \log P_i={}&m\mathcal N(h)+11L/4+C_*(h)+O(1/a),\\
 C_*(h)={}&\log(2\pi^2)+\tfrac12\log(2\pi^2 h)
                       +\tfrac94\log(1-h).
 \end{aligned}}
```

Tutaj $`\mathcal N`$ jest dokładnie funkcją modelową z §5 etapu 81 przy $`\epsilon=1/a`$ i danym $`\alpha`$. W szczególności $`C_*(1/2)=3\log\pi-(5/4)\log 2`$. Do wzoru wstawiamy dokładny indeks całkowity $`i`$ w $`h=i/m`$.

**Zakres.** Wzór wyprowadzamy dla całki pomocniczej z części III etapu 65, dalej oznaczanej przez III. W §6 przenosimy go na zarodek z punktu zatrzymania w §3 etapu 75 przy założeniach tamtej pracy. Za przejście od tego punktu do pełnego jądra odpowiada osobne oszacowanie zmiany form.

W §§2–5 dyskretną rekurencję Tody badamy na jednym przedziale indeksów. Dla całki pomocniczej omijamy podział na 100 bloków. Wciąż potrzebujemy oszacowań zmiany końca całki z wcześniejszych etapów dla danych spoza tego modelu. Rachunek jest projektem do niezależnego audytu.

## Etap 89. Siodło

### 1. Szeroki dysk dla jednego składnika

*Strona 2 w PDF*

Piszemy $`k_0=8/L,\ W=k_0z,\ y=-W/a,\ x=\log(1+y)`$, jak w §2 etapu 81. Na każdym z góry ustalonym dysku w $`x`$, dla dużego $`a`$, mamy holomorficzne $`Q=x+O(1/a)`$ oraz

```math
 V=(1-Q/L)e^Q=e^x-Q/a+Q^2/(2La),\qquad v=aV .
```

Wystarcza twierdzenie o funkcji uwikłanej przy $`1/a=0`$ i zwartość. Starą zmienną III (3) oznaczamy przez $`\zeta`$. Wyznaczamy ją z

```math
 Q=\zeta+\left((e^{-\zeta}-1)/2+\alpha\zeta\right)/a.
```

Mamy $`\zeta=x+O(1/a)`$ na tym samym ustalonym dysku, również przy ustalonej liczbie pochodnych po niewielkim zmniejszeniu promienia. Pozwala to odtworzyć dokładnie drogę III §3.

Dla $`\xi=v+t e^{\zeta/2},\ -d\le t\le d`$, kładziemy

```math
 \begin{aligned}
 p_*&=\sqrt{16s+2L(W+\xi)}-L,\quad
 \phi(\xi,W)=\log\xi-e^{p_*}/a,\\
 M_1(p_*)&=e^{9p_*/4}\left(1-3e^{-p_*}/(2\pi e^L)\right),\\
 \mathcal A_0&=\int_{-d}^d e^{m\phi(\xi,W)}
                   \frac{M_1(p_*)}{\xi}e^{\zeta/2}\,dt .
 \end{aligned}
```

Wymagamy tu dysku $`|x|\le35`$. Przy $`t=0`$ pierwiastek ma wartość $`L-Q`$, a $`\log v=\log a+x+O(1/a)`$ przez wybór gałęzi w zerze. Obie funkcje przedłużamy lokalnie względem $`t`$, bo $`|v|\asymp a`$ i $`|L-Q|\asymp L`$. Jest to jeden składnik na krótkim odcinku. Nie przedłużamy na ten dysk szeregu theta.

### 2. Amplituda i jej pochodne

*Strona 3 w PDF*

W siodle $`\phi_\xi(v,W)=0,\ p_*=-Q`$. Przez $`\partial_\xi p_*=(1+p_*/L)^{-1}`$ otrzymujemy

```math
 H_0=-a\phi_{\xi\xi}(v,W)
  =\frac{1}{aV^2}+e^{-Q}
    \left(\frac1{(1-Q/L)^2}-\frac{1/L}{(1-Q/L)^3}\right).
```

Mamy $`e^\zeta H_0=1+O(1/a)`$. Na drodze z §1 $`\partial_\xi^3\phi=O(1/a)`$, więc po wybraniu dostatecznie małego stałego $`d>0`$ spadek części rzeczywistej fazy wynosi co najmniej $`t^2/(4a)`$ na całym dysku. Można wybrać ten sam mniejszy $`d`$ od początku w III §§3 i 13–15. Stałe w oszacowaniach mogą zależeć od ustalonego promienia.

Amplituda podzielona przez wartość centralną to $`1+O(|t|)`$. Względem głównego czynnika w siodle różnica dwóch wykładniczych przy zastąpieniu fazy kwadratową jest najwyżej $`C(m/a)|t|^3 e^{-cmt^2/a}`$ przez całkowanie po odcinku między wykładnikami. Z całki Gaussa jak w III (5) otrzymujemy

```math
 \begin{aligned}
 \mathcal A_0&=e^{m\phi(v,W)}\sqrt{\frac{2\pi}{ma}}
       \exp(\mu(x))\,(1+O(\sqrt{a/m})),\\
 \mu(x)&=-9Q/4-\log V-\tfrac12\log H_0=-11x/4+O(1/a).
 \end{aligned}
```

Użyliśmy $`e^{-L}=\pi a/m`$, a pierwiastek wybraliśmy dodatni przy $`x=0`$. Logarytm czynnika korekcyjnego z ostatniego nawiasu jest holomorficzny i ma tę samą osłonę z dwiema pochodnymi na dysku 34 przez wzór Cauchy’ego. To samo dotyczy reszty w $`\mu`$.

## Etap 89. Równanie dyskretne

### 3. Współczynnik początkowy

*Strona 4 w PDF*

Dla $`h_i=i/m`$, $`1\le i<3m/5`$, zdefiniujmy $`\Lambda_i`$ przez $`B_i=h_i e^{\Lambda_i}`$ w skali etapu 75 §4. Dla danych zależnych od $`x`$ używamy przesuniętego argumentu $`s+z`$ przy skali $`w_s`$ zamrożonej w punkcie wyjścia. Niech

```math
 D=\partial_x^2-\partial_x,\qquad
 (T_m f)_i=\frac1m\sum_{j=1}^{i-1}(1-j/i)f_j,\qquad C=e^x V_x/V^2 .
```

Z III (6) lub etapu 74 (2), bo $`\partial_y^2=e^{-2x}D`$, wynika dokładnie

```math
 e^{2x+\Lambda_i}=C_m-D(T_m\Lambda)_i,\qquad
 C_m=-m^{-1}D\log\mathcal A_0.
```

Istotnie $`B_i=-(\log F_i)''/w_s^2`$ z pochodnymi po $`z`$, a $`\partial_z=-(w_s/m)\partial_y`$. Wstawiamy $`F_i`$ jako iloczyn potęg $`F_1`$ i ilorazów kolejnych norm z III §4. Na początku traktujemy te równania jako trójkątną rekurencję. Uzasadnienie niezerowych mianowników podajemy w §4.

Z $`\partial_W\phi(v,W)=-1/v`$ po zróżniczkowaniu po $`y`$ mamy $`\partial_y\phi(v,W)=1/V`$. Przez §2 na dysku 34 zachodzi więc

```math
 C_m=C-\frac{D\mu}{m}+O\left(\frac{\sqrt{a/m}}m\right)
     =C-\frac{11}{4m}+O(1/(am)).
```

Czynnik $`m^{-1}`$ przed $`D`$ jest niezbędny w tej ocenie. Błąd względny przybliżenia Laplace’a w §2 sam w sobie byłby za duży po zsumowaniu po $`i`$.

## Etap 89. Stabilność

### 4. Jedna kontrakcja dla rekurencji dyskretnej

*Strona 5 w PDF*

Przy $`H=3/5`$ stosujemy normę z §3 etapu 81 z supremum po dyskretnych $`h_i`$ zamiast zespolonych $`h`$ i $`r(t)=8+32(\sqrt H-\sqrt t)`$. To norma algebry Banacha. Wtedy

```math
 \|DT_m\|<0{,}11 .
```

Rzeczywiście dla $`t=i/m,\ u=16\sqrt t/r(t)`$, przejście z potęgi $`x^n`$ do $`x^{n-j}`$ przy $`j=1,2,\ n\ge j`$, kosztuje najwyżej

```math
 \frac{t\,n!}{r(t)^j(n-j)!}
   \frac1i\sum_{l=1}^{i-1}\frac{l/i}{(1+ul/i)^n}.
```

Dla $`n=j`$ suma z czynnikiem $`1/i`$ jest poniżej $`1/2`$. Dla $`j=1,\ n\ge2`$ usuwamy $`l/i`$ z licznika i całkujemy malejącą funkcję do nieskończoności, dostając $`1/(u(n-1))`$. Dla $`j=2,\ n\ge3`$ używamy całki gamma dla $`(1+ul/i)^{-n}`$ i $`\sum_{l\ge1}l e^{-zl}\le z^{-2}`$ dla $`z>0`$. Suma jest wtedy najwyżej $`1/[u^2(n-1)(n-2)]`$. Łącznie koszt nie przekracza $`2\sqrt H/16+3/256<0{,}11`$.

Dla $`U_i=\Lambda_i+2x-\log(1-h_i)`$ równanie §3 przybiera postać

```math
 U_i=\log\left(1+\frac{C_m-1+1/m-D(T_m U)_i}{1-h_i}\right).
```

Tutaj $`D(T_m(-2x))_i=h_i-1/m`$. Z $`r(0)<33`$ i §3 przyrost danych ma normę $`O(1/a)`$. Jak w §3 etapu 81 na kuli $`1/4`$ mamy stałą kontrakcji poniżej $`1/3`$. Otrzymujemy niezerowe $`e^{\Lambda_i}`$. Od niezerowej $`\mathcal A_0`$ odzyskujemy indukcyjnie przez III §4 wszystkie ilorazy i znaki w zerze.

### 5. Pierwsza poprawka do rozwiązania ciągłego

*Strona 6 w PDF*

Rozwiązanie ciągłe $`\Lambda(h,x)`$ z §§2–3 etapu 81 otrzymujemy też na $`|x|\le39`$, powtarzając dowód z $`r(t)=40+32(\sqrt H-\sqrt t)`$ i danymi $`Q,V`$ na dysku 66. Mamy $`r(0)<65`$, a stała operatora nie rośnie. To ta sama funkcja przez jednoznaczność kontrakcji po ograniczeniu do mniejszych promieni. Na $`|x|\le35,\ 0\le h\le H`$ mamy

```math
 \Lambda(h,x)=\log(1-h)-2x+O(1/a)
```

również po dwóch pochodnych w obu zmiennych. Dla zapasu w $`h`$ można w dowodzie ciągłym wziąć $`H=0{,}61`$, bo $`2\sqrt{0{,}61}/16+3/256<0{,}11`$.

Przy $`T`$ z §2 etapu 81 wzór trapezów daje

```math
 D(T_m\Lambda)_i=D(T\Lambda)(h_i,x)
                  -\frac{D\Lambda(0,x)}{2m}+O(m^{-2}).
```

Funkcja podcałkowa to $`(1-t/h_i)D\Lambda(t,x)`$. Druga pochodna po $`t`$ jest $`O(1+1/h_i)`$ na odcinku długości $`h_i`$, co daje jednostajność aż do $`i=1`$.

Wstawiamy $`\widehat\Lambda_i=\Lambda(h_i,x)-7/[4m(1-h_i)]`$. Poprawka nie zależy od $`x`$, więc znika pod $`D`$. Zmiana lewej strony §3 wynosi $`-7/(4m)+O(1/(am))`$, bo $`e^{2x+\Lambda}=1-h_i+O(1/a)`$. Zmiana prawej wynosi tyle samo przez §3 oraz $`D\Lambda(0,x)=2+O(1/a)`$. Reszta jest $`O(1/(am))`$ na dysku 34, zatem również w normie §4 przez nierówność Cauchy’ego. Po wzięciu logarytmu zachowujemy tę osłonę i z kontrakcji

```math
 \Lambda_i(x)=\Lambda(h_i,x)-\frac{7}{4m(1-h_i)}+O(1/(am)).
```

To działa także z pochodnymi po $`x`$ przy zerze.

## Etap 89. Normy

### 6. Dwa źródła współczynnika przy L

*Strona 7 w PDF*

Niech $`f_0`$ oznacza zarodek całki pomocniczej w normalizacji $`I^mS`$. Z III §2 oraz §3 etapu 75 mamy dokładnie

```math
 P_0=w_s^m f_0(0)=\frac{(m/a)^m}{\Gamma(m)}
                  2\pi^2 e^{9L/4}\mathcal A_0(0).
```

W istocie $`e^{(L+p_*)/4}`$ z jądra i $`2(\pi e^{L+p_*})^2`$ dają po wyłączeniu $`M_1`$ czynnik $`2\pi^2e^{9L/4}`$. Z §2 przy $`V=1,\ Q=0,\ H_0=1+O(1/a)`$ oraz ze wzoru Stirlinga

```math
 \log P_0=m(1-1/a)+9L/4-\tfrac12\log a+\log(2\pi^2)+O(1/a).
```

Przy $`h=i/m`$ bliskim $`1/2`$ stosujemy $`P_i=P_0\prod_{j=1}^i B_j`$. Sumowanie §5 i wzór trapezów dają

```math
 \begin{aligned}
 \sum_{j=1}^i\Lambda_j(0)
 &= m\int_0^h\Lambda(t,0)\,dt+\tfrac94\log(1-h)+O(1/a),\\
 \sum_{j=1}^i\log(j/m)
 &=m(h\log h-h)+\tfrac12\log(2\pi mh)+O(1/m).
 \end{aligned}
```

W pierwszej linii $`1/2`$ przy logarytmie pochodzi z końców odcinka, a $`7/4`$ z całki poprawki. Ponieważ $`m/a=\pi e^L`$, druga linia wnosi dodatkowe $`L/2`$ po skasowaniu $`-(\log a)/2`$ z $`P_0`$. Otrzymujemy formułę ze strony tytułowej.

Do punktu zatrzymania w §3 etapu 75 przy założeniach tamtej pracy używamy osłony zmian względnych danych początkowych i logarytmów ilorazów w zerze. Są wykładniczo małe z zapasem rzędu $`m/a^2`$ w wykładniku. Koszt $`m`$ sumowań jest nadal $`o(1/a)`$. Nie jest tu potrzebna osłona pozostałej zmiany końca.
