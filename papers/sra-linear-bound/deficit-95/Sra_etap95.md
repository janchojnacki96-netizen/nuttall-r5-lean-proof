# Dopasowanie obu osłon na całej półosi

[Wersja ze składem matematycznym (PDF)](Sra_etap95.pdf) · [Źródło (TeX)](Sra_etap95.tex) · [Kod i instrukcja](README.md)

**Etap 95**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Niech $`n=r-1,\ \pi A e^{2A}=2n,\ \ell=\log A`$. Używamy $`h_\star,a_\star,p_0`$ z etapu 81, $`D(a)=\log a-\partial_p{\cal Q}_0(1/a,p_0(a))`$ z etapu 90 oraz fazy odniesienia $`T_\star(r)`$ z etapu 94. Piszemy

```math
 \begin{aligned}
 m_\star&=2n-h_\star,\qquad N_\star=\sqrt{m_\star/a_\star},\\
 x_\star&=\operatorname{dist}(T_\star(r),\pi/2+\pi\mathbb Z),\qquad
 X=\max(x_\star,1/N_\star).
 \end{aligned}
```

**Wynik przy przesłankach §1.** Dla $`r\to\infty`$ mamy

```math
 \boxed{\displaystyle
 2r-m(r)=h_\star+\frac{3A/2-\log X}{D(A)}+O(1).}
```

Górna granica pochodzi z etapu 94. Dowodzimy dolnej granicy z tym samym $`X`$. Utrata dokładności przy zerze sumy oscylacyjnej jest już zawarta w zastąpieniu odległości przez co najmniej $`1/N_\star`$.

Wystarcza przenieść wyraz główny etapu 93 na bardzo krótki odcinek argumentów $`s`$. Przesuwamy tam punkt kontaktu z brzegiem dziedziny dokładnie o zmianę wynikającą z $`s`$. Dla większych $`s`$ wystarcza osłona z etapu 90. Nie korzystamy z monotoniczności wyznaczników względem $`s`$.

Błąd ograniczony nie rozstrzyga jeszcze, którą liczbę całkowitą wybrać. Wynik wymaga niezależnego audytu analitycznego.

## Etap 95. Dane

### 1. Dwie skale i argument jądra

*Strona 2 w PDF*

Zakładamy przesłanki etapów 90, 93 i 94. Potrzebne są w szczególności zatrzymane dane z etapu 75 §3 i kryterium znaków etapu 81 §1. Rozpatrujemy całkowite $`q=n,\ h=2q-m`$ przy

```math
 |h-h_\star|\le 4A/\ell.
```

Piszemy $`\pi A_m e^{2A_m}=m,\ H_0(m)=mp_0(A_m)/A_m`$. Mamy $`A_m=A+O(1/(A\ell))`$ i $`H_0(m)=h_\star+O(\ell^{-2})`$ z etapu 81 §12. W obszarze III dla $`s\ge0`$ kładziemy

```math
 \begin{aligned}
 m&=\pi a e^L,\quad16s=L^2-2La,\quad\alpha=a/L,\\
 \nu&=m/a=N^2,\quad k_0=8/L,\quad w_s=mk_0/a .
 \end{aligned}
```

Stąd $`a\le A_m`$. W §§2–6 zakładamy $`0\le \nu s\le a^K`$ dla ustalonego $`K\ge2`$. Symbol $`{\cal P}`$ w osłonach oznacza $`O(A^C)`$ z dowolnym ustalonym wykładnikiem zależnym także od $`K`$.

W zmiennej $`Z=W/k_0`$ z etapu 75 §3 mamy

```math
 a_m(s+Z)=\frac{k_0^{-m}}{(m-1)!}
  \int_0^\infty u^{m-1} S\big(s+(W+u)/k_0\big)\,du .
```

Przy zmianie dolnego końca $`u`$ rzeczywistym parametrem drogi jest $`y=a\theta`$ oraz parametr każdego łącznika. Pochodna końca jest liczona przy stałym $`Z`$. Argument $`s`$ pozostaje stały w całym rachunku danej macierzy. Potrzebujemy jednostajności po $`s`$, bez całkowania po nim.

### 2. Zależność parametrów od małego argumentu

*Strona 3 w PDF*

Dla ustalonego $`m`$ mamy dokładnie

```math
 L=\log(m/(\pi a)),\qquad
 \alpha=\tfrac12-8s/L^2,\qquad
 A_m-a=O(s/a).
```

Ostatnia osłona wynika z $`L-2a=16s/L`$, bo lewa strona znika dla $`a=A_m`$ i ma pochodną $`-2-1/a`$. W zakresie §1 zatem $`a\sim A,\ \nu\sim N_\star^2`$ i

```math
 \begin{aligned}
 |a-a_\star|+|\alpha-1/2|+|N/N_\star-1|&\le{\cal P}/N_\star^2,\\
 p=h/\nu,\qquad |p-p_0(a_\star)|+|p-p_0(a)|&\le{\cal P}/N_\star^2 .
 \end{aligned}
```

Użyliśmy $`h_\star=N_\star^2p_0(a_\star)`$, $`m-m_\star=O(A/\ell)`$ oraz $`m A_m'=1/(2+1/A_m)`$.

W szczególności $`p\log a\to y_0-1,\ y_0=\pi/\sqrt8`$ i $`{\cal R}_a(p)=O(1/a)`$. Można więc dojść do zatrzymania na $`y=2y_0`$ przy stopniu $`q=m(1+p/a)/2`$ bez zaokrąglania. Dane $`P_i,\chi_i`$ są brane przy rzeczywistych $`a,\alpha,w_s`$ dla danego $`s`$. Osłony części A etapu 93 są jednostajne w tych parametrach. Do dolnej granicy wystarczy nawet etap 90 §2 i etap 81 §5, z błędem $`O(1)`$ dla $`\log P_q`$ oraz $`O(|z|/m)`$ dla $`m^{-1}\log\chi_q(z)`$. Ten ostatni błąd można różniczkować na mniejszym dysku względem $`z`$.

## Etap 95. Kontakt

### 3. Zmiana położenia brzegu

*Strona 4 w PDF*

Niech $`P=\pi/2,\ \beta=\pi/8`$. W części B etapu 93 zmieniamy funkcję minimalizowaną i rzeczywisty koniec na brzegu. Przy $`x=yH/a,\ H=e^{\mathrm{i}\psi},\ t=e^x-1`$ otrzymujemy

```math
 \begin{aligned}
 \phi_{d,s}(\rho)&=\frac{\log P_q}{m}+\frac pa\log(\rho/a)
    +\frac{8\alpha(\beta^2+s)}{a\rho}-\frac2m\log\chi_q(\rho/a),\\
 {\cal Q}&=16s+2L(U-at),\qquad U_{\rm br}=at-k_0(\beta^2+s).
 \end{aligned}
```

Równość $`{\cal Q}=-P^2`$ zachodzi dokładnie dla $`U=U_{\rm br}`$, bo $`2Lk_0=16`$. Piszemy $`\rho_c=\arg\min\phi_{d,s}`$ na $`[1/100,4]`$, $`\sigma_c=\min\phi_{d,s},\ \sigma=\sigma_c-1/m`$. Istnienie jedynego wewnętrznego minimum z $`a\phi_{d,s}''\ge c>0`$ wynika z etapu 81 §6 i §2 powyżej, bo w normie dwóch pochodnych po $`\rho`$, z pominięciem stałej, zmiana przeskalowanej funkcji $`a\phi`$ względem modelu dla $`\alpha=1/2`$ jest $`O(s+1/m)`$.

Stosujemy drogę etapu 93 B2 z tymi dwiema wartościami $`\sigma_c,\sigma`$. Przy $`\psi=0,\ \rho=at/r_0(x)`$ mamy

```math
 \begin{aligned}
 j&=U_{\rm br}/\rho=r_0-8\alpha(\beta^2+s)/(a\rho)
                  =1+\rho\phi_{d,s}'(\rho),\\
 \log(\bar U/U_{\rm br})&=\phi_{d,s}(\rho)-\sigma_c+j-1-\log j.
 \end{aligned}
```

Pierwsza linia to równanie siodła gamma. Druga wynika przez podstawienie $`U_{\rm br}=\rho j`$ do logarytmu drogi, tak jak w etapie 81 §10.

### 4. Osłona i zmiana częstości

*Strona 5 w PDF*

Niech $`y_c`$ odpowiada $`\rho_c`$ jak w etapie 93 B2. Ponownie $`j=1,\ \bar U_c=\rho_c,\ \bar{\cal Q}_c=-P^2,\ \bar{\cal Q}_y(y_c,0)=0`$. Ponieważ $`2LU_{\rm br}\asymp a`$ przy $`1/10\le y\le y_0`$, z §3, $`U=e^{1/m}\bar U`$ oraz etapu 90 §4 dostajemy

```math
 E\ge c[\nu^{-1}+(y-y_c)^2+p^2\psi^2] .
```

Mamy $`|\sigma|\le{\cal P}/m`$ przez §§2–3 i etap 90 §2. Zatem pochodna po $`\cos\psi`$ i pozostałe odcinki zachowują tamte osłony. W częściach B3–B4 i C etapu 93 amplituda, faza gamma i lokalizacja wymagają jedynie tych samych jednostajnych stałych. W szczególności nie zmienia się czynnik $`\nu`$ w B4, bo $`w_s/k_0=m/a`$.

Wprowadźmy

```math
 F=p+\frac{y_c}{1+y_c/(2a)},\qquad
 \lambda=-\frac{\partial_\psi\bar{\cal Q}(y_c,0)}{2P\mathrm{i}}.
```

W punkcie kontaktu $`y\partial_y\bar{\cal Q}=0`$. Dla funkcji samego $`x`$ operator $`y\partial_y-\partial_\psi/\mathrm{i}`$ znika. Na $`\log\bar U`$ daje on $`F/a`$ przez B4. Zatem

```math
 \lambda=\frac{L\rho_c F}{aP},\qquad
 T=N\sqrt{\pi F/\lambda}=\pi N\sqrt{\frac{\alpha}{2\rho_c}} .
```

To jest dokładna faza dla danego $`s`$. Podstawianie $`\rho_c=Y+O(1/a)`$ dopiero po pomnożeniu przez $`N`$ nie dawałoby wymaganej dokładności.

## Etap 95. Asymptotyka

### 5. Wyraz główny przy małym dodatnim argumencie

*Strona 6 w PDF*

W oknie części C etapu 93 piszemy $`\xi=N\psi,\ v'=N(y-y_c),\ z=\exp\sqrt{\cal Q}-\mathrm{i}`$. Odsunięcie od kontaktu przy $`\psi=0,\ y=y_c`$ daje

```math
 2L\rho_c(e^{1/m}-1)=\frac{2P\lambda}{F N^2}+O(N^{-4}).
```

Pochodna $`z`$ po $`{\cal Q}`$ w $`-P^2`$ na gałęzi z $`\sqrt{-P^2}=\mathrm{i}P`$ wynosi $`1/(2P)`$. Zatem przy $`\xi>0`$

```math
 \begin{aligned}
 z={}&-\frac{\mathrm{i}\lambda\xi}{N}
 +\frac{1}{N^2}\left(\frac{\lambda}{F}
    +\frac{\bar{\cal Q}_{yy}}{4P}(v')^2+\mu\xi^2
    +\mathrm{i}\left(\frac{\lambda^2\xi^2}2-\lambda' v'\xi\right)\right)
 +O({\cal P}/N^3).
 \end{aligned}
```

Tu $`\mu=(\bar{\cal Q}_{\psi\psi}-2\lambda^2)/(4P)`$, a $`\lambda'`$ różniczkuje $`-\bar{\cal Q}_\psi(y,0)/(2P\mathrm{i})`$. Pochodne bierzemy w kontakcie. Pierwszy wyraz w nawiasie daje dokładnie $`e^{-1}`$ w siodle $`\xi^2=\pi(j+1/2)^2/(\lambda F)`$ po przekształceniu Poissona.

Pozostałe współczynniki, także do następnego rzędu i po sześciu pochodnych w $`\xi`$, zmieniają się względem $`s=0`$ przy tych samych $`m,q`$ o najwyżej $`{\cal P}/N^2`$ dla skalarnej amplitudy. Istotnie w częściach A i B zmiany parametrów są $`O({\cal P}/N^2)`$, siodła mają jednostajnie niezerową krzywiznę po przeskalowaniu, a wyrażenia na oknie kosztują co najwyżej potęgi $`a`$. Szybką fazę $`T`$ zachowujemy oddzielnie.

### 6. Porównanie z fazą odniesienia

*Strona 7 w PDF*

Po zastosowaniu części C i D etapu 93 otrzymujemy jednostajnie

```math
 \begin{aligned}
 \delta M&=M_0[-W(T,d_\circ)bb^t+O_1({\cal P}/N)],\\
 M_0&=C_0\nu^2 e^{-m\sigma},\qquad C_0\asymp1,\qquad
 d_\circ=\frac{p}{\sqrt{y_0^2+p^2}}+O(1/a).
 \end{aligned}
```

Istotnie w §5 współczynnik gaussowski przy $`(v')^2`$ ma stałą dodatnią dolną granicę, a $`\mu/\lambda^2\asymp p`$ jak dla $`s=0`$. Stąd te same osłony reszty. Zachowujemy także drugi wyraz etapu 93, gdy jest potrzebny w §10. W $`O_1`$ sumujemy moduły wpisów. Mamy $`\|b\|_1=1+O(1/a)`$.

Punkt użyty w $`T_\star`$ oznaczmy przez $`\rho_\star`$. W normie jednej pochodnej po $`\rho`$, z pominięciem stałej, różnica $`a\phi_{d,s}`$ od funkcji odniesienia po przeskalowaniu przez $`a_\star`$ wynosi $`O({\cal P}/N_\star^2)`$ przez §§2–3 i etap 93 A5. Z dolnej granicy krzywizny

```math
 |\rho_c-\rho_\star|\le{\cal P}/N_\star^2,\qquad
 |T-T_\star|\le{\cal P}/N_\star.
```

Dla każdego dodatniego $`d_\circ`$ suma $`W`$ znika w $`\pi/2+\pi\mathbb Z`$. Ponadto $`\sup|W_T|=O(\ell)`$ przez sumowanie modułów z wagą gaussowską. Z twierdzenia o wartości średniej i $`X\ge1/N_\star`$ wynika

```math
 \boxed{\|\delta M\|_1\le {\cal P}\,X\nu^2e^{-m\sigma}.}
```

### 7. Koszt w wykładniku

*Strona 8 w PDF*

W §§1–6 zachodzi

```math
 m\sigma\ge11A/2-D(A)(h-h_\star)+c\nu s-O(1).
```

Rzeczywiście przez etap 90 §2 i etap 81 §5, z $`\varphi_a`$ etapu 81 §6, mamy jednostajnie w $`\rho`$

```math
 \begin{aligned}
 m\phi_{d,s}(\rho)
 &=11L/4+m\varphi_a(p,\rho;1/2)\\
 &\quad+8\alpha\nu s/\rho+O(1+ms/a^2).
 \end{aligned}
```

Pochodne modelu po $`\alpha`$ są ograniczone, a $`|\alpha-1/2|=O(s/a^2)`$. Na całym przedziale $`[1/100,4]`$ dodatni wyraz pochłania koszt $`O(\nu s/a)`$ z zachowaniem $`c\nu s`$.

Przez definicję $`{\cal Q}_0`$ i §2 mamy

```math
 m\min_\rho\varphi_a(p,\rho;1/2)
 =-D(a)(h-\nu p_0(a))+O(\nu(p-p_0(a))^2).
```

Reszta jest $`o(1)`$. Funkcja $`p_0(a)/a`$ maleje dla dużych $`a`$, zatem $`\nu p_0(a)\ge H_0(m)`$. Ponieważ $`D'(a)=O(1/a)`$, dostajemy

```math
 D(a)(h-H_0(m))=D(A)(h-h_\star)+o(1)
```

przez §1 i $`a=A_m+O(s/a)`$. Pozostaje $`L=2A+o(1)`$ oraz $`m\sigma=m\min\phi_{d,s}-1`$, co kończy dowód. Jeśli $`\nu s\le2`$, we wzorze otwierającym stronę można pisać równość z błędem $`O(1)`$, gdyż

```math
 0\le \nu p_0(a)-H_0(m)\le C\nu s/(a^2\log a)
```

przez osłonę pochodnej $`p_0`$.

## Etap 95. Większe argumenty

### 8. Powyżej krótkiego odcinka

*Strona 9 w PDF*

Przy dużym $`a`$ oraz $`\nu s\ge a^K,\ K\ge2`$ stosujemy etap 90 z

```math
 p_1=p_0(a)+\frac{3a}{\nu D(a)},\quad
 q_1=\left\lfloor\frac m2(1+p_1/a)\right\rfloor,\quad
 \sigma_1=\frac{9L/4+40\log a}{m}.
```

W §§3–4 tamtej pracy, przy $`\widehat p=a(2q_1/m-1)`$ i minimum modelowym $`\rho_1`$ dla $`\widehat p,\alpha=1/2`$, mamy

```math
 m\varphi_a(\widehat p,\rho;1/2)
 \ge -3a+c\nu(\rho-\rho_1)^2-O(1)
```

przez $`\widehat p\le p_1`$, malejące minimum i koszt reszty $`O(a^2/\nu)`$. Przy ograniczonym $`s`$ i $`H=1,\ 1/10\le y\le y_0`$ wracamy do brzegu **etapu 90** obliczanego bez zmiany $`\beta^2`$. Otrzymujemy

```math
 m\log(U/U_{\rm br})\ge
 c\nu(\rho-\rho_1)^2-C(a+ms/a^2).
```

Tu $`11L/4-m\sigma_1=L/2-40\log a`$. Przez $`2LU_{\rm br}\asymp a`$ i $`e^t-1\ge t`$

```math
 {\cal Q}+P^2\ge16s+c'(\rho-\rho_1)^2-C'(a/\nu+s/a).
```

Z $`\nu s\ge a^2`$ zostaje co najmniej $`8s+c'(\rho-\rho_1)^2`$. W szczególności wystarcza to do osłony etapu 90 §4 z $`\delta=\log a/\nu`$. Dla dużego $`s`$ oraz $`L>3a`$ tamte osłony działają bez zmian. W §§5–8 etapu 90 dostajemy zatem ścisłe znaki do $`q_1+1`$.

## Etap 95. Wniosek

### 9. Jeden poziom całkowań na całej półosi

*Strona 10 w PDF*

Niech

```math
 h=\left\lfloor h_\star+
 \frac{3A/2-\log X}{D(A)}-B\right\rfloor,\qquad m=2n-h
```

dla stałej $`B>0`$. Ponieważ $`\log N_\star=A+O(1)`$, jesteśmy w zakresie §1. Ustalamy $`K=2`$. W krótkim przedziale §§6–7 i $`\log\nu=L+\log\pi`$ dają

```math
 \|\delta M\|_1
 \le C A^{C'} X\exp[D(A)(h-h_\star)-3A/2-c\nu s]
 \le C A^{C'} e^{-B D(A)}.
```

Stałe można wybrać na całym zakresie §1 niezależnie od $`B`$. Bierzemy $`B>C'+2`$. Zmiana ma normę $`o(1)`$. Każdy blok początkowy w porządku rosnących stopni zachowuje znak wyznacznika przez interpolację od macierzy diagonalnej z wpisami $`(-1)^i`$.

W §8 stopień $`q_1`$ wystarcza do $`n`$, gdyż

```math
 \nu p_0(a)+3a/D(a)\ge H_0(m)+3A_m/D(A_m)>h.
```

Pierwsza nierówność wynika z ujemnej pochodnej lewej strony względem $`a`$ przy stałym $`m`$. Składnik ujemny ma moduł rzędu $`m/(a^2\log a)`$, a drugi kosztuje $`O(1/\log a)`$. Druga nierówność wynika z §1 i $`-\log X\le A+O(1)`$.

Obszary I–II mają wcześniejszą jednolitą nadwyżkę rzędu jak w etapie 90 §9. Kryterium etapu 81 §1 daje zatem $`m(r)\le m`$. Stąd $`2r-m(r)\ge h+2`$, co wraz z górną granicą etapu 94 dowodzi wzoru ze strony tytułowej.

## Etap 95. Drugi dowód przy zerze

### 10. Dwa argumenty na tym samym poziomie

*Strona 11 w PDF*

Zmienimy teraz argument zamiast przechodzić między sąsiednimi poziomami $`h`$ w części o rezonansie etapu 94. Możemy przyjąć $`q=n`$ lub $`q=n-1`$ z $`m=2q-h`$. Wtedy $`m-m_\star=O(A/\ell)`$ jak poprzednio i §§1–7 działają bez innych zmian. Indeks $`0`$ w $`a_0=A_m,\ N_0=\sqrt{m/a_0}`$ oznacza wartość dla $`s=0`$. Porównamy argumenty $`0`$ i $`s_1=N_0^{-2}`$.

Z etapu 93 A5 i §3 z dokładnością do stałej niezależnej od $`\rho`$

```math
 a\phi_{d,s_1}(\rho)-a_0\phi_{d,0}(\rho)
       =4s_1/\rho+o(s_1)
```

w normie dwóch pochodnych. Rzeczywiście zmiany $`1/a,\alpha,p`$ wynoszą $`o(s_1)`$ przez §2. Część zależna od $`\rho`$ po wyłączeniu jawnego $`8\alpha s_1/\rho`$ jest analityczna w tych parametrach z poprawką analityczną rzędu $`1/m`$ i błędem $`O({\cal P}/m^2)`$. Wyrażenia $`a{\cal C},a{\cal C}_1`$ są regularne przy $`1/a=0`$ przez znikanie w zerze argumentu.

W obu minimach krzywizna przeskalowanej funkcji dąży do $`1/y_0`$. Z różnicy pierwszych pochodnych i §4

```math
 \begin{aligned}
 \rho_c(s_1)-\rho_c(0)&=(4/y_0+o(1))s_1,\\
 T(s_1)-T(0)&=-\frac{\pi/y_0^{5/2}+o(1)}{N_0}.
 \end{aligned}
```

W ostatnim wzorze użyliśmy $`\alpha-1/2=o(s_1)`$ i $`N/N_0-1=o(s_1)`$. Z etapów 93 D5–D6 i §§5–6 zmiany $`d_\circ,\ b_*`$ mają odpowiednio osłony $`{\cal P}/N_0^2,\ {\cal P}/N_0`$.

### 11. Wybór argumentu i parzystości

*Strona 12 w PDF*

Niech $`X\le A^P/N_\star`$ dla ustalonego wykładnika $`P`$. Z części o zerach etapu 94 we wszystkich rozpatrywanych punktach $`W_T`$ ma ten sam znak i $`|W_T|\asymp w_A`$, gdzie

```math
 w_A=\ell^{3/2}A^{-\pi^2 y_0/(16(y_0-1))}.
```

Kładziemy $`J=-N W(T,d_\circ)+b_*,\ \lambda_M=M_0/N`$. Z §10 oraz etapu 93 D6

```math
 |J(q,s_1)-J(q,0)|\ge c w_A .
```

Zmiana $`N,d_\circ,b_*`$ kosztuje najwyżej $`{\cal P}/N_0`$, a zmiana $`T`$ daje tezę przez twierdzenie o wartości średniej. Dla każdej z dwóch reguł wyboru argumentu $`s=0`$ lub $`s=N_0^{-2}`$ przejście $`q=n\to n-1`$ przy stałym $`h`$ zmienia $`J`$ o $`o(w_A)`$. Dla zera wynika to z etapu 94. Dla drugiej reguły dodajemy §10, gdzie współczynnik przesunięcia fazy ma tę samą granicę dla obu $`q`$. Zmiana $`d_\circ`$ lub $`b_*`$ nadal kosztuje najwyżej $`{\cal P}/N_0`$ w $`J`$.

Stąd przy jednym z dwóch wyborów argumentu mamy $`|J|\ge c' w_A`$ i wspólny znak dla obu $`q`$. Wybieramy $`(-1)^q J<0`$. Macierz z etapu 93 ma postać

```math
 S+\lambda_M(Jbb^t+bv^t+vb^t)+M_0R,
 \qquad S_{ii}=(-1)^{q-i}.
```

Indeks $`i`$ liczymy od najwyższego stopnia. Mamy $`v_0=0,\ \|v\|_1=O(w_A/A)`$, a $`\|R\|_1\le{\cal P}/\nu`$.

### 12. Jak opanować skok skali

*Strona 13 w PDF*

Przy $`h=h_\star+5A/(2D(A))+O(1)`$ oba argumenty §10 dają przez §7

```math
 \lambda_M w_A\asymp Z_h,\qquad
 Z_h=w_A\exp[D(A)(h-h_\star)-5A/2] .
```

Stałe porównania są jednostajne na zakresie §1. Wybieramy najmniejsze całkowite $`h`$ z $`Z_h\ge B_1`$, gdzie $`B_1`$ jest ustaloną dużą stałą. Wówczas

```math
 B_1\le Z_h\le C B_1 A
```

przez $`e^{D(A)}\asymp A`$. Mamy wymagany zakres $`h`$, gdyż $`\log w_A=O(\ell)`$. W szczególności $`\|M_0 R\|_1\le{\cal P}/N`$.

Redukcja wyznacznika do dwóch wymiarów z etapu 94 po wyborze znaku w §11 wymaga jedynie

```math
 |J|/w_A>C'\left(Z_h^{-1}+A^{-2}+Z_h/A^2\right).
```

Ostatni składnik odpowiada części kwadratowej wyznacznika. Mimo skoku o czynnik rzędu $`A`$ jest on $`O(B_1/A)`$. Najpierw ustalamy $`B_1>3C'/c'`$, a następnie bierzemy dostatecznie duże $`A`$. Otrzymujemy $`F_{q+1}<0`$ dla jednego z obu rzędów. Stąd $`m(r)>2q-h`$ i

```math
 2r-m(r)\le h_\star+5A/(2D(A))+O(1).
```

W zakresie $`X\le A^P/N_\star`$ jest to górna granica ze strony tytułowej. Ten wariant korzysta z ruchu fazy przy zmianie $`q`$ tylko dla zachowania znaku po zmianie parzystości. Nie wymaga dolnej granicy tego ruchu ani żadnego porównania faz na różnych poziomach $`h`$.

## Etap 95. Konsekwencje

### 13. Wszystkie wartości graniczne poprawki

*Strona 14 w PDF*

Niech $`g(r)`$ będzie funkcją analitycznego modelu z etapu 83, we współrzędnych etapu 90 §10. Wówczas z tego paragrafu i §9 powyżej

```math
 \frac{\Delta-g(r)}{\log r/\log\log r}
   =\frac34-\frac{\log X}{2A}+o(1).
```

Rzeczywiście $`g(r)-h_\star=o(1)`$, $`A\sim(\log r)/2`$ i $`D(A)\sim\log\log r`$. Ponieważ $`1/N_\star\le X\le\pi/2`$, wszystkie punkty skupienia lewej strony leżą w $`[3/4,5/4]`$. Z etapu 94 C3 na zbiorze gęstości 1 iloraz dąży do $`3/4`$. Nie oznacza to zbieżności ciągu.

**Każdy punkt przedziału jest osiągany jako granica podciągu.** Dla $`0\le b\le1`$ rozwiązujemy w rzeczywistym $`r`$

```math
 T_\star(r)=(k+1/2)\pi+e^{-bA(r)}
```

przy kolejnych dużych całkowitych $`k`$. Rozwiązania istnieją i są jednoznaczne, gdyż lewa strona rośnie do nieskończoności, a prawa nie rośnie. Zaokrąglamy każde rozwiązanie do najbliższego całkowitego $`r_k`$. Przez etap 94 C3 błąd fazy jest

```math
 O(1/(A N_\star))=o(e^{-bA}),
```

a zmiana $`A`$ jest $`O(1/r)`$. Zatem $`-\log X(r_k)/A(r_k)\to b`$, co daje $`3/4+b/2`$. W szczególności jedna stała przy $`\log r/\log\log r`$ nie wystarczy do przybliżenia z błędem niższego rzędu dla wszystkich $`r`$. Wniosek jest warunkowy na tych samych zasadach co §9.

### 14. Liczność bliskich przejść przez zero

*Strona 15 w PDF*

Dla ustalonych $`0\le b\le1,\ 0<c<\pi/2`$ oraz wystarczająco dużego stałego $`r_0`$ zachodzi

```math
 \#\{r_0\le r\le R:\ x_\star(r)\le c e^{-bA(r)}\}
 \sim\frac{2c}{\pi(1-b/2)}R e^{-bA(R)}.
```

To rachunek dla fazy odniesienia, niezależny od przeniesienia znaków.

Dzielimy oś $`T_\star`$ na okresy $`[k\pi,(k+1)\pi]`$. Przeciwobraz jednego okresu ma długość rzędu $`r/T_\star`$, gdzie $`r`$ można wziąć w środku tego przeciwobrazu. Wynika to z $`T_\star'\sim T_\star/(2r)`$ przez całkowanie pochodnej logarytmicznej. Na takim odcinku ilorazy dowolnych dwóch wartości $`T_\star'`$ oraz $`e^{-bA}`$ dążą do 1. Ściskając zmienną szerokość między jej minimum i maksimum, dostajemy długość dopuszczalnej części równoważną

```math
 \frac{2c}{\pi}\int_{\text{odcinek}} e^{-bA(t)}\,dt .
```

Przy liczeniu punktów całkowitych to samo ściśnięcie kosztuje dodatkowo $`O(1)`$ na okres. Nawet przy $`b=1`$ długość ta ma rząd $`A`$ i rośnie do nieskończoności. Niepełny końcowy okres kosztuje najwyżej $`O(1+R e^{-bA(R)}/T_\star(R))`$. Wreszcie $`2(t-1)=\pi A e^{2A}`$ i podstawienie $`A`$ dają

```math
 \int_{r_0}^R e^{-bA(t)}\,dt
   \sim R e^{-bA(R)}/(1-b/2).
```

Sumując pełne okresy, dostajemy wzór. Jest to częstość warunku na $`x_\star`$. Ograniczony błąd w §9 nie identyfikuje dokładnej liczby całkowań na każdym z tych rzędów.
