# Pierwsza poprawka w skali odwrotności logarytmu

[Wersja ze składem matematycznym (PDF)](Sra_etap73.pdf) · [Źródło (TeX)](Sra_etap73.tex) · [Kod i instrukcja](README.md)

**Etap 73**  ·  15 grudnia 2026  ·  Projekt dowodu do niezależnego audytu

Niech $`m(r)`$ będzie minimalną liczbą całkowań jądra Sry z §1. Piszemy

```math
 R=\log r,\quad L_r=\log R,\quad y_0=\frac{\pi}{2\sqrt2},\quad
 d=y_0-1,\qquad X_r=L_r-\log y_0 .
```

Model etapu 72 wyznacza jedyne dodatnie rozwiązanie równania

```math
 Xz=\sqrt{y_0^2+z^2}-1-z\operatorname{arsinh}(z/y_0),\qquad X>0.
```

**Twierdzenie warunkowe.** Przy wynikach wcześniejszych prac wyszczególnionych w §1, dla całkowitych $`r\to\infty`$,

```math
 \boxed{\displaystyle
 \frac{(2r-m(r))R}{4r}
 =z(X_r)+\frac{d}{R}
                +O\left(\frac{1}{R L_r}\right).} \tag{1}
```

Równoważnie

```math
 2r-m(r)=\frac{4r}{R} z(X_r)
       +(\sqrt2\,\pi-4)\frac{r}{R^2}
       +O\left(\frac{r}{R^2 L_r}\right).
```

Przy tych założeniach dla dostatecznie dużych rzędów pełny model z etapu 72 zaniża liczbę zaoszczędzonych całkowań. Główny współczynnik tej różnicy to $`0{,}442882938158\ldots`$. W §§23–24 określamy, ile wyrazów szeregu modelu wystarcza do rozróżnienia nowej poprawki.

**Najważniejszy krok.** W skali pomocniczej ograniczamy błąd z obu stron do $`O(1/(A\log A))`$. Dopiero wtedy przeliczenie na rząd $`r`$ daje współczynnik w (1). Samo rozwinięcie zmiennej w wyniku etapu 72 nie wystarczało.

Dowód nie zakłada RH. Nadal wymaga niezależnego sprawdzenia przesłanek i nowych oszacowań. Nie ma formalizacji w Lean ani progu liczbowego dla $`r`$.

## Etap 73. Punkt wyjścia

### 1. Definicje i założenia

*Strona 2 w PDF*

Dla $`t\ge0,\ x_j=\pi j^2 e^{4u}`$ przyjmijmy

```math
 \Phi(u)=e^u\sum_{j\ge1}x_j(2x_j-3)e^{-x_j},\qquad
 S(t)=\Phi(\sqrt t),\quad If(t)=\int_t^\infty f(v)\,dv .
```

Kładziemy $`a_m=I^mS`$ dla $`m\ge0`$, $`a_{-k}=(-1)^k S^{(k)}`$ dla $`k>0`$. Niech $`m(r)`$ oznacza najmniejsze całkowite $`m\ge0`$ takie, że

```math
 \epsilon_j\det[a_m(u_i+v_k)]_{i,k=1}^j\ge0,\qquad
 \epsilon_j=(-1)^{j(j-1)/2}
```

dla $`1\le j\le r`$ i dwóch ściśle rosnących ciągów nieujemnych węzłów. Piszemy

```math
 \Delta(r)=2r-m(r),\qquad
 F_j(m;t)=\epsilon_j\det[a_{m-i-k}(t)]_{0\le i,k<j},\quad F_0=1 .
```

Dla $`m\ge m(r)`$ mamy $`F_j\ge0`$ do $`j=r`$ przez całkowanie i zlanie węzłów. Ścisłe znaki na całej półosi do $`j=r`$ na poziomie $`m`$ wystarczają do $`m(r)\le m`$.

**Zależności w wersji f5eb15c.** Przyjmujemy kryterium IV §4 etapu 65, wyniki I (1) i II (1) dla ograniczonego parametru $`m/(\pi e^{4\sqrt t})`$, rozwiązanie pomocnicze, osłony blokowe i pierwszy kontur z III wraz z ich rozwinięciami w etapach 66, 70 i 72. W §§3–6 kontrolujemy wymagane zmiany. Z etapu 70 §13 bierzemy także normalizację pierwszego momentu w zerze.

Z etapów 69–72 korzystamy z tożsamości wielomianowych, rekurencji dla znaków, transformacji theta i jej lokalnych osłon. Poniżej podajemy konkretne odwołania. Oszacowania zależne od rosnących parametrów wyprowadzamy na nowo. Z etapu 72 §§22–23 bierzemy szereg funkcji modelowej. Wynik (1) etapu 72 służy wyłącznie do porównania dokładności.

### 2. Błąd, który trzeba uzyskać

*Strona 3 w PDF*

Oznaczmy $`b=\pi/8,\ \sigma=2\sqrt2,\ P=\pi/2`$, zatem $`y_0=b\sigma=P/\sqrt2`$. Dla $`v\ge0`$ i dużego $`a`$ piszemy

```math
 \begin{aligned}
 {\cal F}(v)&=\sqrt{y_0^2+v^2}-1-v\operatorname{arsinh}(v/y_0),\\
 X(a)&=\log(2a/y_0),\quad \ell_a=\log a,\quad z_a=z(X(a)),\\
 {\cal R}_a(v)&={\cal F}(v)-X(a)v .
 \end{aligned}
```

Mamy $`{\cal F}(0)=d,\ {\cal F}'(v)=-\operatorname{arsinh}(v/y_0)`$, więc zero $`z_a`$ jest jedyne i $`z_a\sim d/\ell_a`$. Dla $`m>0`$ niech $`\pi A_m e^{2A_m}=m`$. Ustalamy

```math
 \begin{gathered}
 n=r-1,\quad M=2n,\quad A=A_M,\quad\ell=\log A,\\
 \nu=M/A=\pi e^{2A},\qquad U=\nu/A,\qquad w=4U .
 \end{gathered}
```

Naszym głównym celem jest

```math
 \boxed{\displaystyle \Delta(r)=\nu z_A+O(U/\ell).} \tag{2}
```

Różnica $`U/\ell`$ w liczbie całkowań oznacza zmianę rzędu $`U`$ w wykładniku $`\nu{\cal R}_A`$. W szczególności czynniki wielomianowe w $`\nu`$ są dopuszczalne, gdyż $`\log\nu=o(U)`$. W etapie 72 błąd w (2) był rzędu co najwyżej $`\nu A^{-1/40}/\ell`$, za dużego dla (1).

**Plan.** W dolnej granicy stosujemy zapas rzędu $`1/a`$ w skalowanej fazie. W górnej przenosimy koszt zależny od $`t`$ do całki Laplace’a, a przybliżenie jądra rozkładamy wzdłuż drogi zmieniającej zarówno stopień, jak i poziom całkowania. Zamknięty okrąg z §17 daje jednocześnie tłumienie dla niższych stopni i dla częstotliwości powyżej $`\sigma\nu`$.

## Etap 73. Dolna granica

### 3. Mniejszy zapas na blokach

*Strona 4 w PDF*

W §§3–6 stosujemy siodło z III §2

```math
 m=\pi a e^L,\qquad 16t=L^2-2La,\quad \alpha=a/L\in(0,1/2].
```

Litera $`L`$ jest tu parametrem siodła. Dla stałych $`D,B>0`$, wybranych w tej kolejności, przyjmujemy

```math
 \delta_a=D/a,\quad p(a)=z_a-\frac{B}{a\ell_a},\quad
 \tau=1+p(a)/a,\; N=\tau m,\quad
 \varepsilon=p(a)\log2+2\delta_a .
```

Poniżej $`p=p(a)`$. Przy ustalonych stałych i dostatecznie dużym $`a`$ mamy $`p>0,\ p\ell_a\to d`$. Dla $`a^{-3}\le\theta\le P`$, $`s\in[0,1/2]`$ stosujemy etap 72 §4 z tymi parametrami

```math
 \begin{aligned}
 \beta(s)&=s/(1-s)-2\log(1-s),\quad r^0(s)=\arcsin((1-2s)\sin\theta),\\
 a_s&=1+\big[-\beta(s)(1-r^0(s))_+/2+p/(2(1-s))+\delta_a\big]/a,\\
 r(h)&=a^{-6}+\int_h^{1/2}\frac{a_s\,ds}{\sqrt{s(1-s)+\tfrac14\cot^2\theta}} .
 \end{aligned}
```

Dla $`R_\theta=\theta[1-(K(\theta)-\varepsilon)/a]`$, z $`K`$ z etapu 70 §3, mamy

```math
 R_\theta-r(0)\ge\theta\delta_a/a-a^{-6}
                    \ge D\theta/(2a^2).
```

W szczególności dwie pochodne kosztują $`O_D(a^{10})`$. W osłonie kontrakcji z etapu 72 §4 otrzymujemy na każdym bloku

```math
 1-2D/a^2+O(a^{-2})\le1-D/a^2
```

po wyborze dużego $`D`$. Stała reszty jest wspólna dla $`0\le p,\delta_a\le1`$, bo rozwinięcie tamtego iloczynu używa tylko tych ograniczeń, gładkości $`\beta`$ i wahania $`r^0`$ rzędu $`1/a`$. Błąd nieliniowy $`O(a^{-3})`$ z etapu 70 §6 mieści się w tym zapasie. Absorpcja kosztuje $`O(a^2)`$ na blok, więc dodatkowy logarytm kosztu po zdjęciu wag pozostaje $`a^{10}+O(a^2\log^2m)=o(m/a^2)`$.

### 4. Odległość od brzegu pasa

*Strona 5 w PDF*

Niech $`\rho=\cos\theta,\ y=a\theta,\ \theta_1=a^{-1/2},\ y_b=1/10`$. Dla $`|x|\le R_\theta`$ bierzemy

```math
 \begin{aligned}
 V&=x+[(e^{-x}-1)/2+\alpha x]/a,\quad v=a(1-V/L)e^V,\\
 u&=v-a\rho(1+cx/a),\qquad Q=(L-V)^2-2La\rho(1+cx/a).
 \end{aligned}
```

Stosujemy drogę (4) etapu 72 z nowymi $`\theta_1,\delta_a`$. Powyżej $`\theta_1`$ zostaje $`c=0{,}124-0{,}020\rho+1/2-\alpha`$. Przy $`\theta_1`$ zmieniamy $`c`$ liniowo. Poniżej stosujemy kolejno

```math
 c=\begin{cases}
 d-\delta_a+1/2-\alpha &y_0\le y\le a\theta_1,\\
 \min\{1,c_*(y)-\delta_a+1/2-\alpha\}& y_b\le y\le y_0,\\
 1 & a^{-2}\le y\le y_b,
 \end{cases}\qquad
 c_*(y)=\frac{y_0^2+y^2}{2y}-1.
```

Na pierwszym odcinku i łączniku etap 72 §6 daje przy $`\alpha=1/2`$ osłonę $`P-\sqrt2 D/a+O(\theta_1^2+1/a)`$ dla $`|\Im\sqrt Q|`$. Ponieważ $`\theta_1^2=1/a`$, wystarczy duże $`D`$. Na drugim końcu $`\alpha=0`$ osłona to $`O(\theta_1)`$. Wklęsłość pierwiastka w oszacowaniu pasa daje ten sam zapas pomiędzy końcami.

Dla $`y_b\le y\le y_0`$ i ograniczonego $`t`$ z etapu 72 §6

```math
 \Re Q+P^2-(\Im Q)^2/(4P^2)\ge 4yD/a-O(1/a).
```

Stałą można wybrać przed $`D`$. Dla $`L\le3a`$ mamy $`|Q-16t|\le C`$ z bezwzględnym $`C`$ przez $`|c|\le1`$. Zatem wystarczy badać $`t`$ na ustalonym zwartym odcinku, bo dalej $`|\Im\sqrt Q|\le C/(4\sqrt t)`$. Przy $`L>3a`$ mamy $`|\Im\sqrt Q|=O(1/a)`$. Pozostałe kąty obejmuje etap 72 §6. Po zwiększeniu $`D`$ na całej drodze mamy $`|\Im\sqrt Q|\le P-\kappa/a`$ dla pewnego $`\kappa>0`$.

### 5. Rozdzielenie małych kątów

*Strona 6 w PDF*

Dla $`f=-\log\sin\theta`$ i $`\Re\sqrt Q\ge0`$ kładziemy

```math
 G=\log\sin\theta-\log|u/v|-
             \Re(e^{-V}-e^{\sqrt Q-L})/a .
```

W punkcie $`u=0`$ przyjmujemy $`G=+\infty`$. Z etapu 70 (6) dla małych kątów mamy $`aG\ge c-\varepsilon-C(\theta+1/a)`$. Ponieważ $`\theta_1=a^{-1/2}`$, potraktowanie całego błędu jako $`O(1/a)`$ byłoby niedopuszczalne.

**Blisko minimum.** Dla $`y_b\le y\le 2y_0`$ z $`c\ne1`$ mamy przez etap 72 (3)

```math
 \begin{aligned}
 aG-pf &\ge {\cal R}_a(p)-3D/a-O(1/a)\\
       &\ge (B-3D-C_1)/a .
 \end{aligned}
```

Rzeczywiście $`f=\ell_a-\log y+O(\theta^2)`$, a minimum $`c_*(y)+p\log(y/y_0)`$ wynosi $`{\cal F}(p)`$. Przy $`y\ge y_0`$ wystarcza zamiast $`c_*(y)`$ stała $`d`$. Ponadto $`{\cal R}_a(z_a)=0`$ i $`-{\cal R}'_a\ge X(a)>\ell_a`$. Wybieramy $`B>3D+C_1+1`$.

**Dalej od minimum.** Dla $`2y_0\le y\le a\theta_1`$ poniżej łącznika po podstawieniu $`c\ge d-D/a`$ mamy dodatkowy zapas $`p\log2`$, bo $`p\log(y/y_0)\ge p\log2`$ i $`d\ge{\cal F}(p)`$. Zapas ten dominuje $`O(\theta_1+1/a)`$. Przy $`c=1`$ i $`y\le y_0`$ wystarcza $`3d<1`$. Dla $`\theta\ge\theta_1`$, także na łączniku, gdy $`\theta\to0`$, koszt $`pf`$ jest najwyżej $`d/2+o(1)<0{,}104`$.

Pozostałe kąty obejmuje etap 70 §10 jak w etapie 72 §7. W efekcie na całej drodze zmiany końca, z pewną stałą $`\kappa'>0`$,

```math
 G\ge(\tau-1)f+\kappa'/a^2. \tag{3}
```

### 6. Znaki z zapasem potrzebnym w górnej granicy

*Strona 7 w PDF*

W etapie 72 §8 używamy teraz (3) oraz §§3–4. Pierwszy kontur pozostaje ten sam, bo $`\varepsilon<0{,}003`$ dla dużych $`a`$. Droga ma długość $`O(a)`$, a zmiana $`f`$ na kroku kątowym długości do $`a^{-7}`$ jest $`O(a^{-4})`$. Błąd względny pojedynczej zmiany jest zatem najwyżej $`e^{-Nf-\kappa''m/a^2}`$ przez III §§15–16. Koszty z §3, liczba kroków i pochodne na promieniu $`a^{-6}`$ zostawiają błąd wykładniczo mały. Rozwiązanie pomocnicze różniczkujemy osobno na stałym dysku. W konsekwencji dla

```math
 J(a)=p(a)/a,\qquad 0\le i\le\lfloor m(1+J(a))/2\rfloor
```

mamy $`F_{i+1}>0`$ i dla $`i\ge1`$ wzór (3) etapu 70 wraz z pierwszą pochodną i resztą $`O(a^{-2})`$.

**Ujednolicenie.** Funkcje $`p,J`$ są ostatecznie malejące i dodatnie. Istotnie

```math
 a\frac{d z_a}{da}=-\frac{z_a}{X(a)+\operatorname{arsinh}(z_a/y_0)}
 \sim -d/\ell_a^2 ,
```

a $`a`$ razy pochodna poprawki w $`p`$ ma rząd $`O(1/(a\ell_a))`$. Mamy $`a\le A_m`$ i $`m/(\pi e^{4\sqrt t})\le a e^{2a}`$. W zakresie ograniczonego ilorazu stosujemy I–II z §1. Na całej półosi dostajemy ścisłe znaki do $`1+\lfloor m(1+J(A_m))/2\rfloor`$.

Ustalmy $`B_0=B+10`$ i $`v_0=z_A-B_0/(A\ell)`$. Dla $`m=2r-\lfloor\nu v_0\rfloor`$ mamy $`m\le M,\ m/M=1+O(1/(A\ell))`$, więc

```math
 mJ(A_m)\ge mJ(A)=\nu[p(A)+O(1/(A\ell^2))]\ge 2r-m .
```

Z kryterium wrońskianowego wynika

```math
 \Delta(r)\ge\nu z_A-B_0 U/\ell-1. \tag{4}
```

## Etap 73. Wielomiany

### 7. Obszar znaków na przedziale do A

*Strona 8 w PDF*

Dla stałej $`H>0`$, którą ustalimy w §19, bierzemy

```math
 \begin{aligned}
 h_0&=2\lfloor\nu v_0/2\rfloor,\quad h=\lceil\nu z_A+H U/\ell\rceil,\quad
 m_0=M-h_0,\\
 s&=h-h_0=(B_0+H)U/\ell+O(1),\qquad T=A .
 \end{aligned}
```

W szczególności $`s=o(U)`$ dla każdej ustalonej $`H`$. Dla liczb całkowitych $`j,m`$ piszemy

```math
 {\cal D}_a=\{0\le j\le n,\quad m_0-2a\le m\le m_0,\quad
                       m-j\ge n-h_0-a\}.
```

Załóżmy dla sprzeczności na podciągu rzędów

```math
 F_j(m;t),F_{j+1}(m;t)\ge0\qquad
 ((j,m)\in{\cal D}_{s+1},\ 0\le t\le T). \tag{5}
```

Na gęstym zbiorze punktów wszystkie znaki są ścisłe przez etap 69 §2.

**Zakres znany z §6.** Dla wszystkich wskazanych $`m`$ aż do $`i=q_m=\lfloor(m+h_0)/2\rfloor`$ mamy ścisłe znaki i osłony pochodnych. W istocie $`mJ(A_m)\ge mJ(A)>h_0`$ przez ten sam rachunek co przy (4). Dla $`0\le t\le A`$ siodło z §3 spełnia $`a=A_m+O(t/A)`$, $`L=2A_m+O(t/A^2)`$.

Piszemy $`P_i=w^{m-2i}F_{i+1}/F_i,\ B_i=P_i/P_{i-1},\ D_i=-w^{-1}\partial_t\log P_i`$. Z etapu 72 §9, przy $`u=i/m,\ w_m=4m/A_m^2,\ E_t=(1+t)/A^2`$,

```math
 \begin{aligned}
 B_i&=(w_m/w)^2 u(1-u)[1+(\beta(u)-1)/A_m+O(E_t)],\\
 D_i&=(w_m/w)[1-2u+(2u-(1-2u)\log(1-u))/A_m+O(E_t)] .
 \end{aligned} \tag{6}
```

Pierwszy wzór dotyczy $`i\ge1`$. Błąd zapisujemy punktowo, bo zmiana $`8m/(La)`$ względem $`w_m`$ jest względnie $`O(E_t)`$, a przyrosty $`D_i`$ sumujemy przy tym samym $`t`$.

### 8. Punktowy koszt norm i zmiany poziomu

*Strona 9 w PDF*

Dla funkcjonału $`{\cal L}_m^t(X^i)=w^{m-i}a_{m-i}(t)`$ oznaczmy przez $`Q_j^{m,t}`$ wielomian moniczny ortogonalny do niższych potęg. Jego podpisana norma wynosi $`(-1)^jP_j`$. Piszemy $`R_j(m;t)=(-1)^jQ_j^{m,t}(-1)`$, $`R_j^*=R_j(m_0;0)`$.

Dla $`q=\lfloor m/2\rfloor`$ z etapu 69 §5 i (6)

```math
 \log P_q\le-\nu+O(\log M+M E_t+|M-m|/A)
                   \le-\nu+C U(1+t).
```

Tutaj $`a_m(t)\le a_m(0)`$, $`\log(w_m^m a_m(0))=m-m/A_m+O(\log m)`$ i $`\int_0^{1/2}(\beta(u)-1)\,du=0`$. Dla $`q<i\le q_m`$ zachodzi $`B_i=(1/4)(1+O(1/A))`$. Mnożenie przez $`h_0/2`$ takich czynników daje $`-h_0\log2+O(h_0/A)`$ w logarytmie. Cofanie do mniejszych stopni dodaje najwyżej $`C(n-j)`$ jak w etapie 72 §10.

W rekurencji $`R_{i+1}=(1+D_i)R_i+B_iR_{i-1}`$ do $`q_m`$ niezerowe współczynniki są dodatnie. Z (6) zmieniają się względem $`m_0,0`$ względnie o $`O(s/M+E_t)`$. Po $`n`$ krokach daje to koszt $`O(s+U(1+t))`$ w logarytmie.

**Brzeg.** Dla $`2j>m+h_0`$ stosujemy etap 72 §11 z większym obszarem $`{\cal D}_{s+1}`$ w dowodzie dodatniości $`R_j`$. W mniejszym $`{\cal D}_s`$ mamy dostęp do $`R_j(m-1;t)>0`$ i porównujemy $`P_j/R_j`$ z $`P_{j-1}/R_{j-1}`$ na poziomie $`m-1`$. Kończymy w stopniu $`m-j+h_0\ge n-s`$. Stosunki sąsiednich $`R_j^*`$ są ograniczone z obu stron. Stąd na $`{\cal D}_s`$

```math
 \begin{aligned}
 R_j&\ge R_j^*\exp[-C(s+U(1+t))],\\
 P_j&\le\exp[-\nu-h_0\log2+C(s+U(1+t)+n-j)].
 \end{aligned} \tag{7}
```

### 9. Pochodne i waga wykładnicza

*Strona 10 w PDF*

Ustalmy $`Q=Q_n^{m_0,0}`$, $`g(t)={\cal L}_{m_0}^t(Q^2)`$. Wykażemy na $`[0,T]`$

```math
 |g^{(j)}(t)|\le w^j e^{-\nu-h_0\log2+C_g U(1+t)}
       \qquad(0\le j\le s). \tag{8}
```

Ważne, że $`C_g`$ można ustalić przed wyborem $`H`$. Próg dla $`n`$ może zależeć od $`H`$. W (6)–(7) wystarcza $`s\le U`$ i $`|M-m|=O(\nu/\ell)`$ ze stałą niezależną od $`H`$ dla dużych $`n`$.

Z etapu 71 §10 mamy $`Q=\sum_i c_i(t) Q_i^{m_0,t}`$, $`|c_i(t)|\le(Cwt)^{n-i}/(n-i)!`$, przez różniczkowanie ortogonalności. Dla $`m=m_0-j`$ kładziemy $`Q_i^{m_0,t}=\sum_k V_{ik}Q_k^{m,t}`$. Mamy $`0\le i-k\le j`$ i

```math
 \sum_k|V_{ik}|R_k(m;t)=R_i(m_0;t).
```

Z (7) i §8 dostajemy $`|V_{ik}|\le e^{C(s+U(1+t))}`$. Wobec tego dla każdej ustalonej $`C'>0`$

```math
 \sum_k e^{C'(n-k)}\left|\sum_i c_iV_{ik}\right|
 \le (s+1)e^{C(s+U(1+t))+C's+Cwt e^{C'}} .
```

Stosując (7) do $`(-1)^jg^{(j)}=w^j\sum_k(-1)^kP_k(m;t)(\sum_i c_iV_{ik})^2`$, dostajemy (8) na gęstym zbiorze, a następnie przez ciągłość.

**Różnica wobec etapu 72.** Po przyjęciu $`c=K U`$, $`K>C_g+1`$, dla $`F=g^{(s)}{\bf1}_{[0,T]}`$ mamy na prostej $`\Re P'=c`$

```math
 |{\cal L}F(P')|\le\int_0^T e^{-ct}|g^{(s)}(t)|\,dt
 \le w^s e^{-\nu-h_0\log2+C_g U}. \tag{9}
```

Użycie supremum po $`t`$ przed całkowaniem kosztowałoby w logarytmie rząd $`\nu`$. Waga zostawia koszt rzędu $`U`$.

## Etap 73. Odtwarzanie jądra

### 10. Przybliżenie całkowite i reszta

*Strona 11 w PDF*

Dla stopnia $`j`$ i poziomu $`m`$ z dostępnymi ścisłymi znakami w zerze oznaczamy przez $`J_{j,m}`$ macierz mnożenia przez $`X`$ modulo moniczny wielomian ortogonalny stopnia $`j`$ w skali naturalnej, w bazie monicznych wielomianów ortogonalnych niższych stopni. Dla tej skali moment stopnia $`i`$ to $`a_{m-i}(0)`$. Kładziemy

```math
 \begin{aligned}
 \chi_{j,m}(z)&=\det(1-zJ_{j,m}),\quad
 {\cal T}_{j,m}(f)=a_m(0)[f(J_{j,m})]_{00},\\
 S_{j,m}(t)&=\sum_{i\ge0}{\cal T}_{j,m}(X^{m+i})(-t)^i/i! .
 \end{aligned}
```

Niech $`Vf(t)=-\int_0^t f(x)\,dx,\ \chi=\chi_{n,m_0},\ {\cal B}=1/\chi(V)^2`$, gdzie stosujemy szereg potęgowy odwrotności w zerze. Z etapu 71 §12 dla wielomianu Taylora $`P_g`$ stopnia do $`s-1`$ w zerze

```math
 \begin{aligned}
 E(u)&=S_{n,m_0}(u^2)+w^{h_0}({\cal B}V^{h_0}P_g)(u^2),\\
 \Phi(u)-E(u)&=(-1)^s w^{h_0}({\cal B}V^h g^{(s)})(u^2)
                              \qquad(u\in\mathbb R).
 \end{aligned} \tag{10}
```

Odwrotność istnieje na skończonych odcinkach przez $`\|V^i\|\le T^i/i!`$.

Niech $`{\rm CT}_z`$ oznacza wyraz stały w rozwinięciu Laurenta wokół zera. Część z $`P_g`$ w $`E`$ jest sumą dla $`0\le i<s`$ wyrazów

```math
 w^{h_0}(-1)^i g^{(i)}(0)\,
 {\rm CT}_z\frac{z^{h_0+i} e^{-u^2/z}}{\chi(z)^2}. \tag{11}
```

Wynika to z $`V^j1=(-t)^j/j!`$. Taką samą postać uzyskamy dla różnic budujących $`S_{n,m_0}`$. Dzięki temu wszystkie części $`E`$, poza ustalonym wyrazem początkowym, można oszacować na jednym okręgu.

### 11. Droga o zmiennym poziomie i stopniu

*Strona 12 w PDF*

Niech $`j_*`$ będzie dostatecznie dużym stałym indeksem początkowym. Dla $`j_*\le j\le n`$ przyjmijmy

```math
 A^{[j]}=A_{2j},\quad \nu_j=2j/A^{[j]},\quad
 w^{[j]}=4\nu_j/A^{[j]},\quad
 l_j=2\lfloor\nu_j v_0/2\rfloor,\quad m_j=2j-l_j .
```

Mamy $`l_{j_*}=0`$ dla dużych $`n`$, $`l_n=h_0`$ i $`m_n=m_0`$. Ponadto $`l_{j+1}-l_j`$ jest równe 0 lub 2. Rzeczywiście przed zaokrągleniem funkcja $`\nu_j`$ ma pochodną $`4/(1+2A^{[j]})`$ względem rzeczywistego $`j`$, a $`v_0\to0`$.

**Dostępność znaków.** Dla $`a=A^{[j]}`$ mamy $`v_0\le z_a-B_0/(a\log a)`$ przez monotoniczność jak w §6. Gdy $`m_j\le m\le 2j`$, zachodzi

```math
 m J(A_m)\ge m J(a)\ge
 \nu_j(1-v_0/a)p(a)\ge\nu_j v_0\ge l_j .
```

Ostatni zapas wynika z $`p(a)-v_0\ge(B_0-B)/(a\log a)`$ oraz $`v_0p(a)=O((\log a)^{-2})`$. W zerze §6 daje znaki i lokalne osłony aż do stopnia $`j`$.

**Przejście do $`j+1`$.** Gdy $`l_{j+1}=l_j+2`$, zwiększamy stopień przy stałym $`m_j`$. Gdy $`l_{j+1}=l_j\ge2`$, najpierw podnosimy poziom o jeden dwukrotnie przy stopniu $`j`$, potem zwiększamy stopień przy stałym poziomie. Gdy $`l_{j+1}=l_j=0`$, przechodzimy bezpośrednio z $`(j,2j)`$ do $`(j+1,2j+2)`$. Każdy punkt spełnia sprawdzone warunki. Przy podnoszeniu poziomu zapas $`2j-m`$ maleje najwyżej o 2. To ograniczenie będzie istotne w §18.

### 12. Trzy różnice przybliżeń

*Strona 13 w PDF*

Oznaczmy $`W_{j,m}=\sum_{i\ge0}{\cal T}_{j,m}(X^i)z^i`$. Ma ono mianownik $`\chi_{j,m}`$ i licznik stopnia poniżej $`j`$. Pierwsze $`2j`$ współczynników to $`a_{m-i}(0)`$ przez dzielenie wielomianów. Niech

```math
 e_{j,m}=a_{m-2j}(0)-{\cal T}_{j,m}(X^{2j})
     =(-1)^j(w^{[j]})^{2j-m}P_j(m;0),
```

gdzie $`P_j`$ liczymy w skali $`w^{[j]}`$. Jest to norma monicznego wielomianu w skali naturalnej ze znakiem.

Każda różnica końca i początku kroku w §11, obliczona w $`u^2`$, ma postać

```math
 e\,{\rm CT}_z\frac{z^l e^{-u^2/z}}{\chi_1(z)\chi_2(z)}, \tag{12}
```

gdzie mianowniki pochodzą z obu końców tego kroku.

**Zwiększenie stopnia przy $`m`$.** Z etapu 71 (9) mamy $`e=e_{j,m},\ l=2j-m`$. Licznik różnicy $`W_{j+1,m}-W_{j,m}`$ po sprowadzeniu do wspólnego mianownika to $`e_{j,m}z^{2j}`$.

**Podniesienie poziomu z $`m-1`$ do $`m`$.** Zachodzi

```math
 W_{j,m}-a_m(0)-zW_{j,m-1}
  =\frac{-e_{j,m}z^{2j}}{\chi_{j,m}\chi_{j,m-1}} .
```

Po usunięciu mianowników stopień nie przekracza $`2j`$, niższe współczynniki znikają i przy $`2j`$ drugi funkcjonał jest nadal dokładny. Po pomnożeniu przez $`z^{-m}e^{-u^2/z}`$ i wzięciu wyrazu stałego otrzymujemy $`e=-e_{j,m},\ l=2j-m`$.

**Równoczesne zwiększenie obu indeksów przy zerowym zapasie.** Z etapu 69 §10, przez odjęcie dwóch pierwszych momentów i porównanie z $`z^2W_{j,2j}`$, mamy $`l=0`$ oraz $`e=e_{j,2j}-e_{j+1,2j+2}`$.

### 13. Wspólne oszacowania na całej drodze

*Strona 14 w PDF*

Każdy składnik (12) o początkowym stopniu $`j`$ spełnia

```math
 \begin{aligned}
 l_j-2\le l\le l_j,\qquad
 |e|&\le e^{-\nu_j-l\log2+C U} w^l,\\
 \max_{\lambda\in{\rm spec}(J)}|\lambda|&\le C U,\qquad
 \operatorname{tr}J=\nu_j^2+O(\nu^2/A)
 \end{aligned} \tag{13}
```

dla obu macierzy w mianowniku. Dokładniej dla $`a=A^{[j]}`$ i każdego punktu stopnia $`j`$ stosujemy (6) w zerze ze skalą $`w^{[j]}`$ i parametrem $`a`$ zamiast $`A`$. Jest to dozwolone przez §11 oraz $`m=2j-O(\nu_j/\log a)`$. Jak w §8 do $`\lfloor m/2\rfloor`$ norma ma logarytm co najwyżej $`-\nu_j+O(\nu_j/a)`$. Dalej mamy $`\lceil l/2\rceil`$ czynników $`(1/4)(1+O(1/a))`$, także przy nieparzystym $`m`$. To daje pierwszą osłonę, bo $`w^{[j]}\le w`$ i $`\nu_j/a\le U`$. W różnicy dwóch norm dla $`l=0`$ stosujemy sumę modułów.

Sprzężenie diagonalne z etapu 69 §9 daje widmo rzędu $`O(w^{[j]})`$. Sumując na przekątnej $`w_m(1-2i/m+O(1/a))`$ do $`i=j-1`$, otrzymujemy $`\nu_j^2+O(\nu_j^2/a)`$. Używamy monotoniczności $`e^{2a}/a,\ e^{4a}/a`$ dla dużego $`a`$. Zmiana $`j`$ na $`j+1`$ w głównym wyrazie śladu kosztuje $`O(\nu)`$, więc (13) obejmuje także drugi koniec kroku.

Dla (11) przypisujemy $`j=n,\ l=h_0+i`$. Przez (8) przy $`t=0`$ ta sama osłona $`|e|`$ działa po dodaniu $`s\log2=o(U)`$ w wykładniku. Tu $`h_0\le l\le h-1`$. We wszystkich przypadkach

```math
 l_j-2\le l\le k,\qquad k=h-1 . \tag{14}
```

**Reszta dla małych stopni.** Dla dwóch macierzy w (11) albo (12) oznaczmy przez $`S_J`$ sumę ich śladów. Dla dużego $`j_*`$ mamy $`S_J\ge\nu_j^2`$ przez powyższe lokalne oszacowanie śladu. Sumując po obu widmach z krotnościami, dostajemy

```math
 \sum_\lambda |\lambda|^2
   \le C(j+1)(w^{[j]})^2\le C'\nu_j^2 U\le C' S_J U ,
```

bo $`2j=A^{[j]}\nu_j`$ i $`w^{[j+1]}=O(w^{[j]})`$. W §17 będzie ważna zależność tego błędu od rzeczywistego stopnia $`j`$.

## Etap 73. Uśrednienie

### 14. Koszt okna o długim nośniku

*Strona 15 w PDF*

Wracamy do zmiennej kwadratowej z etapu 72 §14. Przy $`\xi_0=\sigma\nu,\ R_*=A\nu`$ definiujemy

```math
 \begin{aligned}
 Y(x)&=x+x^2/(2\xi_0),\quad x(Y)=\xi_0(\sqrt{1+2Y/\xi_0}-1),\\
 W(x)&=Y(x)^k(1-Y(x)/R_*)^kY'(x)\quad(0\le x\le x(R_*)),\\
 Z_\beta&=\int W(x)e^{-\beta x}\,dx,\qquad Z=Z_b,\\
 \Omega(u)&=Z^{-1}\int W(x)e^{\mathrm{i} xu}\,dx .
 \end{aligned}
```

Obie całki są po podanym nośniku. Mamy $`\Omega(\mathrm{i} b)=1`$. Dla $`v=k/\nu`$ maksimum $`k\log Y(x)-bx`$ wypada w $`x_*=k/b+\sqrt{\xi_0^2+(k/b)^2}-\xi_0`$. Z etapu 72 (13)–(14), przez całkowanie na $`Y_*\le Y\le Y_*+1,\ Y_*=Y(x_*)=O(k)`$,

```math
 \log(k!/Z)=k\log b+\nu[{\cal F}(v)-d]+o(U). \tag{15}
```

Istotnie strata na odcięciu to $`O(k^2/R_*)=O(U/\ell^2)`$, a $`\log R_*=o(U)`$. Drugą stronę daje maksimum razy długość.

**Osłona w górnej półpłaszczyźnie.** Tutaj wykorzystujemy wielkość całki w zerze. Dla $`\Im u\ge0`$

```math
 \log|\Omega(u)|\le(k+1)\log R_*-\log Z
            \le k\log(R_*/k)+O(k+\log R_*)=(d+o(1))\nu .
```

Mamy bowiem $`k\ell/\nu\to d`$ oraz $`\log(R_*/k)=\ell+O(\log\ell)`$. W szczególności $`|\Omega|\le e^\nu`$ dla dużego $`n`$. Osłona $`e^{bR_*}`$ z samej długości nośnika byłaby za duża. Przy $`\Im u\ge b`$ wystarcza $`|\Omega|\le1`$ przez dodatniość wagi.

### 15. Zachowanie wykładnika Gaussa

*Strona 16 w PDF*

Dla $`\xi\ge\xi_0`$ oraz $`\Re q>0`$ użyjemy mocniejszej postaci etapu 72 (15)

```math
 \begin{aligned}
 &\left|Z^{-1}\int W(x)e^{-(\xi+x)^2/(4q)}\,dx\right|\\
 &\qquad\le R_*\frac{k!}{Z}
       \left(\frac{2|q|}{\xi_0}\right)^k
       \exp\left[-\frac{\xi^2}{4}\Re(1/q)\right].
 \end{aligned} \tag{16}
```

Ostatni czynnik będzie decydujący na okręgu w §17. Dla $`Y,t\ge0`$ połóżmy $`Z'=Y+qt`$. Mamy

```math
 (\xi+x(Z'))^2=\xi^2+2\xi_0 Z'+2(\xi-\xi_0)x(Z'),
```

a $`\Re(x(Z')/q)\ge0`$, gdyż $`x(Y)\ge0`$ oraz $`\Re x'(Y+qu)>0`$ dla $`u\ge0`$ na głównej gałęzi pierwiastka. Zatem dla $`H_q(Y)=e^{-(\xi+x(Y))^2/(4q)}`$

```math
 |H_q(Y+qt)|\le e^{-\xi^2\Re(1/q)/4} e^{-\xi_0t/2}.
```

Funkcja

```math
 U_k(Y)=\frac{q^k}{(k-1)!}\int_0^\infty t^{k-1}H_q(Y+qt)\,dt
```

spełnia

```math
 U_k^{(k)}=(-1)^kH_q,\qquad
 |U_k|\le (2|q|/\xi_0)^k e^{-\xi^2\Re(1/q)/4}.
```

Pochodne pod całką są ograniczone przez wielomian razy zanik wykładniczy jak w etapie 72 §16. Po przejściu do $`Y`$ przenosimy $`k`$ pochodnych na $`Y^k(1-Y/R_*)^k`$. Dane brzegowe znikają, a moduł ostatniej pochodnej jest co najwyżej $`k!`$ przez wzór Rodriguesa z etapu 71 §15. To daje (16).

## Etap 73. Transformata

### 16. Reszta na prostej pionowej

*Strona 17 w PDF*

Przyjmijmy $`c=K U,\ \eta=2K/A`$ i $`q=2c-p`$, gdzie $`p`$ jest teraz zmienną Laplace’a. Stałą $`K>C_g+1`$ wybieramy dostatecznie dużą, niezależnie od $`H`$. Niech $`D_h`$ oznacza jądro splotowe $`{\cal B}V^h`$, a $`F`$ pochodzi z §9. Kładziemy

```math
 D(u)=(-1)^s w^{h_0}(D_h*F)(u^2),\qquad
 {\cal L}D_h(p)=(-1)^h p^{-h}/\chi(-1/p)^2 .
```

Druga równość wynika z etapu 71 §15, bo $`c`$ jest większe od modułów wartości własnych z (13). Na $`|u|\le\sqrt T`$ mamy $`\Phi=E+D`$.

Dla $`\Re p=c`$ zachodzi

```math
 \log|\chi(-1/p)^{-2}|
 \le -2\operatorname{tr}J_{n,m_0}\,c/|p|^2
       +C\nu^2 U/|p|^2\le0 . \tag{17}
```

Wystarcza $`|\lambda/p|\le1/2`$, suma kwadratów modułów wartości własnych $`O(nU^2)=O(\nu^2 U)`$ oraz (13). Powiększenie $`K`$ zapewnia ostatnią nierówność.

Używamy unitarnej transformaty Fouriera ze znakiem dodatnim. Odwrócenie Laplace’a jak w etapie 71 §16 i całka po $`u`$ przy wadze $`\Omega(u)e^{-2cu^2}`$ dają czynnik $`\sqrt{\pi/q}\,e^{-(\xi+x)^2/(4q)}`$. Zamiana całek jest dozwolona przez $`e^{-cu^2}|p|^{-h}`$ ze stałą dla ustalonego $`n`$. W (16) mamy $`|q|=|p|`$, więc pozostaje całka z $`|p|^{-3/2}`$, rzędu $`O(c^{-1/2})`$. Z (9), (15)–(17) dla $`\xi\ge\xi_0`$

```math
 \begin{aligned}
 \log|\widehat{D\,\Omega e^{-2c(\cdot)^2}}(\xi)|
 &\le-\nu-h_0\log2+h\log w+k\log(2b/\xi_0)\\
 &\quad+\nu[{\cal F}(k/\nu)-d]+C_g U+o(U)\\
 &\le-y_0\nu-(H-C_g-o(1))U .
 \end{aligned} \tag{18}
```

Użyliśmy $`h-k=1,\ h-h_0=o(U),\ wb/\xi_0=y_0/(2A)`$ oraz $`\nu{\cal R}_A(h/\nu)\le-H U`$.

### 17. Okrąg dla funkcji całkowitej

*Strona 18 w PDF*

Każdy składnik (11) lub (12) zapisujemy w postaci

```math
 E_j(u)=\frac{(-1)^l e}{2\pi\mathrm{i}}
 \oint_{\cal C}\frac{e^{pu^2}p^{-l-1}}
                 {\chi_1(-1/p)\chi_2(-1/p)}\,dp .
```

Indeks $`j`$ wskazuje stopień początkowy, przy którym może wystąpić kilka składników. Całka na dużym dodatnio zorientowanym okręgu wybiera współczynnik $`p^{-1}`$, co przez rozwinięcie daje dokładnie żądany wyraz stały. Przed całkowaniem po $`u`$ przechodzimy do okręgu

```math
 {\cal C}:\qquad \Re p=c-|p|^2/\nu,\qquad
 |p+\nu/2|^2=\nu^2/4+c\nu .
```

Na nim $`c/2\le |p|\le\nu+c`$ dla dużych $`n`$. Początek układu i wszystkie bieguny pozostają wewnątrz przez (13) po wyborze dużego $`K`$. Mamy $`\Re q\ge c`$, więc wolno teraz wziąć transformatę z tymi samymi wagami co w §16.

Niech $`\gamma=1+4c/\nu`$. Dokładnie na całym okręgu

```math
 |q|^2=\gamma |p|^2,\quad
 \Re(1/p)=c/|p|^2-1/\nu,\quad
 \Re(1/q)=(c/|p|^2+1/\nu)/\gamma . \tag{19}
```

Dla $`\xi_0\le\xi\le(\sigma+1)\nu`$ pokazujemy

```math
 \log\left|\frac{e^{-\xi^2/(4q)}}{\chi_1(-1/p)\chi_2(-1/p)}\right|
 \le -\frac{\xi^2/4-2\nu_j^2}{\nu}+C_K U . \tag{20}
```

Niech $`S_J`$ będzie sumą obu śladów. Jak w (17) lewą stronę ogranicza

```math
 \frac{S_J-\xi^2/(4\gamma)}{\nu}
 +\frac{-c(S_J+\xi^2/(4\gamma))+C\nu^2 U}{|p|^2}.
```

Drugi licznik jest niedodatni dla dużego $`K`$, bo $`S_J=2\nu_j^2+O(\nu^2/A)`$ i $`\xi_0^2=8\nu^2`$. Pierwszy składnik daje (20), gdyż $`\gamma=1+4K/A`$.

Bez czynnika Gaussa używamy ostatniej osłony z §13. Na tym samym okręgu dla dużego $`K`$

```math
 \log\left|\frac{1}{\chi_1(-1/p)\chi_2(-1/p)}\right|
 \le S_J/\nu+\frac{(-c+CU)S_J}{|p|^2}\le 2\nu+O(U).
```

### 18. Jednostajna osłona wszystkich stopni

*Strona 19 w PDF*

Zastosujmy (16) na okręgu. Ostatni czynnik w (16) łączymy z odwrotnościami wyznaczników według (20). Z (14) i (19)

```math
 \frac{|q|^k}{|p|^l}
 =\gamma^{k/2}|p|^{k-l}\le \nu^{k-l}e^{O_K(k/A)}.
```

Mamy $`k/A=o(U)`$. Długość okręgu, $`R_*`$, czynnik $`1/|p|`$ i $`|q|^{-1/2}`$ wnoszą w logarytmie najwyżej $`O(\log\nu)`$. Z (13), (15) i $`w=4\nu/A`$ dostajemy

```math
 \begin{aligned}
 \log|\widehat{E_j\,\Omega e^{-2c(\cdot)^2}}(\xi)|
 &\le -\nu_j-l\log(A/2)+k\log(2b/\sigma)\\
 &\quad+\nu[{\cal F}(k/\nu)-d]
       -\frac{\xi^2/4-2\nu_j^2}{\nu}+C_K' U .
 \end{aligned} \tag{21}
```

**Porównanie z końcem drogi.** W pierwszej linii przy $`j=n,\ l=h_0`$, wraz z poprawką $`\nu[{\cal F}(k/\nu)-d]`$, otrzymujemy

```math
 -y_0\nu+\nu{\cal R}_A(h_0/\nu)+o(U)
 =-y_0\nu+B_0 U+o(U).
```

Tutaj $`k-h_0=s-1=o(U)`$, a $`(2/A)(2b/\sigma)=y_0/(2A)`$. Dla pozostałych stopni wzrost tej części wynosi najwyżej

```math
 (\nu-\nu_j)[1+v_0\log(A/2)]+4\log(A/2)
 \le\tfrac32(\nu-\nu_j)+o(U),
```

gdyż $`l\ge l_j-2`$ i $`1+v_0\log(A/2)\to y_0<3/2`$. Tymczasem

```math
 \frac{\xi^2/4-2\nu_j^2}{\nu}
 \ge 2(\nu-\nu_j)+\sqrt2\,(\xi-\xi_0).
```

Otrzymujemy zatem osłonę z dodatkowym spadkiem co najmniej $`(\nu-\nu_j)/2`$ dla niższych stopni. Stałe przy $`U`$ są niezależne od $`H`$, bo wkłady zależne od $`s`$ są $`o(U)`$ dla każdej ustalonej $`H`$.

### 19. Wybór pasma i stałych

*Strona 20 w PDF*

Początkowy składnik $`S_{j_*,2j_*}(u^2)`$ ma moduł co najwyżej $`C e^{C|u|^2}`$ przez stałą macierz z §10. W jego transformacie z wagami przesuwamy prostą do wysokości $`2>b`$, gdzie $`|\Omega|\le1`$. Dostajemy $`e^{-2\xi+O(c+1)}`$ jako osłonę. Zanik na bokach wynika z $`2c>C`$ oraz §14. Łącznie z §18, po zsumowaniu $`O(n+s)`$ składników,

```math
 \log|\widehat{E\,\Omega e^{-2c(\cdot)^2}}(\xi)|
 \le-y_0\nu-\sqrt2\,(\xi-\xi_0)+C_E U
 \quad(\xi_0\le\xi\le(\sigma+1)\nu). \tag{22}
```

**Ogony.** Z odwrócenia Laplace’a, (9) i (17)

```math
 |D(u)|\le C e^{cu^2-\nu-h_0\log2+C_g U} w^h c^{1-h}.
```

Wybieramy $`K>10`$ spełniające także wcześniejsze warunki, więc $`w/c=4/K<1`$. Na okręgu mamy $`w/|p|\le8/K<1`$. Z ostatniej osłony w §17, (13) i $`\Re p\le c`$ suma modułów (11)–(12) jest najwyżej $`e^{cu^2+2\nu+O_K(U)}`$ na osi rzeczywistej. Razem ze składnikiem początkowym dostajemy $`|E(u)|\le e^{cu^2+3\nu}`$.

Dla $`|u|>\sqrt T`$ ogony z $`E,D,\Phi`$ po dodaniu obu wag mają łączną normę całkową poniżej $`e^{-3\nu}`$, gdyż $`cT=K\nu`$, $`\Phi`$ jest ograniczona i $`|\Omega|\le e^\nu`$. W transformacie zastępujemy więc $`\Phi`$ przez $`E+D`$ z tym błędem.

Najpierw ustalamy $`K`$ i wynikającą z niego stałą $`C_E`$, potem $`P_0>0`$ i na końcu $`H`$, tak by

```math
 (\sqrt2-b)P_0>C_E+4,\qquad H>C_g+2bP_0+4 .
```

Dla $`J=[\sigma+P_0/A,\sigma+2P_0/A]`$ kładziemy

```math
 f(u)=e^{-2cu^2}\Omega(u)\Phi(u),\qquad
 y=b-1/\nu,\qquad G(x)=e^{-2cy^2} f(x+\mathrm{i} y).
```

W pasie używamy etapu 69 (14). Z (18), (22) i $`y\xi\le y_0\nu+b(\xi-\xi_0)`$ wynika

```math
 |\widehat G(\xi)|=e^{y\xi-2cy^2}|\widehat f(\xi)|
              \le e^{-U}\qquad(\xi/\nu\in J). \tag{23}
```

## Etap 73. Sygnał theta

### 20. Wykrycie sygnału w węższym paśmie

*Strona 21 w PDF*

Dla $`N_*=\sqrt\nu`$ niech $`U_*(v)=\nu^{-9/4}G(v/N_*)`$. Przy $`y\le\beta\le b`$ i gęstości $`W(x)e^{-\beta x}/Z_\beta`$ średnia i wariancja są $`O(k)`$. Dowód etapu 72 §19 działa bez ograniczenia na $`R_*`$. Istotnie pochodna funkcji

```math
 x\left(\beta-\frac{W'(x)}{W(x)}\right)
 =\beta x-k-\frac{kx}{2\xi_0+x}
       +\frac{kxY'(x)}{R_*-Y(x)}-\frac{x}{\xi_0+x}
```

jest co najmniej $`b/2`$. Oznaczmy lewą stronę przez $`H_\beta(x)`$. Całkowanie przez części daje $`\mathbb E H_\beta=1`$ i $`\operatorname{Cov}(x,H_\beta)=\mathbb E x`$. Ponieważ $`H_\beta(0)=-k`$, otrzymujemy $`\mathbb E x\le2(k+1)/b`$. Stosując dolną osłonę pochodnej do dwóch niezależnych kopii i mnożąc przez ich różnicę, mamy $`(b/2)\operatorname{Var}x\le\mathbb E x`$. Z $`\partial_\beta\log Z_\beta=-\mathbb E x`$ i rozwinięcia wykładnika wokół średniej wynika $`Z_y/Z=e^{O(k/\nu)}`$ i na zwartym odcinku w $`v>0`$

```math
 \Omega(v/N_*+\mathrm{i} y)=e^{\mathrm{i}\mu v/N_*}(1+O(1/\ell)),
```

gdzie $`\mu`$ jest średnią dla $`\beta=y`$. Na całej osi wystarcza osłona $`Z_y/Z=O(1)`$.

Przez etap 69 §15 mamy $`\|U_*\|_2=O(\eta^{-3/4})=O(A^{3/4})`$, gdyż $`\eta\nu=2c`$ dominuje $`\log\nu`$. Z etapu 70 §17 na tym samym zwartym odcinku

```math
 \begin{aligned}
 U_*(v)&=\sum_{j\ge0} A_j(v)e^{\mathrm{i} N_*\phi_j(v)}+O(1/\ell),\\
 \phi_j(v)&=a_j/(4v)-2\eta bv+\mu v/\nu,\qquad a_j=\pi(j+1/2)^2,\\
 A_j(v)&=-2e^{\mathrm{i} b}a_j^2(4\mathrm{i} v)^{-9/2}
        \exp(-\eta v^2-a_j/(4v^2)-\mathrm{i} a_j/2).
 \end{aligned}
```

Istotna jest dokładna średnia. Sam fakt $`\mu/\nu=O(1/\ell)`$ nie pozwala jej pominąć przy szerokości pasma $`P_0/A`$. Dlatego uwzględniamy ją w położeniu punktu stacjonarnego, zanim zawęzimy test.

### 21. Sprzeczność i przejście do wszystkich rzędów

*Strona 22 w PDF*

Niech $`\alpha_*=\sigma+3P_0/(2A),\ w_*=N_*^{-2/3}`$. Kładziemy

```math
 v_*=\sqrt{\frac{a_0}{4(\alpha_*-2\eta b+\mu/\nu)}},\qquad
 V(v)=\psi((v-v_*)/w_*)e^{-\mathrm{i}N_*\alpha_* v},
```

gdzie $`\psi`$ jest gładka, nieujemna, o całce 1 i nośniku w $`(-1,1)`$. Mamy $`\phi_0'(v_*)=-\alpha_*`$, a $`v_*`$ zbiega do dodatniej liczby. Jak w etapie 70 §18 pierwszy wyraz w $`\langle U_*,V\rangle`$ ma moduł co najmniej $`c_1w_*`$, bo $`|A_0(v_*)|`$ ma dodatnią granicę i $`N_* w_*^2\to0`$. Dla $`j\ge1`$ na nośniku $`|\phi_j'+\alpha_*|\ge c_2 a_j`$. Całkowanie przez części daje łącznie $`O(1/N_*)`$ dzięki zanikowi amplitud i ich pochodnych. Reszta daje $`O(w_*/\ell)`$.

Poza $`\zeta/N_*\in J`$ z drugiej pochodnej $`\psi`$ wynika osłona normy $`L^2`$ transformaty testu przez

```math
 C\sqrt{w_*}(N_*w_*P_0/(2A))^{-2}.
```

Iloczyn z $`\|U_*\|_2`$ to $`O(A^{11/4}/N_*)=o(w_*)`$. Przez Plancherela, skalowanie i $`\|V\|_2=O(\sqrt{w_*})`$

```math
 \nu^{-4}\int_{\xi/\nu\in J}|\widehat G(\xi)|^2\,d\xi\ge c_3w_* ,
```

co przeczy (23). Wszystkie $`c_i`$ są dodatnie.

**Zakończenie (2).** W punkcie naruszenia (5) mamy $`k'=n-j\le s`$, bo dla $`2j\le m+h_0`$ znaki są ścisłe przez §7. Ponieważ $`m(r-k')>m\ge M-h-1-k'`$, mamy $`\Delta(r-k')<h+3-k'`$. Z $`m(r)\ge m(r-k')`$ wynika

```math
 \Delta(r)<h+3+k'\le\nu z_A+(2H+B_0)U/\ell+O(1).
```

Razem z (4) otrzymujemy (2).

## Etap 73. Zmiana skali

### 22. Pierwsza poprawka poza szeregiem etapu 72

*Strona 23 w PDF*

Niech $`B_*=2A,\ \lambda=\log y_0,\ \beta_0=\log(4/\pi)`$. Ponieważ $`M=2(r-1)`$, zachodzi dokładnie

```math
 B_*+\log B_*=R+\beta_0+\log(1-1/r).
```

Przez podstawienie i pochodną lewej strony większą od 1 otrzymujemy $`B_*=R-L_r+\beta_0+O(L_r/R)`$. Zatem

```math
 \begin{aligned}
 X(A)&=X_r-\frac{L_r-\beta_0}{R}+O(L_r^2/R^2),\\
 \frac{\nu R}{4r}&=(1-1/r)\frac{R}{B_*}
             =1+\frac{L_r-\beta_0}{R}+O(L_r^2/R^2).
 \end{aligned}
```

Różniczkując $`Xz={\cal F}(z)`$, mamy $`z'=O(X^{-2})`$ i $`z''=O(X^{-3})`$. Rozwinięcie samego przelicznika wraz z funkcją modelową daje

```math
 \frac{\nu R}{4r}z_A=z(X_r)
   +\frac{L_r-\beta_0}{R}\big[z(X_r)-z'(X_r)\big]+O(L_r/R^2).
```

Ponieważ $`z(X_r)=d/L_r+O(L_r^{-2})`$, wyraz z nawiasem po pomnożeniu ma wartość $`d/R+O(1/(R L_r))`$. W (2) przy mnożeniu przez $`R/(4r)`$ reszta daje $`O(1/(R L_r))`$. To kończy dowód (1).

**Skala z etapów 71–72.** Dla $`D_r=\Delta(r)R L_r/r`$ mamy

```math
 D_r=4 L_r z(X_r)+(\sqrt2\,\pi-4)\frac{L_r}{R}+O(1/R).
```

W tej normalizacji nowy wyraz zawiera czynnik $`L_r`$. Dokładny współczynnik przy samym $`1/R`$ pozostaje otwarty. Część pochodząca z przeliczenia skali jest jawna, ale błąd z (2) jest jeszcze tego samego rzędu co ten kolejny składnik.

## Etap 73. Obcinanie szeregu

### 23. Jak szybko maleją współczynniki modelu

*Strona 24 w PDF*

Z etapu 72 §§22–23 niech

```math
 \begin{aligned}
 B(u)&=\sqrt{y_0^2-u^2}-1+u\arcsin(u/y_0),\\
 u_c&=\sqrt{y_0^2-1},\quad\theta_c=\arccos(1/y_0),\\
 z(X)&=\sum_{j\ge0} c_j X^{-2j-1},\qquad X>\theta_c .
 \end{aligned}
```

Dla $`m=2j+1`$ mamy $`(-1)^jc_j=[u^{2j}]B(u)^m/m>0`$. Wyprowadzimy dokładniejszą zależność

```math
 |c_j|\sim\frac{u_c\theta_c^m}{\sqrt{2\pi V}\,m^{3/2}},
 \qquad V=\frac{u_c}{4\theta_c}. \tag{24}
```

Rozważmy rozkład na nieujemnych liczbach całkowitych o funkcji tworzącej $`P(t)=B(u_c\sqrt t)/B(u_c)`$. Jest określony, bo $`B`$ ma dodatnie współczynniki przy parzystych potęgach i zerowe przy nieparzystych. Promień zbieżności $`P`$ jest większy od 1. Mamy $`B(u_c)=u_c\theta_c,\ B'(u_c)=\theta_c,\ B''(u_c)=1`$. Zatem średnia wynosi $`1/2`$, a wariancja $`V`$. Dla sumy $`S_m`$ niezależnych zmiennych o tym rozkładzie

```math
 |c_j|=\frac{u_c\theta_c^m}{m}\Pr(S_m=j).
```

**Rachunek lokalny.** Piszemy $`\phi(x)=P(e^{\mathrm{i} x})e^{-\mathrm{i} x/2}`$. Przez dodatnie masy w 0 i 1 mamy $`|\phi(x)|<1`$ dla $`0<|x|\le\pi`$. W pobliżu zera $`\phi(x)=1-Vx^2/2+O(|x|^3)`$, więc dla małych $`x`$ moduł jest co najwyżej $`e^{-V x^2/4}`$. W całce

```math
 \Pr(S_m=j)=\frac{1}{2\pi}\int_{-\pi}^\pi
                 \phi(x)^m e^{\mathrm{i} x/2}\,dx
```

część poza stałym otoczeniem zera jest wykładniczo mała. W środku podstawiamy $`x=s/\sqrt m`$. Zbieżność zdominowana daje po pomnożeniu przez $`\sqrt m`$ granicę $`1/\sqrt{2\pi V}`$. To dowodzi (24).

### 24. Ile wyrazów wystarcza do zobaczenia poprawki

*Strona 25 w PDF*

Niech $`Z_J(X)=\sum_{j=0}^J c_j X^{-2j-1}`$, $`m=2J+3`$. Z (24) ilorazy $`|c_{j+1}/c_j|`$ mają skończoną granicę $`\theta_c^2`$, więc są ograniczone na całym ciągu. Dla $`X\to\infty`$, jednostajnie w całkowitym $`J\ge0`$, suma modułów wyrazów po pierwszym pominiętym jest względem jego modułu rzędu $`O(X^{-2})`$. Stąd

```math
 z(X)-Z_J(X)=c_{J+1} X^{-m}(1+O(X^{-2})).
```

Przy $`J\to\infty`$ i $`X=X_r`$, używając (24), dostajemy

```math
 R\,|z(X_r)-Z_J(X_r)|
 \sim\frac{u_c}{\sqrt{2\pi V}}\,
      \frac{\exp[L_r-m\log(X_r/\theta_c)]}{m^{3/2}}. \tag{25}
```

Dla stałego $`J`$ błąd po pomnożeniu przez $`R`$ rośnie bez ograniczenia. Nawet przy znajomości wielu współczynników nie wolno więc odejmować raz na zawsze ustalonej liczby wyrazów, chcąc wyznaczyć granicę z (1).

**Próg asymptotyczny.** Dla dowolnego ustalonego $`0<\epsilon<1`$ wystarcza

```math
 J\ge(1+\epsilon)\frac{L_r}{2\log L_r}.
```

Wtedy prawa strona (25) dąży do zera, gdyż $`\log(X_r/\theta_c)\sim\log L_r`$. Dla $`J\le(1-\epsilon)L_r/(2\log L_r)`$ błąd dominuje nad $`1/R`$. Na granicy tych reżimów rozstrzyga dokładniejszy wzór (25).

Można też wybrać najmniejsze $`J\ge0`$, dla którego $`m\log(X_r/\theta_c)\ge L_r`$. Wtedy $`m\sim L_r/\log L_r`$, więc $`m^{-3/2}=o(1/L_r)`$. Takie obcięcie zachowuje nawet rząd reszty w (1). Jest to reguła dla szeregu modelu. Nie daje progu stosowalności oszacowań wyznaczników.

## Etap 73. Kontrole

### 25. Zakres kontroli obliczeniowych

*Strona 26 w PDF*

Plik check73.py zawiera nowe kontrole. Wyniki zapisano w checks73.log. Żaden z poniższych testów nie zastępuje oszacowań analitycznych.

**Znaki w (12).** Dla modelu $`S(t)=(2-t)^{12}/12!`$ na $`[0,2]`$, przedłużonego zerem, mamy $`a_i(0)=2^{i+12}/(i+12)!`$ dla $`i\ge-12`$ i zero poniżej. Na ułamkach skonstruowano macierze mnożenia w bazie potęgowej. Sprawdzono 57 kroków zmiany stopnia, 48 zmian poziomu i 9 kroków przy zerowym zapasie. Porównano pochodne w zerze do rzędu 30 i osobno współczynnik przy $`p^{-1}`$ z §17 dla każdej z tych pochodnych. W szczególności sprawdzono minus przy zmianie poziomu.

**Droga i okrąg.** Dla 65 988 par kolejnych stopni z modelowymi wartościami $`\nu_j=j`$ sprawdzono 171 076 kroków, w tym stratę do czterech jednostek w §18. Symbolicznie sprawdzono (19), rozdzielenie wykładnika w (20)–(21), współczynnik poprawki w promieniu i różniczkowanie przy zmianie skali.

**Przeliczenie skali.** W arytmetyce przedziałowej Arb przy 448 bitach, dla $`R=10^j,\ j=3,6,12,24,48,96`$, obliczono wyłącznie

```math
 4R\left[\frac{\nu R}{4r}z_A-z(X_r)\right]
```

z rzeczywistym $`r=e^R`$. Przykładowo dla $`j=12,48,96`$ uzyskano odpowiednio $`0{,}45666347`$, $`0{,}44633933`$, $`0{,}44461203`$. Granica tego przelicznika to $`4d=0{,}44288294\ldots`$. Osobno sprawdzono 65 modułów współczynników z §23.

**Zależności.** Odtworzono dzienniki etapów 71 i 72 oraz pełny przebieg z etapu 70 obejmujący także etapy 65, 66 i 69. Uzyskano zgodność. Niezależnego audytu wymagają w szczególności jednostajność stałych w §§3–9 oraz przejścia między okręgiem i transformatą w §§15–19.
