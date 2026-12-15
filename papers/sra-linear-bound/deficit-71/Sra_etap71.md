# Drugi wyraz deficytu Sry

[Wersja ze składem matematycznym (PDF)](Sra_etap71.pdf) · [Źródło (TeX)](Sra_etap71.tex) · [Kod i instrukcja](README.md)

**Etap 71**  ·  15 grudnia 2026  ·  Projekt dowodu do niezależnego audytu

Niech $`m(r)`$ oznacza minimalną liczbę całkowań z §1. Ustalmy

```math
 \Delta(r)=2r-m(r),\qquad L_r=\log\log r,\qquad
 D_r=\frac{\Delta(r)\log r\,L_r}{r}.
```

W etapie 70 uzyskaliśmy warunkowo błąd $`O(\log L_r/L_r)`$. Poniższy argument prowadzi do jego zmniejszenia oraz identyfikacji pierwszej poprawki.

**Twierdzenie warunkowe.** Przy wynikach wcześniejszych prac wyszczególnionych w §1, dla $`r\to\infty`$ przez liczby całkowite,

```math
 \boxed{\displaystyle
 \lim_{r\to\infty} L_r\big[D_r-(\sqrt2\,\pi-4)\big]
 =(\sqrt2\,\pi-4)\log\frac{\pi}{2\sqrt2}.} \tag{1}
```

Równoważnie, dla $`C_0=\sqrt2\,\pi-4`$, $`C_1=C_0\log(\pi/(2\sqrt2))`$,

```math
 \Delta(r)=\frac{r}{\log r}
       \left(\frac{C_0}{L_r}+\frac{C_1}{L_r^2}
                      +o(L_r^{-2})\right).
```

Mamy $`C_0=0{,}442882938158\ldots`$ i $`C_1=0{,}046506745388\ldots>0`$. W szczególności przy tych przesłankach $`D_r`$ jest ostatecznie powyżej granicy. Nie wynika stąd monotoniczność ani próg liczbowy.

**Główna zmiana.** W górnej granicy stosujemy wielomiany z poziomu, na którym poprzednie oszacowania już dają znaki. Pozwala to zachować czynnik $`2^{-h_0}`$. Następnie szacujemy transformatę reszty po uśrednieniu w paśmie częstotliwości. W dolnej granicy dobieramy promienie osobno dla każdego stopnia i przesuwamy miejsce zmiany konturu.

**Status.** Dowód nie zakłada hipotezy Riemanna. Opiera się na wcześniejszych dowodach analitycznych i obliczeniowych projektu. Brak niezależnej recenzji oraz formalizacji w Lean.

## Etap 71. Założenia

### 1. Definicje i zależności

*Strona 2 w PDF*

Dla $`u,t\ge0`$, $`x_j=\pi j^2e^{4u}`$, niech

```math
 \Phi(u)=e^u\sum_{j\ge1}x_j(2x_j-3)e^{-x_j},\qquad
 S(t)=\Phi(\sqrt t),\quad If(t)=\int_t^\infty f(s)\,ds .
```

Przez wzór Poissona $`\Phi`$ jest parzysta w pasie $`|\Im u|<\pi/8`$ jak w etapie 69 §1. Piszemy $`a_m=I^mS`$ dla $`m\ge0`$, $`a_{-k}=(-1)^kS^{(k)}`$ dla $`k>0`$. Niech $`\epsilon_j=(-1)^{j(j-1)/2}`$. Liczba $`m(r)`$ to najmniejsze całkowite $`m\ge0`$ dające $`\epsilon_j\det[a_m(x_i+y_k)]\ge0`$ dla $`1\le j\le r`$ i dwóch ściśle rosnących ciągów nieujemnych węzłów. Piszemy

```math
 F_j(m;t)=\epsilon_j\det[a_{m-i-k}(t)]_{0\le i,k<j},\qquad F_0=1.
```

Mamy $`F_j(m;t)\ge0`$ dla $`m\ge m(r),\ j\le r`$ przez zachowanie znaków przy następnym całkowaniu i zlanie węzłów. Z kolei ścisłe znaki wszystkich tych wrońskianów na półosi dla danego poziomu $`m`$ wystarczają do $`m(r)\le m`$. Używamy etapu 69 §1 i IV §4 pracy z etapu 65.

**Co przyjmujemy z wersji 86afd30.** Dla ograniczonego $`z=m/(\pi e^{4\sqrt t})`$ potrzebne są I (1) i II (1) z etapu 65. Dla dużego $`z`$ potrzebujemy konstrukcji rozwiązania pomocniczego, osłon operatora i konturu z części III tej pracy oraz etapów 66 i 70. Paragrafy 2–6 poniżej wskazują zmiany i sprawdzają ich jednostajność. Do górnej granicy używamy (3) z etapu 70, łącznie z pochodną w zerze, oraz tożsamości i oszacowań wskazanych w §§7–18. Nie zakładamy (1) ani zbieżności z określoną szybkością.

Numeracja I–IV dotyczy pracy bazowej z etapu 65. Pozostałe odwołania bez numeru etapu dotyczą tego suplementu. Wszystkie logarytmy są naturalne.

## Etap 71. Dwie skale

### 2. Wspólna stała w skali siodła

*Strona 3 w PDF*

Oznaczmy

```math
 \begin{gathered}
 b=\pi/8,\qquad \sigma=2\sqrt2,\qquad P=\pi/2,\\
 y_0=P/\sqrt2=\sigma b,\quad d=y_0-1,\quad
 K_0=d\log(y_0/2).
 \end{gathered}
```

Mamy $`d>0,\ K_0=-0{,}065119078628\ldots`$. Dla dodatniego $`m`$ niech $`\pi A_m e^{2A_m}=m`$. Dla $`n=r-1,\ M=2n`$ przyjmijmy

```math
 A=A_M,\qquad \ell=\log A,\qquad
 \nu=M/A,\qquad H_n=\nu/\ell,\qquad w=4M/A^2.
```

W §§3–5 do zmiennego siodła używamy litery $`a`$, żeby zarezerwować $`A`$ dla punktu odniesienia. Celem jest

```math
 \lim_{r\to\infty} \ell\left(\frac{\Delta(r)}{H_n}-d\right)=K_0 . \tag{2}
```

Znak drugiego wyrazu zmieni się po przeliczeniu na $`D_r`$. W §19 przeprowadzamy tę zmianę po obu stronach.

**Dolna granica.** Wybieramy dowolną stałą $`K_-<K_0`$. Zmniejszamy zapas w promieniu z etapu 70 do $`d\log2`$ z dowolnie małym naddatkiem, w jednostkach $`1/\log a`$. Koszt zmiany kąta przy $`a\theta`$ bliskim $`y_0`$ wnosi $`d\log y_0`$.

**Górna granica.** Wybieramy $`K_+>K_0`$. W dowodzie przez sprzeczność zachowujemy $`h=(d+K_+/\ell)H_n+O(1)`$ całkowań w reszcie. Czynnik $`2^{-h_0}`$ z normy przy $`h_0/h\to1`$ oraz częstotliwość $`\sigma`$ dają wartość graniczną kosztu na jedno całkowanie

```math
 \frac12\cdot4\cdot\frac{2b}{\sigma}
       =\frac{y_0}{2}.
```

W §§14–16 uzasadniamy tę wartość przez granicę po rodzinie okien. W obu kierunkach najpierw ustalamy stałe, dopiero potem zwiększamy rząd.

## Etap 71. Dolna granica

### 3. Mniejszy koszt promienia

*Strona 4 w PDF*

Przy $`t\ge0`$ piszemy jak w etapie 70

```math
 m=\pi a e^L,\quad16t=L^2-2La,\quad \alpha=a/L\in(0,1/2],\quad v_0=\log a.
```

Wybieramy $`0<\omega,\ 1/10<y_1<y_0`$ tak, by

```math
 3\omega+d\log(y_0/y_1)<K_0-K_- .
```

Kładziemy $`\lambda=d+K_-/v_0,\ \tau=1+\lambda/(av_0),\ N=\tau m`$. Dla $`0\le s\le1/2,\ a^{-3}\le\theta\le P`$ oznaczmy

```math
 \begin{aligned}
 B(s)&=s/(1-s)-2\log(1-s),\quad D=\tfrac12\cot\theta,\\
 r^0(s)&=\arcsin((1-2s)\sin\theta),\quad g(s)=s(1-s),\\
 a_s&=1-\frac{B(s)(1-r^0(s))_+}{2a}
                  +\frac{d/(2(1-s))+\omega}{av_0},\\
 r(h)&=a^{-6}+\int_h^{1/2}\frac{a_s\,ds}{\sqrt{g(s)+D^2}} .
 \end{aligned}
```

Używamy $`K(\theta)`$ z etapu 70 §3 i

```math
 \varepsilon=(d\log 2+2\omega)/v_0,\qquad
 R_\theta=\theta[1-(K(\theta)-\varepsilon)/a] .
```

Przy $`u=r^0(s)/\theta`$ mamy $`s=(1-\sin(u\theta)/\sin\theta)/2\le(1-u)/2`$ przez wklęsłość sinusa. Zatem

```math
 \int_0^1\frac{d\,du}{2(1-s(u))}\le d\log2,\qquad
 R_\theta-r(0)\ge\omega\theta/(av_0)-a^{-6}
                        \ge\omega\theta/(2av_0).
```

Odwrotność odstępu jest rzędu co najwyżej $`O_\omega(a^4 v_0)`$. Promienie są niemalejące po $`\theta`$ i mieszczą się na dyskach rozwiązania pomocniczego z III §6. Przy ustalonych parametrach i dużym $`a`$ mamy $`\varepsilon<0{,}003`$.

### 4. Kontrakcja i miejsce zmiany drogi

*Strona 5 w PDF*

W rachunku etapu 70 §§5–7 zostają $`s=i/N`$, model $`Z^a(\tau s,x)`$ i waga z kosztem $`N f_\theta(1/2)=-N\log\sin\theta`$. Współczynnik na bloku, wraz z mnożeniem przez odwrotność starego rozwiązania, jest ograniczony przez

```math
 \begin{aligned}
 &\frac{\tau(1-s)}{1-\tau s}
    \frac{1-B(\tau s)(1-r^0(s))_+/a}{a_s^2}+O(a^{-2})\\
 &=1+\frac{(\lambda-d)/(1-s)-2\omega}{av_0}+O(a^{-2})
 \le 1-\frac{\omega}{av_0}.
 \end{aligned}
```

Reszta jest jednostajna. Nowa funkcja $`d/(2(1-s))`$ ma ograniczoną pochodną, a wahania $`r^0`$ na blokach są $`O(1/a)`$. Liczba bloków, koszt przejścia między nimi i koszt zdjęcia wag pozostają jak w etapie 70 §7. Strata na jednym bloku to $`O_\omega(av_0)`$. Łączny logarytm kosztu ponad $`N f_\theta(1/2)`$ wynosi $`o(m/a^2)`$.

**Koniec całki.** Piszemy $`\rho=\cos\theta,\ \theta_1=v_0^{-2},\ \delta=1/10,\ \gamma=d-\omega/v_0`$. Zachowujemy $`\theta_0`$ oraz $`c_0`$ z etapu 70. Przy $`U=x+[(e^{-x}-1)/2+\alpha x]/a,\ v=a(1-U/L)e^U`$ bierzemy $`u=v-a\rho(1+cx/a)`$, gdzie

```math
 c=\begin{cases}
 c_0(\theta)+1/2-\alpha&\theta_1\le\theta\le\theta_0,\\
 \gamma+1/2-\alpha &y_1/a\le\theta\le\theta_1,\\
 d+\zeta+1/2-\alpha&\delta/a\le\theta\le y_1/a,\\
 1&a^{-3}\le\theta\le\delta/a .
 \end{cases}
```

Przy każdym przejściu zmieniamy $`c`$ liniowo przy stałym kącie. Stałą $`0<\zeta<1/10`$ wybieramy w §5. Zaczynamy od największego kąta. Wszystkie przejścia zwiększają $`c`$ dla dostatecznie dużego $`a`$.

### 5. Zapas przy kontakcie z parabolą

*Strona 6 w PDF*

Rozważmy $`Q=(L-U)^2-2La\rho(1+cx/a)`$ dla $`|x|\le R_\theta`$. Dziedzina wymagana przez szereg theta to

```math
 |\Im\sqrt Q|<P
 \quad\Longleftrightarrow\quad
 \Re Q+P^2-(\Im Q)^2/(4P^2)>0 .
```

W przedziale $`[y_1/a,\theta_1]`$ z $`c\le\gamma+1/2-\alpha`$ używamy etapu 70 §8. Dla $`q=1-2\alpha\rho`$ mamy

```math
 |\Im\sqrt Q|\le |Q-L^2q|/(2L\sqrt q)
 \le (1+c\rho+O(1/a))\theta/\sqrt q .
```

Przy $`\alpha=1/2`$ prawa strona nie przekracza $`P-\sqrt2\,\omega/v_0+O(v_0^{-4}+1/a)`$. Przy $`\alpha=0`$ jest $`O(\theta_1)`$. Przed podzieleniem przez $`\sqrt q`$ korzystamy z wklęsłości po $`\alpha`$. Obejmuje to łącznik przy $`\theta_1`$.

**Nowy fragment.** Przy $`\delta\le a\theta\le y_1`$ i $`t\to\infty`$ mamy $`|\Im\sqrt Q|\to0`$. Dla $`L\le3a`$ zachodzi $`Q=16t+O(1)`$, a dla $`L>3a`$ mamy $`16t>L^2/3,\ Q=16t+O(L/a)`$. Przy ograniczonym $`t`$ bierzemy podciąg z $`t\to t_0,\ a\theta\to y,\ x/\theta\to X`$. Dostajemy $`\alpha\to1/2`$ oraz

```math
 Q\to16t_0+2y^2-4CyX,\qquad |X|\le1,\quad y_0\le C\le y_0+\zeta,
```

również na łączniku przy $`y_1/a`$. Dla $`p=\Re X`$ dolna osłona lewej strony nierówności parabolicznej to

```math
 16t_0+P^2+2y^2-4Cyp-4C^2y^2(1-p^2)/P^2 .
```

Wybieramy $`(y_0+\zeta)y_1<y_0^2,\ 4\zeta y_1<2(y_0-y_1)^2`$. Minimum po $`p\in[-1,1]`$ wypada w 1. Pozostaje co najmniej $`2(y_0-y_1)^2-4\zeta y_1>0`$. Na łączniku przy $`\delta/a`$ i poniżej korzystamy z etapu 70 §9, gdzie wystarcza $`c\le1`$.

### 6. Porównanie faz i pełna dolna granica

*Strona 7 w PDF*

Dla $`G=\log\sin\theta-\log|u/v|-\Re(e^{-U}-e^{\sqrt Q-L})/a`$ z $`\Re\sqrt Q\ge0`$, etap 70 (6) daje $`aG\ge c-\varepsilon-O(\theta+1/a)`$ przy małych kątach. Osłona jest jednostajna dla ograniczonych $`c`$ w pasie. Na $`[y_1/a,\theta_1]`$ z $`c\ge\gamma`$ mamy

```math
 \begin{aligned}
 aG&\ge d-(d\log2+3\omega)/v_0-O(v_0^{-2}),\\
 a(\tau-1) f_\theta(1/2)&\le d+(K_--d\log y_1)/v_0+O(v_0^{-2}).
 \end{aligned}
```

Zapas jest ściśle dodatni w skali $`1/v_0`$ przez §3. Działa to na łączniku przy $`y_1/a`$. Niżej do $`\delta/a`$, także na łączniku przy $`\delta/a`$, granica dolna $`aG`$ jest co najmniej $`d+\zeta`$, a koszt dąży do $`d`$. Poniżej $`\delta/a`$ mamy $`1>3d`$. Przy $`\theta_1`$ i wyżej dla $`\theta\to0`$ koszt jest $`o(1)`$, a $`c\ge0{,}104`$.

Pozostałe kąty i pierwszy kontur są objęte etapem 70 §§10–11. Dyski są zawarte w użytych w III §§10–15, bo $`\varepsilon<0{,}003`$. Na całej drodze zmiany końca $`G\ge(\tau-1) f_\theta(1/2)+\kappa/a^2`$ z pewnym $`\kappa>0`$. Dzielimy ruch co najwyżej co $`a^{-7}`$, z osobnymi łącznikami. Zmiana kosztu na kroku jest $`O(a^{-4})`$. Z §§3–4 i etapu 70 §11 otrzymujemy $`F_j>0`$ do $`1+\lfloor\tau m/2\rfloor`$ przy dużym $`a`$.

Jak w etapie 70 §12, $`J(a)=(d+K_-/\log a)/(a\log a)`$ jest ostatecznie malejąca i $`a\le A_m`$. Na całej półosi, łącznie z ograniczonym $`z`$ z §1, wystarcza zatem zakres $`1+\lfloor m(1+J(A_m))/2\rfloor`$. Dla ustalonego $`K'<K_-`$ podstawiamy $`m=2r-\lfloor(d+K'/\ell)H_n\rfloor`$. Mamy $`m/M=1+O(1/(A\ell))`$ oraz $`mJ(A_m)\ge mJ(A)\ge 2r-m`$. Przechodząc z $`K'`$ do $`K_0`$, otrzymujemy

```math
 \liminf_{r\to\infty}\ell(\Delta(r)/H_n-d)\ge K_0 . \tag{3}
```

## Etap 71. Znaki i wielomiany

### 7. Początek w pobliżu ostatniego kontrolowanego rzędu

*Strona 8 w PDF*

Ustalmy $`K_+>K_0`$. Wybieramy

```math
 \begin{aligned}
 h&=\lceil(d+K_+/\ell)H_n\rceil,\quad
 h_0=2\lfloor(d-2/\ell)H_n/2\rfloor,\quad s=h-h_0,\\
 m_0&=M-h_0,\qquad S_*=s+1 .
 \end{aligned}
```

Mamy $`s=(2+K_++o(1))H_n/\ell>0`$, w szczególności $`s=o(H_n)`$. Na razie $`T=C_T\ell^2`$ z dowolnym ustalonym $`C_T>0`$. Załóżmy dla sprzeczności na podciągu $`n`$ jednocześnie $`F_j(m;t),F_{j+1}(m;t)\ge0`$ dla $`0\le t\le T`$ w obszarze

```math
 {\cal D}_{S_*}=\{0\le j\le n,\quad m_0-2S_*\le m\le m_0,\quad
                          m-j\ge n-h_0-S_*\}. \tag{4}
```

Indeksy są całkowite. Ścisłe znaki w tym skończonym zbiorze zachodzą na gęstym zbiorze punktów jak w etapie 69 §2.

**Zakres znany bez (4).** Dla wszystkich wskazanych $`m`$ aż do $`q_m=\lfloor(m+h_0)/2\rfloor`$ włącznie mamy $`F_{i+1}>0`$ oraz rozwinięcia (9) etapu 70. Rzeczywiście dla parametru siodła $`a`$ z §3 mamy

```math
 \begin{gathered}
 a=A_m+O(T/A),\qquad A_m=A+O(1/(A\ell)),\\
 \frac{m(d-1/\log a)}{a\log a}=(d-1/\ell+o(1/\ell))H_n>h_0 .
 \end{gathered}
```

Używamy tutaj etapu 70 (2)–(3) na całym jego zakresie $`i\le\lfloor\tau m/2\rfloor`$. Podajmy jawnie rozszerzenie etapu 70 (9) na $`i>m/2`$. Dla $`u=i/m,\ w_m=4m/A_m^2,\ E_T=(1+T)/A^2`$ i współczynników z §8 mamy

```math
 \begin{aligned}
 B_i&=(w_m/w)^2 u(1-u)[1+(B(u)-1)/A_m+O(E_T)],\\
 D_i&=(w_m/w)[1-2u+\Gamma(u)/A_m+O(E_T)],\\
 \Gamma(u)&=2u-(1-2u)\log(1-u).
 \end{aligned}
```

Pierwszy wzór wynika wprost z (3) etapu 70 jak tam w §13. W drugim sumujemy $`D_i-D_{i-1}=-w^{-1}\partial_t\log B_i`$. Do $`q_m`$ pochodna z tego samego (3) daje przyrost $`(w_m/w)m^{-1}[-2+(3-B(u))/A_m+O(E_T)]`$. Tu $`B`$ z §3 jest gładka do $`u=3/5`$, a $`\Gamma'=3-B`$. Błąd sumy Riemanna to $`O(1/m)`$, a $`D_0`$ pochodzi z etapu 70 §13. Tak uzyskujemy jednostajność na rozszerzonym zakresie.

### 8. Skąd pochodzi czynnik dwa

*Strona 9 w PDF*

Przy stałej skali $`w`$ z §2 niech

```math
 \begin{aligned}
 {\cal L}_m^t(X^i)&=w^{m-i}a_{m-i}(t),\quad
 P_i(m;t)=w^{m-2i}F_{i+1}/F_i,\\
 B_i&=P_i/P_{i-1},\qquad D_i=-w^{-1}\partial_t\log P_i .
 \end{aligned}
```

Niech $`Q_i^{m,t}`$ oznacza wielomian moniczny ortogonalny do niższych potęg dla $`{\cal L}_m^t`$. Jego podpisana norma to $`(-1)^iP_i`$. Dla $`q=\lfloor m/2\rfloor`$ z etapu 69 §5 i etapu 70 §14 otrzymujemy

```math
 \log P_q\le-\nu+O(\log M+M(1+T)/A^2+H_n/A)
                       =-\nu+o(H_n).
```

Tutaj istotne jest zachowanie pierwszej poprawki sumującej się do zera. Dla $`q<i\le q_m`$ mamy $`B_i=1/4+o(1)`$ jednostajnie przez §7. Ponieważ $`q_m-q=h_0/2`$, mnożenie daje

```math
 P_{q_m}\le e^{-\nu-h_0\log2+o(H_n)} . \tag{5}
```

Dla $`j\le q_m`$ można dodać w wykładniku $`C(n-j)`$, cofając się po iloczynie jak w etapie 69 §5. Dla $`j<m/4`$ wystarcza $`P_j\le e^{CM}`$ z ograniczoności $`B_i`$ i początkowej normy.

**Wartości w $`-1`$.** Piszemy $`R_j(m;t)=(-1)^jQ_j^{m,t}(-1)`$, $`R_j^*=R_j(m_0;0)`$. Dla $`j\le q_m`$ rekurencja

```math
 R_{i+1}=(1+D_i)R_i+B_iR_{i-1},\quad R_0=1,\ B_0=0
```

ma dodatnie współczynniki przy obecnych składnikach, z $`1+D_i\ge1/2`$. W porównaniu z $`m_0,0`$ ich względne zmiany wynoszą $`O(S_*/M+(1+T)/A^2)`$ przez §7. Po $`n`$ krokach to $`e^{o(H_n)}`$, bo $`S_*=o(H_n)`$. Stąd $`R_j(m;t)=e^{o(H_n)}R_j^*`$, z ilorazami sąsiednich $`R_j^*`$ ograniczonymi z obu stron przez dodatnie stałe.

### 9. Sprawdzenie brzegu po zmianie poziomu

*Strona 10 w PDF*

Pracujemy w punkcie ścisłych znaków i pomijamy $`t`$. Tożsamości etapu 69 (7) dają

```math
 \begin{aligned}
 R_j(m)&=R_{j-1}(m-1)+
           \frac{P_{j-1}(m-1)}{P_{j-1}(m)}R_{j-1}(m),\\
 R_j(m)&=R_j(m-1)+
           \frac{P_j(m)}{P_{j-1}(m-1)}R_{j-1}(m-1).
 \end{aligned} \tag{6}
```

Gdy $`2j>m+h_0`$, w pierwszej linii oba punkty z mniejszym stopniem są w $`{\cal D}_{S_*}`$. Na najniższym poziomie $`m=m_0-2S_*`$ warunek ten nie może zachodzić. Indukcja po $`2j-m-h_0`$ daje dodatniość $`R_j`$ w całym obszarze. Podnosząc poziom w drugiej linii dla $`j\ge1`$, dostajemy $`R_j(m)\le R_j(m_0)`$. Dla $`j=0`$ zachodzi równość.

Teraz ograniczamy się do $`{\cal D}_s`$. W drugiej linii $`R_j(m-1)>0`$ jest dostępne w większym obszarze. Dla $`2j>m+h_0`$ mamy

```math
 \frac{P_j(m)}{R_j(m)}
   \le \frac{P_{j-1}(m-1)}{R_{j-1}(m-1)} .
```

Kolejne kroki zmniejszają oba indeksy o jeden i kończą się w

```math
 p=m-j+h_0,\quad m'=2p-h_0,\quad n-s\le p<j,\quad q_{m'}=p .
```

Z pierwszej linii $`R_j(m)\ge R_p(m')`$. Przez (5), $`j-p\le s=o(H_n)`$ i porównanie z $`R_j^*`$ dostajemy na całym $`{\cal D}_s`$

```math
 \begin{aligned}
 R_j(m)&\ge e^{-o(H_n)}R_j^*,\\
 P_j(m)&\le\exp[-\nu-h_0\log2+o(H_n)+C(n-j)] .
 \end{aligned} \tag{7}
```

W szczególności utrata stałej na każdy z $`s`$ kroków nie zmienia współczynnika przy $`h_0`$. Zapas jednego poziomu realizuje poprawkę z etapu 69 §7.

### 10. Ustalony wielomian i krótki zakres pochodnych

*Strona 11 w PDF*

Wybieramy $`Q=Q_n^{m_0,0}`$ i $`g(t)={\cal L}_{m_0}^t(Q^2)`$. Pokażemy

```math
 \boxed{\quad |g^{(j)}(t)|\le
 w^j\exp[-\nu-h_0\log2+o(H_n)]
       \quad(0\le j\le s,\ 0\le t\le T).\quad} \tag{8}
```

Najpierw $`Q=\sum_i c_i(t)Q_i^{m_0,t}`$. Z różniczkowania ortogonalności
$`\partial_t Q_i^{m_0,t}=-wB_iQ_{i-1}^{m_0,t}`$.
Rzeczywiście pochodna funkcjonału to $`-w{\cal L}_{m_0}^t(X\,\cdot)`$. Ostatni test przez $`X^{i-1}`$ daje iloraz podpisanych norm. Stąd $`c_n=1,\ c_i'=wB_{i+1}c_{i+1},\ c_i(0)=0`$ dla $`i<n`$ i

```math
 |c_i(t)|\le(CwT)^{n-i}/(n-i)! .
```

Dla $`m=m_0-j`$ rozwińmy $`Q_i^{m_0,t}=\sum_k U_{ik}Q_k^{m,t}`$. W każdym kroku obniżenia poziomu współczynnik przy zachowanym stopniu wynosi 1, a przy zmniejszeniu stopnia jest ujemny według etapu 69 (7). Mamy $`0\le i-k\le j`$ i

```math
 \sum_k|U_{ik}|R_k(m;t)=R_i(m_0;t).
```

Wszystkie punkty należą do $`{\cal D}_s`$. Przez §8 i (7) otrzymujemy $`|U_{ik}|\le e^{o(H_n)}`$. Dla dowolnej stałej $`C_1'>C`$ z (7)

```math
 \sum_k e^{C_1'(n-k)}\left|\sum_i c_iU_{ik}\right|
 \le (s+1)e^{o(H_n)+C_1's+CwT e^{C_1'}}=e^{o(H_n)}.
```

Mamy $`wT=O(\nu\ell^2/A)=o(H_n)`$. Stosujemy (7) do tożsamości $`(-1)^jg^{(j)}=w^j\sum_k(-1)^kP_k(m;t)(\sum_i c_iU_{ik})^2`$. To dowodzi (8) na gęstym zbiorze i następnie przez ciągłość.

## Etap 71. Odtworzenie jądra

### 11. Zmiana stopnia przy stałym poziomie

*Strona 12 w PDF*

Dla $`q_0=m_0/2\le q\le n`$ pracujemy w zerze, na poziomie $`m_0`$ i w skali naturalnej. Niech $`J_q`$ oznacza mnożenie przez $`X`$ modulo wielomian $`w^q Q_q^{m_0,0}(X/w)`$, w bazie monicznych wielomianów ortogonalnych stopni poniżej $`q`$ w skali naturalnej. Kładziemy

```math
 \chi_q(z)=\det(1-zJ_q),\quad
 {\cal T}_q(f)=a_{m_0}(0)[f(J_q)]_{00},\quad
 W_q(z)=\sum_{j\ge0}{\cal T}_q(X^j)z^j .
```

Przez dzielenie wielomianów jak w etapie 69 §9 mamy

```math
 \begin{aligned}
 {\cal T}_q(X^j)&=a_{m_0-j}(0) &&(0\le j<2q),\\
 a_{m_0-2q}(0)-{\cal T}_q(X^{2q})
   &=(-1)^q w^{2q-m_0}P_q(m_0;0)=:e_q .
 \end{aligned}
```

Obowiązuje to również dla ujemnych indeksów $`a`$. Przy $`q<n`$ różnica $`W_{q+1}-W_q`$ ma po pomnożeniu przez $`\chi_q\chi_{q+1}`$ stopień co najwyżej $`2q`$, przez wzór na odwrotność macierzy. Pierwsze $`2q`$ współczynników znikają, więc

```math
 W_{q+1}-W_q=e_q z^{2q}/(\chi_q\chi_{q+1}) . \tag{9}
```

To jest zmiana stopnia przy tym samym funkcjonale momentów.

Definiujemy funkcje całkowite

```math
 S_q^*(t)=\sum_{j\ge0}{\cal T}_q(X^{m_0+j})\,\frac{(-t)^j}{j!}.
```

Z (9) różnica $`S_{q+1}^*(u^2)-S_q^*(u^2)`$ jest wyrazem stałym rozwinięcia

```math
 e_q z^{2q-m_0} e^{-u^2/z}/(\chi_q(z)\chi_{q+1}(z)).
```

Czynnik $`z^{2q-m_0}`$ będzie potrzebny razem z odwrotnym skalowaniem w $`e_q`$.

### 12. Dokładna tożsamość z dodatkowym całkowaniem

*Strona 13 w PDF*

Niech $`Vf(t)=-\int_0^t f(x)\,dx`$ i $`p(z)=\chi_n(z)^2=\sum_{i=0}^M p_i z^i`$. Mamy $`\chi_n(z)=(wz)^n Q(1/(wz))`$, stąd

```math
 w^{h_0}g(t)=\sum_{i=0}^M p_i a_{i-h_0}(t).
```

Pokażemy

```math
 p(V)(S-S_n^*)=w^{h_0} V^{h_0}g . \tag{10}
```

Dla $`j\ge0`$ podpisana pochodna $`(-\partial_t)^j`$ lewej strony w zerze to

```math
 \sum_{i\le\min(j,M)}p_i
    \big[a_{i-j}(0)-{\cal T}_n(X^{m_0+j-i})\big].
```

Dla $`j<h_0`$ jest to zero przez dokładność do stopnia $`M-1`$. Dla $`j\ge h_0`$ wolno dopełnić sumę do $`M`$, bo dodatkowe potęgi mają stopnie od 0 do $`m_0-1`$. Pełna suma z $`{\cal T}_n`$ znika, gdyż oblicza wartość na $`X^{j-h_0}[w^nQ(X/w)]^2`$. Pozostaje $`w^{h_0}(-\partial_t)^{j-h_0}g(0)`$. To dowodzi (10) przez analityczność w zerze i wzdłuż półosi.

Piszemy $`1/p(z)=\sum_{i\ge0}b_i z^i,\ {\cal B}=\sum b_i V^i`$. Na każdym skończonym odcinku lub dysku o środku zero i promieniu $`R`$ mamy $`\|V^i\|\le R^i/i!`$. Szereg jest zbieżny w normie i odwraca $`p(V)`$. Niech $`P_g`$ będzie wielomianem Taylora $`g`$ do stopnia $`s-1`$. Z (10), dla

```math
 E(u)=S_n^*(u^2)+w^{h_0}({\cal B}V^{h_0} P_g)(u^2),
```

otrzymujemy dokładnie

```math
 \Phi(u)-E(u)=(-1)^s w^{h_0}({\cal B} V^h g^{(s)})(u^2)
                 \qquad(u\in\mathbb R). \tag{11}
```

Tu $`h=h_0+s`$ i korzystamy z parzystości. Wykorzystamy wszystkie $`h`$ całkowań po prawej stronie.

### 13. Wzrost przybliżenia i kontrola odwrotności

*Strona 14 w PDF*

Dla każdego ustalonego $`C>0`$ mamy

```math
 |E(u)|\le \exp\{\sigma\nu|\Im u|+o(\nu)\}\qquad(|u|\le C\ell). \tag{12}
```

Podajemy szczegóły. Dla $`q_0\le q\le n`$ oszacowania z §7 dają w skali naturalnej

```math
 \operatorname{tr}J_q=\nu^2(1+O(1/A)),\qquad
 \max_{\xi\in{\rm spec}(J_q)}|\xi|=O(\nu/A).
```

Sumujemy $`w_{m_0}(1-2i/m_0+O(1/A))`$ do $`q-1`$. Zmiana końca o $`O(H_n)`$ i zmiana $`m_0/M`$ o $`O(1/(A\ell))`$ mieszczą się w błędzie. Dla widma sprzęgamy macierz przez $`\operatorname{diag}(w^{-i})`$ jak w etapie 69 §9.

Na okręgu $`|z|=\max(|u|,1/\ell)/(\sqrt2\,\nu)`$ rozwinięcie logarytmu daje

```math
 \log[1/(\chi_q\chi_{q+1})]=2\nu^2 z+O_C(\nu\ell^2/A).
```

To samo zachodzi dla $`\chi_n^2`$. Maksimum części rzeczywistej $`2\nu^2z-u^2/z`$ jest co najwyżej $`\sigma\nu|\Im u|+O(\nu/\ell)`$ jak w etapie 70 §15. W wyrazie stałym z §11 mamy $`|wz|<1`$ i $`P_q(m_0;0)\le e^{-\nu+o(H_n)}`$ przez iloczyn do $`q_0`$, a następnie $`B_i<1`$. Wyraz początkowy $`S_{q_0}^*`$ jest zwykłym przybliżeniem na poziomie $`2q_0`$. Stosujemy etap 70 §§15–16 z dowolnym stałym mnożnikiem przy $`\ell`$. Zamiana $`\nu_{q_0}=m_0/A_{m_0}`$ na $`\nu`$ kosztuje $`o(\nu)`$ także po pomnożeniu przez $`\ell`$. Sumowanie (9) daje (12) dla $`S_n^*`$.

Dla splotu w $`{\cal B}`$ jądro jest wyrazem stałym $`-z^{-1}e^{-u^2/z}/p(z)`$ jak w etapie 69 §12. Obowiązuje ta sama osłona. Na $`|t|\le C^2\ell^2`$ z (8) mamy $`|P_g(t)|\le e^{-\nu+o(\nu)}`$ i $`\|(wV)^{h_0}\|\le e^{w C^2\ell^2}=e^{o(\nu)}`$. Całkowanie po promieniu daje (12).

## Etap 71. Uśrednienie

### 14. Okno, które zachowuje właściwą stałą

*Strona 15 w PDF*

Niech $`k=h-2,\ B>8/b,\ R=Bk`$. Symbol $`B`$ bez argumentu oznacza odtąd ustaloną długość w skali $`k`$. Używamy

```math
 \begin{aligned}
 W(x)&=x^k(1-x/R)^k\quad(0\le x\le R),\\
 Z&=\int_0^R W(x)e^{-bx}\,dx,\qquad
 \Omega(u)=Z^{-1}\int_0^R W(x)e^{\mathrm{i} xu}\,dx .
 \end{aligned}
```

Okno jest całkowite, $`\Omega(\mathrm{i} b)=1`$ oraz $`|\Omega(u)|\le e^{bR}=e^{o(\nu)}`$ w górnej półpłaszczyźnie. Dla $`\lambda_B=b+2/B`$ mamy

```math
 Z\ge\int_0^{R/2} x^k e^{-\lambda_B x}\,dx
   \ge \frac{k!}{2\lambda_B^{k+1}}
```

dla dużego $`k`$. Pierwsza nierówność wynika z $`\log(1-v)\ge-2v`$ dla $`0\le v\le1/2`$. Z części powyżej $`R/2`$ tracimy ułamek najwyżej $`2(k+1)/(R\lambda_B)`$ przez pierwszy moment.

Niech $`\Re q>0,\ \xi>0`$. Dla $`x\ge0`$ kładziemy

```math
 U_k(x)=\frac{q^k}{(k-1)!}
  \int_0^\infty t^{k-1}
       \exp\left(-\frac{(\xi+x+qt)^2}{4q}\right)dt .
```

Mamy $`U_k^{(k)}(x)=(-1)^k e^{-(\xi+x)^2/(4q)}`$, bo pochodna po $`x`$ wykładniczej równa się $`q^{-1}`$ razy pochodna po $`t`$. Wszystkie całki są zbieżne, gdyż moduł wykładniczej jest najwyżej $`e^{-(\xi+x)t/2}`$. Stąd

```math
 |U_k(x)|\le(2|q|/\xi)^k .
```

Wartości brzegowe $`W,\ldots,W^{(k-1)}`$ znikają na obu końcach. Przeniesiemy wszystkie pochodne na wagę.

### 15. Znoszenie potęg zmiennej Laplace’a

*Strona 16 w PDF*

Ze wzoru Rodriguesa $`W^{(k)}(x)=k!\,{\rm P}_k(1-2x/R)`$, gdzie $`{\rm P}_k`$ jest wielomianem Legendre’a. Na $`[-1,1]`$ jego moduł nie przekracza 1. Na przykład całkując potęgi $`(t+\mathrm{i}\sqrt{1-t^2}\cos v)^k`$ po $`0\le v\le\pi`$ i dzieląc przez $`\pi`$, dostajemy $`{\rm P}_k(t)`$ przez rozwinięcie funkcji tworzącej $`(1-2tz+z^2)^{-1/2}`$. Każda z potęg ma moduł co najwyżej 1. Przez §14 i całkowanie przez części

```math
 \left|Z^{-1}\int_0^R W(x)e^{-(\xi+x)^2/(4q)}\,dx\right|
 \le 2R\lambda_B (2\lambda_B |q|/\xi)^k . \tag{13}
```

Ustalmy $`D_*>0`$, $`T=D_*^2\ell^2,\ \eta=4/T,\ c=\eta\nu/2`$. Niech $`F(t)=g^{(s)}(t){\bf1}_{[0,T]}(t)`$ i $`D_h`$ oznacza jądro splotowe $`{\cal B}V^h`$ na półosi. Dla $`p=c+\mathrm{i} v`$ mamy

```math
 \begin{aligned}
 D_h(t)&=\sum_{j\ge0} b_j(-1)^{j+h}
                  \frac{t^{j+h-1}}{(j+h-1)!}\quad(t\ge0),\\
 {\cal L}D_h(p)&=(-1)^h p^{-h}/\chi_n(-1/p)^2 .
 \end{aligned}
```

Tutaj $`{\cal L}`$ oznacza transformatę Laplace’a. Mamy $`c\gg\nu/A`$ oraz $`c/(\nu/A)\to\infty`$, więc promień zbieżności $`1/\chi_n^2`$ przekracza $`1/c`$. Całkowanie szeregu z wagą $`e^{-ct}`$ jest bezwzględnie dozwolone. Jednostajnie na tej prostej

```math
 \log|\chi_n(-1/p)^{-2}|=-2\operatorname{tr}J_n\Re(1/p)
                 +O_{D_*}(\nu\ell^4/A)\le o(H_n).
```

Pierwszy wyraz jest niedodatni, a osłona reszty wynika z §13 i $`n(\ell^2/A)^2=O(\nu\ell^4/A)`$. Tu ważny jest znak przy $`1/p`$.

### 16. Oszacowanie transformaty reszty

*Strona 17 w PDF*

Przedłużmy prawą stronę (11) na osi przez $`D(u)=(-1)^s w^{h_0}(D_h*F)(u^2)`$. Na $`|u|\le\sqrt T`$ jest to dokładnie $`\Phi(u)-E(u)`$. Używamy unitarnej transformaty Fouriera ze znakiem dodatnim. Odwrócenie Laplace’a na prostej z §15 jest zwykłym odwróceniem Fouriera dla splotu z wagą $`e^{-ct}`$. Splot po przedłużeniu zerem jest ciągły i transformata jest całkowalna, bo $`h\ge3`$ i $`|{\cal L}F|\le T\|F\|_\infty`$.

Obliczamy transformatę $`D(u)\Omega(u)e^{-\eta\nu u^2}`$. Po odwróceniu Laplace’a całka po $`u`$ dla przesunięcia $`x`$ z okna wynosi

```math
 \int_{\mathbb R}e^{-qu^2+\mathrm{i}(\xi+x)u}du
   =\sqrt{\pi/q}\,e^{-(\xi+x)^2/(4q)},\quad
 q=\eta\nu-p=c-\mathrm{i} v.
```

Zamianę całek uzasadnia $`e^{-cu^2}|p|^{-h}`$ z czynnikiem stałym dla każdego $`n`$. Mamy $`|q|=|p|`$. Z (13) pozostaje zatem $`|p|^{-h+k}=|p|^{-2}`$, a całka po $`v`$ daje $`\pi/c`$. Dla $`\xi\ge\sigma\nu`$ przez (8) otrzymujemy

```math
 \begin{aligned}
 |\widehat{D\,\Omega e^{-\eta\nu(\cdot)^2}}(\xi)|
 &\le e^{-\nu-h_0\log 2+o(H_n)}
       w^h\left(\frac{2\lambda_B}{\sigma\nu}\right)^{h-2}\\
 &\le\exp\left[-(1+d)\nu+
 \left(d\log\frac{4\lambda_B}{\sigma}-K_++o(1)\right)H_n\right].
 \end{aligned} \tag{14}
```

W błędzie wykładnika uwzględniliśmy czynniki wielomianowe w $`\nu`$, gdyż $`\log\nu=o(H_n)`$. Użyliśmy $`h\log A=d\nu+K_+H_n+O(\ell)`$ oraz $`h_0/H_n\to d`$. Usunięcie straty z etapu 70 §16 polega na zniesieniu potęg przed wzięciem modułu całki po $`v`$. Nie stosujemy tu osłony $`T^h/h!`$.

## Etap 71. Sygnał theta

### 17. Co wynikałoby ze znaków w trójkącie

*Strona 18 w PDF*

Ponieważ $`4b/\sigma=y_0/2`$, ustalamy kolejno $`B>8/b`$ duże, $`\epsilon>0`$ małe i $`D_*>0`$ duże tak, aby

```math
 m_*=K_+-d\log(4\lambda_B/\sigma)>3b\epsilon/2,\qquad
 \epsilon D_*/2>6 .
```

Niech $`\alpha_*=\sigma+\epsilon/\ell,\ J_\ell=[\alpha_*-\epsilon/(2\ell),\alpha_*+\epsilon/(2\ell)]`$ i $`f(u)=e^{-\eta\nu u^2}\Omega(u)\Phi(u)`$. Obliczamy $`\widehat f`$ dla $`\xi/\nu\in J_\ell`$.

**Ogony.** Z odwrócenia w §16 przed całkowaniem po $`u`$ i z (8)

```math
 \begin{aligned}
 |D(u)|&\le e^{cu^2-\nu-h_0\log2+o(H_n)}
         w^h T\int_{\mathbb R}|c+\mathrm{i} v|^{-h}\,\frac{dv}{2\pi}\\
 &\le e^{cu^2-(1+d)\nu+o(\nu)} .
 \end{aligned}
```

Całka z miarą $`dv`$ jest najwyżej $`\pi c^{1-h}`$, a $`w/c=2D_*^2\ell^2/A`$. Dla $`|u|>\sqrt T`$ ogon z $`D`$ po dodaniu obu wag wnosi najwyżej $`e^{-(3+d)\nu+o(\nu)}`$, bo $`cT=2\nu`$. Ogon z ograniczoną $`\Phi`$ wnosi $`e^{-4\nu+o(\nu)}`$.

**Środek.** Na odcinku $`[-\sqrt T,\sqrt T]`$ mamy $`\Phi=D+E`$. Część z $`D`$ rozszerzamy do całej osi i stosujemy (14). Część z $`E`$ przesuwamy na wysokość $`\sqrt T`$. Przez (12) i §14 wykładnik podzielony przez $`\nu`$ wynosi na górze najwyżej $`-\epsilon D_*/2+4+o(1)`$. Na bokach jest najwyżej $`-4+o(1)`$, bo $`\eta v^2-\epsilon v/(2\ell)\le0`$ do tej wysokości. Stąd

```math
 |\widehat f(\xi)|\le e^{-(1+d)\nu-(m_*+o(1))H_n}.
```

Dla $`y=b-1/\nu,\ G(x)=e^{-\eta\nu y^2} f(x+\mathrm{i} y)`$ przesuwamy kontur tylko wewnątrz pasa theta jak w etapie 69 (14). Okno jest tam ograniczone dla każdego $`n`$. Z $`y\xi\le(1+d)\nu+3b\epsilon H_n/2`$ dostajemy dla pewnego $`c_*>0`$

```math
 |\widehat G(\xi)|=e^{y\xi-\eta\nu y^2}|\widehat f(\xi)|
                 \le e^{-c_* H_n} . \tag{15}
```

### 18. Okno zachowuje sygnał

*Strona 19 w PDF*

Niech $`N_*=\sqrt\nu,\ U(v)=\nu^{-9/4}G(v/N_*)`$. Dla gęstości proporcjonalnej do $`W(x)e^{-yx}=e^{-V_0(x)}`$ na $`(0,R)`$ oznaczmy zmienną losową przez $`X`$ i jej średnią przez $`\mu`$. Mamy $`V_0''=k/x^2+k/(R-x)^2\ge8k/R^2`$. Całkując przez części, otrzymujemy

```math
 1=\mathbb E[(X-\mu)(V_0'(X)-V_0'(\mu))]
 \ge (8k/R^2)\operatorname{Var}X .
```

Stąd $`|\Omega(v/N_*+\mathrm{i} y)|\le e^{R/\nu}=1+O(1/\ell)`$ na osi, a dla ograniczonego $`v`$, z rozwinięcia wokół średniej,

```math
 \Omega(v/N_*+\mathrm{i} y)
 =e^{\mathrm{i}\mu v/N_*}\big(1+O_B((1+v^2)k/\nu)\big).
```

Istotnie iloraz całek normalizujących przy $`y,b`$ leży w $`[1,e^{R/\nu}]`$.

Z etapu 70 §§17–18 dla naszej $`\eta`$ mamy $`\|U\|_2=O_{D_*}(\ell^{3/2})`$, a na zwartym odcinku w $`v>0`$

```math
 U(v)=\sum_{j\ge0} A_j(v)e^{\mathrm{i} N_*\phi_j(v)}+O(1/\ell),\quad
 \phi_j(v)=\frac{a_j}{4v}-2\eta bv+\frac{\mu v}{\nu}.
```

Tu $`a_j=\pi(j+1/2)^2`$, a amplitudy są z etapu 70 §17. Wybieramy

```math
 v_0=\sqrt{a_0/[4(\alpha_*-2\eta b+\mu/\nu)]},\qquad \phi_0'(v_0)=-\alpha_* .
```

Punkt zbiega do dodatniej liczby, bo $`0\le\mu\le R=o(\nu)`$.

Użyjmy testu $`V(v)=\chi((v-v_0)/w_*)e^{-\mathrm{i}N_*\alpha_*v}`$ z etapu 70 §18, $`w_*=N_*^{-2/3}`$. Pierwszy składnik daje moduł co najmniej $`c_1 w_*`$, bo $`N_*w_*^2\to0`$ i $`|A_0(v_0)|`$ ma dodatnią granicę. Dla $`j\ge1`$ dalej $`|\phi_j'+\alpha_*|\ge c_2 a_j`$ na nośniku, więc ich łączny wkład to $`O(1/N_*)`$. Błąd okna daje $`O(w_*/\ell)`$. Poza pasmem norma transformaty testu wynosi $`O(\sqrt{w_*}(N_*w_*\epsilon/(2\ell))^{-2})`$. Po pomnożeniu przez $`\|U\|_2`$ to $`o(w_*)`$. Plancherel i $`\|V\|_2=O(\sqrt{w_*})`$ dają

```math
 \nu^{-4}\int_{\xi/\nu\in J_\ell}|\widehat G(\xi)|^2\,d\xi\ge c_3w_*,
```

co przeczy (15). Stałe $`c_i`$ są dodatnie.

## Etap 71. Złożenie

### 19. Drugi wyraz dla wszystkich rzędów

*Strona 20 w PDF*

Dla każdego ustalonego $`K_+>K_0`$ wykluczyliśmy jednoczesne znaki z (4) dla wszystkich dostatecznie dużych $`n`$. Weźmy punkt naruszenia i $`k'=n-j`$. Przez §7 musi być $`2j>m+h_0`$, skąd $`0\le k'<S_*`$. Jeden ze znaków do rzędu $`r-k'=j+1`$ jest ujemny. Przez §1 i (4) mamy

```math
 m(r-k')>m\ge M-h_0-S_*-k'=M-h-1-k'.
```

Wobec tego $`\Delta(r-k')<h+3-k'`$. Ponieważ wszystkie wymagania dla niższego rzędu obowiązują też dla wyższego, $`m(r)\ge m(r-k')`$. Stąd

```math
 \Delta(r)\le\Delta(r-k')+2k',\qquad
 \Delta(r)+\Delta(r-k')<2h+6 .
```

**Użycie dolnej granicy.** Jednostajnie w tym zakresie $`H_{n-k'}/H_n=1+O(1/(A\ell))`$ i $`\log A_{2(n-k')}=\ell+o(1)`$. Stosując (3) do $`r-k'`$, dostajemy

```math
 \limsup_{r\to\infty}\ell(\Delta(r)/H_n-d)\le 2K_+-K_0 .
```

Dopiero teraz przechodzimy z $`K_+`$ w dół do $`K_0`$. W połączeniu z (3) daje to (2).

**Zmiana skali.** Równanie siodła daje $`2A=\log r-L_r+O(1)`$ oraz $`\ell=L_r-\log2+O(L_r/\log r)`$. Zatem

```math
 \begin{aligned}
 H_n\log r\,L_r/r&=4(1+\log2/L_r+O(L_r^{-2})),\\
 D_r&=4d+\frac{4(K_0+d\log2)}{L_r}+o(1/L_r).
 \end{aligned}
```

Ostatecznie $`4d=\sqrt2\,\pi-4`$, a $`K_0+d\log2=d\log y_0`$. To dowodzi (1) przy założeniach z §1. Poprawkę można też zapisać jako przesunięcie w mianowniku

```math
 \Delta(r)=\frac{4d\,r}{\log r\,[L_r-\log y_0+o(1)]} .
```

Nie wolno na tej podstawie wyliczać współczynnika przy następnej potędze $`1/L_r`$.

## Etap 71. Kontrole

### 20. Zapas parametrów i koszt uśrednienia

*Strona 21 w PDF*

**Jeden wybór dla obu stron.** Dla dowolnego $`0<\delta_* \le1/10`$ można wziąć

```math
 \begin{aligned}
 K_\pm&=K_0\pm\delta_*,\quad \omega=\delta_*/10,\quad
 y_1=y_0(1-\delta_*),\quad\zeta=\delta_*^2/10,\\
 B&=100/\delta_*,\qquad \epsilon=\delta_*,\qquad D_*=16/\delta_* .
 \end{aligned}
```

Rzeczywiście $`-\log(1-\delta_*)\le10\delta_*/9`$, więc $`3\omega+d\log(y_0/y_1)<\delta_*/2`$. Z $`\zeta<y_0\delta_*`$ i $`4\zeta y_1<2y_0^2\delta_*^2`$ dostajemy obie nierówności z §5. Ponadto

```math
 m_*-3b\epsilon/2
 \ge \delta_*\left(1-\frac{2d}{100b}-\frac{3b}{2}\right)
 >\delta_*/3 .
```

Użyliśmy $`\log(1+x)\le x`$ i $`0{,}39<b<0{,}40,\ 0<d<0{,}12`$. W §17 mamy $`\epsilon D_*/2=8`$. Progi stosowalności oszacowań nadal mogą zależeć od $`\delta_*`$.

**Dlaczego w (13) pojawia się $`b`$.** Dla dowolnej niezerowej wagi $`W\ge0`$ klasy $`C^k`$ na $`[0,R]`$ z tymi samymi zerowymi danymi brzegowymi co w §14, całkowanie przez części daje

```math
 b^k Z=\int_0^R W^{(k)}(x)e^{-bx}\,dx
             \le\int_0^R |W^{(k)}(x)|\,dx .
```

Dla wag z §14 mamy z kolei

```math
 b\le\left(\frac{\|W^{(k)}\|_1}{Z}\right)^{1/k}
       \le \lambda_B (2R\lambda_B)^{1/k}.
```

W granicy górnej po $`k`$ przy ustalonym $`B`$, a następnie przy $`B\to\infty`$, obie strony zbiegają do $`b`$. Stała jest więc optymalna w kroku, w którym używamy normy całkowej pochodnej i supremum funkcji pierwotnej. Ten wniosek dotyczy tylko tej konkretnej nierówności.

### 21. Co zostało sprawdzone

*Strona 22 w PDF*

Plik check71.py zawiera cztery grupy kontroli, a checks71.log zapisuje wynik. Pierwsze trzy grupy używają liczb całkowitych, ułamków i rachunku symbolicznego. Ostatnia używa arytmetyki przedziałowej Arb z precyzją 160 bitów.

**Indeksy.** Dla 1650 trójek $`(n,h_0,s)`$ sprawdzono 699 831 punktów obszaru (4), kroki do sąsiednich stopni i poziomów oraz rachunek z §19. W 7095 odwołaniach z mniejszego obszaru trzeba było użyć większego obszaru z $`S_*=s+1`$.

**Odtwarzanie jądra.** Jako model lokalny użyto $`S(t)=(2-t)^8/8!`$ dla $`0\le t\le2`$, przedłużony zerem powyżej 2. Wtedy $`a_i(0)=2^{i+8}/(i+8)!`$ dla $`i\ge-8`$, a niższe indeksy dają zero. Przy skali $`w=13/7`$ sprawdzono (10) na pochodnych w zerze do rzędu $`2n+19`$ dla 19 par $`(n,h_0)`$. Po odwróceniu $`p(V)`$ sprawdzono też (11) do tego samego rzędu w 76 przypadkach z $`s=1,2,3,6`$. Dla 39 par sąsiednich stopni sprawdzono współczynniki (9) do potęgi $`4n+19`$. Program konstruuje macierze mnożenia w bazie potęgowej niezależnie od rekurencji z §8.

**Okno i parametry.** Sprawdzono wzór Rodriguesa i warunki brzegowe do $`k=20`$, tożsamość dla pochodnych Gaussa, rachunek fazy, minimum paraboli i pierwszy wyraz kontrakcji. Osobno sprawdzono $`K_0,C_0,C_1`$ i przykłady z §20 dla $`\delta_*=10^{-1},\ldots,10^{-5}`$. W szczególności

```math
 0{,}04650674538880<C_1<0{,}04650674538882 .
```

**Zakres.** Pełne powtórzenie programu weryfikującego etap 70 dało zgodność z dziennikami etapów 65, 66, 69 i 70. Kontrole skończone służą wykrywaniu błędów. Wniosek asymptotyczny wymaga dowodów z §§1–19 wraz z przywołanymi tam pracami. Szczególnej uwagi przy recenzji wymagają jednostajność na dyskach z §§3–6, rozszerzenie (9) etapu 70 w §7 oraz przejścia między transformatami z §§15–18.
