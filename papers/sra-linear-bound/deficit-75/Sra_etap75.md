# Próg znaków dla jądra Sry

[Wersja ze składem matematycznym (PDF)](Sra_etap75.pdf) · [Źródło (TeX)](Sra_etap75.tex) · [Kod i instrukcja](README.md)

**Etap 75**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Niech $`m(r)`$ będzie minimalną liczbą całkowań z §1. Zapiszmy

```math
 R=\log r,\quad L_r=\log R,\quad D_r=(2r-m(r))R L_r/r .
```

Niech $`y_0=\pi/\sqrt8,\ d=y_0-1,\ X_r=L_r-\log y_0`$. Dla $`X>0`$ definiujemy $`z(X)`$ jako jedyne dodatnie rozwiązanie

```math
 Xz=\sqrt{y_0^2+z^2}-1-z\operatorname{arsinh}(z/y_0).
```

**Twierdzenie przy założeniach z §1.** Dla całkowitych $`r\to\infty`$

```math
 \boxed{\displaystyle
 \lim_{r\to\infty}\big\{R[D_r-4L_r z(X_r)]-4dL_r\big\}
 = C_{75}.} \tag{1}
```

Stała jest równa kandydatowi z etapu 74. Dokładniej

```math
 \begin{aligned}
 N&=\tfrac12-\tfrac32\log2,\qquad g=\tfrac12+\log2,\\
 H_*&=N+y_0g/2=0{,}12290588556277\ldots,\\
 C_{75}&=4d[1+\log y_0-\log(4/\pi)]+8H_*\\
       &=1{,}36565198348689\ldots .
 \end{aligned}
```

**Dwie zmiany.** Po stronie dolnej zachowujemy fazę w całce gamma dla iloczynu wielomianów. Po stronie górnej przenosimy przybliżenie wymierne wraz z argumentem jądra. Pozwala to dowolnie zmniejszyć stałą w wadze Gaussa, która w etapie 74 powodowała dodatnią stratę.

Wynik jest asymptotyczny. Argument wymaga niezależnej kontroli, również w zakresie prac, na których się opiera. Nie zakłada RH. Nie daje jawnego progu liczbowego ani dokładnego minimum dla zadanego rzędu.

## Etap 75. Zależności

### 1. Definicje i wejścia z poprzednich etapów

*Strona 2 w PDF*

Dla $`s\ge0`$ przyjmijmy

```math
 \begin{gathered}
 x_j=\pi j^2 e^{4u},\quad
 \Phi(u)=e^u\sum_{j\ge1}x_j(2x_j-3)e^{-x_j},\qquad S(s)=\Phi(\sqrt s),\\
 If(s)=\int_s^\infty f(v)\,dv,\quad a_m=I^mS\ (m\ge0),\quad
 a_{-k}=(-1)^k S^{(k)}\ (k>0).
 \end{gathered}
```

Dla $`\epsilon_j=(-1)^{j(j-1)/2}`$ niech $`m(r)`$ będzie najmniejszym całkowitym $`m\ge0`$, dla którego $`\epsilon_j\det[a_m(u_i+v_k)]_{i,k=1}^j\ge0`$ przy dwóch ściśle rosnących ciągach nieujemnych węzłów i $`1\le j\le r`$. Piszemy

```math
 F_j(m;s)=\epsilon_j\det[a_{m-i-k}(s)]_{0\le i,k<j},\quad F_0=1 .
```

Dla $`m\ge m(r)`$ mamy wszystkie te $`F_j\ge0`$. Ścisła dodatniość na całej półosi do rzędu $`r`$ wystarcza do $`m(r)\le m`$.

**Zakres warunkowości.** Odwołania dotyczą wersji e80820d projektu. Przyjmujemy następujące wyniki wcześniejszych prac.

**Dolna strona.** Kryterium z etapu 65 IV §4, obszary I–II, rozwiązanie pomocnicze i kontrolę zmian końca III §§2–16, z dopracowaniem w etapach 66, 70, 72 i 73 §§3–6. Ostatnie z tych oszacowań stosujemy tylko do granicy $`a\theta=2y_0`$. Rozwinięcie etapu 74 §§2–5 rozszerzamy w §4.

**Górna strona.** Z etapu 69 §2 bierzemy analityczność i fakt, że wyznaczniki nie znikają identycznie. Korzystamy z ortogonalności z jego §§6–10 oraz z okna i wykrycia sygnału z etapu 73 §§14–15 i 20–21 wraz z ich przesłankami. Nie zakładamy równości progu znaków z progiem porównawczym ani oszacowania (8) z etapu 74.

### 2. Skala i plan dowodu

*Strona 3 w PDF*

Niech $`\pi A_m e^{2A_m}=m`$. Ustalamy

```math
 \begin{gathered}
 n=r-1,\quad M=2n,\quad A=A_M,\quad\ell=\log A,\\
 \nu=M/A,\quad U=\nu/A,\quad w=4U,\quad \Delta=2r-m(r),\\
 b=\pi/8,\quad\sigma=2\sqrt2,\quad b\sigma=y_0,\quad P=\pi/2.
 \end{gathered}
```

Dla dużego $`a`$ piszemy

```math
 \begin{aligned}
 {\cal F}(v)&=\sqrt{y_0^2+v^2}-1-v\operatorname{arsinh}(v/y_0),\\
 X(a)&=\log(2a/y_0),\quad z_a=z(X(a)),\\
 {\cal R}_a(v)&={\cal F}(v)-X(a)v .
 \end{aligned}
```

Mamy $`z_a\sim d/\log a`$, bo $`{\cal F}(0)=d`$, zaś $`{\cal F}'(v)=-\operatorname{arsinh}(v/y_0)`$. Dla ustalonego rzeczywistego $`J`$

```math
 a{\cal R}_a\left(z_a+\frac{J}{a\log a}\right)=-J+o(1).
```

Celem obu części jest

```math
 \boxed{\displaystyle \Delta=\nu z_A+(H_*+o(1))U/\ell.} \tag{2}
```

Wzór (1) wynika wtedy z przeliczenia w etapie 74 §1. W szczególności nie obcinamy szeregu $`z`$ po ustalonej liczbie wyrazów.

**Dolna strona.** Ustalamy dowolne małe $`\eta>0`$ i przyjmujemy

```math
 p=z_a+(H_*-\eta)/(a\log a),\quad \tau=1+p/a,\quad q=\lfloor m\tau/2\rfloor.
```

Pokażemy ścisłe znaki do $`F_{q+1}`$ w obszarze dużego $`a`$. Parametr $`a`$ zależy od poziomu $`m`$ oraz punktu $`s`$, przy $`s=0`$ jest równy $`A_m`$. Część górna użyje tego wyniku z dowolnie małym zapasem.

## Etap 75. Dolna strona

### 3. Zatrzymanie wcześniejszego konturu

*Strona 4 w PDF*

Dla $`m,s`$ używamy siodła z III §2

```math
 m=\pi a e^L,\quad16s=L^2-2La,\quad \alpha=a/L\in(0,1/2],
 \quad k_0=8/L,\quad w_s=mk_0/a .
```

W zmiennej zespolonej $`z=W/k_0`$ dana wyjściowa ma postać

```math
 a_m(s+z)=\frac{k_0^{-m}}{(m-1)!}
 \int_0^\infty u^{m-1} S(s+(W+u)/k_0)\,du .
```

W III dolny koniec jest przemieszczany. Przyjmujemy tę samą normalizację przy każdym położeniu końca.

**Punkt zatrzymania.** W etapie 73 §§3–6 z nowym $`p`$ kończymy na $`\theta=2y_0/a`$. Oznaczamy otrzymany zarodek przez $`f(z)`$. Do tego miejsca nadal mamy zapas $`\kappa m/a^2`$ w wykładniku. Istotnie w osłonie bloków wystarcza $`0<p<1`$. W osłonie pasa wybór dużego $`D`$ jest niezależny od drugiego wyrazu $`p`$. W §5 etapu 73 dla $`2y_0\le a\theta\le\sqrt a`$ zapas $`p\log2`$ dominuje $`O(a^{-1/2})`$ i zmianę $`{\cal R}_a(p)=O(1/a)`$. Większe kąty wymagają tylko $`p\log a\to d`$ i $`p\log 2+2D/a<0{,}003`$. Zatem do $`q`$ włącznie mamy znaki i przybliżenie z III wraz z wykładniczo małą zmianą względem rozwiązania pomocniczego w zerze, również dla ustalonej liczby pochodnych.

Nie potrzeba jednego dużego dysku dla całego $`f`$. Osobno będziemy badać różnicę danych jako całkę po drodze końca. Na każdym jej odcinku użyjemy właściwego dla niego dysku. Zgodność zarodków przy składaniu wynika z wypukłości dziedziny z III (4).

### 4. Normy w punkcie zatrzymania

*Strona 5 w PDF*

Dla danych $`f`$ definiujemy funkcjonał $`\mathcal L(X^i)=w_s^{m-i}(-1)^if^{(i)}(0)`$. Niech $`Q_i`$ będą jego monicznymi wielomianami ortogonalnymi, $`{\cal L}(Q_i^2)=(-1)^i P_i`$, $`P_i>0`$ do $`q`$. W rekurencji

```math
 XQ_i=Q_{i+1}+D_i Q_i-B_i Q_{i-1},\qquad B_i=P_i/P_{i-1}
```

pierwszy wiersz nie ma ostatniego składnika. Niech $`h=i/m`$, $`\beta(h)=h/(1-h)-2\log(1-h)`$, $`\Gamma(h)=2h-(1-2h)\log(1-h)`$. Z $`Y,Z`$ z etapu 74 §3 otrzymujemy

```math
 \begin{aligned}
 \log B_i&=\log[h(1-h)]+(\beta(h)-1)/a\\
         &\quad+[Y(h)+\alpha Z(h)]/a^2+O(a^{-3})\qquad(i\ge1),\\
 D_i&=1-2h+\Gamma(h)/a+O(a^{-2}).
 \end{aligned} \tag{3}
```

W naturalnej zmiennej $`x=\log(1-W/a)`$ i dla $`S_0=e^x`$ współrzędne siodła $`v=a(1-Q/L)e^Q,\ W=a-Q+Q^2/(2L)-v`$ spełniają

```math
 \begin{aligned}
 Q&=x+(\alpha x-x/S_0)/a+O(a^{-2}),\\
 v/a&=S_0-x/a+(x/S_0-\alpha x+\alpha x^2/2)/a^2+O(a^{-3}).
 \end{aligned}
```

To zastępuje $`1/2`$ przez $`\alpha`$ przy $`V_1`$ w (3) etapu 74. Równanie dla $`V_1`$ jest liniowe jednorodne. Reszta w §4 tamtej pracy jest jednostajna, bo $`\alpha\in[0,1/2]`$ i pracujemy na tych samych dyskach. Drugą linię (3) daje suma pochodnych z etapu 70 §13 ze skalą $`w_s`$, bez zastępowania jej przez $`w_m`$. W szczególności $`D_i>0`$ do $`q`$, gdyż w pobliżu $`1/2`$ mamy $`\Gamma(1/2)=1`$ i $`p=o(1)`$.

### 5. Dane do oszacowania macierzy

*Strona 6 w PDF*

Niech $`M_i`$ będzie macierzą mnożenia przez $`X`$ modulo $`Q_i`$ w bazie monicznych wielomianów niższych stopni. Przez zmianę długości wektorów bazy dostajemy przekątną $`D_j`$ i pary $`\pm\sqrt{B_j}`$ na sąsiednich przekątnych. Norma operatorowa jest ograniczona. Piszmy

```math
 N_\alpha=-\log2+\alpha(1-\log2),\qquad \chi_i(z)=\det(I-zM_i).
```

Przyjmujemy $`\chi_0=1`$. Z (3) i sumowania z etapu 74 §5 mamy

```math
 \log P_q=-m/a-(mp/a)\log2+N_\alpha m/a^2+o(m/a^2).
 \tag{4}
```

Rzeczywiście $`\log P_0=m-m/a+O(\log m)`$ z III (5) po przywróceniu skali i wzorze Stirlinga. Czynniki zależne wykładniczo od $`L`$ w amplitudzie kosztują $`O(L)=O(\log m)`$. Za połową mamy $`mp/(2a)+O(1)`$ czynników $`1/4+O(1/a)`$. Ponadto $`P_i\ge P_q`$ do $`q`$, bo $`0<B_i<1`$.

Dla $`0\le i,j\le q,\ D=i+j,\ \rho=(2q-D)/m`$ oraz $`D\ge m/2`$ dostajemy

```math
 \begin{aligned}
 \operatorname{tr}M_i+\operatorname{tr}M_j
  &=m/2+mg/(2a)+O(m(\rho+a^{-2})),\\
 \operatorname{tr}(M_i^2)+\operatorname{tr}(M_j^2)
  &=O(m(\rho+a^{-1})).
 \end{aligned} \tag{5}
```

Do połowy używamy całek z §5 etapu 74. Wydłużenie do $`q`$ w pierwszej linii kosztuje $`O(m/a^2)`$, bo tam $`D_i=O(1/a)`$. Skrócenie o $`m\rho`$ pozycji kosztuje $`O(m\rho)`$. Znikanie głównego wyrazu drugiego śladu wynika z ujemnego iloczynu sąsiednich elementów.

## Etap 75. Kasowanie faz

### 6. Dokładna całka dla zmiany danych

*Strona 7 w PDF*

Dla $`a^{-2}\le y\le 2y_0`$ kładziemy $`\theta=y/a,\ |x|=\theta,\ z=a(1-e^x)/k_0`$. Niech $`\delta f(z)`$ będzie analitycznym przyrostem na tym dysku w $`x`$ i niech $`\delta{\cal L}`$ będzie zdefiniowany jak w §4. Dla $`e=0,1`$ oraz $`d'=i+j+e`$ zachodzi

```math
 \delta{\cal L}(X^e Q_iQ_j)
 =\frac{w_s^m}{2\pi\mathrm{i}}\oint
  \delta f(z)\frac{d'!}{(-w_s z)^{d'}}\,I_{ij}(x)\frac{dz}{z},
 \tag{6}
```

```math
 I_{ij}(x)=\frac{1}{d'!}\int_0^\infty e^{-v}v^{d'}
       \chi_i\left(\frac{m(e^x-1)}v\right)
       \chi_j\left(\frac{m(e^x-1)}v\right)\,dv .
```

W istocie $`Q_i(X)=X^i\chi_i(1/X)`$. Każde obniżenie stopnia o $`l`$ w iloczynie odpowiada w formule Cauchy’ego zastąpieniu $`d'!`$ przez $`(d'-l)!`$. Dokładnie to daje całka gamma. Obraz okręgu w $`z`$ ma orientację dodatnią i $`|dz/z|\le 2|dx/x|`$.

**Cel lokalny.** Wystarczy wykazać, że przy pewnym stałym $`\varepsilon>0`$ warunek

```math
 \begin{aligned}
 \log |w_s^m\delta f(z)|
 &\le m\left[1+\log\theta-\frac{C_y}{a}
       +\frac{N_\alpha-\varepsilon}{a^2}+\Re B(x)\right],\\
 C_y&=1+p\log(2/\theta),\qquad
 B(x)=x+x^2/6+gx/(2a)
 \end{aligned} \tag{7}
```

daje $`|\delta{\cal L}(X^e Q_iQ_j)|\le P_q\exp[-\varepsilon m/(2a^2)]`$. Potem zrealizujemy (7) na rzeczywistej drodze zmiany końca.

### 7. Obrót promienia gamma

*Strona 8 w PDF*

Dla $`D\ge m/2`$ pokażemy jednostajnie

```math
 \log|I_{ij}(x)|\le
 \Re\left[-mx/2-mgx/(2a)-mx^2/8\right]
       +O(m\rho/a)+o(m/a^2). \tag{8}
```

W całce (6) obracamy promień przez podstawienie $`v=e^{x/2}u`$. Po usunięciu potęg $`v`$ funkcja podcałkowa jest wielomianem razy $`e^{-v}`$. Łuk w nieskończoności znika. Względem gęstości $`e^{-u}u^{d'}/d'!`$ pozostaje czynnik o logarytmie

```math
 (d'+1)x/2-u(e^{x/2}-1)
 +\sum_{l=i,j}\log\chi_l(2m\sinh(x/2)/u),
```

gdzie sumujemy oba czynniki także przy $`i=j`$. Gałęzie logarytmów z zera stosujemy tylko dla $`d'/2\le u\le2d'`$.

Oznaczmy $`T_1=\operatorname{tr}M_i+\operatorname{tr}M_j,\ v_1=u-d'`$. Z szeregu logarytmu oraz (5) suma logarytmów wynosi

```math
 -T_1 mx/u+O(m\rho/a^2+m/a^3).
```

Kwadrat korzysta z drugiego śladu. Dalsze potęgi ograniczamy normą. Przy $`u=d'`$ cały logarytm wynosi

```math
 -mx/2-mgx/(2a)-mx^2/8+O(m\rho/a)+o(m/a^2),
```

bo $`d'/m=1+p/a-\rho+O(1/m)`$ i $`p=o(1)`$. Zmiana jego części głównej ma moduł co najwyżej

```math
 C[(\rho/a+a^{-2})|v_1|+v_1^2/(ma)] .
```

Kluczowy jest współczynnik liniowy. Wyrażenie $`-(e^{x/2}-1)+T_1mx/(d')^2`$ ma zerowy wyraz pierwszego rzędu przy $`T_1=m/2,\ d'=m`$. Wzięcie modułu na pierwotnym promieniu pomijałoby to kasowanie.

### 8. Domknięcie oszacowania macierzy

*Strona 9 w PDF*

Na środkowym przedziale gęstość z §7 jest co najwyżej $`C m^{-1/2}\exp(-c v_1^2/m)`$ przez wzór Stirlinga i wklęsłość logarytmu. Po uzupełnieniu kwadratu koszt w logarytmie to $`O(1+m\rho^2/a^2+m/a^4)`$. Na ogonach moduł obróconej całki ma osłonę z funkcją

```math
 \frac{e^{O(m/a)}}{d'!}e^{-u(1-C/a)}(u+Cm/a)^{d'} .
```

Po przesunięciu i przeskalowaniu $`u`$ są to ogony rozkładu gamma poza $`[0{,}6d',1{,}8d']`$, z czynnikiem $`e^{O(m/a)}`$. Ich zanik $`e^{-c' m}`$ wynika z całkowania z wagami $`e^{\pm 0{,}1u}`$ w nowej zmiennej. To kończy (8). Dla $`D<m/2`$ całka z powyższej osłony na całej półosi daje $`e^{O(m/a)}`$.

Dla $`D\ge m/2`$ z (8), $`\log((e^x-1)/x)=x/2+x^2/24+O(x^3)`$ oraz wzoru Stirlinga mamy

```math
 \begin{aligned}
 \log\left|\frac{d'! I_{ij}}{(-w_s z)^{d'}}\right|
 &\le -m-d'\log\theta-m\Re B(x)\\
 &\quad+O(m\rho)+o(m/a^2).
 \end{aligned}
```

Użyliśmy $`1-v+v\log v=O(\rho+p^2/a^2+1/m)`$ dla $`v=d'/m`$. Po dodaniu (7) wyrazy z $`B(x)`$ znikają, a $`m\rho\log\theta`$ pochłania $`O(m\rho)`$. Pozostaje (4) z ubytkiem $`(\varepsilon+o(1))m/a^2`$. Dla $`D<m/2`$ wystarcza $`(m-d')\log\theta+O(m)`$. Dowodzi to celu §6.

## Etap 75. Geometria końca

### 9. Droga, na której działa oszacowanie

*Strona 10 w PDF*

Wybieramy $`0<2\varepsilon<\eta`$. Dla $`x=\theta H,\ |H|\le1`$ definiujemy

```math
 u=y\exp\left[-C_y/a+(N_\alpha-2\varepsilon)/a^2+B(x)\right]
       \frac{H+\theta/2}{1+\theta H/2},
 \enspace {\mathcal Q}=16s+2L(W+u). \tag{9}
```

Ułamek ma moduł 1 na brzegu i wartość 1 przy $`H=1`$. Sprawdzimy

```math
 |\Im\sqrt{\mathcal Q}|\le P-\kappa/a
 \quad(a^{-2}\le y\le 2y_0)
 \tag{10}
```

z pewnym $`\kappa>0`$. Wtedy $`S({\mathcal Q}/16)`$ kosztuje najwyżej potęgę $`a`$, jeśli $`\Re\sqrt{\mathcal Q}`$ jest ograniczona. Dla dużej części rzeczywistej to samo wynika z szeregu theta, gdyż $`\Re e^{\sqrt{\mathcal Q}}\ge c e^{\Re\sqrt{\mathcal Q}}/a`$. Można wybrać znak pierwiastka z nieujemną częścią rzeczywistą.

Rozwijając na $`|H|\le2`$, dostajemy

```math
 W+u=(y^2/2-y C_y H)/a+O(y/a^2).
```

Człon kwadratowy w $`H`$ z $`W`$ kasuje się dzięki ułamkowi z (9). Gdy $`L>3a`$, mamy $`16s>L^2/3`$, więc $`|\Im\sqrt{\mathcal Q}|=O(1/a)`$. Przy $`L\le3a`$ mamy $`{\mathcal Q}=16s+O(1)`$. Dla $`y\le1/10`$ wystarcza $`C_y\le1+3d+o(1)<1{,}4`$, bo $`|{\mathcal Q}-16s|<1`$ na dysku jednostkowym. W pozostałym zakresie wystarczy badać $`s`$ na ustalonym zwartym odcinku. Mamy tam $`2L/a=4+O(a^{-2})`$ i $`\alpha=1/2+O(a^{-2})`$.

### 10. Dokładne miejsce kontaktu z parabolą

*Strona 11 w PDF*

Minimum funkcji superharmonicznej

```math
 \Re{\mathcal Q}+P^2-(\Im{\mathcal Q})^2/(4P^2)
```

występuje na brzegu. Dla $`v=\Re H,\ |H|=1`$ dostajemy

```math
 16s+P^2+2y^2-4y C_y v-4y^2 C_y^2(1-v^2)/P^2+O(a^{-1}).
```

Błąd wraz z pochodną w $`v`$ jest $`O(a^{-1})`$. Istotnie rzeczywiste współczynniki na podwojonym dysku dają geometryczny zanik współczynników cosinusowych reszty, także po mnożeniu. Pochodna $`\cos(j\arccos v)`$ ma moduł najwyżej $`j^2`$.

Mamy $`C_{y_0}=y_0-p^2/(2y_0)+O(p^4+1/a)`$. Dla $`y\ge y_0`$ zachodzi $`C_y\le y_0-cp^2`$. Minimum kwadratu po całej prostej po odjęciu $`16s`$ to $`2y^2(1-C_y^2/y_0^2)`$, więc wystarcza zapas rzędu $`p^2`$. Przy $`1/10\le y\le y_0`$ funkcja $`yC_y`$ rośnie i nie przekracza $`y_0^2-c'p^2`$. Pochodna w $`v`$ jest więc ujemna nawet z resztą. W $`H=1`$ mamy dokładniej

```math
 \begin{aligned}
 {\mathcal Q}+P^2={}&16s+4y[(y^2+y_0^2)/(2y)-C_y]\\
 &+\frac{4y}{a}[N+gy/2-2\varepsilon+(y-C_y)^2/2]+O(a^{-2}).
 \end{aligned}
```

Pierwszy nawias ma minimum $`{\cal R}_a(p)`$ przez etap 72 §3. Poza otoczeniem $`y_0`$ ma stały zapas. Gdy $`y\to y_0`$, drugi nawias dąży do $`H_*-2\varepsilon`$, a $`a{\cal R}_a(p)\to-H_*+\eta`$. Dostajemy dodatnią dolną granicę rzędu $`1/a`$. To daje (10) przez tożsamość z etapu 72 §6.

## Etap 75. Dolna strona

### 11. Połączenie dróg i zachowanie wszystkich znaków

*Strona 12 w PDF*

Przy $`y=2y_0`$ stara zmienna spełnia $`\zeta=(1-1/(2a))x+O(a^{-3})`$. Stary dysk z §3 etapu 73 obejmuje nowy, bo $`K(\theta)=1/2+O(1/a)`$, a względna nadwyżka promienia to $`p\log2/a+O(a^{-2})`$. Dla starego końca z $`c=d-D/a+1/2-\alpha`$ mamy

```math
 u_{\rm st}/y=H+[y(1+H^2)/2-(1+c)H]/a+O(a^{-2}).
```

Na brzegu $`\log|u_{\rm st}/y|-\Re x=-(1+c)/a+O(a^{-2})`$, a $`1+c-C_y\ge p\log2-O(1/a)`$. Zatem na całym dysku stary koniec spełnia ograniczenie na $`|u e^{-B(x)}|`$ z (9) przez zasadę maksimum. Łączymy końce liniowo. Ograniczenia modułu i (10) są zachowane przez wypukłość, w drugim przypadku stosujemy parabolę z $`P-\kappa/a`$.

Całkujemy zmiany końca przy stałym $`z`$ po tym łączniku, następnie wzdłuż (9) do $`y=a^{-2}`$, wreszcie liniowo do zera. Na ostatnim odcinku $`|W|+|u|=O(a^{-2})`$, więc (10) trwa. Dla każdej wartości parametru drogi stosujemy (6) do gęstości zmiany z §3 na przypisanym jej okręgu. Ze wzoru Stirlinga $`w_s^m k_0^{-m}/(m-1)!=\exp[m(1-\log a)+O(\log m)]`$. Ten czynnik, $`u^{m-1}`$, (10) i osłona pochodnej drogi potęgą $`a`$ dają (7). Używamy górnej osłony z (9) do potęgi $`m-1`$, co kosztuje $`O(\log a)`$ w logarytmie. Całkę i skończenie wiele pochodnych w zerze wolno zamienić na wspólnym mniejszym dysku dla ustalonego $`m,s`$.

Po podzieleniu bazy przez $`\sqrt{P_i}`$ macierz formy przed zmianą jest diagonalna o znakach $`(-1)^i`$. Z §8 zmiana w normie jest wykładniczo mała nawet po zsumowaniu $`q+1`$ pozycji. Każdy blok początkowy zachowuje znak wyznacznika przez interpolację liniową.

## Etap 75. Przejście do rzędu

### 12. Dolna granica i wybór dwóch poziomów

*Strona 13 w PDF*

W tej samej bazie zmiana macierzy formy z dodatkowym $`X`$ jest wykładniczo mała przez przypadek $`e=1`$. Pierwotna macierz tej formy jest ograniczona przez (3). Ortogonalizując ponownie wektor $`Q_i/\sqrt{P_i}`$ względem poprzednich, rozwiązujemy układ o normie odwrotności najwyżej 2 z wykładniczo małą prawą stroną. Współczynnik wiodący pozostaje bez zmian. Zatem normy względnie i przekątne bezwzględnie zmieniają się wykładniczo mało. Wzory (3)–(4) obowiązują dla pełnych danych.

Funkcja $`J(a)=p/a`$ jest ostatecznie malejąca przez różniczkowanie jak w etapie 73 §6. Tamto przejście przy $`a\le A_m`$ i wynikach I–II daje na całej półosi ścisłe znaki do $`1+\lfloor m(1+J(A_m))/2\rfloor`$.

Wybieramy małe ustalone $`\delta>0,\ \eta=\delta/2`$ i

```math
 \begin{aligned}
 H_0&=H_*-\delta,\qquad H_1=H_*+\delta,\quad
 v_0=z_A+H_0/(A\ell),\\
 h_0&=2\lfloor\nu v_0/2\rfloor,\quad
 h=\lceil\nu z_A+H_1U/\ell\rceil,\quad m_0=M-h_0,\\
 s_1&=h-h_0=2\delta U/\ell+O(1),\qquad k=h-1 .
 \end{aligned}
```

Dla $`m_0-2s_1-2\le m\le m_0`$

```math
 mJ(A_m)\ge mJ(A)=\nu p(A)+O(U/\ell^2)>h_0.
```

W szczególności $`m(r)\le m_0`$ i $`\Delta\ge h_0+2`$. Znane są również wszystkie potrzebne dane przy $`2i\le m+h_0`$ na tych poziomach.

## Etap 75. Górna strona

### 13. Porównanie norm w tym samym punkcie

*Strona 14 w PDF*

Od teraz $`t`$ jest argumentem jądra. Bierzemy $`c=\epsilon U,\ \epsilon=\delta/100,\ T=20 A/\epsilon`$. Przyjmijmy dla sprzeczności na podciągu rzędów nieujemność $`F_i,F_{i+1}`$ dla $`0\le t\le T`$ w zbiorze $`{\cal D}_{s_1+1}`$, gdzie

```math
 {\cal D}_j=\{0\le i\le n,\ m_0-2j\le m\le m_0,\ m-i\ge n-h_0-j\}.
```

Wystarczy rozumować na gęstym zbiorze punktów ścisłych znaków jak w etapie 69 §2. Stosujemy oznaczenia §4 dla pełnych danych w stałej skali $`w=4U`$. Przy zmianie skali z $`w_t=8m/(La)`$ mnożymy $`D_i`$ przez $`\kappa=w_t/w`$, a $`B_i`$ przez $`\kappa^2`$. Mamy $`a=A+O_\epsilon(1)`$, $`\kappa=1+O_\epsilon(1/A)`$ z równań siodła.

W znanym obszarze $`2i\le m+h_0`$ mamy $`D_i\ge c_0/A`$ przez (3), a więc $`\partial_t\log P_i=-wD_i<0`$ przez różniczkowanie ortogonalności. Kładziemy $`\Lambda=-\nu-h_0\log2+NU`$. Dla $`i_0=n-s_1-2\le i\le n`$ w tym obszarze

```math
 \log P_i(m;t)\le\log P_i(m;0)
 \le \Lambda+o(U). \tag{11}
```

Istotnie sumujemy (3) do $`i`$ jak w (4), zastępując $`mp/a`$ przez $`2i-m=h_0+O(s_1+1)`$. Mamy $`m/A_m=\nu+O(U/\ell)`$, $`m/A_m^2=U+o(U)`$. Zmiana skali kosztuje $`O(h_0|\log(w/w_m)|)=o(U)`$ w logarytmie. Użycie monotoniczności usuwa koszt rosnący z $`t`$.

### 14. Przejście przez ostatnie rzędy

*Strona 15 w PDF*

Niech $`R_i(m)=(-1)^i Q_i^m(-1)`$ w tym samym $`t`$. Z (7) etapu 69

```math
 \begin{aligned}
 Q_i^m&=XQ_{i-1}^{m-1}-b_i Q_{i-1}^m
       =Q_i^{m-1}-\mu_i Q_{i-1}^{m-1},\\
 b_i&=P_{i-1}(m-1)/P_{i-1}(m),\qquad \mu_i=B_i(m)/b_i .
 \end{aligned}
```

W obszarze znanym $`1\le R_i/R_{i-1}\le C`$ przez rekurencję. Dla przejść między kolejnymi poziomami do $`i_0`$ mamy $`b_1=D_0,\ b_{i+1}=D_i+B_i/b_i`$ przez podstawienie zera. Dodatni pierwiastek $`r_i=(D_i+\sqrt{D_i^2+4B_i})/2`$, z $`B_0=0`$, jest porównywalny z 1, a $`|r_i-r_{i-1}|=O(A^{-2})`$ z (3). Stąd $`r_i/2\le b_{i+1}\le2r_i`$ przez indukcję. Przy końcach przedziału dla $`b_i`$ z $`r_i`$ otrzymujemy $`(r_i+D_i)/2`$ oraz $`2r_i-D_i`$. Koszt zmiany $`r_i`$ na $`r_{i-1}`$ jest mniejszy od zapasu $`D_i/2`$. Zatem $`\mu_{i_0}`$ jest ograniczone i $`1\le R_{i_0}(m)/R_{i_0}(m-1)\le C`$.

Poza obszarem znanym pierwsza tożsamość daje $`R_i(m)\ge R_{i-1}(m-1)>0`$ przez indukcję w większym trójkącie. Istotnie w $`{\cal D}_j`$ przy $`m=m_0-2j`$ mamy $`i\le n-j`$, więc znak jest już znany. W pozostałych krokach $`(i-1,m-1)`$ jest dostępne. Druga daje $`R_i(m)\le R_i(m_0)`$, a w mniejszym $`{\cal D}_{s_1}`$ także $`P_i(m)/R_i(m)\le P_{i-1}(m-1)/R_{i-1}(m-1)`$. Tu $`R_i(m-1)>0`$ jest dostępne w większym trójkącie. Kończymy w stopniu $`m-i+h_0\ge n-s_1`$. Łącznie dla $`i\ge i_0`$ w mniejszym trójkącie $`R_i(m)/R_n(m_0)=e^{O(s_1+1)}`$ oraz (11) trwa z błędem $`o(U)`$.

## Etap 75. Ruchomy wielomian

### 15. Momenty i przybliżenie wymierne

*Strona 16 w PDF*

W naturalnej skali mamy $`{\cal L}_t(X^j)=a_{m_0-j}(t)`$. Niech $`Q(X,t)=w^n Q_n^{m_0}(X/w)`$ i

```math
 Y_j(t)={\cal L}_t(X^j Q(X,t)^2),\qquad
 |Y_j(t)|\le w^{h_0+j}\exp(\Lambda+o(U))\quad(0\le j\le s_1). \tag{12}
```

Aby uzyskać osłonę, w skali $`w`$ obniżamy poziom o $`j`$ w drugiej tożsamości §14. W rozwinięciu po stopniach $`n-j\le i\le n`$ każdy wkład do $`V_i`$ ma znak $`(-1)^{n-i}`$. Zatem $`\sum |V_i|R_i(m_0-j)=R_n(m_0)`$. Wszystkie kroki należą do $`{\cal D}_{s_1}`$. Przez §14 współczynniki kosztują $`e^{O(s_1+1)}`$, a ortogonalność daje (12) po przywróceniu skali. Ciągłość na poziomie $`m_0`$ usuwa ograniczenie do gęstego zbioru.

Niech $`J(t)`$ będzie macierzą mnożenia modulo $`Q`$, $`\chi(z)=\det(I-zJ)`$, $`{\cal T}_t(f)=a_{m_0}(t)[f(J)]_{00}`$ w bazie monicznych wielomianów. Wprowadzamy szeregi formalne

```math
 M_t(z)=\sum_{j\ge0}a_{m_0-j}(t)z^j,\quad
 W_t(z)=\sum_{j\ge0}{\cal T}_t(X^j)z^j,\quad
 Y(z)=\sum_{j\ge0}Y_j(t)z^j .
```

Mamy

```math
 M_t-W_t=z^{2n}Y/\chi^2 . \tag{13}
```

Istotnie pierwszych $`2n`$ momentów zgadza się przez dzielenie przez $`Q`$ i ortogonalność. Po mnożeniu przez $`\chi^2`$ współczynnik od stopnia $`2n`$ daje moment z $`Q^2`$, bo $`\chi=z^nQ(1/z,t)`$ i $`Q(J)=0`$.

### 16. Równanie z resztą na ruchomej bazie

*Strona 17 w PDF*

Kropka oznacza pochodną w $`t`$. Zachodzą równości

```math
 \dot W_t+(W_t-a_{m_0})/z=-z^{2n-1}Y_0/\chi^2,\qquad
 \dot Y=-(Y-Y_0)/z+R_1Y,\quad R_1=2\dot\chi/\chi .
```

Pierwsza po pomnożeniu przez $`\chi^2`$ ma po lewej wielomian stopnia do $`2n-1`$, bo $`W_t\chi`$ ma stopień poniżej $`n`$. Współczynniki wynikają z (13) i $`\dot M_t=-(M_t-a_{m_0})/z`$. Druga równość wynika z różniczkowania (13).

Niech $`B=[Y]_{<s_1}`$ oznacza wielomian obcięty przed stopniem $`s_1`$. Kładziemy

```math
 \begin{aligned}
 \widetilde W&=W_t+z^{2n}B/\chi^2,\\
 T_t(z)&=z^{-m_0}\left(\widetilde W-\sum_{i<m_0,\ i\ge0}a_{m_0-i}(t)z^i\right),\\
 Z_t(z)&=Y_{s_1}(t)+z^{1-s_1}[R_1 B]_{\ge s_1}.
 \end{aligned}
```

Ponieważ $`\dot B=-(B-Y_0)/z-z^{s_1-1}Y_{s_1}+[R_1 B]_{<s_1}`$, dostajemy dokładnie

```math
 \boxed{\dot T_t+(T_t-S(t))/z=-z^{h-1} Z_t(z)/\chi^2.} \tag{14}
```

Wszystkie wyrażenia w (14) są wymierne. Nie potrzebujemy zbieżności $`M_t`$ ani $`Y`$. Tożsamość (14) zastępuje użycie wysokich pochodnych wielomianu zamrożonego w punkcie początkowym. W szczególności w (12) porównujemy wyłącznie normy w tym samym $`t`$.

### 17. Odtworzenie jądra i osłona reszty

*Strona 18 w PDF*

Przez $`{\rm CT}`$ oznaczamy wyraz stały w $`z`$ wokół zera. Niech

```math
 \begin{aligned}
 E(u)&={\rm CT}\ e^{-u^2/z} T_0(z),\\
 D(u)&=-\int_0^{\min(T,u^2)}
 {\rm CT}\ e^{-(u^2-t)/z}z^{h-1} Z_t(z)/\chi(t,z)^2\,dt .
 \end{aligned}
```

Dla rzeczywistych $`|u|\le\sqrt T`$ mamy $`\Phi(u)=E(u)+D(u)`$. Różniczkujemy $`{\rm CT}\ e^{-(u^2-t)/z} T_t(z)`$ i stosujemy (14). Wyraz $`S(t)/z`$ po pomnożeniu przez wykładnik daje zerowy wyraz stały, a $`T_t(0)=S(t)`$. Wspólny mały okrąg istnieje przez ciągłość na zwartym przedziale.

**Oszacowanie $`Z_t`$.** W bazie z §5 macierz $`J`$ ma normę $`O(w)`$ oraz nieujemną część hermitowską przez §13. Różniczkowanie ortogonalności daje $`\dot Q=-w^2 B_n Q_{n-1}^{\rm nat}`$ w naturalnej skali. Z ostatniego kofaktora

```math
 R_1=-2w^2B_n z[(I-zJ)^{-1}]_{n-1,n-1}.
```

W $`z^{1-s_1}[R_1B]_{\ge s_1}`$ współczynnik przy $`Y_j`$ to zatem

```math
 -2w^2 B_n z[J^{s_1-1-j}(I-zJ)^{-1}]_{n-1,n-1}.
```

Na prostej $`\Re p=c,\ z=-1/p`$ mamy $`\|(p+J)^{-1}\|\le1/c`$. Z (12) otrzymujemy

```math
 |Z_t(-1/p)|\le w^h\exp(\Lambda+o(U)). \tag{15}
```

Koszt dodatkowy to najwyżej $`1+(w/c)s_1 C^{s_1+1}`$ z bezwzględną stałą $`C`$, więc $`w/c`$ występuje tylko raz.

## Etap 75. Droga wielomianów

### 18. Rozkład części całkowitej

*Strona 19 w PDF*

Korzystamy z §§10–13 etapu 73 przy nowym $`v_0`$. Dla ustalonego dużego $`j_*\le j\le n`$ kładziemy

```math
 a_j^*=A_{2j},\quad \nu_j=2j/a_j^*,\quad w_j^*=4\nu_j/a_j^*,
 \quad l_j=2\lfloor \nu_j v_0/2\rfloor,\quad m_j=2j-l_j .
```

Mamy $`l_{j_*}=0,\ l_n=h_0`$ i przyrosty 0 lub 2. Funkcja $`z_a+H_0/(a\log a)`$ jest ostatecznie malejąca. Dla $`m_j\le m\le 2j`$ stąd $`mJ(A_m)\ge\nu_j(1-v_0/a_j^*)p(a_j^*)\ge l_j`$ jak w §12. Zatem wszystkie wymagane znaki i oszacowania są dostępne.

Przy wzroście $`l_j`$ podnosimy stopień. Przy stałym dodatnim $`l_j`$ najpierw dwukrotnie podnosimy poziom o jeden, potem stopień. Przy stałym zerze zwiększamy oba indeksy równocześnie. Z (12) etapu 73 oraz definicji $`T_0`$ każdy składnik poza ustalonym początkiem ma postać

```math
 E_j(u)=e\,{\rm CT}\frac{z^l e^{-u^2/z}}{\chi_1(z)\chi_2(z)},\qquad l_j-2\le l\le k ,
```

z naturalnymi macierzami obu końców kroku. Dla dodanych składników z §16 mamy $`j=n,\ l=h_0+i,\ e=Y_i(0)`$ dla $`0\le i<s_1`$ i dwukrotnie tę samą macierz. Z (4), (12) i §13 etapu 73

```math
 \log |e|\le-\nu_j+l\log(w/2)+O(U).
```

Gdy $`\nu-\nu_j=O(U)`$, resztę można zastąpić przez $`NU+o(U)`$. Dla kroków stopnia i poziomu stosujemy (11) w lokalnej skali odpowiednio do normy początkowej lub końcowej. Dla składników dodanych $`i\log2=o(U)`$. Przy zerowym zapasie wystarcza suma modułów obu norm.

## Etap 75. Wyznacznik

### 19. Małe przesunięcie prostej Laplace’a

*Strona 20 w PDF*

W §§19–20 dowodzimy osłony także dla mniejszego przesunięcia, potrzebnego w dalszym rozwinięciu. Niech $`0\le\lambda\le1/100`$, $`c=c_1 U A^{-\lambda}`$ ze stałym $`c_1>0`$, $`T=20\nu/c`$. W tym etapie wystarczy $`\lambda=0,\ c_1=\epsilon`$. Rozpatrujemy zarówno macierze §18, jak i macierz ruchomą §17 na $`[0,T]`$, pod warunkiem (3) w zakresie znanym. W drugim przypadku z równań siodła $`a=A+O(A^\lambda)`$, $`L=2A+O(A^{\lambda-1})`$.

Niech $`J`$ ma rozmiar $`j`$, a $`w'`$ oznacza $`w_j^*`$ lub dla macierzy ruchomej $`8m_0/(La)`$. Po zmianie bazy $`J/w'`$ ma normę ograniczoną, nieujemną część hermitowską i ślad porównywalny z $`j`$. Wprost z (3) oraz sumowania jak w (5), dla wartości własnych $`\mu_i`$,

```math
 |\operatorname{tr}J^2|\le C(U/A)\operatorname{tr}J,\quad
 \sum|\mu_i|^l\le C(w')^{l-1}\operatorname{tr}J\quad(l=2,3).
```

Używamy $`w_j^*/a_j^*\le4U/A`$ oraz $`2j-m=O(j/(a_j^*\log a_j^*))`$ na drodze. Dla $`|p|\ge M_1 U A^\lambda`$ przy dużej stałej $`M_1`$ szereg logarytmu daje

```math
 -\log|\chi(-1/p)|
 \le-\operatorname{tr}J\Re(1/p)+\frac{c\operatorname{tr}J}{2|p|^2}. \tag{16}
```

Po wyłączeniu $`\operatorname{tr}J/|p|^2`$ reszta jest $`O(U/A+U^2/|p|)`$. Przy $`\Re p\ge c/2`$ i $`w'\le c/C_1`$ dla dużego $`C_1`$ mamy $`|\chi(-1/p)|\ge1`$ bez warunku na moduł, przez rozwinięcie do pierwszego śladu i sumę kwadratów modułów.

### 20. Średnia na półsferze

*Strona 21 w PDF*

Pozostaje $`\Re p\ge c/2,\ |p|\le M_1 U A^\lambda,\ w'>c/C_1`$. Na drodze statycznej $`w_j^*=4\pi e^{2a_j^*}/a_j^*`$ daje $`a_j^*=A+O(\log A)`$. W obu przypadkach $`j\ge e^A`$ dla dużego $`A`$, a $`z=p/w'`$ spełnia $`\Re z\ge c_2 A^{-\lambda},\ |z|\le C_2 A^{2\lambda}`$. W macierzy $`J/w'`$ dzielimy indeksy na bloki długości porównywalnej z $`\sqrt j`$. W każdym zamrażamy $`x=1-i/j`$ przy lewym końcu. Tworzymy blok cykliczny z przekątną $`x`$ i dwiema sąsiednimi przekątnymi $`\pm\sqrt{1-x^2}/2`$ z zawinięciem na końcach.

Z (3) suma modułów zmian wpisów podzielona przez $`j`$ to $`O(A^{-1}+j^{-1/4})`$. Wykorzystujemy błąd względny dla $`B_i`$, ciągłość pierwiastka z wykładnikiem $`1/2`$ oraz tylko $`O(\sqrt j)`$ styków. Na odcinku interpolacji część hermitowska jest nieujemna. Całkując pochodną logarytmu wyznacznika i używając normy odwrotności po dodaniu $`zI`$ co najwyżej $`1/\Re z`$, tracimy w logarytmie na indeks $`O(A^\lambda(A^{-1}+j^{-1/4}))`$.

Wartości własne bloku to $`x+\mathrm{i}\sqrt{1-x^2}\sin(2\pi l/m')`$ dla długości $`m'`$. Przejście do całki kosztuje $`O(A^\lambda j^{-1/4})`$ przez tę samą ciągłość. Dostajemy średnią $`\log|1+(X+\mathrm{i}Y)/z|`$ na jednostkowej półsferze $`X\ge0`$ w trzech wymiarach. Na całej sferze średnia jest nieujemna przez uśrednienie po kącie w płaszczyźnie $`XY`$, dające $`\log^+(\sqrt{X^2+Y^2}/|z|)`$. Osobliwości logarytmiczne są całkowalne.

Odbicie $`X\mapsto-X`$ i $`-\log(1-v)\ge v`$ dają przewagę półsfery co najmniej $`\Re z/[2(1+|z|)^2]`$, bo średnia $`X`$ to $`1/2`$. Zapas rzędu $`A^{-5\lambda}`$ dominuje błąd. Stąd $`|\chi(-1/p)|\ge1`$ również tutaj.

## Etap 75. Transformata

### 21. Reszta na pionie

*Strona 22 w PDF*

Wracamy do $`c=\epsilon U,\ \xi_0=\sigma\nu`$. Stosujemy dodatni znak w unitarnej transformacie Fouriera. Niech $`R_*=A\nu`$, $`Y=x+x^2/(2\xi_0)`$, $`W(x)=Y^k(1-Y/R_*)^kY'(x)`$ na $`x\ge0,\ 0\le Y\le R_*`$, poza tym zero. Kładziemy

```math
 Z_b=\int W(x)e^{-bx}\,dx,\qquad
 \Omega(u)=Z_b^{-1}\int W(x)e^{\mathrm{i} xu}\,dx.
```

Dla $`\xi\ge\xi_0,\ \Re q'>0`$ z etapu 73 §§14–15

```math
 \begin{aligned}
 \log(k!/Z_b)&=k\log b+\nu[{\cal F}(k/\nu)-d]+o(U),\\
 \left|\int\frac{W(x)}{Z_b}e^{-(\xi+x)^2/(4q')}\,dx\right|
 &\le R_*\frac{k!}{Z_b}\left(\frac{2|q'|}{\xi_0}\right)^k
 e^{-\xi^2\Re(1/q')/4}.
 \end{aligned} \tag{17}
```

Jądro pod całką §17 jest odwrotną transformatą Laplace’a funkcji

```math
 (-1)^{h-1}p^{-h} Z_t(-1/p)/\chi(t,-1/p)^2 .
```

Rozwinięcie na prawym pionie daje to przez całkowanie potęg, dla ujemnego argumentu dostajemy zero. Wolno przesunąć do $`\Re p=c`$ przez §17 i zanik jak $`|p|^{-h}`$. Po wstawieniu $`e^{p(u^2-t)}`$ całkujemy po $`0\le t\le T`$. Z (15)–(17), dla $`q'=2c-p`$ mamy $`|q'|=|p|`$, więc po całce Gaussa w $`u`$ pozostaje całkowalne $`|p|^{-3/2}`$. Zamiana całek przed (17) wynika z $`e^{-cu^2}|p|^{-h}`$ ze stałą dla ustalonego $`n`$. Tak jak w (18) etapu 73

```math
 \log|\widehat{D\,\Omega e^{-2c(\cdot)^2}}(\xi)|
 \le -y_0\nu+(N-H_1)U+o(U). \tag{18}
```

Istotnie dodajemy do $`\Lambda`$ wyrazy $`h\log w+k\log(2b/\xi_0)+\nu[{\cal F}(k/\nu)-d]`$. Mamy $`h-h_0=o(U)`$ i $`\nu{\cal R}_A(h/\nu)=-H_1U+o(U)`$.

### 22. Część całkowita na okręgu

*Strona 23 w PDF*

Dla każdego składnika §18 całkujemy

```math
 E_j(u)=\frac{(-1)^l e}{2\pi\mathrm{i}}\oint
 \frac{e^{pu^2}p^{-l-1}}{\chi_1(-1/p)\chi_2(-1/p)}\,dp
```

na okręgu $`\Re p=c-|p|^2/\nu`$. To wyraz stały przez rozwinięcie w nieskończoności. Bieguny $`-\mu_i`$ są wewnątrz, bo $`\Re\mu_i\ge0,\ |\mu_i|^2/\nu=O(U/A)=o(c)`$. Na okręgu $`c/2\le|p|\le\nu+c`$, a dla $`q'=2c-p,\ \gamma=1+4c/\nu`$

```math
 |q'|^2=\gamma |p|^2,\quad
 \Re(1/q')=(c/|p|^2+1/\nu)/\gamma .
```

Niech $`S_J`$ będzie sumą dwóch śladów. Dla $`|p|\ge M_1U`$ z (16) wynika

```math
 \log\left|\frac{e^{-\xi^2/(4q')}}{\chi_1(-1/p)\chi_2(-1/p)}\right|
 \le (S_J-\xi^2/(4\gamma))/\nu . \tag{19}
```

Dla mniejszych modułów mamy $`\Re p\ge c/2`$, więc z §20 i Gaussa lewa strona jest najwyżej $`-c_3\nu^2/U`$. W używanym paśmie $`\xi=\sigma\nu+O(U)`$ wystarcza to do (19).

Stosując (17) i $`|q'|^k/|p|^l\le\nu^{k-l}\exp(o(U))`$, dostajemy dla logarytmu modułu transformaty $`E_j\Omega e^{-2c(\cdot)^2}`$ osłonę

```math
 \begin{aligned}
 &-\nu_j-l\log(A/2)+k\log(2b/\sigma)+\nu[{\cal F}(k/\nu)-d]\\
 &\qquad +(S_J-\xi^2/(4\gamma))/\nu+O(U).
 \end{aligned} \tag{20}
```

Gdy $`\nu-\nu_j=O(U)`$, ostatnie $`O(U)`$ wolno zastąpić przez $`NU+o(U)`$ na mocy §18. Czynniki wielomianowe kosztują $`O(\log\nu)`$.

### 23. Jedno pasmo dla obu oszacowań

*Strona 24 w PDF*

Niech $`\xi=\sigma\nu+P' U,\ P'=\sqrt2\,g+v\delta,\ 3/2\le v\le2,\ y=b-1/\nu`$. Do (18) i (20) dodajemy $`y\xi-2cy^2`$. W (18) po podzieleniu przez $`U`$ zostaje co najwyżej

```math
 N-H_1+bP'-2\epsilon b^2+o(1)\le(-1+2b)\delta+o(1).
```

Użyliśmy $`H_*=N+b\sqrt2 g`$.

**Stopnie bliskie.** Dla ograniczonego $`L'=(\nu-\nu_j)/U`$ mamy $`S_J=2\nu_j^2+2g\nu^2/A+o(\nu U)`$ z (5) etapu 74. W pierwszej linii (20) przy $`j=n,l=h_0`$ otrzymujemy $`-y_0\nu-H_0 U+o(U)`$ przez §2. Wzrost przy innym $`j,l`$ jest najwyżej $`(\nu-\nu_j)[1+v_0\log(A/2)]+4\log A`$. Zatem po przesunięciu i podzieleniu przez $`U`$ w (20) mamy najwyżej

```math
 \begin{aligned}
 &N-H_0+(y_0-4)L'+2g+(b-\sqrt2)P'+8\epsilon-2\epsilon b^2+o(1)\\
 &\le[1-\tfrac32(\sqrt2-b)+0{,}08]\delta+o(1)<0 .
 \end{aligned}
```

W ostatnim porównaniu $`2g+(b-\sqrt2)\sqrt2 g=b\sqrt2 g`$.

**Stopnie dalsze.** Gdy $`L'\to\infty`$, wzrost pierwszej linii to najwyżej $`1{,}5(\nu-\nu_j)+O(\log A)`$. Druga linia wnosi najwyżej $`-2(\nu-\nu_j)+O(U)`$ przez $`S_J=2\nu_j^2+O(\nu U)`$. Podział na podciągi daje wspólny ujemny zapas. Suma $`O(n+s_1)`$ składników kosztuje $`o(U)`$ w logarytmie. Stały składnik początkowy z §18, ograniczony przez $`C e^{C|u|^2}`$, przesuwamy na wysokość 2 jak w etapie 73 §19, uzyskując przed przesunięciem o $`y`$ osłonę $`e^{-2\xi+O(c+1)}`$.

## Etap 75. Zakończenie

### 24. Sprzeczność i przejście do wszystkich rzędów

*Strona 25 w PDF*

Na osi rzeczywistej $`|E(u)|\le e^{cu^2+3\nu}`$ przez §22 bez Gaussa. W (19) zostaje $`S_J/\nu\le2\nu+O(U)`$, a dla małych modułów wystarcza §20. Czynniki $`(2w/c)^l`$ kosztują $`e^{o(\nu)}`$. Podobnie $`|D(u)|\le e^{cu^2+o(\nu)}`$ przez pion z §21 i $`(w/c)^h=e^{o(\nu)}`$. Ponieważ $`|\Omega|\le e^\nu`$ w górnej półpłaszczyźnie i $`cT=20\nu`$, łączny ogon $`E,D,\Phi`$ po dodaniu wag poza $`|u|\le\sqrt T`$ ma normę całkową poniżej $`e^{-3\nu}`$.

Kładziemy $`f=\Phi\Omega e^{-2c(\cdot)^2},\ G(x)=e^{-2cy^2}f(x+\mathrm{i} y)`$. Przez przesunięcie w pasie jak w etapie 73 §19 i §23 niniejszej pracy mamy $`|\widehat G(\xi)|\le e^{-\kappa U}`$ na całym paśmie. Tymczasem §§20–21 etapu 73 dają

```math
 \nu^{-4}\int_{\text{pasmo}}|\widehat G(\xi)|^2\,d\xi\ge c_4\nu^{-1/3}.
```

Bierzemy środek naszego pasma podzielony przez $`\nu`$ zamiast tamtego $`\alpha_*`$, połowę szerokości $`\delta/(4A)`$ oraz $`2c/\nu=2\epsilon/A`$. Średnią wagi włączamy do fazy bez przybliżenia. Nośnik testu ma szerokość $`\nu^{-1/3}`$, a koszt wycieku $`O_\delta(A^{11/4}/\sqrt\nu)`$ jest mniejszego rzędu. Dostajemy sprzeczność.

Przy naruszeniu znaku w §13 dla $`i=n-j`$ mamy $`j\le s_1`$ przez §12. Ponieważ $`m(r)\ge m(r-j)>m\ge M-h-1-j`$, mamy

```math
 \Delta<h+3+s_1\le\nu z_A+(H_*+3\delta)U/\ell+O(1).
```

Wraz z §12 i dowolnością $`\delta`$ kończy to (2) i (1). Skończone testy z plików lower75.py i moving75.py sprawdzają wybrane tożsamości. Jednostajność oszacowań pozostaje przedmiotem audytu analitycznego.
