# Ten sam próg dla wszystkich rzędów rozwinięcia

[Wersja ze składem matematycznym (PDF)](Sra_etap82.pdf) · [Źródło (TeX)](Sra_etap82.tex) · [Kod i instrukcja](README.md)

**Etap 82**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Niech $`m(r)`$ będzie minimum dla jądra Sry z etapu 81 §1, a $`p_0`$ małym dodatnim rozwiązaniem równania $`p_0\log a={\cal Q}_0(1/a,p_0)`$ z §12 tamtej pracy. Oznaczamy

```math
 \begin{aligned}
 n&=r-1,\qquad M=2n=\pi A e^{2A},\quad \ell=\log A,\\
 M&=\pi(a_\star+p_0(a_\star))e^{2a_\star},\qquad
 h_\star=\pi e^{2a_\star}p_0(a_\star),\qquad \nu=M/A .
 \end{aligned}
```

**Twierdzenie przy założeniach z §1.** Dla każdego ustalonego całkowitego $`J\ge4`$ i całkowitych $`r\to\infty`$

```math
 \boxed{\displaystyle \Delta=2r-m(r)=h_\star+O_J(\nu A^{-J}/\ell).}
```

Ta sama funkcja $`h_\star`$ działa dla wszystkich $`J`$. Dolną nierówność daje etap 81. Tutaj dowodzimy górnej, zachowując logarytm wyznacznika w całości.

**Pomysł.** Dobieramy wagę testu Fouriera do wyznacznika na poziomie o znanych znakach. Wielomian z §4 przybliża wykładnik z przeciwnym znakiem. Może mieć współczynniki obu znaków. W §§7–9 sprawdzamy, że po zastosowaniu operatora różniczkowego część wagi decydująca o całce jest dodatnia, a pozostała ma znikomy wpływ. W §10 łączymy dokładnie wszystkie wyrazy w minimum z etapu 81.

Wynik wymaga audytu razem z wcześniejszymi pracami. Nie został zweryfikowany w Lean. Nie wymaga RH ani jej nie dowodzi.

## Etap 82. Poziomy

### 1. Przesłanki i dwa poziomy

*Strona 2 w PDF*

Przyjmujemy wejścia etapu 81 §1, jego wynik wraz z osłonami macierzy oraz kryteria i tożsamości etapów 69–73 użyte w §§13–24 etapu 75. Korzystamy z konstrukcji etapów 75, 77 i 80 w miejscach wskazanych poniżej. Nie zakładamy oszacowań reszty dowolnego rzędu dla rzeczywistego minimum.

Niech $`A_m`$ spełnia $`m=\pi A_m e^{2A_m}`$. Piszemy

```math
 \begin{aligned}
 U&=\nu/A,\quad V=\nu/A^2,\quad w=4U,\quad K=A^{1/4},\quad c=KV,\\
 e&=\nu A^{-J},\qquad T=100(J+10)\nu/c,\quad v_0=h_\star/\nu-A^{-J}/\ell,\\
 h_0&=2\lfloor\nu v_0/2\rfloor,\quad h=\lceil h_\star+e/\ell\rceil,\quad k=h-1,\\
 m_0&=M-h_0,\qquad s_1=h-h_0=2e/\ell+O(1).
 \end{aligned}
```

Litera $`e`$ bez wykładnika oznacza skalę błędu. W skorygowanym progu dolnym z etapu 81 §6 mamy dla $`a=A_m`$ oraz $`m_0-2s_1-2\le m\le m_0`$

```math
 mp(a)/a=h_\star-(1/4+o(1))e/\ell>h_0 .
```

Istotnie $`A_m=A+O(1/(A\ell))`$, a zmiana $`H_0(m)=mp_0(A_m)/A_m`$ od $`m_\star=M-h_\star`$ wynosi $`O((1+s_1)/(A\ell))`$ przez §12 etapu 81. Zatem $`\Delta\ge h_0+2`$ i znamy znaki dla $`2i\le m+h_0`$. Dla sprzeczności na podciągu zakładamy nieujemne $`F_i,F_{i+1}`$ na $`0\le s\le T`$ w trójkącie

```math
 0\le i\le n,\quad m_0-2s_1-2\le m\le m_0,\quad m-i\ge n-h_0-s_1-1 .
```

### 2. Normy w trójkącie i droga statyczna

*Strona 3 w PDF*

Na poziomie $`m_0`$ i przy argumencie zero niech $`\Lambda=\log P_n`$ w skali $`w`$ z §13 etapu 75. Przy $`m`$ z §1, $`i\ge n-s_1-2,\ 2i\le m+h_0`$, w tej samej skali

```math
 \log P_i(m;s)\le \log P_i(m;0)=\Lambda+O(s_1+\log M).
```

Przy zerze sumujemy model $`{\cal N}`$ z etapu 81 §5, z dodatkiem $`(m-2i)\log(w/w_m)`$, gdzie $`w_m=4m/A_m^2`$. Pochodne tego przybliżenia po $`m,i`$ są ograniczone, bo $`m A_m'=1/(2+1/A_m)`$ i $`i/m`$ jest bliskie połowie. Dla $`s\le T=o(A^2)`$ działa §3 etapu 77. Przekątna w znanej części jest dodatnia i $`\partial_s\log P_i=-wD_i`$.

Stosujemy §§14–17 etapu 75. Ich koszty porównań wynoszą $`O(s_1+\log M)=o(e)`$. Dostajemy $`\Phi(u)=E(u)+D(u)`$ dla $`|u|\le\sqrt T`$, z resztą na pionie o współczynniku w (15) tamtej pracy

```math
 |Z_s(-1/p)|\le w^h\exp(\Lambda+o(e)),\qquad\Re p=c .
```

Tutaj $`p`$ jest już zmienną całki Laplace’a.

Dla części $`E`$ używamy §18 etapu 75 z $`a_j=A_{2j},\ \nu_j=2j/a_j,\ l_j=2\lfloor\nu_jv_0/2\rfloor`$. Funkcja $`h_\star/\nu-A^{-J}/\ell`$ maleje dla dużego $`A`$. Wynika to z $`h_\star/\nu=A p_0(a_\star)/(a_\star+p_0(a_\star))`$ i pochodnych w §12 etapu 81. Stosując §1 przy $`a_j`$ zamiast $`A`$ i monotoniczność $`mp(A_m)/A_m`$ jak w §5 etapu 79, otrzymujemy znaki od $`2j-l_j`$ do $`2j`$. Indeks początkowy $`j_*`$ jest dostatecznie duży i stały.

## Etap 82. Faza

### 3. Wybór funkcji kompensującej

*Strona 4 w PDF*

Niech $`J_n`$ będzie naturalną macierzą mnożenia z §15 etapu 75 na poziomie $`m_0`$ przy zerze. Kładziemy

```math
 \begin{aligned}
 \chi(\zeta)&=\det(I-\zeta J_n),\quad {\cal G}(z)=-2\log\chi(z/\nu),\\
 \alpha&=2c/\nu,\quad z=z(t)=t/(1-\alpha t),\quad B=A^{1/16},\\
 \xi_0^2/(4\nu)&={\cal G}'(0)+k\alpha,\qquad \xi_0>0,\\
 L(t)&=-{\cal G}(z(t))+\xi_0^2t/(4\nu)+k\log(1-\alpha t).
 \end{aligned}
```

Gałęzie logarytmów znikają w zerze. Zatem $`L(0)=L'(0)=0`$, a $`\xi_0/\nu=2\sqrt2+O(1/A)`$. Dla $`|t|\le10B`$

```math
 L(t)=-4ct^2+O(V(|t|^2+|t|^3)).
```

Istotnie $`{\cal G}'(0)=2\nu(1+O(1/A))`$. Współczynnik kwadratowy w $`{\cal G}`$ jest $`O(V)`$ przez §4 etapu 77, a suma od trzeciej potęgi jest $`O(n(|z|/A)^3)=O(V|z|^3)`$. Zmiana argumentu liniowego daje $`-4ct^2`$ z kosztem $`O((c/A)|t|^2+(c^2/\nu)|t|^3)`$. Pozostały koszt $`O(k\alpha^2 |t|^2)`$ również wystarcza.

**Macierz zależna od argumentu.** Dla wyznacznika $`\chi_s`$ z ruchomego wielomianu i $`\Re p=c`$ zachodzi dokładnie

```math
 \partial_s\log|\chi_s(-1/p)|
 =w^2B_n\Re[(p+J_n(s))^{-1}]_{n-1,n-1}\ge0 .
```

To §17 etapu 75. Diagonalna zmiana bazy zachowuje wpis. Część hermitowska odwrotności jest nieujemna, co widać po podstawieniu $`v=(p+J_n(s))u`$ do formy kwadratowej. Zatem na pionie wystarcza zawsze $`\chi_0=\chi`$.

## Etap 82. Przybliżenie wielomianowe

### 4. Obcięcie szeregu przy rosnącym promieniu

*Strona 5 w PDF*

Ustalmy $`J\ge4`$. Przyjmujemy

```math
 K=A^{1/4},\quad V=\nu/A^2,\quad c=KV,\quad B=A^{1/16},
 \quad e=\nu A^{-J},\quad M'=\lfloor8cB^2\rfloor .
```

Niech $`L`$ będzie holomorficzna na otoczeniu $`|t|\le10B`$, rzeczywista na osi rzeczywistej, z $`L(0)=L'(0)=0`$ i

```math
 L(t)=-4ct^2+O(V(|t|^2+|t|^3)).
```

Dla ustalonego całkowitego $`j\ge4J`$ kładziemy

```math
 F(t)=L(t)-cB^{3/2}(t/B)^{4j},\qquad
 P(t)=\sum_{l=0}^{M'} t^l [z^l]\exp F(z).
```

Ostatni składnik $`F-L`$ jest $`o(e)`$ na każdym ustalonym dysku, bo $`cB^{3/2-4j}=o(e)`$.

Na $`|t|=B`$ zachodzi

```math
 \Re F(t)\le H_B=4cB^2-\tfrac12 cB^{3/2}.
```

Istotnie $`VB^3=c/B`$, a $`\Re(-4ct^2)=4cB^2-8c(\Re t)^2`$. Dla $`|\Re t|\ge B^{3/4}`$ wystarcza to nawet po dodaniu $`cB^{3/2}`$. W pozostałej części okręgu $`t/B`$ jest w odległości $`O(B^{-1/4})`$ od jednego z punktów $`\pm\mathrm{i}`$, więc $`\Re(t/B)^{4j}=1+o(1)`$.

Z oszacowania Cauchy’ego dla każdego współczynnika mamy na całej płaszczyźnie

```math
 |P(t)|\le (M'+1)\exp(H_B)\max(1,|t|/B)^{M'}.
```

W szczególności logarytm modułu ma osłonę

```math
 D(t)=4cB^2+8cB^2\log^+(|t|/B).
```

### 5. Osłona w pasie i błąd na dysku

*Strona 6 w PDF*

Dla $`|t|\le B`$ funkcja $`(P-\exp F)/t^{M'+1}`$ ma w zerze osobliwość usuwalną. Z zasady maksimum i §4 dostajemy

```math
 |P(t)-\exp F(t)|\le(M'+2)\exp(H_B)(|t|/B)^{M'+1}.
```

W szczególności dla $`|t|\le B/4`$ błąd ten jest najwyżej $`\exp(-6cB^2)`$, gdyż $`4-8\log4<-6`$. Przy tym $`\Re F(t)\ge-cB^2`$ na mniejszym dysku, więc błąd względny jest wykładniczo mały.

Oznaczmy przez $`E(t)`$ różnicę $`P(t)-\exp F(t)`$ dla $`|t|\le B`$, a przez $`E(t)=P(t)`$ wartość na zewnątrz. Z obu osłon wynika

```math
 \log |E(t)|\le 4c|t|^2-\tfrac13 cB^{3/2}.
```

Istotnie dla $`u=|t|/B`$ stosujemy $`1+2\log u\le u^2`$, biorąc $`M'+1\ge8cB^2`$ wewnątrz i $`M'\le8cB^2`$ na zewnątrz. Koszt $`\log(M'+2)`$ jest $`o(cB^{3/2})`$.

W obszarze $`|\Re t|\le2,\ |t|\le10B`$ mamy

```math
 \Re L(t)=4c|t|^2+O(c),\qquad \Re F(t)\le\Re L(t)+o(e).
```

Druga nierówność wynika dla $`|t|\ge C_j`$ przez $`\Re t^{4j}\ge0`$, gdyż argument jest bliski $`\pm\pi/2`$. Na ustalonym dysku korzystamy z §4. Zatem w całym obszarze

```math
 \boxed{\log |P(t)|\le\Re L(t)+o(e).}
```

## Etap 82. Pochodne

### 6. Suma pochodnych z wagami silniowymi

*Strona 7 w PDF*

Niech $`k\sim d\nu/\ell,\ \tau=A^{-J-4},\ |\zeta|\le C\tau`$, a $`C>0`$ będzie dowolną stałą. Definiujemy $`D_*(t)=\Re L(t)`$ w obszarze §5 i $`D_*(t)=D(t)`$ poza nim. Wtedy jednostajnie

```math
 \sum_{l=0}^{M'} |P^{(l)}(t+\zeta)|[C(|t|+\tau)]^l\frac{(k-l)!}{k!}
 \le\exp[D_*(t)+o(e)] .
```

Dla $`l\ge1`$ stosujemy wzór Cauchy’ego w promieniu $`h_l=\max(B,|t|)l/M'`$. Przyjmijmy też $`h_0=0`$. Na $`|w-t-\zeta|\le h_l`$ mamy

```math
 \log|P(w)|\le D_*(t)+O_j(l)+o(e).
```

Poza obszarem §5 wynika to wprost z §4, bo

```math
 \max(B,|w|)\le\max(B,|t|)(1+l/M'+C\tau/B).
```

W obszarze §5 dla $`E(w)`$ wystarcza $`4c|w|^2\le4c|t|^2+O(cB(h_l+\tau))`$ i ubytek z §5. Dla $`|w|\le B`$ trzeba dodać $`\exp F(w)`$. Gdy $`l\ge M'/2`$, wystarcza $`\Re F(w)=O(cB^2)=O(l)`$ i $`\Re L(t)\ge-O(c)`$. Gdy $`l<M'/2`$, mamy $`|t|\le2(B+C\tau)\le3B`$, a $`\sup_{|z|\le3B}|F'(z)|=O_j(cB)`$ przez §4 i wzór Cauchy’ego. Stąd $`\Re F(w)\le\Re L(t)+o(e)+O_j(l)`$, bo $`cB\tau=o(e)`$.

Po wyłączeniu wspólnego wykładnika wraz z jednostajnym $`o(e)`$ wyraz rzędu $`l\ge1`$ kosztuje najwyżej

```math
 l! (C_j M'/l)^l(k-M')^{-l}\le(C_j M'/(k-M'))^l .
```

Suma jest ograniczona, gdyż $`M'=o(k)`$. Stały czynnik mieści się w $`\exp[o(e)]`$.

## Etap 82. Obrót

### 6a. Przeniesienie osłony na całkę okna

*Strona 8 w PDF*

Niech $`\xi_0\asymp\nu,\ 0\le\xi-\xi_0=O(e),\ \Re q>0`$. Piszemy

```math
 t=\nu/q,\quad \omega=\tau+\xi_0/(2q),\quad
 R(z)=P(2\nu z/\xi_0),\quad {\cal P}(Y)=R(\partial_Y)Y^k.
```

Dla $`Y=x+x^2/(2\xi_0)`$ jak w §4 etapu 80 otrzymujemy

```math
 \begin{aligned}
 &\left|\int_0^\infty e^{-\tau Y}{\cal P}(Y)Y'(x)e^{-(\xi+x)^2/(4q)}\,dx\right|\\
 &\quad\le k!(2|q|/\xi_0)^k
 \exp[-\xi^2\Re(1/q)/4+D_*(t)+o(e)] .
 \end{aligned}
```

Po wyłączeniu Gaussa i zmianie na $`Y`$ stosujemy całkowanie przez części z tamtego paragrafu. Ponieważ $`M'<k`$, nie ma wyrazów brzegowych. Na obróconym promieniu $`Y=u/\omega`$, dla $`g(Y)=\exp[-(\xi-\xi_0)x(Y)/(2q)]`$, mamy

```math
 |g^{(l)}(Y)|\le l!(2|\omega|/u)^l\exp(\epsilon u),
 \qquad \epsilon=C e/\nu .
```

Jest to wzór Cauchy’ego na dysku promienia $`|Y|/2`$, gdzie $`|x(Z)|\le2|Z|`$, z $`|q\omega|\ge\xi_0/2`$. Po całkowaniu $`u^{k-l}e^{-(1-\epsilon)u}`$ pozostaje osłona

```math
 \frac{k!}{|\omega|^{k+1}(1-\epsilon)^{k+1}}
 \sum_{l=0}^{M'} |R^{(l)}(\omega)|(2|\omega|)^l\frac{(k-l)!}{k!}.
```

Stosujemy §6 z $`\zeta=2\nu\tau/\xi_0`$. Mamy $`\epsilon k=o(e),\ |\omega|^{-1}\le\tau^{-1}`$ oraz $`|\omega|^{-k}\le(2|q|/\xi_0)^k`$. Dowód dopuszcza współczynniki dowolnego znaku.

## Etap 82. Waga ze znakiem

### 7. Dodatniość tam, gdzie koncentruje się całka

*Strona 9 w PDF*

W oznaczeniach §6a niech

```math
 \begin{aligned} W(x)&=e^{-\tau Y}{\cal P}(Y)Y'(x),\quad
 Z_\beta=\int_0^\infty W(x)e^{-\beta x}\,dx,\\
 \Omega(u)&=Z_b^{-1}\int_0^\infty W(x)e^{\mathrm{i} xu}\,dx,
 \quad b=\pi/8 .\end{aligned}
```

Nie zakładamy dodatniości wszystkich współczynników. Dla dowolnych stałych $`0<a_1<a_2`$ i $`a_1 k\le Y\le a_2 k`$ zachodzi

```math
 {\cal P}(Y)=\frac{k!\exp(Ys+f(s))}{s^k\sqrt{2\pi H_s}}(1+o(1)),
 \quad f(z)=F(2\nu z/\xi_0),\quad H_s=k+s^2 f''(s),
```

gdzie $`s>0`$ rozwiązuje $`s(Y+f'(s))=k`$ blisko $`k/Y`$.

Istotnie na każdym stałym dysku $`f`$ i jej pierwsze trzy pochodne są $`O(c)=o(k)`$, przez §4 i oszacowanie Cauchy’ego. Rozwiązanie istnieje jednoznacznie w tym otoczeniu przez dodatnią pochodną rzędu $`k`$, mamy $`s=(k/Y)(1+o(1))`$ i $`H_s\sim k`$. Korzystamy z dokładnej postaci

```math
 {\cal P}(Y)=k![z^k]\exp(Yz)R(z).
```

Na $`|z|=s`$ zastępujemy $`R`$ przez $`\exp f`$ z jednostajnym wykładniczo małym błędem względnym przez §5. Dla $`z=s e^{\mathrm{i}\theta},\ |\theta|\le\pi`$ spadek części rzeczywistej $`Yz+f(z)`$ od zera wynosi co najmniej $`c_0 k\theta^2`$, bo pierwsza pochodna części rzeczywistej $`f`$ znika w zerze kąta. Na $`|\theta|\le k^{-2/5}`$ zmiana pełnego wykładnika z $`-\mathrm{i} k\theta`$ to $`-H_s\theta^2/2+O(k|\theta|^3)`$. Całka Gaussa daje wzór wraz z jednostajnym błędem. W szczególności na całym tym odcinku $`{\cal P}>0`$.

### 8. Ogony i wariancja

*Strona 10 w PDF*

W zmiennej $`Y`$ piszemy $`x(Y)=\xi_0(\sqrt{1+2Y/\xi_0}-1)`$. Rozważamy dwa tłumienia $`e^{-g(Y)}`$, gdzie $`g=\beta x(Y)`$ przy $`b-1/\nu\le\beta\le b`$ lub $`g=\lambda Y`$ przy $`\lambda\to b`$. Poza $`a_1 k\le Y\le a_2 k`$ całka z

```math
 (1+Y^2)e^{-g(Y)-\tau Y}|{\cal P}(Y)|
```

jest mniejsza niż $`k^k e^{-C k}`$ dla dowolnego zadanego $`C`$, jeśli odpowiednio dobierzemy $`a_1,a_2`$. Dla dolnego ogona używamy wzoru Cauchy’ego dla współczynnika z §7 na promieniu $`1/a_1`$ i $`\log|R|=O_{a_1}(c)`$. Otrzymujemy osłonę $`k!a_1^k\exp(k+o(k))`$ dla wielomianu. Dla górnego ogona bierzemy promień $`k/Y`$, co daje $`Y^k\exp(o(k))`$. Przy $`u=Y/k\ge1`$ mamy $`g(Y)\ge c_1 k\sqrt u`$ przez wzór na $`x`$ i $`k/\xi_0=o(1)`$. To pochłania $`k\log u`$, a całka pozostałego ogona ma żądany zanik. Wkład na $`k\le Y\le 2k`$ jest co najmniej $`k^k e^{-C_1 k}`$ przez §7.

Na ustalonym środkowym przedziale główny wykładnik po odjęciu $`\log k!`$ wynosi

```math
 H(Y)=Ys+f(s)-k\log s-\tau Y-g(Y).
```

Mamy $`H'=s-\tau-g'`$ i $`H''=-s^2/H_s-g''`$. Z $`|g''|=O(1/\nu)`$ dostajemy $`-H''\asymp1/k`$. Maksimum jest wewnętrzne przy $`Y/k\to1/b`$. Porównanie z dwiema funkcjami Gaussa oraz $`H_s\sim k`$ daje po normalizacji średni kwadrat odchylenia od maksimum $`O(k)`$, również dla wartości bezwzględnej wagi. Po przejściu do $`x`$ wystarcza $`0<x'(Y)\le1`$.

### 9. Normalizacja przez styczną

*Strona 11 w PDF*

Z §§7–8 mamy $`Z_\beta>0`$, średnią $`\mu_\beta=O(k)`$ i bezwzględny drugi moment centralny $`O(k)`$ przy dzieleniu przez $`Z_\beta`$. Masa całkowitego modułu po takim dzieleniu wynosi $`1+O(e^{-c_2 k})`$. Zatem dla $`y=b-1/\nu`$

```math
 Z_y/Z_b=e^{O(k/\nu)},\qquad
 \Omega(u/\sqrt\nu+\mathrm{i} y)
   =e^{\mathrm{i}\mu_y u/\sqrt\nu}(1+O(k/\nu))
```

na ustalonych zwartych przedziałach $`u`$. Korzystamy z pochodnej $`\log Z_\beta`$ oraz reszty drugiego rzędu w rozwinięciu wykładniczej na osi rzeczywistej.

Niech $`0<\lambda<b,\ \lambda=b+O(1/\ell)`$. Styczna do $`bx(Y)`$ o nachyleniu $`\lambda`$ ma wyraz wolny

```math
 I(\lambda)=b^2\xi_0/(2\lambda)-b\xi_0+\lambda\xi_0/2 .
```

Funkcja jest wklęsła. Na dodatnim środku daje to dolną osłonę $`Z_b`$ przez całkę z tłumieniem liniowym i czynnikiem $`\exp[-I(\lambda)]`$. Ogony obu całek są wykładniczo małe względem tej ostatniej, bo $`I(\lambda)=o(k)`$ dla użytego niżej $`\lambda=b+O(1/\ell)`$. Całkując poszczególne wyrazy jak w §2 etapu 80, otrzymujemy

```math
 \log(k!/Z_b)\le k\log\lambda+I(\lambda)
                       -L(2\nu\lambda/\xi_0)+o(e).
```

W istocie dokładna całka liniowa to $`k!R(\lambda+\tau)/(\lambda+\tau)^{k+1}`$. Na ustalonym dysku działa §5, a $`k\tau+c\tau=o(e)`$.

W całej górnej półpłaszczyźnie $`|\Omega|\le\exp[(J+6)\nu]`$. Ze wzoru Cauchy’ego $`{\cal P}`$ ma współczynniki $`a_i(k)_i`$ przy $`Y^{k-i}`$, gdzie $`a_i=[z^i]R(z)`$. Suma modułów po całkowaniu z tłumieniem $`\tau`$ jest najwyżej $`k!\tau^{-k-1}\sum|a_i|\tau^i`$, a suma w tym wyrażeniu jest $`\le\exp[O(c)]`$ przez promień 1.

## Etap 82. Wspólny próg

### 10. Dokładna zgodność obu stron

*Strona 12 w PDF*

Niech $`a=A_{m_0},\ p_*=ah_0/m_0,\ w_0=4m_0/a^2`$. Wybieramy $`\rho_*`$ minimalizujące $`\varphi_a(p_*,\rho;1/2)`$ z §6 etapu 81 i

```math
 z_*=\frac{\nu\rho_*}{a w_0},\qquad t_*=\frac{z_*}{1+\alpha z_*},
 \qquad \lambda=\frac{\xi_0 t_*}{2\nu}.
```

Wtedy $`\rho_*=y_0-p_*+O(p_*^2+1/a)`$, $`z_*=\rho_*/4+O(1/A)`$. Mamy $`\lambda=b-p_*/(2\sqrt2)+O(p_*^2+1/A)`$ oraz $`p_*\sim d/\ell`$. Styczna z §9 zatem istnieje.

Dokładna zmiana skali i §5 etapu 81 dają

```math
 \begin{aligned}
 \Lambda+h_0\log(wz_*/\nu)+{\cal G}(z_*)
 &=m_0\min_\rho\varphi_a(p_*,\rho;1/2)-b^2\nu/z_*+O(\log M).
 \end{aligned}
```

Rzeczywiście zmiana skali w normie to $`-h_0\log(w/w_0)`$, a $`w_0 z_*/\nu=\rho_*/a`$. Ponieważ $`H_0(m_0)-h_0=(1+o(1))e/\ell`$, z pochodnej po $`p`$ w §6 etapu 81 pierwszy wyraz po prawej wynosi $`(1+o(1))e`$.

Kluczowa tożsamość z definicji $`L`$ brzmi

```math
 \begin{aligned}
 &k\log(2\lambda/\xi_0)+I(\lambda)+b\xi_0-2cb^2-L(t_*)\\
 &\hspace{12mm}= k\log(z_*/\nu)+b^2\nu/z_*+{\cal G}(z_*).
 \end{aligned}
```

Używamy $`1/t_*=1/z_*+2c/\nu`$ oraz $`t_* /(1-\alpha t_*)=z_*`$. To krok, w którym górne ograniczenie odzyskuje dokładnie ten sam model co nierówność kontaktu z §10 etapu 81.

## Etap 82. Transformata

### 11. Dwa kontury i jedno pasmo

*Strona 13 w PDF*

Wybieramy $`\xi=\xi_0+Pe,\ 3/2\le P\le2`$. Tu $`P`$ bez argumentu oznacza liczbę, a $`P(t)`$ nadal wielomian. Stosujemy całki z §§21–22 etapu 75 z $`q=2c-p,\ t=\nu/q,\ z=-\nu/p=z(t)`$. Na pionie $`\Re p=c`$ kładziemy $`\lambda_0=0`$, a na okręgu $`\Re p=c-|p|^2/\nu`$ przyjmujemy $`\lambda_0=1`$. Na obu

```math
 \gamma=1+4\lambda_0 c/\nu,\quad |q|^2=\gamma |p|^2,\quad
 \Re t=\lambda_0/\gamma+c|t|^2/\nu.
```

Przy $`|t|\le10B`$ mamy $`\Re t=\lambda_0+o(1)`$. Z §6a, po użyciu wspólnego mianownika $`\chi(z/\nu)^2`$ i wydzieleniu potęgi $`|p|^{-k}`$, dostajemy dokładnie

```math
 \begin{aligned}
 &-\xi^2\Re t/(4\nu)+D_*(t)+\Re{\cal G}(z)+k\log|q/p|\\
 &\qquad=-(\xi^2-\xi_0^2)\Re t/(4\nu)
          =-\sqrt2\,P e\lambda_0+o(e).
 \end{aligned}
```

Znak przy logarytmie wynika z $`|q/p|=|1-\alpha t|^{-1}`$. Na pionie wolno użyć tego mianownika na mocy §3. Na okręgu pozostałe mianowniki porównamy w §12.

Dla potęgi $`l`$ części całkowitej zostaje jeszcze $`|p|^{k-l}`$. Ponieważ $`|p|\le\nu+c`$, wydzielamy $`\nu^{k-l}`$ z kosztem co najwyżej $`(k-l)c/\nu`$ w logarytmie. Stosujemy §18 etapu 75 z $`D_j=\nu-\nu_j`$ i $`0\le k-l\le s_1+v_0 D_j+O(1)`$. Koszt wynosi więc $`o(e)+o(D_j)`$.

### 12. Porównanie wszystkich bliskich stopni

*Strona 14 w PDF*

Dla $`0\le D_j\le\nu/2`$ składnik statyczny o potędze $`l`$ i współczynniku $`e_j`$ z §18 etapu 75 spełnia

```math
 \log|e_j| \le \Lambda+l\log w+(1+o(1))D_j+o(e).
```

Istotnie po odjęciu $`l\log w`$ można zwiększyć osłonę, stosując w normie lokalną skalę $`4\nu_j/a_j\le w`$. Dla ciągłego parametru $`x=\nu_j`$ mamy $`a_j=\frac12\log(x/\pi),\ m_j=x(a_j-v_0)+O(1)`$. W modelu §5 etapu 81 zamiast $`m_j`$ bierzemy $`m'=x(a_j-v_0)`$ i indeks $`xa_j/2`$. Zmiana poziomu lub stopnia o ograniczoną liczbę kosztuje $`O(\log M)`$. Model logarytmu normy ma postać

```math
 x[-1-v_0\log2+O(1/a_j)] .
```

Reszta w nawiasie jest analityczna w $`1/a_j,v_0`$. Istotnie $`A_{m'}-a_j`$ rozwiązuje $`2s+\log(1+s/a_j)=\log(1-v_0/a_j)`$, więc zmiana skali również ma tę własność. Zatem pochodna po $`x`$ to $`-1+o(1)`$. Przy $`x=\nu`$ mamy $`\Lambda+O(\log M)`$. Dla dodanych składników przy $`j=n`$ wystarcza §2 i (12) etapu 75.

Przy $`|t|\le10B`$ suma obu ujemnych logarytmów wyznaczników przy $`z/\nu`$ ma względem $`{\cal G}(z)`$ zmianę części rzeczywistej

```math
 -2(1+\nu_j/\nu)D_j\Re z+O(D_j(|z|+|z|^2)/A)+o(e).
```

Istotnie z §5 etapu 81 dla jednej macierzy model to $`x^2 z/\nu`$ plus $`x^2 z/(\nu a_j)`$ razy funkcja analityczna o rozmiarze $`O(1+|z|)`$. Uzasadnienie różniczkowania podajemy w §13.

### 13. Ubytek ze stopniem i znaki wykładników

*Strona 15 w PDF*

W modelu z §12 pierwszy wyraz bierze się z $`{\cal T}_1=1/4+O(1/a_j)`$ i $`m' w_{m'}=4x^2(1+O(1/a_j))`$. Reszta od drugiego wyrazu jest dokładnie postaci

```math
 \frac{x^3 z^2}{a_j\nu^2}
  \,{\cal H}\left(1/a_j,v_0,xz/(a_j\nu)\right)
```

z $`{\cal H}`$ analityczną w pobliżu zera przez zbieżny szereg §5 etapu 81. Pochodna tej reszty po $`x`$ wynosi $`O(|z|^2/A)`$, a reszty liniowej $`O(|z|/A)`$. Zmiany całkowitoliczbowe o jeden przy stałym $`x`$ kosztują $`O(1+|z|)`$ przez ten sam model. To uzasadnia osłonę §12.

Na okręgu $`\Re z=1-c|z|^2/\nu=1+o(1)`$ dla $`|t|\le10B`$, zaś $`B^2/A=o(1)`$. Spadek od obu wyznaczników to więc co najmniej $`(3-o(1))D_j-o(e)`$. Zmiana potęgi po wydzieleniu $`\nu^{k-l}`$ z §11 kosztuje najwyżej $`(h_0-l)\log(\nu/w)\le(d+o(1))D_j+O(\log A)`$. Łącznie z normą §12 wystarcza to do odrzucenia wkładu od $`D_j`$.

Niech $`l_0=h_0`$ na okręgu i $`l_0=h`$ na pionie. Z §§9–11 po dodaniu $`y\xi-2cy^2`$, gdzie $`y=b-1/\nu`$, logarytm osłony wynosi najwyżej

```math
 \begin{aligned}
 &\Lambda+l_0\log(wz_*/\nu)+b^2\nu/z_*+{\cal G}(z_*)\\
 &\qquad +(b-\sqrt2\lambda_0)Pe+o(e).
 \end{aligned}
```

Przy $`\log z_*`$ zmiana $`k`$ na $`l_0`$ kosztuje $`O(s_1+1)`$, na pionie pojedyncza potęga $`\nu`$ kosztuje $`O(\log\nu)`$. Pierwsza linia to $`+e+o(e)`$ na okręgu i $`-e+o(e)`$ na pionie, bo $`\log(wz_*/\nu)=-\ell+O(1)`$.

## Etap 82. Pozostałe zakresy

### 14. Dalekie stopnie i duże wartości modułu

*Strona 16 w PDF*

W §13 dostaliśmy po podzieleniu przez $`e`$ na okręgu $`1+3(b-\sqrt2)/2+o(1)`$, a na pionie $`-1+2b+o(1)`$ jako górne osłony. Obie są mniejsze od $`-1/10`$. Teraz stosujemy zgrubne oszacowania z §§13–14 etapu 79. Nie potrzebujemy tamtej kalibracji okna. Wystarczą $`c\le U,\ K\to\infty`$ i $`\xi=2\sqrt2\nu+O(U)`$.

Niech $`S_1`$ będzie sumą dwóch śladów. Dla $`|p|\ge M_1\max(w'_1,w'_2)`$, z lokalnymi skalami z §3 etapu 77, część od Gaussa i odwrotności wyznaczników ma logarytm co najwyżej

```math
 \lambda_0\frac{S_1-\xi^2/(4\gamma)}{\nu}
          -\frac{c\xi^2}{4|q|^2},\qquad
 \gamma=1+4\lambda_0 c/\nu .
```

To §20 etapu 78. Na okręgu pierwszy wyraz wynosi najwyżej $`-2D_j+O(U)`$ przez $`S_1=2\nu_j^2+O(\nu U)`$. Drugi na obu konturach jest najwyżej $`-c|t|^2`$. Dla mniejszych $`|p|`$ spadek jest co najmniej $`c_1 K\nu`$ jak w §21 etapu 78.

Poza tymi wyrazami oraz $`D_*(t)`$ koszt na pionie jest $`O(U)`$, a na okręgu najwyżej $`3D_j/2+O(U)`$. Rzeczywiście z §18 etapu 75 stosujemy $`-\nu_j+l\log(w/2)+O(U)`$ oraz §11. Zmiana przy $`\log(2\nu/w)`$ kosztuje $`(d+o(1))D_j+O(\log A)`$. Dla końca drogi porównujemy z §10, gdzie $`|L(t_*)|=O(c)`$ i $`\Lambda=-\nu-h_0\log2+O(U)`$. Iloraz $`|q/p|^k`$ kosztuje $`O(kc/\nu)=O(U)`$.

## Etap 82. Zakończenie

### 15. Suma i sprzeczność

*Strona 17 w PDF*

Dla $`|t|>10B`$ mamy $`D_*(t)\le c|t|^2/2`$ przez $`4+8\log s\le s^2/2`$ przy $`s\ge10`$. W §14 można w tym zakresie poprawić koszt $`O(U)`$ przy bliskich stopniach. Precyzujemy to, gdyż $`cB^2=o(U)`$ dla wyboru z §4.

Dla $`D_j\le\nu/2`$ z §12 mamy na okręgu $`S_1=2\nu_j^2+O(\nu U)`$, a dokładniej $`S_1-2\operatorname{tr}J_n=-2(\nu+\nu_j)D_j+O(\nu D_j/A+\nu)`$ przez pochodną wyrazu liniowego. Stąd z definicji $`\xi_0`$ pierwszy wyraz w §14 jest najwyżej $`-(3-o(1))D_j+O(c+e+1)`$. Stosujemy §12 dla normy zamiast zgrubnej osłony z §14, a §10 dla wartości przy końcu. Poza wyznacznikami, Gaussem i $`D_*(t)`$ pozostaje najwyżej $`3D_j/2+O(c+e)`$, na pionie $`O(c+e)`$. To wystarcza, bo $`cB^2\gg c+e`$ z ilorazem dążącym do nieskończoności.

Dla $`D_j>\nu/2`$ wystarcza §14, także gdy $`|t|\le10B`$, bo globalna osłona wielomianu wynosi wtedy $`O(cB^2)=o(\nu)`$. Przy małych $`|p|`$ mamy $`D_*(t)=O(cB^2(1+\log(\nu/c)))=o(\nu)`$, więc również tam spadek dominuje.

Wzory §6a i §11 pozostawiają na pionie całkowalną potęgę $`|p|^{-3/2}`$ jak w §21 etapu 75. Na okręgu długość, dodatkowe potęgi i sumowanie kosztują $`O(\log M)=o(e)`$. Ustalony składnik początkowy przesuwamy na wysokość 2 jak w §23 etapu 75 przez bezwzględną masę w §9.

### 16. Dolna granica energii

*Strona 18 w PDF*

Na osi rzeczywistej jak w §24 etapu 75 mamy $`|E|+|D|\le e^{cu^2+4\nu}`$. Istotnie w częściach obejmujących odwrotności wyznaczników wystarcza §6 etapu 77 i $`S_1/\nu\le2\nu+O(U)`$, a $`(8U/c)^h\le\exp[(d+o(1))\nu]`$. Współczynniki w części stałej ograniczamy jak tam. Z §9 oraz $`cT=100(J+10)\nu`$ ogony $`E,D,\Phi`$ poza $`|u|\le\sqrt T`$ po dodaniu obu wag mają normę całkową poniżej $`\exp(-3\nu)`$.

Dla $`f(u)=e^{-2cu^2}\Omega(u)\Phi(u)`$, $`G(x)=e^{-2cy^2}f(x+\mathrm{i} y)`$ z przesunięcia w pasie i §§13–15 otrzymujemy

```math
 |\widehat G(\xi)|\le \exp(-e/20),\qquad
 3e/2\le\xi-\xi_0\le2e .
```

Stosujemy test z §§20–21 etapu 73 przy środku $`(\xi_0+7e/4)/\nu`$, połowie szerokości $`e/(4\nu)`$ i $`\eta=2c/\nu`$. W §9 zachowaliśmy dokładną średnią w fazie oraz błąd $`O(k/\nu)`$ na nośniku testu. Osłona na całej osi przesuniętej wynika z bezwzględnej masy w §9. Norma przeskalowanego sygnału wynosi $`O(\eta^{-3/4})`$. Koszt wycieku

```math
 O(\eta^{-3/4}(\nu/e)^2/\sqrt\nu)=o(\nu^{-1/3})
```

daje przez ten sam test $`\nu^{-4}\int_{\text{pasmo}}|\widehat G|^2\ge c_3\nu^{-1/3}`$. Otrzymujemy sprzeczność.

Naruszenie znaków w trójkącie §1 daje z §24 etapu 75

```math
 h_0+2\le\Delta<h+3+s_1=h_\star+3e/\ell+O(1).
```

To dowodzi twierdzenia. Stałe i próg mogą zależeć od ustalonego $`J`$.
