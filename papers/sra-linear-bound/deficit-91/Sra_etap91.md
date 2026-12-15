# Zysk z oscylacji w całce kątowej

[Wersja ze składem matematycznym (PDF)](Sra_etap91.pdf) · [Źródło (TeX)](Sra_etap91.tex) · [Kod i instrukcja](README.md)

**Etap 91**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Zachowujemy przesłanki i oznaczenia z §1 etapu 90, normę z §2 i drogę z §3. Dla jądra Sry niech $`\Delta=2r-m(r),\ 2(r-1)=\pi A e^{2A}`$. Próg $`h_\star`$ oraz funkcje $`p_0,{\cal Q}_0`$ pochodzą z §12 etapu 81. Kładziemy $`D(a)=\log a-\partial_p{\cal Q}_0(1/a,p_0(a))`$.

**Twierdzenie warunkowe.** Dla całkowitych $`r\to\infty`$ mamy

```math
 \boxed{\displaystyle
 \Delta\ge h_\star+\frac{3A}{2D(A)}-O(1),\qquad
 \liminf_{r\to\infty}\frac{\log A}{A}(\Delta-h_\star)\ge\frac32 .}
```

Względem etapu 90 zyskujemy $`L/4`$ w logarytmie kosztu zmiany formy dzięki drugiej pochodnej fazy po zastosowaniu wzoru Poissona.

Dla $`s\ge0,\ m=\pi a e^L,\ 16s=L^2-2La`$, przy dużym $`a`$, wybieramy

```math
 \begin{aligned}
 p&=p_0(a)+\frac{a(3L/4-200\log a)}{mD(a)},
 &m\sigma_a&=2L+100\log a,\\
 q&=\left\lfloor\frac m2(1+p/a)\right\rfloor,
 &\tau&=2q/m,\quad \widehat p=a(\tau-1).
 \end{aligned}
```

W §§3–4 etapu 90 minimum $`m\varphi_a(\widehat p,\rho;1/2)`$ ma teraz dolną granicę $`-3L/4+200\log a-O(1)`$ przez ten sam rozwój Taylora, gdyż $`L\ge2a`$. Pozostaje ten sam składnik kwadratowy przy minimizatorze $`\rho_*`$. Dodając $`11L/4-m\sigma_a`$ uzyskujemy zapas $`100\log a-O(1)`$, więc działa §4 tamtej pracy. W §1 poniżej bierzemy $`h_{\min}=a\log a/m`$, a za $`y_*`$ punkt o najmniejszym $`|\rho(y)-\rho_*|`$, gdyż $`\rho'(y)=1+O(1/a)`$.

## Etap 91. Kontakt

### 1. Dane do oszacowania kątowego

*Strona 2 w PDF*

Używamy drogi z §§7–11 etapu 81. Parametr $`s`$ jest ograniczony, $`L=2a+O(1/a),\ m=\pi a e^L`$, a $`p\asymp1/\log a`$. Niech

```math
 \theta=y/a,\quad x=\theta e^{\mathrm{i}\psi},\quad
 M=\frac{e^{\mathrm{i}\psi}+\theta/2}{1+\theta e^{\mathrm{i}\psi}/2},
 \qquad h={\cal Q}(y,0)+P_*^2,\quad P_*=\pi/2.
```

Rozpatrujemy okolice kontaktu $`1/10\le y\le y_0,\ h\le h_c,\ |\psi|\le\psi_c`$, z małymi stałymi dodatnimi. Potrzebna jest osłona dla pewnego $`y_*`$ i $`0<h_{\min}\le1`$

```math
 h\ge c[h_{\min}+(y-y_*)^2] .
```

Wystarcza $`h_{\min}\ge1/m`$. Z §9 etapu 81 mamy

```math
 {\cal D}=\Re{\cal Q}+P_*^2-\frac{(\Im{\cal Q})^2}{4P_*^2}
       \ge h+c p^2\psi^2 .
```

Istotnie pochodna po $`\cos\psi`$ jest najwyżej $`-c p^2`$. Reszta jest $`O(1/a)`$ również po pochodnej. W tym otoczeniu wybieramy pierwiastek z dodatnią częścią urojoną. Dla $`z=\exp(\sqrt{\cal Q})-\mathrm{i}`$ otrzymujemy

```math
 \begin{aligned}
 c(h+p^2\psi^2)&\le\Re z\le C(h+\psi^2),\qquad |z|\le C(h+|\psi|),\\
 z'(0)&=-\mathrm{i} b_y+O(h),\qquad c\le b_y\le C .
 \end{aligned}
```

Rzeczywiście przy $`\sqrt{\cal Q}=u+\mathrm{i} v`$ mamy $`{\cal D}=(P_*^2-v^2)(1+u^2/P_*^2)`$, a $`\Re z=e^u\cos v`$. Pochodna $`{\cal Q}'(0)=-4\mathrm{i} yC_y+O(1/a)`$ jest czysto urojona. Wystarcza $`b_y=-\Im{\cal Q}'(0)/(2P_*)`$. Pochodne do trzeciej są ograniczone przez rozwinięcie z §9 etapu 81 na większym dysku.

### 2. Wyłączenie pełnej fazy przed różniczkowaniem

*Strona 3 w PDF*

Dla $`0\le i,j\le q,\ e=0,1,\ N=2q-i-j`$ kładziemy

```math
 {\cal B}_{ij,e}(x)=x^{2q}e^{-mS_*(x)}G_{ij,e}(x),\qquad
 Z=a(1-e^x)/k_0 .
```

Na pierścieniu $`1/(30a)\le|x|\le4/a`$ mamy, pisząc $`t=e^x-1`$ oraz używając §7 etapu 81,

```math
 \begin{aligned}
 G_{ij,e}(x)&=m\int_0^\infty e^{-mr}(r/t)^{i+j+e}\chi_i(t/r)\chi_j(t/r)\,dr,\\
 |{\cal B}_{ij,e}(x)|&\le C a\sqrt m(C/a)^N.
 \end{aligned}
```

Argument §8 etapu 81 działa na całym tym pierścieniu, gdyż potrzebuje tylko $`|t|=O(1/a)`$ oraz $`t/x=1+O(1/a)`$ w osłonie dla fazy. Przy $`1/16\le u\le8`$ spadek fazy wynosi co najmniej $`cm(u-1)^2`$ przez wklęsłość. Czynnik $`m`$ przed całką daje więc łącznie $`O(\sqrt m)`$. Obniżenie stopni daje $`(C/a)^N`$ przez osłonę różnicy logarytmów wyznaczników i $`|t/r|^N`$. Dodatkowe $`e=1`$ kosztuje $`O(a)`$. Na ogonach zachowujemy potęgę $`|x|^{2q-i-j-e}`$ przed oszacowaniem całki. Gdy $`i+j+e<m/2`$, koszt $`e^{O(m)}`$ mieści się w $`C^N`$, gdyż $`N\ge m/2`$. W przeciwnym razie wystarcza zanik $`e^{-1{,}1m}`$ jak tam. Funkcja $`{\cal B}_{ij,e}`$ jest holomorficzna na pierścieniu, więc tę samą osłonę ma pochodna po $`\psi`$ na okręgach kontaktu przez wzór Cauchy’ego.

W §6 etapu 75 po wstawieniu drogi etapu 81 pozostaje, z dokładnością do znaku i stałego czynnika,

```math
 \frac{m^me^{-m}}{(m-1)!}P_qe^{-m\sigma_a}
 \iint e^{\mathrm{i}(m\arg M-2q\psi)}
 {\cal B}_{ij,e}(x)\frac{x e^x}{e^x-1}\frac{u_y|_x}u
 S({\cal Q}/16)\,d\psi\,dy .
```

Istotnie $`\tau=2q/m`$. Mamy $`u_y|_x/u=\tau/y+(-e^{\mathrm{i}\psi}/y+1/(2a))/(e^{\mathrm{i}\psi}+\theta/2)`$. Oba ułamki i ich pochodne po kącie są ograniczone.

### 3. Szereg po przekształceniu Poissona

*Strona 4 w PDF*

Niech $`T(z)=\sum_{n\in\mathbb Z}(-1)^n e^{-\pi z n^2}`$. Dla $`\Re z>0`$ mamy

```math
 T(z)=z^{-1/2}\sum_{l\in\mathbb Z} e^{-a_l/z},\qquad
 a_l=\pi(l+1/2)^2.
```

Dla dodatniego $`z`$ jest to wzór Poissona dla Gaussa z przesunięciem o pół, dalej przedłużenie analityczne. Z definicji jądra

```math
 S({\cal Q}/16)=\tfrac12 e^{\sqrt{\cal Q}/4}
 [2(\mathrm{i}+z)^2T''(z)+3(\mathrm{i}+z)T'(z)] .
```

Po wyłączeniu czynników $`\exp(-a_l/z)`$ każdy wyraz jest sumą stałej liczby składników postaci $`c(\psi)a_l^j z^{-d'}`$, gdzie $`0\le j\le2,\ 0<d'\le9/2`$, a $`c,c'`$ są ograniczone.

Przy $`|\psi|\le h^{2/3}`$ mamy $`|z|\ge ch,\ \Re(1/z)\ge c h^{-1/3}`$, więc cały szereg jest ograniczony przez stałą. Dla reszty bierzemy dyadyczne przedziały $`\Theta\le|\psi|\le2\Theta`$, przecięte z $`h^{2/3}\le|\psi|\le\psi_c`$ i rozdzielone według znaku. Zachodzą tam

```math
 \begin{aligned}
 z&=-\mathrm{i} b_y\psi+O(\Theta^{3/2}),\quad |z|\asymp\Theta,\\
 W&=\Re(1/z)\ge c(p^2+h/\Theta^2),\\
 |W'|&\le C(1+h/\Theta^2)/\Theta,\\
 \Im(1/z)''&=2/(b_y\psi^3)+O(\Theta^{-5/2}).
 \end{aligned}
```

Dla $`W'`$ różniczkujemy $`\Re z/|z|^2`$ i używamy $`|\Re z'|\le C(|\psi|+h)`$. Ostatni wzór wynika z $`2(z')^2/z^3-z''/z^2`$ i §1.

### 4. Zysk z oscylacji i suma obu szerokości

*Strona 5 w PDF*

Wyłączmy osłonę $`Ca\sqrt m(C/a)^N`$ z §2. Wtedy dla wyrazu $`l`$ z §3 z fazą

```math
 F_l=m\arg M-2q\psi-a_l\Im(1/z)
```

suma supremum i wahania amplitudy na odcinku dyadycznym jest co najwyżej

```math
 C(1+a_l)^3\Theta^{-9/2}
 \exp[-c a_l(p^2+h/\Theta^2)] .
```

Dla pochodnej $`e^{-a_lW}`$ stosujemy §3 i pochłaniamy $`a_l h/\Theta^2`$ częścią zaniku. Pozostałe straty pochodnych rzędu $`1/\Theta`$ pokrywa długość odcinka.

Gdy $`\Theta\le m^{-1/3}`$, mamy $`|F_l''|\ge c a_l/\Theta^3`$, gdyż $`(\arg M)''=O(|\psi|)`$ przez nieparzystość i ograniczone pochodne. Oszacowanie drugiej pochodnej van der Corputa daje czynnik $`C\Theta^{3/2}/\sqrt{a_l}`$. Wynika też przez usunięcie obszaru $`|F_l'|\le\sqrt{a_l/\Theta^3}`$ i całkowanie przez części na obu pozostałych odcinkach. Dla większych $`\Theta`$ korzystamy z długości $`O(\Theta)`$. Sumowanie po $`l`$ kosztuje najwyżej $`C p^{-7}`$, przy zachowaniu $`e^{-c' h/\Theta^2}`$. Z §1 całka po $`y`$ tego ostatniego czynnika kosztuje najwyżej $`C\Theta e^{-c''h_{\min}/\Theta^2}`$. Łącznie suma wynosi co najwyżej

```math
 C p^{-7}\left(
 \sum_{\Theta\le m^{-1/3}}\Theta^{-2} e^{-c''h_{\min}/\Theta^2}
 +\sum_{\Theta>m^{-1/3}}\Theta^{-5/2}\right)
 \le C' p^{-7}(h_{\min}^{-1}+m^{5/6}).
```

Przywracamy §2 i $`m^me^{-m}/(m-1)!=O(\sqrt m)`$. Po podzieleniu przez $`\sqrt{P_iP_j}\ge P_q`$ oraz sumowaniu szeregu geometrycznego w obu indeksach wkład kontaktu do normy każdej formy wynosi $`O(a p^{-7} m^2e^{-m\sigma_a})`$ dla $`h_{\min}\ge 1/m`$.

## Etap 91. Przeniesienie znaków

### 5. Koszt całej drogi i wybór liczby całkowań

*Strona 6 w PDF*

Poza kontaktem przy ograniczonym $`s`$ na głównej drodze mamy $`{\cal D}\ge cp^2`$ z §4 etapu 90 i §1 powyżej, więc jądro jest $`O(p^{-5})`$. Przy dużym $`s`$ i na łącznikach wystarcza §6 etapu 90. W §§7–8 tamtej pracy zachowujemy spadek $`(C/a)^N`$. Dla $`e=1`$ dochodzi najwyżej $`Ca^3`$ z $`\theta^{-1}`$ przy $`\theta\ge a^{-3}`$, na ogonach przez ten sam podział według $`i+j+e`$ co w §2. Z §4 powyżej i osłony $`O(a^{5/2})`$ jądra na łącznikach łączny koszt zmiany w obu formach jest co najwyżej

```math
 C a^8 p^{-7} m^2e^{-m\sigma_a}=O(a^{-90}p^{-7})=o(1).
```

Przy $`e=0`$ wyjściowa macierz w bazie $`Q_i/\sqrt{P_i}`$ jest diagonalna o wpisach $`(-1)^i`$. Przez interpolację liniową każdy blok początkowy zachowuje znak wyznacznika. Dostajemy wymagane znaki do $`F_{q+1}`$.

Niech $`\pi A_m e^{2A_m}=m,\ H_0(m)=mp_0(A_m)/A_m`$. Przy ustalonym $`m`$ poprawka $`(3L/4-200\log a)/(mD(a))`$ w $`p/a`$ maleje dla dużych $`a\le A_m`$, bo $`L=\log(m/(\pi a)),\ D'(a)\sim1/a`$. Jak w §9 etapu 90, z uwzględnieniem obszarów I–II, wystarcza więc

```math
 m+H_0(m)+\frac{3A_m/2-200\log A_m}{D(A_m)}\ge 2(r-1).
```

Dla $`m_\star=2(r-1)-h_\star`$ wybieramy

```math
 m=\left\lceil m_\star-\frac{3A}{2D(A)}+250\right\rceil .
```

Mamy $`A_m=A+o(1)`$ i $`H_0(m)=h_\star+o(1)`$ przez $`H_0(m_\star)=h_\star,\ H_0'(m)=O(1/(A_m\log A_m))`$. Pochodna $`a/D(a)`$ jest ograniczona. Zapas wynosi co najmniej $`250-200+o(1)`$. Zatem $`m(r)\le m`$, co daje tezę ze strony tytułowej. Ponieważ $`A\sim(\log r)/2`$, w oznaczeniach §10 etapu 90 otrzymujemy też

```math
 \liminf_{r\to\infty}
 \frac{2r-m(r)-g(r)}{\log r/\log\log r}\ge\frac34 .
```

Wynik jest jednostronny i wymaga audytu analitycznego. Nie rozstrzyga RH.
