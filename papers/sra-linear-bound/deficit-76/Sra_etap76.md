# Pełna poprawka w skali odwrotności logarytmu

[Wersja ze składem matematycznym (PDF)](Sra_etap76.pdf) · [Źródło (TeX)](Sra_etap76.tex) · [Kod i instrukcja](README.md)

**Etap 76**  ·  15 grudnia 2026  ·  Suplement do etapu 75

Przyjmujemy przesłanki i oznaczenia etapu 75. W szczególności $`m(r)`$ dotyczy jądra $`S(t)=\Phi(\sqrt t)`$ i znaków wszystkich minorów do rzędu $`r`$. Niech

```math
 R=\log r,\quad L_r=\log R,\quad D_r=(2r-m(r))R L_r/r .
```

Kładziemy $`y_0=\pi/\sqrt8,\ d=y_0-1,\ X_r=L_r-\log y_0`$. Dla $`X>0`$ rozwiązanie $`z=z(X)>0`$ wyznacza równanie

```math
 Xz={\cal F}(z)=\sqrt{y_0^2+z^2}-1-z\operatorname{arsinh}(z/y_0).
```

**Wynik warunkowy.** Przy $`\tau=1/100`$ i $`Z=z(X_r)`$ otrzymujemy

```math
 D_r=4L_r Z+\frac{4dL_r+{\cal C}(L_r)}{R}
                +O(R^{-1-\tau}).
```

Funkcja $`{\cal C}`$ z §10 jest jawna i analityczna w odwrotności argumentu w pobliżu zera. W szczególności

```math
 {\cal C}(L)=1{,}36565198348689\ldots
         +\frac{0{,}04832270799733\ldots}{L}+O(L^{-2}).
```

Pierwsza stała pochodzi z etapu 75. Z postaci funkcji można odzyskać wszystkie dalsze współczynniki w tej grupie.

**Metoda.** Zachowujemy zależność od małego przesunięcia rzędu w obliczeniu normy, całce gamma i położeniu okna częstotliwości. Najważniejsze nowe oszacowanie dotyczy wyznacznika przy zbliżaniu się do osi urojonej. Argument nie używa RH. Wymaga niezależnego audytu analitycznego, także dla przesłanek etapu 75.

## Etap 76. Skala

### 1. Równanie dla drugiej grupy współczynników

*Strona 2 w PDF*

W oznaczeniach etapu 75 §§1–2 mamy

```math
 \begin{gathered}
 n=r-1,\quad M=2n=\pi A e^{2A},\quad \ell=\log A,\\
 \nu=M/A,\quad U=\nu/A,\quad w=4U,\quad\Delta=2r-m(r),\\
 X(a)=\log(2a/y_0),\quad z_a=z(X(a)),\quad
 {\cal R}_a(v)={\cal F}(v)-X(a)v,\\
 N=\tfrac12-\tfrac32\log2,\quad g=\tfrac12+\log2,\quad H_*=N+gy_0/2.
 \end{gathered}
```

Niech $`Y(v)=\sqrt{y_0^2+v^2}-v`$. Wprowadzamy

```math
 \begin{aligned}
 G(v)&=N+v(1+\log2)-v^2+Y(v)(g/2-v),\\
 \Psi_a(v)&=a{\cal R}_a(v)+G(v).
 \end{aligned}
```

Niech $`v_a`$ będzie zerem $`\Psi_a`$ w $`(0,1/4)`$ dla dużych $`a`$. Takie zero jest jedno, bo wartości na końcach mają przeciwne znaki i $`\Psi'_a=-a(\log a+O(1))`$ na tym przedziale. Udowodnimy

```math
 \boxed{\Delta=\nu v_A+O(U A^{-\tau}/\ell).} \tag{1}
```

Z twierdzenia o wartości średniej, a następnie z rozwinięcia Taylora,

```math
 v_a=z_a+\frac{G(z_a)}
 {a[X(a)+\operatorname{arsinh}(z_a/y_0)]}
       +O(1/(a^2\log^2 a)).
```

Celem jest kontrola obu oszacowań etapu 75 z jednolitą dokładnością $`o(U A^{-\tau})`$ w wykładniku. Sama równość graniczna etapu 75 nie wystarcza do (1).

## Etap 76. Dolna granica

### 2. Pełny koszt przyrostu danych

*Strona 3 w PDF*

Niech $`\pi A_m e^{2A_m}=m`$. W części dolnej stosujemy oznaczenia lokalnego siodła z etapu 75 §§3–11, w tym $`a\le A_m`$ i $`\alpha=a/L`$. Wybieramy $`p=p(a)`$ z równania

```math
 a{\cal R}_a(p)+N+p\log2+gY(p)/2=a^{-\tau}/4. \tag{2}
```

Dla dużego $`a`$ istnieje dokładnie jedno rozwiązanie w $`(0,1/4)`$, z $`p=z_a+O(1/(a\log a))`$. W szczególności $`p\log a\to d`$. Wstępny kontur z §3 etapu 75 działa bez zmian. Kładziemy $`q=\lfloor m(1+p/a)/2\rfloor`$ oraz $`N_\alpha=-\log2+\alpha(1-\log2)`$.

**Norma.** W (4) etapu 75 zachowujemy więcej wyrazów

```math
 \log P_q=-m/a-(mp/a)\log2+
 (N_\alpha+p\log2)m/a^2+O(m/a^3+\log m).
```

Dodatkowe $`mp/(2a)+O(1)`$ czynników mają logarytm $`-2\log2+2\log2/a+O(a^{-2})`$ przez (3) etapu 75, bo $`\beta(1/2)-1=2\log2`$, a pochodna $`h(1-h)`$ w tym punkcie znika.

**Całka gamma.** W §§6–8 etapu 75 oznaczmy $`D=i+j,\ \rho=(2q-D)/m,\ d'=D+e`$ dla $`e=0,1`$. Dla $`D\ge m/2`$, przy $`u=d'`$ w obróconej całce, zastępujemy oba błędy po prawej stronie (8) etapu 75 przez

```math
 +mp\Re x/(2a)+O(m/a^3+m\rho/a+1).
```

Pochodzi to z $`m/d'=1-p/a+O(\rho+a^{-2}+1/m)`$ przy pierwszym śladzie. Wahania względem $`u=d'`$ oraz ogony z §§7–8 kosztują nadal najwyżej $`O(m\rho/a+1+m/a^3)`$ w logarytmie.

### 3. Miejsce kontaktu na drodze końca

*Strona 4 w PDF*

W czynniku Cauchy’ego część $`-d'\Re(x/2)`$ kasuje dodatkowy wyraz z §2. Wzór Stirlinga dla $`v=d'/m`$ wnosi

```math
 1-v+v\log v=p^2/(2a^2)+O(\rho+a^{-3}+1/m).
```

W (7) oraz (9) etapu 75 zastępujemy zatem $`N_\alpha`$ przez

```math
 n_\alpha=N_\alpha+p\log2-p^2/2,
 \qquad\varepsilon=a^{-\tau}/32 .
```

Po kasowaniu w §8 tamtej pracy pozostaje błąd $`O(m/a^3+\log m)`$ oprócz $`O(m\rho)`$ pochłoniętego przez $`m\rho\log\theta`$. Jest to $`o(\varepsilon m/a^2)`$, gdyż $`m\ge\pi a e^{2a}`$. Dla $`D<m/2`$ osłona pozostaje bez zmian.

**Pas.** Oznaczmy $`C_y=1+p\log(2a/y)`$ oraz $`J_y=(y^2+y_0^2)/(2y)-C_y`$. W §10 etapu 75 nadal mamy $`C_{y_0}=y_0-p^2/(2y_0)+O(p^4+1/a)`$. Wystarczy więc sprawdzić kontakt przy $`H=1,\ 1/10\le y\le y_0`$ i ograniczonym argumencie jądra $`s`$. Wtedy

```math
 \frac{{\mathcal Q}+P^2-16s}{4y}
 =J_y+\frac{n_{1/2}+gy/2-2\varepsilon+(y-C_y)^2/2}{a}+O(a^{-2}).
```

Na tym przedziale $`J_y''=y_0^2/y^3-p/y^2\ge c>0`$, zaś nawias w liczniku ma ograniczoną pochodną. Minimum prawej strony jest więc z dokładnością $`O(a^{-2})`$ równe wartości w $`y=Y(p)`$, przez uzupełnienie kwadratu. Tam $`J_y={\cal R}_a(p)`$, $`y-C_y=-p+{\cal R}_a(p)`$. Składnik $`p^2/2`$ kasuje się i (2) daje $`(a^{-\tau}/4-2\varepsilon)/a+O(a^{-2})`$.

### 4. Przejście do rzędu fizycznego

*Strona 5 w PDF*

Otrzymujemy zatem osłonę pasa z zapasem $`\kappa a^{-1-\tau}`$, co przy szacowaniu szeregu theta nadal kosztuje najwyżej potęgę $`a`$. Przy łączeniu dróg jak w §11 etapu 75 wystarcza zapas $`p\log2/a+O(a^{-2})`$. Macierze obu form zmieniają się w znormalizowanej bazie o $`O(\exp(-c m/a^{2+\tau}))`$ przez §§2–3. Obowiązuje więc §12 etapu 75 z nowym $`p`$. Funkcja $`p/a`$ jest ostatecznie malejąca przez różniczkowanie (2). Dla wszystkich dużych $`m`$ mamy ścisłe znaki na półosi do $`2i\le m[1+p(A_m)/A_m]`$, z oszacowaniami (3) tamtej pracy w obszarze dużego siodła.

Piszemy $`v_-(a)=v_a-a^{-1-\tau}/\log a`$. Ta funkcja jest ostatecznie malejąca, bo $`a v_a'\sim-d/\log^2 a`$. Twierdzimy, że

```math
 (1-v_-(a)/a)p(a)>v_-(a)+a^{-1-\tau}/(2\log a) . \tag{3}
```

Podstawiamy $`p'=v_-/(1-v_-/a)=v_-+v_-^2/a+O(a^{-2})`$ do lewej strony (2). Dostajemy $`\Psi_a(v_-)+O(\log a/a)`$, bo

```math
 v_-[X(a)+\operatorname{arsinh}(v_-/y_0)]
 =Y(v_-)+v_--1-{\cal R}_a(v_-).
```

Mamy $`{\cal R}_a(v_-)=O(1/a)`$, a $`\Psi_a(v_-)=(1+o(1))a^{-\tau}`$. Z pochodnej w (2) wynika $`p-p'=(3/4+o(1))a^{-1-\tau}/\log a`$, co daje (3).

Wprowadzamy $`E_A=U A^{-\tau},\ v=v_A,\ v_0=v_-(A)`$ oraz

```math
 h_0=2\lfloor\nu v_0/2\rfloor,\quad
 h=\lceil\nu v+E_A/\ell\rceil,\quad s_1=h-h_0,\quad m_0=M-h_0 .
```

Z (3) mamy $`\Delta\ge h_0+2`$.

## Etap 76. Górna granica

### 5. Ruchomy wielomian i normy

*Strona 6 w PDF*

Od teraz $`\rho=A^{-\tau}`$, $`\epsilon=\rho/100,\ c=\epsilon U,\ T=20A/\epsilon`$. Mamy $`s_1=2E_A/\ell+O(1)=o(E_A)`$. Dla $`m_0-2s_1-2\le m\le m_0`$ zachodzi

```math
 mp(A_m)/A_m\ge mp(A)/A>h_0.
```

W (3) zapas po przemnożeniu przez $`\nu`$ wynosi $`E_A/(2\ell)`$, zaś strata przez zmianę poziomu wynosi $`O((s_1+1)p(A)/A)`$. Przyjmijmy jak w etapie 75 §13 nieujemne znaki na trójkącie $`{\cal D}_{s_1+1}`$ i przedziale $`0\le t\le T`$.

Z równań siodła $`a=A+O(A^\tau)`$, $`L=2A+O(A^{\tau-1})`$ i $`w_t/w=1+O(A^{\tau-1})`$. W §13 etapu 75 wciąż $`D_i\ge c_0/A`$ w znanym zakresie. Zachowujemy monotoniczność norm po $`t`$. Piszemy

```math
 G_1(v)=N+v(1+\log2)-v^2,\quad
 \Lambda=-\nu-h_0\log2+G_1(v)U .
```

Dla $`i\ge n-s_1-2`$ i $`2i\le m+h_0`$ mamy

```math
 \log P_i(m;t)\le\log P_i(m;0)=\Lambda+o(E_A).
```

Istotnie w sumie z §2 przy $`a=A_m`$ połówkę przekraczamy o $`h_0/2+O(s_1+1)`$. Mamy $`m/a=\nu-vU+O(U/A)`$ oraz $`m/a^2=U+O(U/A)`$. Zmiana skali daje

```math
 (m-2i)\log(w/w_m)=-v^2 U+O(U/A)
```

przez $`\log(w/w_m)=v/A+O(A^{-2})`$. Błąd sumowania wynosi $`O(s_1+1+U/A+\log M)=o(E_A)`$.

### 6. Zakres ważności oszacowań macierzy

*Strona 7 w PDF*

W §§14–17 etapu 75 wszystkie porównania zachowują koszt $`o(E_A)`$ w logarytmie. W istocie porównujemy współczynniki na tym samym poziomie i przy tym samym $`t`$, więc zmiana $`r_i`$ względem $`r_{i-1}`$ pozostaje $`O(A^{-2})`$ z (3) tamtej pracy. W §14 strata to $`O(s_1+1)`$, w §17 dodatkowo $`O(\log A)`$, bo $`w/c`$ występuje tylko raz. Otrzymujemy zatem (12) i (15) etapu 75 z $`\Lambda`$ z §5 i resztą $`o(E_A)`$.

Na drodze stopni z §18 etapu 75 używamy $`v_0=v_-(A)`$. Dla $`a=A_{2j}`$ mamy $`v_0\le v_-(a)`$, więc (3) daje dostęp do wszystkich potrzebnych znaków. Piszemy $`l_j=2\lfloor\nu_jv_0/2\rfloor`$, gdzie $`\nu_j=2j/a`$, oraz $`w_j=4\nu_j/a`$. Dla $`D=\nu-\nu_j=O(U)`$ mamy $`a=A+O(1/A)`$. W kroku o współczynniku $`e`$ i potędze $`l=l_j+O(1)`$ z (12) etapu 73 dostajemy

```math
 \begin{aligned}
 \log |e|&\le-\nu_j+l\log(w/2)+G_1(v)U+o(E_A),\\
 S_J&=2\nu_j^2[1+(g-2v)/A]+O(\nu^2/A^2).
 \end{aligned} \tag{4}
```

W pierwszej linii stosujemy §5 z lokalnym $`w_j\le w`$ oraz $`v_0=v+O(1/A)`$. Przy zmianie poziomu używamy normy na końcu kroku. Druga linia dotyczy sumy obu śladów. Sumujemy (3) etapu 75 do połowy przy własnym poziomie, a dalej mamy $`O(m/A)`$ składników przekątnej rzędu $`O(1/A)`$. Dostajemy (5) tamtej pracy z czynnikiem $`w_m m/4=\nu_j^2(1-2v/A+O(A^{-2}))`$. Zmiana stopnia o jeden kosztuje $`O(\nu)`$. Przy $`j=n`$ i $`h_0\le l\le h-1`$ współczynniki z §15 etapu 75 spełniają te same osłony, bo $`(l-h_0)\log2=o(E_A)`$.

### 7. Wyznaczniki i przesunięcie okna

*Strona 8 w PDF*

Stosujemy ilościową wersję §§19–20 etapu 75 z $`\rho=A^{-\tau}`$. Dla jasności podajemy potrzebne skale. Na prostej $`\Re p=c`$ oraz okręgu $`\Re p=c-|p|^2/\nu`$ przy $`|p|\le C U/\rho`$ mamy $`\Re p\ge c/2`$, bo $`3\tau<1`$. Dla lokalnej skali $`w'\gg c`$ argument $`z=p/w'`$ spełnia $`\Re z\gg\rho,\ |z|\ll \rho^{-2}`$. Zapas średniej półsferycznej rzędu co najmniej $`\rho^5`$ przewyższa błąd $`O(1/(A\rho))`$. Dla mniejszych $`w'`$ wystarcza pierwszy ślad. Przy $`|p|\ge C U/\rho`$ używamy drugiego śladu i $`C`$ dostatecznie dużego. W szczególności na pionie $`|\chi(-1/p)|\ge1`$. Na małej części okręgu wyraz Gaussa daje spadek w logarytmie rzędu co najmniej $`\nu A^{1-3\tau}`$.

Przy $`b=\pi/8,\ \sigma=2\sqrt2,\ k=h-1`$ modyfikujemy okno z etapu 73 §§14–15

```math
 \begin{gathered}
 \xi_0=\sigma\nu[1+(g/2-v)/A],\quad y'=b\xi_0/\nu,\\
 \xi=\xi_0+PU,\quad 3\rho/2\le P\le2\rho,\quad R_*=A^2\nu,\\
 {\cal F}_y(x)=\sqrt{y^2+x^2}-1-x\operatorname{arsinh}(x/y).
 \end{gathered}
```

Wtedy dla $`x=k/\nu`$

```math
 \log(k!/Z_b)=k\log b+\nu[{\cal F}_{y'}(x)-(y'-1)]+o(E_A),
```

gdyż $`k^2/R_*=O(U/A)`$. Na całej górnej półpłaszczyźnie $`\log|\Omega|\le(2d+o(1))\nu<\nu`$, bo $`\log(R_*/k)=2\ell+O(\log\ell)`$. Nierówność (16) etapu 73 pozostaje bez zmian przy nowym $`\xi_0`$.

### 8. Wspólny wykładnik dla obu przybliżeń

*Strona 9 w PDF*

Dla $`l\in\{h_0,h\}`$ definiujemy

```math
 \begin{aligned}
 {\cal B}(l)={}&-\nu-l\log2+l\log w+
 l\log(2b/\xi_0)+G_1(v)U\\
 &+\nu[{\cal F}_{y'}(l/\nu)-(y'-1)]+b\xi_0 .
 \end{aligned}
```

To połączenie normy, okna i przesunięcia o $`b`$. Ponieważ $`w=4\nu/A`$ i $`4b^2/y'=y_0^2/(2y')`$, mamy

```math
 {\cal B}(l)=\nu[{\cal F}_{y'}(l/\nu)-(l/\nu)\log(2Ay'/y_0^2)]
                         +G_1(v)U .
```

Zachodzi $`y\partial_y{\cal F}_y(x)=\sqrt{y^2+x^2}`$. Po uwzględnieniu wkładu $`-x`$ z pochodnej logarytmu i podstawieniu $`y=y_0,\ x=v`$ dostajemy dokładnie $`Y(v)`$. Z $`l/\nu=v+O(1/A)`$ i jednostajności drugiej pochodnej wynika

```math
 {\cal B}(l)=\nu{\cal R}_A(l/\nu)+G(v)U+O(U/A).
```

Przez definicję $`v`$ i pochodną $`{\cal R}'_A=-\ell+O(1)`$,

```math
 {\cal B}(h_0)=E_A+o(E_A),\qquad {\cal B}(h)=-E_A+o(E_A).
```

W §21 etapu 75 dla reszty $`D`$ po przesunięciu do $`y=b-1/\nu`$ otrzymujemy więc osłonę logarytmu transformaty z wagami

```math
 {\cal B}(h)+bPU-2cb^2+o(E_A)\le(-1+2b+o(1))E_A.
```

Różnica $`k-h=-1`$ kosztuje najwyżej $`O(\log\nu)`$, a $`h-h_0=o(E_A)`$ przy koszcie $`\log 2`$.

### 9. Oszacowanie na okręgu i sprzeczność

*Strona 10 w PDF*

W §22 etapu 75 przy $`\gamma=1+4c/\nu`$ i $`D=\nu-\nu_j=O(U)`$ otrzymujemy z (4)

```math
 \frac{S_J-\xi^2/(4\gamma)}{\nu}
 =-4D-\sqrt2\,PU+8c+o(E_A).
```

W istocie $`\xi_0^2/4=2\nu^2[1+(g-2v)/A+O(A^{-2})]`$. Koszt zmiany normy i potęgi względem $`j=n,\ l=h_0`$ wynosi najwyżej

```math
 D[1+v_0\log(A/2)]+O(\log A)\le 3D/2+o(E_A)
```

przez $`l\ge l_j-2`$. Iloraz $`|2c-p|^k/|p|^l`$ kosztuje poza $`\nu^{k-l}`$ co najwyżej $`O(kc/\nu)=o(E_A)`$ w logarytmie. Różnica $`k-h_0`$ mnoży tylko ograniczone współczynniki po wyłączeniu potęg $`\nu`$.

Na dużej części okręgu dostajemy po przesunięciu następującą osłonę wykładnika

```math
 \begin{aligned}
 {\cal B}(h_0)&-\tfrac52 D+(b-\sqrt2)PU+8c+o(E_A)\\
 &\le[1+\tfrac32(b-\sqrt2)+0{,}08+o(1)]E_A< -0{,}3 E_A.
 \end{aligned}
```

Na małej części okręgu strata $`O(\nu)`$, także od $`(8/\epsilon)^h`$, jest pochłonięta przez spadek z §7. Dla $`D/U\to\infty`$ wystarcza starszy spadek $`-D/2+O(U)`$ z §18 etapu 73. Rozdzielenie podciągów daje jednostajność. Koszt ogonów z §24 etapu 75 obejmuje teraz $`(8/\epsilon)^h=\exp[(\tau d+o(1))\nu]`$. Nadal wystarcza $`cT=20\nu`$.

W teście z etapu 73 §§20–21 szerokość pasma w skali $`\xi/\nu`$ wynosi $`\rho/(2A)`$. Środek nadal dąży do $`\sigma`$, a nowy parametr $`2c/\nu`$ spełnia $`2c\gg\log\nu`$. Norma sygnału to $`O((A/\rho)^{3/4})`$. Łączny błąd poza pasmem wynosi $`O((A/\rho)^{11/4}/\sqrt\nu)=o(\nu^{-1/3})`$. Otrzymujemy tę samą sprzeczność i stąd $`\Delta<h+3+s_1`$ jak w §24 etapu 75. Razem z §4 dowodzi to (1).

## Etap 76. Przeliczenie

### 10. Współczynniki w zmiennej fizycznej

*Strona 11 w PDF*

Niech $`\lambda=\log y_0,\ \beta=\log(4/\pi),\ L=L_r`$ i $`Z=z(L-\lambda)`$. W przeliczeniu z etapu 73 §22 uwzględniamy (1) i rozwinięcie z §1. Mamy $`2A=R-L+\beta+O(L/R)`$. Zatem

```math
 \begin{aligned}
 {\cal C}(L)={}&4L(L-\beta)[Z-z'(L-\lambda)]-4dL\\
 &+\frac{8L G(Z)}{L-\lambda+\operatorname{arsinh}(Z/y_0)}.
 \end{aligned}
```

Rzeczywiście część od zmiany skali po pomnożeniu przez $`R`$ w formule na $`D_r`$ ma błąd $`O(L^2/R)`$. W części od $`G`$ zastąpienie $`X(A)`$ przez $`L-\lambda`$ oraz $`R/(2A)`$ przez 1 kosztuje $`O(L/R)`$. Pozostaje błąd z (1) rzędu $`O(R^{-\tau})`$ w tak przemnożonej formule.

Szereg z etapu 72 lub twierdzenie o funkcji uwikłanej daje analityczność $`Z`$ względem $`1/L`$ przy zerze. Biegun pierwszej linii znika przez odjęcie $`4dL`$. Kładąc

```math
 J_*=d(\log 2-g/2-d)-H_*\log(2/y_0),
```

otrzymujemy $`{\cal C}(L)=C_{75}+C_{76}/L+O(L^{-2})`$, gdzie

```math
 C_{76}=4[d(\lambda^2+2\lambda-\beta(\lambda+1))-d^2/(2y_0)]
                   +8(H_*\log2+J_*).
```

Wystarczy podstawić $`z(X)=d/X-d^2/(2y_0 X^3)+O(X^{-5})`$, $`G(0)=H_*`$ oraz $`G'(0)=\log2-g/2-d`$.

**Kontrole.** Skrypt check76audit.py weryfikuje tożsamości w §§2–4 i 8 oraz bada równania modelowe w arytmetyce przedziałowej przy $`A=10^j,\ j=5,10,20,40,80`$. Testy nie wyznaczają minimalnej liczby całkowań przy tych parametrach.
