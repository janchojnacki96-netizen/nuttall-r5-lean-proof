# Stały wyraz trzeciej grupy poprawek

[Wersja ze składem matematycznym (PDF)](Sra_etap78.pdf) · [Źródło (TeX)](Sra_etap78.tex) · [Kod i instrukcja](README.md)

**Etap 78**  ·  15 grudnia 2026  ·  Suplement do etapów 75–77

Dla minimum z §1 etapu 75 oznaczmy $`\Delta=2r-m(r)`$, $`R=\log r,\ L=\log R,\ D_r=\Delta RL/r`$. Odejmiemy wszystkie wyrazy rozstrzygnięte w etapie 77. W oznaczeniach jego §§1 i 8–9 definiujemy

```math
 \begin{aligned}
 E_r={}&R^2\left[D_r-4Lz(L-\lambda)
                  -\frac{4dL+{\cal C}(L)}R\right]\\
       &-4dL^2-C_{77}L,\qquad
 I_r=\frac{A\ell}U(\Delta-\nu v_A).
 \end{aligned}
```

Obie reszty są ograniczone przy przesłankach etapu 77.

**Wynik warunkowy.** Przy tych samych założeniach

```math
 \boxed{\lim_{r\to\infty} I_r=H_2,\qquad
 \lim_{r\to\infty} E_r=C_0+16H_2 .}
```

Stałe z §§1 i 8 mają wartości

```math
 H_2=0{,}06781947052632\ldots,\qquad
 C_0+16H_2=1{,}63998959864539\ldots .
```

Dolne ograniczenie otrzymujemy w §8. W §§10–22 dobieramy nową wagę w transformacie Fouriera i uzyskujemy takie samo ograniczenie z góry.

**Metoda.** Wyprowadzamy trzecią poprawkę do logarytmu normy z równania Tody. Uwzględniamy trzeci ślad w obróconej całce gamma oraz ruch minimum na drodze zmiany końca. Posługujemy się wcześniejszymi założeniami analitycznymi z etapu 75 §1. Projekt wymaga niezależnego audytu i nie jest sformalizowany w Lean. Nie zakładamy RH.

## Etap 78. Skala

### 1. Próg w lokalnej zmiennej

*Strona 2 w PDF*

Z etapu 77 §1 przypominamy

```math
 \begin{gathered}
 M=2(r-1)=\pi A e^{2A},\quad \nu=M/A,\quad U=\nu/A,\quad \ell=\log A,\\
 y_0=\pi/\sqrt8,\quad d=y_0-1,\quad N=(1-3\log2)/2,\quad g=1/2+\log2,\\
 X(a)=\log(2a/y_0),\qquad Y(v)=\sqrt{y_0^2+v^2}-v,\\
 {\cal R}_a(v)=\sqrt{y_0^2+v^2}-1-v[X(a)+\operatorname{arsinh}(v/y_0)],\\
 G(v)=N+v(1+\log2)-v^2+(g/2-v)Y(v).
 \end{gathered}
```

Niech $`v_a`$ będzie małym dodatnim zerem $`\Psi_a=a{\cal R}_a+G`$. Ze stałych $`N_3,g_2`$ z §§3–4 tworzymy

```math
 H_2=N_3+y_0(g_2/2-g^2/8)+y_0^2/6-y_0^3/24 .
```

Dla poziomu $`m`$ i argumentu $`s\ge0`$ kładziemy $`m=\pi a e^{L_s},\ 16s=L_s^2-2L_s a,\ \alpha=a/L_s`$. Wybieramy małe ustalone $`\eta>0`$. Dla dużego $`a`$ określamy $`p`$ przez

```math
 a{\cal R}_a(p)+N+p\log2+gY(p)/2=-(H_2-\eta)/a . \tag{1}
```

Pochodna lewej strony w $`p`$ to $`-a(\log a+O(1))`$ na $`[0,1/4]`$. Istnieje tam dokładnie jedno rozwiązanie i $`p\log a\to d`$. Stosujemy zatrzymanie konturu z §3 etapu 75 do $`q=\lfloor m(1+p/a)/2\rfloor`$. Wystarcza tam $`{\cal R}_a(p)=O(1/a)`$.

## Etap 78. Równanie Tody

### 2. Trzeci rząd w zmiennej naturalnej

*Strona 3 w PDF*

Zachowujemy $`h=i/m,\ x=\log(1-W/a)`$ oraz oznaczenia $`b_h,F,T,V_1,Y_{74},Z_{74}`$ z §3 etapu 74. Indeks 74 wyróżnia tamte funkcje $`Y,Z`$ zmiennej $`h`$. W skali $`w_s=8m/(L_s a)`$ z §4 etapu 75 dla $`\epsilon=1/a`$ mamy w rozwiązaniu pomocniczym

```math
 \begin{aligned}
 \log(B_i/h)={}&\log(1-h)-2x+\epsilon e^{-x}F\\
 &+\epsilon^2(e^{-2x}T+\alpha e^{-x}V_1)\\
 &+\epsilon^3\sum_{j=1}^3\alpha^{3-j}e^{-jx}Q_j(h,x)+O(\epsilon^4).
 \end{aligned} \tag{2}
```

Tutaj $`Q_j`$ oznaczają współczynniki rozwinięcia. Dla $`b=e^{-x}`$ zapisujemy zmienną siodła jako $`Q=x+\epsilon q_1+\epsilon^2 q_2+O(\epsilon^3)`$. Z $`V=(1-\alpha\epsilon Q)e^Q=e^x-\epsilon Q+\alpha\epsilon^2Q^2/2`$ mamy

```math
 q_1=(\alpha-b)x,\quad
 q_2=(\alpha-b)q_1+(\alpha b-b^2+\alpha^2)x^2/2 .
```

Składnik rzędu trzeciego w $`\log(b\,\partial_x V/V^2)`$ daje dane

```math
 \begin{aligned}
 Q_1(0,x)&=-x^2+3x-1,\\
 Q_2(0,x)&=-x^3+13x^2/2-8x+1,\\
 Q_3(0,x)&=2x^3/3-4x^2+4x-1/3 .
 \end{aligned}
```

W równaniu z etapu 74 §3 porównujemy współczynniki przy $`\epsilon^3`$. Dla $`{\cal P}_j=\partial_x^2-(2j+1)\partial_x+j(j+1)`$ otrzymujemy

```math
 \partial_h^2[h(1-h)(Q_j+M_j)]+{\cal P}_j Q_j=0,
 \quad(M_1,M_2,M_3)=(0,FV_1,FT+F^3/6).
```

### 3. Zbieżność i norma

*Strona 4 w PDF*

Niech $`Q_{j,k},M_{j,k}`$ oznaczają współczynniki przy $`h^k`$. Równanie z §2 wyznacza wielomiany stopnia co najwyżej trzy przez

```math
 Q_{j,k+1}=Q_{j,k}-\frac{{\cal P}_jQ_{j,k}}{(k+1)(k+2)}+M_{j,k}-M_{j,k+1}.
```

W normie sumy modułów współczynników w $`x`$ mamy $`\|{\cal P}_j\|\le39`$. Dla $`\delta=3/4`$ zachodzi $`\sum_k\delta^k\|M_{j,k}\|\le600`$, bo analogiczne sumy dla $`F,T,V_1`$ z etapu 74 §3 są odpowiednio co najwyżej $`9,45,45`$. Iteracja daje

```math
 \delta^k\|Q_{j,k}\|\le(20+1200)e^{39}<2\cdot10^{20}.
```

Na $`0\le h\le0{,}6`$ szeregi i potrzebne pochodne są jednostajnie zbieżne na każdym ograniczonym dysku w $`x`$.

Po dwóch całkowaniach w $`h`$ błąd w rekurencji całkowej wynosi $`O(a^{-4})`$, jednostajnie w $`0\le\alpha\le1/2`$. Jak w etapie 74 §4 koszt sumowania to $`O(1/m)`$. Poprawka nie zmienia osłony odwrotności na blokach. Oszacowanie Cauchy’ego i ta sama kontrakcja przenoszą błąd na rozwiązanie pomocnicze wraz z pochodną w zerze. Do miejsca zatrzymania zmiany w zerze są wykładniczo małe.

Niech $`N_\alpha=-\log2+\alpha(1-\log2)`$ oraz

```math
 N_3(\alpha)=\int_0^{1/2}\sum_{j=1}^3\alpha^{3-j}Q_j(h,0)\,dh,\qquad N_3=N_3(1/2).
```

Z (2) i etapu 76 §2 otrzymujemy

```math
 \log P_q=-\frac m a-\frac{mp}a\log2+(N_\alpha+p\log2)\frac m{a^2}
                   +[N_3(\alpha)+o(1)]\frac m{a^3}.
```

Błąd od dodatkowych czynników za połową to $`O(mp/a^3+1)`$, gdyż ich logarytmy wynoszą $`-2\log2+2\log2/a+O(a^{-2})`$.

## Etap 78. Ślady

### 4. Trzy potęgi macierzy

*Strona 5 w PDF*

Dla $`0\le i,j\le q,\ D=i+j\ge m/2,\ \rho=(2q-D)/m`$ piszemy $`T_k=\operatorname{tr}M_i^k+\operatorname{tr}M_j^k`$ dla macierzy z §5 etapu 75. Wtedy

```math
 \begin{aligned}
 T_1&=\tfrac m2[1+g/a+g_2(\alpha)/a^2]+O(m\rho)+o(m/a^2),\\
 T_2&=m/(3a)+O(m\rho)+o(m/a),\\
 T_3&=-m/8+O(m\rho)+o(m).
 \end{aligned}
```

Istotnie $`D_0=1+O(1/m)`$, a $`D_i-D_{i-1}=m^{-1}\partial_x\log B_i`$ w zerze. Sumując (2) najpierw dla przekątnej, potem w śladzie, mamy

```math
 g_2(\alpha)=4\int_0^{1/2}(\tfrac12-h)
 [b_h-3-2Y_{74}+\alpha(3-b_h-Z_{74})]\,dh .
```

Całkując przez części, otrzymujemy

```math
 \int_0^{1/2}(\tfrac12-h)Z_{74}\,dh
 =-\operatorname{Li}_2(1/2)/4+\int_0^{1/2}(3h-2)\log(1-h)\,dh .
```

Z $`\operatorname{Li}_2(1/2)=\pi^2/12-(\log2)^2/2`$ wynika

```math
 g_2=g_2(1/2)=-7/8+(\log2)/4+3(\log2)^2/4+\pi^2/24 .
```

Dla $`D_*=1-2h,\ B_*=h(1-h),\ \Gamma=2h-D_*\log(1-h)`$ używamy

```math
 \begin{aligned}
 \int_0^{1/2}[2D_*\Gamma-2B_*(b_h-1)]\,dh&=1/6,\\
 \int_0^{1/2}[D_*^3-6B_*D_*]\,dh&=-1/16 .
 \end{aligned}
```

Wydłużenie od połowy do $`q`$ w pierwszym śladzie kosztuje $`O(mp/a^2+1)`$, bo tam $`D_i=O(1/a)`$. W pozostałych dwóch kosztuje $`O(mp/a+1)`$.

## Etap 78. Całka gamma

### 5. Znikanie wyrazów sześciennych

*Strona 6 w PDF*

W §§6–8 etapu 75 przyjmujemy $`d'=D+e,\ e=0,1,\ |x|=\theta=y/a,\ a^{-2}\le y\le 2y_0`$. Dla $`D\ge m/2`$ w punkcie $`u=d'`$ obróconej całki logarytm dodatkowego czynnika wynosi

```math
 (d'+1)x/2-d'(e^{x/2}-1)
 -\sum_{k=1}^3\frac{T_k}k\left(\frac{2m\sinh(x/2)}{d'}\right)^k+O(m/a^4).
```

Po podstawieniu §4 składniki przy $`mx^3`$ dają $`-1/48-1/48+1/24=0`$. Wahania względem $`u=d'`$ kosztują $`O(1+m\rho^2/a^2+m/a^4)`$ w logarytmie osłony. W istocie zachowujemy pochodną z §7 etapu 75 z błędem $`O(a^{-2})`$, bo na $`d'/2\le u\le2d'`$ szereg od drugiej potęgi ma pochodną tego rzędu przez ograniczoną normę macierzy. Ogony mają tę samą osłonę co w §8.

W czynniku Cauchy’ego używamy

```math
 \log((e^x-1)/x)=x/2+x^2/24+O(x^4).
```

Składnik $`-mpx/(2a)`$ kasuje poprawkę z $`m/d'`$ w pierwszym śladzie. Pozostałe iloczyny z $`p`$ kosztują $`O(m\rho)+o(m/a^3)`$. Wzór Stirlinga dla $`v=d'/m`$ wnosi $`m(1-v+v\log v)=mp^2/(2a^2)+O(m\rho+1)+o(m/a^3)`$.

W (7) oraz (9) etapu 75 zastępujemy zatem $`B,N_\alpha,\varepsilon`$ przez

```math
 \begin{aligned}
 B(x)&=x+x^2/6+gx/(2a)+x^2/(6a)+g_2(\alpha)x/(2a^2),\\
 n_\alpha&=N_\alpha+p\log2-p^2/2+N_3(\alpha)/a,\quad
 \varepsilon=\eta/(8a).
 \end{aligned}
```

Wyraz $`m\rho\log\theta`$ pochłania $`O(m\rho)`$, a $`o(m/a^3)`$ mieści się w zapasie. Dla $`D<m/2`$ wystarcza §8 etapu 75.

## Etap 78. Geometria końca

### 6. Rozwinięcie w pobliżu kontaktu

*Strona 7 w PDF*

Drogę z (9) etapu 75 zmieniamy zgodnie z §5. Jak w §§9–10 tamtej pracy wystarczy sprawdzić $`H=1,\ 1/10\le y\le y_0`$ i ograniczone $`s`$. W istocie przy $`C_y=1+p\log(2a/y)`$ nadal mamy $`C_{y_0}=y_0-p^2/(2y_0)+O(p^4+1/a)`$. Zapas rzędu $`p^2`$ dominuje błąd $`O(1/a)`$ także w pochodnej po $`\Re H`$.

Przyjmijmy

```math
 \begin{aligned}
 J(y)&=(y^2+y_0^2)/(2y)-C_y,\quad t_y=y-C_y,\\
 n&=N+p\log2-p^2/2,\qquad
 F_1(y)=n+gy/2+t_y^2/2,\\
 F_2(y)&=N_3-\eta/4+y^2/6+g_2 y/2-y^3/24\\
       &\quad+t_y(n+y^2/6+gy/2)+t_y^3/6 .
 \end{aligned}
```

Dla $`P=\pi/2,\ x=y/a,\ W=a(1-e^x)`$ oraz

```math
 u=y\exp[-C_y/a+(n_\alpha-2\varepsilon)/a^2+B(x)],
 \qquad {\cal Q}=16s+2L_s(W+u)
```

dostajemy

```math
 \frac{{\cal Q}+P^2}{4y}
 =\frac{4s}y+J(y)+\frac{F_1(y)}a+\frac{F_2(y)}{a^2}
       +O(s/a^2)+O(a^{-3}) . \tag{3}
```

Rzeczywiście $`2L_s/a=4+O(s/a^2)`$ i $`\alpha=1/2+O(s/a^2)`$. Pierwsza zmiana mnoży ograniczone $`a(W+u)`$. Druga wpływa na $`n_\alpha,g_2(\alpha)`$ przez funkcje wielomianowe. Wyraz $`4s/y`$ pochłania oba błędy zależne od $`s`$, nawet przy $`s\to0`$.

### 7. Ruch minimum i ścisłe znaki

*Strona 8 w PDF*

Minimum $`J`$ leży w $`y_*=Y(p)`$, w odległości $`\sim p`$ od prawego końca. Mamy $`J''\ge c>0,\ J''(y_*)\to1/y_0`$, a potrzebne pochodne $`F_1,F_2`$ są ograniczone. Minimum $`J+F_1/a+F_2/a^2`$ pozostaje wewnętrzne, gdyż $`p\gg 1/a`$ i $`ap\to\infty`$. Jego położenie to $`y_*-F_1'(y_*)/[aJ''(y_*)]+O(a^{-2})`$. Wartość minimum wynosi

```math
 J(y_*)+\frac{F_1(y_*)}a+
 \frac1{a^2}\left[F_2(y_*)-\frac{F_1'(y_*)^2}{2J''(y_*)}\right]+O(a^{-3}).
```

Ponieważ $`J(y_*)={\cal R}_a(p)=O(1/a)`$ i $`t_{y_*}=-p+{\cal R}_a(p)`$, otrzymujemy

```math
 F_1(y_*)=N+p\log2+gY(p)/2+o(a^{-1}),
 \qquad F_1'(y_*)\to g/2 .
```

Nawias zmierza do $`H_2-\eta/4`$. Stąd przez (1) minimum wynosi $`(3\eta/4+o(1))/a^2`$. Z (3) i §10 etapu 75 wynika

```math
 |\Im\sqrt{\cal Q}|\le P-\kappa/a^2
```

na całej drodze z pewnym $`\kappa>0`$. W połączeniu konturów nadal wystarcza zapas $`p\log2/a+O(a^{-2})`$, a osłona theta kosztuje najwyżej potęgę $`a`$.

W bazie z §§11–12 etapu 75 obie formy zmieniają się o $`O(\exp(-c_\eta m/a^3))`$. Różniczkowanie (1) daje $`ap'(a)\sim-d/\log^2 a`$. Ponieważ $`a\le A_m`$ dla $`\pi A_m e^{2A_m}=m`$, mamy ścisłe znaki na półosi do $`1+\lfloor m[1+p(A_m)/A_m]/2\rfloor`$.

## Etap 78. Przeliczenie

### 8. Od lokalnego siodła do asymptotyki

*Strona 9 w PDF*

Niech $`v=v_a+(H_2-2\eta)/(a^2\log a)`$. Podstawmy $`p'=v/(1-v/a)`$ do lewej strony (1). Zmiana składnika $`a{\cal R}_a`$ względem punktu $`v`$ wynosi

```math
 -v^2[X(a)+\operatorname{arsinh}(v/y_0)]+O((v^3\log a+v^4)/a).
```

Przez $`v[X(a)+\operatorname{arsinh}(v/y_0)]=Y(v)+v-1-{\cal R}_a(v)`$ oraz $`{\cal R}_a(v)=O(1/a)`$ cała lewa strona daje

```math
 \Psi_a(v)+o(1/a)=-(H_2-2\eta+o(1))/a .
```

Stąd $`(1-v/a)p(a)>v`$. Biorąc $`a=A,\ m=M-\lfloor\nu v\rfloor`$, otrzymujemy $`m p(A_m)/A_m\ge m p(A)/A>\nu v`$. Przez §7 mamy $`m(r)\le m`$. Przejście z $`\eta`$ do zera daje dolną granicę dla $`I_r`$.

Do przeliczenia używamy etapu 77 §§8–9 z $`H_*=N+gy_0/2,\ \lambda=\log y_0,\ \beta=\log(4/\pi),\ c=1+\log2-g/2-y_0`$. Przy $`X=L-\lambda`$ pełne funkcje spełniają

```math
 \begin{aligned}
 z(X)&=d/L+d\lambda/L^2+z_3/L^3+O(L^{-4}),\\
 H(X)&=H_*/L+(H_*\lambda+cd)/L^2+O(L^{-3}),
 \qquad z_3=d\lambda^2-d^2/(2y_0).
 \end{aligned}
```

Podstawiamy do §9 etapu 77 dla modelu $`\Delta=\nu v_A`$. Reszta w rozwinięciu $`v_A`$ z etapu 76 §1 kosztuje $`O(1/L)`$ w $`E_r`$. Przywrócenie $`\Delta`$ daje $`E_r=C_0+16I_r+o(1)`$, bo $`R^3LU/(rA\ell)\to16`$ i $`I_r=O(1)`$. Tu

```math
 \begin{aligned}
 C_0=4[&z_3+2d\lambda(1-\beta)+d\beta(\beta-2)\\
        &+4(H_*\lambda+cd)+(2-4\beta)H_*].
 \end{aligned}
```

## Etap 78. Stała normy

### 9. Dokładna wartość trzeciej poprawki normy

*Strona 10 w PDF*

Można obliczyć $`N_3`$ bez obcinania szeregu. Niech $`u=1-h,\ l=\log u,\ D=\operatorname{Li}_2(h),\ t=x-l`$. Wielomiany z §§2–3 mają postać

```math
 \begin{aligned}
 Q_1={}&V_1,\\
 Q_2={}&-x^3+(3l+8-3/(2u))x^2\\
 &+[2D-2l^2+(-16+2/u+1/h)l-14+6/u+1/u^2]x\\
 &+(1/u-4-2l)D+(6-1/h)l^2+(14-2/u)l+4-3/u,\\
 Q_3={}&2t^3/3+(1/u-5)t^2+(10-5/u-1/u^2)t\\
 &-17/3+5/u+1/(3u^3).
 \end{aligned}
```

W zerze wystarczą $`l/h\to-1,\ D\to0`$, co daje dane z §2. Wstawiając te wielomiany do równań z §2, otrzymujemy trzy zera przy użyciu $`d/du=\partial_u+u^{-1}\partial_l+(l/h)\partial_D`$. Czynniki $`1/h`$ mają usuwalne osobliwości w iloczynach z $`l`$, więc z jednoznaczności rekurencji §3 są to szukane rozwiązania.

Funkcje pierwotne dla $`Q_j(1-u,0)`$ w zmiennej $`u`$ wynoszą

```math
 \begin{aligned}
 A_1={}&(2u-1)D-2u(l-1),\\
 A_2={}&[(1-2u)l+2h]D+(4u-1)l^2+(4u-3)l,\\
 A_3={}&-5u/3+(1-2u)l^3/3+(5/2-3u)l^2\\
 &+(-4u+5-1/u)l-1/u-1/(6u^2).
 \end{aligned}
```

Daje to dla $`J_j=A_j(1)-A_j(1/2),\ b_2=\log2`$

```math
 \begin{aligned}
 J_1&=1-b_2,\quad J_2=-b_2-b_2^2/2-\pi^2/12,\quad J_3=2/3+b_2-b_2^2,\\
 N_3&=J_1/4+J_2/2+J_3=11/12+b_2/4-5b_2^2/4-\pi^2/24 .
 \end{aligned}
```

Skrypt exact78.py weryfikuje układ równań, dane w zerze, funkcje pierwotne i końcową sumę symbolicznie.

## Etap 78. Poziomy

### 10. Ustawienie górnego ograniczenia

*Strona 11 w PDF*

Ustalmy dowolne małe $`\delta>0`$. W §§1–8 bierzemy $`\eta=\delta/2`$. Odtąd $`n=r-1,\ V=U/A,\ v=v_A,\ w=4U`$. Definiujemy

```math
 \begin{aligned}
 v_-(a)&=v_a+(H_2-\delta)/(a^2\log a),\qquad v_0=v_-(A),\\
 h_0&=2\lfloor\nu v_0/2\rfloor,\quad
 h=\lceil\nu v+(H_2+\delta)V/\ell\rceil,\quad k=h-1,\\
 s_1&=h-h_0=2\delta V/\ell+O(1),\qquad m_0=M-h_0.
 \end{aligned}
```

Z §8 i pochodnej w (1) mamy

```math
 (1-v_-(a)/a)p(a)-v_-(a)\sim \delta/(2a^2\log a).
```

Przez monotoniczność $`p(a)/a`$ dostajemy $`mp(A_m)/A_m>h_0`$ na $`m_0-2s_1-2\le m\le m_0`$, gdyż strata $`O((1+s_1)p(A)/A)`$ jest $`o(V/\ell)`$. W szczególności $`\Delta\ge h_0+2`$. Funkcja $`v_-`$ ostatecznie maleje przez §4 etapu 76 i pochodną dodanej poprawki. Daje to też potrzebne znaki na drodze statycznej z §18 etapu 75 po zastosowaniu powyższego zapasu przy $`a=A_{2j}`$.

Niech $`K`$ będzie dostatecznie dużą stałą zależną od $`\delta`$. Ustalamy $`c=KV,\ T=20\nu/c`$. Dla sprzeczności na podciągu zakładamy nieujemne znaki w trójkącie $`{\cal D}_{s_1+1}`$ na $`[0,T]`$ jak w §13 etapu 75. Paragraf 3 etapu 77 daje $`a\ge A/2`$ na pobliskich poziomach. Stosujemy konstrukcję ruchomego wielomianu z §§13–18 etapu 75. Zmiany norm i osłony reszty poza normami początkowymi kosztują $`O(s_1+\log A)=o(V)`$ w logarytmie.

### 11. Normy w skali trzeciej poprawki

*Strona 12 w PDF*

Piszemy $`G_1(v)=N+v(1+\log2)-v^2`$. W miejsce $`\Lambda`$ w (11), (12) i (15) etapu 75 bierzemy

```math
 \Lambda=-\nu-h_0\log2+G_1(v)U+N_3 V
```

z błędem $`o(V)`$. Sprawdzamy to dla górnego oszacowania w znanym zakresie $`2i\le m+h_0,\ i\ge n-s_1-2`$. Monotoniczność w argumencie jądra sprowadza nas do zera. W §3 zastępujemy $`p`$ przez $`p_i=(2i-m)A_m/m`$ w sumie za połową. Mamy

```math
 \begin{aligned}
 m&=M-\nu v+O(V/\ell+1),\quad A_m=A+O(v/A),\\
 p_i&=v+o(1/A),\quad m/A_m=\nu-vU+o(V),\\
 m/A_m^2&=U+o(V),\quad m/A_m^3=V+o(V).
 \end{aligned}
```

Zmiana skali z $`w_m=4m/A_m^2`$ na $`w`$ dodaje $`(m-2i)\log(w/w_m)=-v^2U+o(V)`$, bo $`\log(w/w_m)=v/A+O(A^{-2})`$ i $`v\to0`$. To daje powyższą osłonę z §10.

Dla $`D_j=\nu-\nu_j=O(V)`$ na drodze statycznej z §18 etapu 75 działają te same obliczenia z lokalnymi $`A_{2j},\nu_j,v_0`$. Istotnie $`A_{2j}-A=O(A^{-2})`$, a $`v_0-v=O(1/(A^2\ell))`$. Współczynnik składnika z potęgą $`l`$ spełnia

```math
 \log|e|\le-\nu_j+l\log(w/2)+G_1(v)U+N_3V+o(V).
```

Użyliśmy lokalnej skali nie większej od $`w`$. Dla dodanych składników przy $`j=n`$ koszt $`(l-h_0)\log2`$ jest $`o(V)`$. Dla dalszych stopni zachowujemy osłony z §7 etapu 77.

## Etap 78. Ślady

### 12. Trzy ślady na okręgu i prostej

*Strona 13 w PDF*

Niech $`S_i`$ oznacza sumę śladów $`i`$-tych potęg dwóch naturalnych macierzy w mianowniku składnika z §§17–18 etapu 75. Przy $`D_j=O(V)`$ w części statycznej mamy

```math
 \begin{aligned}
 S_1&=2\nu^2[1+(g-2v)/A+g_2/A^2]-4\nu D_j+o(\nu V),\\
 S_2&=(16/3+o(1))\nu^2 V,\qquad
 S_3=(-8+o(1))\nu^3 V .
 \end{aligned}
```

Stosujemy §4 przy właściwym poziomie $`m`$ i skali $`w_m`$. Skrócenie do potrzebnych indeksów w pierwszym śladzie kosztuje $`o(m/A^2)`$ przed pomnożeniem przez skalę, bo za połową mamy tylko $`O(mv/A)`$ pozycji rzędu $`O(1/A)`$. Pozostałe dwa ślady dopuszczają koszt $`O(mv/A+1)`$ w skali bezwymiarowej. Dla każdej macierzy $`mw_m/4=\nu_j^2(1-2v/A+o(A^{-2}))`$ przez §11, także po zmianie stopnia o jeden. Iloczyn $`vg/A^2`$ jest $`o(A^{-2})`$. W pozostałych potęgach przywracamy odpowiednio $`w_m^2,w_m^3`$.

Na pionie obie macierze są takie same i zależą od $`s\in[0,T]`$. Mamy

```math
 S_1\ge(2-o(1))\nu^2,\quad S_2\ge(16/3-o(1))\nu^2 V,\quad
 |S_3|=O(\nu^3 V).
```

Istotnie $`a\le A_{m_0}\le A`$, a $`a\log(m_0/(\pi a))`$ rośnie z $`a`$ w tym zakresie. Zatem $`w_s\ge w_{m_0}`$ i $`w_s=O(w)`$. Z §4 drugi ślad pojedynczej macierzy wynosi $`m_0 w_s^2[1/(6a)+o(1/A)]`$, jednostajnie w $`\alpha`$. Ten wyraz ma dodatni znak.

## Etap 78. Okno częstotliwości

### 13. Wielomian zmieniający wagę

*Strona 14 w PDF*

Niech $`b=\pi/8,\ \sigma=2\sqrt2,\ t_0=b/\sqrt2`$. Odtąd $`\eta=\delta/100`$ oznacza nowy parametr. Przyjmijmy

```math
 \begin{aligned}
 a_*&=8/3+4K,\quad d_3=8/3,\quad B=2(a_*-\eta)/(3d_3),\\
 \mu&=2(a_*-\eta)B^2,\quad m'=\lfloor\mu V\rfloor,\quad C_B=\sqrt2 B,\\
 \xi_*&=\sigma\nu[1+(g/2-v)/A+(g_2/2-g^2/8)/A^2],\\
 \xi_0&=\xi_*+\mu V/C_B,\quad
 \xi=\xi_0+PV,\quad 3\delta/2\le P\le2\delta.
 \end{aligned}
```

Mamy $`m'=o(k)`$ przy ustalonym $`K`$. Dla $`x\ge0`$ definiujemy

```math
 \begin{aligned}
 Y&=x+x^2/(2\xi_0),\qquad \tau=A^{-3},\\
 {\cal P}(Y)&=(1+C_B^{-1}\partial_Y)^{m'}Y^k,\quad
 W(x)=e^{-\tau Y}{\cal P}(Y)Y'(x),\\
 Z_\beta&=\int_0^\infty W(x)e^{-\beta x}\,dx,\qquad
 \Omega(u)=Z_b^{-1}\int_0^\infty W(x)e^{\mathrm{i} xu}\,dx.
 \end{aligned}
```

Waga jest dodatnia dla $`x>0`$, a $`\Omega`$ całkowita. Zachodzi

```math
 {\cal P}(Y)=Y^k\prod_{i=1}^{m'}(1+r_i/(C_B Y)),\qquad
 r_i=k+O(\sqrt{km'}).
```

Istotnie w zmiennej $`C_BY`$ po wyłączeniu $`Y^{k-m'}C_B^{-m'}`$ zostaje wyznacznik $`C_BY I+J`$. Dla $`a'=k-m'`$ przekątna $`J`$ to $`a'+1+2j,\ 0\le j<m'`$, a po obu stronach $`\sqrt{j(a'+j)}`$ na styku $`j-1,j`$. Rozwinięcie po ostatnim wierszu daje dla rozmiaru $`l`$ współczynnik przy potędze $`i`$ równy $`\binom li(a'+l)!/(a'+i)!`$. Dla $`l=m'`$ to rozwinięcie operatora powyżej. Osłona $`r_i`$ wynika z sum w wierszach $`J-kI`$.

### 14. Koszt normalizacji i rozrzut

*Strona 15 w PDF*

Dla $`y'=b\xi_0/\nu`$ i funkcji $`{\cal F}_{y'}`$ z §7 etapu 76 mamy

```math
 \begin{aligned}
 \log(k!/Z_b)\le{}&k\log b+\nu[{\cal F}_{y'}(k/\nu)-(y'-1)]\\
              &-\mu V\log(1+t_0/B)+o(V).
 \end{aligned}
```

Wystarcza dolna osłona $`Z_b`$ na przedziale $`Y_*\le Y\le Y_*+1`$ z §14 etapu 73 przy nowym $`\xi_0`$. Mamy $`Y_*/k\to1/b`$, stąd każdy czynnik iloczynu z §13 dąży jednostajnie do $`1+b/C_B`$. Koszt $`\tau Y`$ to $`o(V)`$, a wzór Stirlinga i maksimum fazy dają pierwszą linię z błędem $`O(\log\nu)`$. Całkując wyrazy wielomianu, dostajemy $`Z_0=k!\tau^{-k-1}(1+\tau/C_B)^{m'}`$. Zatem w górnej półpłaszczyźnie

```math
 |\Omega|\le Z_0/Z_b\le\exp[(3d+o(1))\nu]<e^\nu .
```

Dla gęstości $`W(x)e^{-\beta x}/Z_\beta,\ b-1/\nu\le\beta\le b`$ oznaczmy $`H_\beta=x(\beta-W'/W)`$. Wtedy $`H_\beta(0)=-(k-m')`$ i $`H_\beta'\ge b/2`$ dla dużych $`A`$. Istotnie $`\tau xY'`$ ma dodatnią pochodną, a $`(xY'/Y)'\le1/(2\xi_0)`$. Dla $`s=r_i/C_B`$ mamy

```math
 (xY'/(Y+s))'\le1/(2\xi_0)+O_K(1/k),
```

bo $`xY'/Y\le2`$, a $`sY'/(Y+s)^2=O_K(1/k)`$ z $`s\asymp_K k,\ Y'\le1+Y/\xi_0`$. Wkład od $`xY''/Y'`$ kosztuje $`O(1/\xi_0)`$. Całkowanie przez części z §20 etapu 73 daje średnią i wariancję $`O(k)`$ oraz $`Z_{b-1/\nu}/Z_b=e^{O(k/\nu)}`$.

### 15. Obrót w całce okna

*Strona 16 w PDF*

Dla $`\Re q>0,\ \xi\ge\xi_0,\ r'=\nu/q`$ zachodzi

```math
 \begin{aligned}
 &\left|\int_0^\infty\frac{W(x)}{Z_b}e^{-(\xi+x)^2/(4q)}\,dx\right|\\
 &\quad\le\frac{k!}{Z_b}\left(\frac{2|q|}{\xi_0}\right)^k
 e^{-\xi^2\Re(1/q)/4}
 \exp[\mu V\log|1+r'/B|+o(V)]
 \end{aligned}
```

jednostajnie na obu konturach z etapu 75. Piszemy $`\omega=\tau+\xi_0/(2q)`$. Po wyłączeniu Gaussa i zmianie na $`Y`$ obracamy promień do $`Y=u/\omega,\ u>0`$. Pozostaje $`e^{-u}`$, wielomian i czynnik $`e^{-(\xi-\xi_0)x(Y)/(2q)}`$ o module najwyżej 1. Dla $`\Im q\ge0`$ na całym sektorze

```math
 0\le\arg x(Y)\le\arg Y\le\arg q<\pi/2
```

przez $`x(Y)=2Y/(1+\sqrt{1+2Y/\xi_0})`$. Dla dolnej połowy stosujemy sprzężenie. Zanik na łuku wynika z $`\Re(\omega Y)>0`$ z zapasem dla ustalonego $`q`$.

Z §13 i $`\Re\omega>0`$ każdy czynnik po obrocie ma osłonę

```math
 |1+r_i\omega/(uC_B)|
 \le(1+o(1))\max(1,k/u)|1+\omega/C_B|.
```

Całka z $`e^{-u}u^k\max(1,k/u)^{m'}`$ jest najwyżej $`k!+k^{m'}(k-m')!=k!\exp[o(V)]`$. Ponadto $`|\omega|^{-k}\le(2|q|/\xi_0)^k`$, a ostatnie $`|\omega|^{-1}\le A^3`$. Ponieważ $`\omega/C_B=\tau/C_B+(1+O_K(1/A))r'/B`$ i $`\Re r'>0`$, błąd względny po dodaniu jedynki to $`O_K(1/A)`$. Zaokrąglenie $`m'`$ kosztuje $`O_K(\log A)`$, bo $`|r'|\le\nu/c`$. To kończy oszacowanie.

## Etap 78. Wykładniki

### 16. Część wspólna obu oszacowań

*Strona 17 w PDF*

Piszemy $`t_0=b/\sqrt2=y_0/4,\ a=a_*=8/3+4K,\ d_3=8/3`$, a także

```math
 F(r)=a r^2-d_3 r^3,\quad
 L_1=\mu/B+\sqrt2 P,\qquad
 \xi_*=\xi_0-(\mu/B)V/\sqrt2 .
```

Od tej chwili $`r=\nu/q`$ oznacza zmienną zespoloną, $`q=2c-p`$. Jak w etapie 76 §8 przyjmujemy $`y'=b\xi_0/\nu`$. W obu wykładnikach po przesunięciu do $`y=b-1/\nu`$ występuje dla $`l=h_0,h`$ część

```math
 \begin{aligned}
 {\cal B}(l)={}&-\nu-l\log2+l\log(2bw/\xi_0)+G_1(v)U\\
 &+N_3 V+\nu[{\cal F}_{y'}(l/\nu)-(y'-1)]+b\xi_0.
 \end{aligned}
```

Różnica $`k-l=O(V/\ell+1)`$ przy ograniczonych współczynnikach oraz strata $`O(\log \nu)`$ z $`h-k=1`$ są $`o(V)`$.

Rozwijamy po $`y'`$ jak w §8 etapu 76. Pierwszą poprawkę daje $`G(v)U`$ łącznie z normą. W niej zastąpienie $`l/\nu`$ przez $`v=v_A`$ kosztuje $`o(V)`$. Druga pochodna po $`y'`$ funkcji

```math
 {\cal F}_{y'}(x)-x\log(2Ay'/y_0^2)
```

dąży do zera przy $`x\to0,\ y'\to y_0`$. Wyrazy drugiego rzędu z samej zmiany środka wnoszą więc

```math
 [y_0(g_2/2-g^2/8)+t_0\mu/B]V+o(V).
```

Ponieważ $`A{\cal R}_A(v)+G(v)=0`$, zaś $`{\cal R}'_A(v)=-\ell+O(1)`$, dostajemy

```math
 {\cal B}(l)/V=\pm\delta-d_3(t_0^2-t_0^3)+t_0\mu/B+o(1),
```

gdzie plus dotyczy $`h_0`$, minus $`h`$.

### 17. Część zależna od wyznaczników

*Strona 18 w PDF*

Korzystamy z rozkładu $`\Phi=E+D`$ etapu 75 §§13–18 przy znakach na trójkącie. Jak tam dla reszty $`D`$ bierzemy pion $`\Re p=c`$, a dla składników $`E`$ okrąg $`\Re p=c-|p|^2/\nu`$. Bieguny leżą po właściwej stronie przez §6 etapu 77. Niech $`J_1,J_2`$ będą macierzami z mianownika. Dla $`D`$ to dwie kopie tej samej macierzy w chwili $`s\in[0,T]`$. Piszemy

```math
 S_j=\operatorname{tr}(J_1^j)+\operatorname{tr}(J_2^j),\quad z=-\nu/p,
 \quad r=\frac{z}{1+2Kz/A^2}.
```

W tym paragrafie $`|r|`$ jest ograniczone ustaloną stałą. Mamy

```math
 \Re z=\lambda-K|z|^2/A^2,\qquad
 r=z-2K z^2/A^2+O_K(A^{-4}),
```

gdzie $`\lambda=0`$ na pionie, $`\lambda=1`$ na okręgu. Stałe reszt mogą zależeć od ustalonej granicy modułu. Dla ograniczonego $`r`$ także $`z`$ jest ograniczone.

W logarytmie połączenia wykładnika Gaussa i odwrotności dwóch wyznaczników mamy

```math
 {\cal J}=
 \Re\left[\frac{S_1 z-\xi^2 r/4}{\nu}
          +\frac{S_2 z^2}{2\nu^2}+\frac{S_3 z^3}{3\nu^3}\right]+o(V).
```

Istotnie wspólna norma macierzy w odpowiednich bazach wynosi $`O(U)`$, więc koszt od czwartego wyrazu to $`O(n/A^4)=o(V)`$. Powyższy wzór wykorzystuje trzy zespolone potęgi przed oszacowaniem modułu.

### 18. Pion i okrąg przy ograniczonym module

*Strona 19 w PDF*

Na okręgu niech $`D_j=\nu-\nu_j`$ oznacza odległość od końca drogi. Dla $`D_j=O(V)`$ mamy

```math
 S_1=\xi_*^2/4-4\nu D_j+o(\nu V),
 \qquad
 \xi^2/4=\xi_*^2/4+L_1\nu V+o(\nu V).
```

Wstawiając ślady do §17 i korzystając z
$`S_1(z-r)/\nu=4K V r^2+o(V)`$, dostajemy

```math
 {\cal J}=-4D_j+V\Re[F(r)-L_1 r]+o(V).
```

Na pionie nie zastępujemy ruchomego śladu jego wartością w zerze. Wystarczą $`S_1\ge(2-o(1))\nu^2`$ i $`S_2\ge(16/3-o(1))\nu^2 V`$. W istocie dokładnie

```math
 \Re z=-K|z|^2/A^2,\quad \Re r=K|z|^2/A^2,\quad |z|=|r|.
```

Stąd pierwszy składnik z §17 jest najwyżej $`-4K V |r|^2+o(V)`$, drugi najwyżej $`-d_3 V |r|^2+o(V)`$, a trzeci to $`o(V)`$, bo $`S_3=O(\nu^3 V)`$ jest rzeczywisty i $`\Re z^3=o(1)`$. Zatem na pionie

```math
 {\cal J}\le V\Re[F(r)-L_1 r]+o(V).
```

Przy zmianie stopnia w części $`E`$ względem końca drogi koszt poza $`{\cal J}`$ jest co najwyżej

```math
 D_j(1+v_0\log(A/2))+o(V)\le3D_j/2+o(V)
```

jak w etapie 73 §18. Używamy $`l_j=\nu_jv_0+O(1)`$, a przy $`j=n`$ i poprawkach z ruchomego wielomianu $`l\ge h_0`$. Po wyłączeniu $`\nu^{k-l}`$ strata od $`|q|^k/|p|^l`$ jest co najwyżej $`O(kc/\nu)=o(V)`$, bo $`|p|\le\nu+c`$, $`k\ge l`$ i $`|q/p|^2=1+4c/\nu`$.

## Etap 78. Kasowanie poprawki

### 19. Jedna funkcja dla dwóch prostych

*Strona 20 w PDF*

Definiujemy dla $`\Re r\ge0`$

```math
 \Psi(r)=F(r)-(\mu/B)r+\mu\log(1+r/B)
```

z gałęzią rzeczywistą na dodatniej półosi. Łączymy §§16–18 z osłoną okna i zmianą wysokości. Oprócz $`{\cal B}`$ i $`{\cal J}`$ występują

```math
 (bP-4Kt_0^2)V
  +\mu V\log\left|\frac{1+r/B}{1+t_0/B}\right|+o(V).
```

Pierwszy nawias zawiera koszt przesunięcia $`y\xi-b\xi_0-2cy^2`$ w jednostkach $`V`$. Po podzieleniu przez $`V`$ i odrzuceniu niedodatniej części od $`D_j`$ otrzymujemy wspólną osłonę

```math
 \pm\delta+\Re\Psi(r)-\Psi(t_0)
       +\sqrt2 P(t_0-\Re r)+o(1).
```

Plus dotyczy okręgu. Na ograniczonym zbiorze można tu zastąpić $`\Re r`$ przez $`\lambda`$, również w argumencie $`\Psi`$, z błędem $`o(1)`$.

Dla $`0\le x\le1`$ mamy $`\Psi(x)=\eta x^2+O(1/K)`$, bo

```math
 \mu/(2B^2)=a-\eta,\qquad \mu/(3B^3)=d_3 .
```

Ponadto dla rzeczywistego $`v'`$

```math
 \Re\Psi(x+\mathrm{i} v')-\Psi(x)
 \le\left[-a+3d_3x+\frac{\mu}{2(B+x)^2}\right](v')^2.
```

To wynika z $`\log(1+u)\le u`$ przy $`u\ge0`$. Nawias jest równy $`-\eta+O(1/K)`$ na całym odcinku. Po wyborze dużego $`K`$ jest ujemny, a $`|\Psi(x)|\le2\eta`$. Zatem oba wykładniki są co najwyżej $`-\delta V/10`$ dla dużych $`A`$, gdyż

```math
 -\delta+2b\delta+4\eta<-\delta/10,\qquad
 \delta+\tfrac32(b-\sqrt2)\delta+4\eta<-\delta/10 .
```

## Etap 78. Osłony jednostajne

### 20. Duże moduły i pozostałe stopnie

*Strona 21 w PDF*

Na całym pionie i okręgu wykorzystujemy od teraz dokładny logarytm $`{\cal J}`$ z §17, bez obcięcia szeregu. Przyjmujemy próg $`M_1`$ z §§4–6 etapu 77 przed wyborem $`K`$. Gdy $`|p|\ge M_1\max(w'_1,w'_2)`$, z (16) etapu 75 i dowodu §4 etapu 77 wynika

```math
 {\cal J}\le
 \lambda\,\frac{S_1-\xi^2/(4\gamma)}{\nu}
           -\frac{c\xi^2}{4|q|^2},\qquad \gamma=1+4\lambda c/\nu .
```

Istotnie po oszacowaniu odwróconych wyznaczników odrzucamy wyłącznie niedodatnią resztę $`-c S_1/(2|p|^2)`$. Zachowujemy część Gaussa równą co najwyżej $`-K V|r|^2`$. Na pionie pierwszy wyraz znika.

Na okręgu dla $`D_j\le L_0 U`$ korzystamy z §7 etapu 77. Pierwszy wyraz to $`-4D_j+O_{K,L_0}(V)`$, a wzrost kosztu norm i potęg względem końca drogi to najwyżej $`3D_j/2+O_{L_0}(V)`$. Dla $`D_j>L_0 U`$ wystarcza $`-D_j/2+O_K(U)`$ z §§18–19 etapu 73 przy dostatecznie dużym $`L_0`$. Całkowity dodatkowy koszt nowego czynnika w oknie po normalizacji jest co najwyżej $`C_K V[1+\log(1+|r|)]`$. Zatem dla dostatecznie dużego stałego progu modułu dominuje $`-K V|r|^2`$. Na pozostałym zwartym zbiorze dla $`D_j/V\to\infty`$ wystarcza spadek ze stopniem. Pozostaje dokładnie zakres §§17–19.

## Etap 78. Transformata

### 21. Osłona na całym paśmie

*Strona 22 w PDF*

Dla $`|p|\le M_1\max(w'_1,w'_2)`$ korzystamy z dolnej osłony 1 na oba wyznaczniki z §§5–6 etapu 77. Gdy para jest sąsiednia, stosujemy tam próg $`2M_1`$. Na obu konturach nadal mamy

```math
 {\cal J}\le-\frac{c\xi^2}{4|q|^2}\le-c_1 K\nu
```

z $`c_1>0`$ niezależnym od dużego $`K`$, gdyż $`|q|=O(U)`$. Mnożnik wielomianowy w oknie kosztuje $`O_K(V\log A)=o(\nu)`$, bo $`|r|\le\nu/c`$. Pozostałe czynniki mają logarytm ograniczony z góry przez $`C\nu`$ niezależnie od dużego $`K`$, jak w etapie 77. Wystarczy zwiększyć $`K`$.

**Złożenie.** Na pionie po wyłączeniu wykładnika pozostaje całka z $`|p|^{-3/2}`$ przez $`k=h-1`$. Na okręgu długość, pozostałe potęgi i liczba składników kosztują w logarytmie $`O(\log \nu)=o(V)`$. Ustalony składnik początkowy przesuwamy na wysokość 2 jak w etapie 73 §19, bo nowa dodatnia waga nadal daje $`|\Omega|\le1`$ od wysokości $`b`$. Ogony poza $`|u|\le\sqrt T`$ traktujemy jak w §24 etapu 75. Na osi $`(8U/c)^h\le e^{(d+o(1))\nu}`$, a $`|\Omega|\le e^\nu`$. Wystarcza $`cT=20\nu`$.

W konsekwencji dla $`f(u)=e^{-2cu^2}\Omega(u)\Phi(u)`$, $`G_0(x)=e^{-2cy^2} f(x+\mathrm{i} y)`$ mamy jednostajnie

```math
 |\widehat G_0(\xi)|=e^{y\xi-2cy^2}|\widehat f(\xi)|
    \le e^{-\delta V/20},\qquad
 3\delta/2\le(\xi-\xi_0)/V\le 2\delta.
```

## Etap 78. Sprzeczność

### 22. Sygnał theta i oba krańce przedziału

*Strona 23 w PDF*

Niech $`N_*=\sqrt\nu,\ w_*=N_*^{-2/3}`$. Stosujemy test z etapu 73 §§20–21. Środek w skali $`\xi/\nu`$ oraz połowa szerokości pasma wynoszą

```math
 \alpha_*=(\xi_0+7\delta V/4)/\nu,\qquad
 \delta/(4A^2).
```

Przy $`\eta_*=2c/\nu=2K/A^2`$ punkt stacjonarny pierwszego składnika wybieramy jako

```math
 s_*=\sqrt{\frac{\pi/4}{4(\alpha_*-2\eta_* b+\mu_y/\nu)}} ,
```

gdzie $`\mu_y`$ to dokładna średnia częstotliwości w oknie po przemnożeniu przez $`e^{-yx}`$ i unormowaniu. Wariancja $`O(k)`$ daje na ustalonym zwartym odcinku

```math
 \Omega(s/N_*+\mathrm{i} y)=e^{\mathrm{i}\mu_y s/N_*}(1+O(1/\ell)).
```

Zachowanie średniej w fazie pozwala użyć tak wąskiego pasma. Błąd w amplitudzie kosztuje $`O(w_*/\ell)`$ w iloczynie z testem.

Tak jak w §8 etapu 77 norma przeskalowanego sygnału wynosi $`O_K(A^{3/2})`$, a wyciek poza pasmo w iloczynie z testem jest $`O_{K,\delta}(A^{11/2}/N_*)=o(w_*)`$. Pierwszy składnik daje moduł co najmniej stałą razy $`w_*`$, zaś pozostałe w sumie $`O(1/N_*)`$ z etapu 70 §18. Zatem jak w §21 etapu 73

```math
 \nu^{-4}\int_{\xi_0+3\delta V/2}^{\xi_0+2\delta V}
              |\widehat G_0(\xi)|^2\,d\xi\ge c_2 w_* ,
```

co przeczy §21. Naruszenie znaków w trójkącie daje jak w §24 etapu 75 $`h_0+2\le\Delta<h+3+(h-h_0)`$. Po odjęciu $`\nu v_A`$ i pomnożeniu przez $`\ell/V`$ dolna i górna granica to $`H_2-\delta`$ i $`H_2+3\delta`$. Dowolność $`\delta>0`$ daje granicę $`I_r`$. Wzór z §8 daje granicę $`E_r`$.
