# Pełna trzecia grupa współczynników

[Wersja ze składem matematycznym (PDF)](Sra_etap79.pdf) · [Źródło (TeX)](Sra_etap79.tex) · [Kod i instrukcja](README.md)

**Etap 79**  ·  15 grudnia 2026  ·  Suplement do etapu 78

W oznaczeniach etapów 77–78 przyjmujemy $`R=\log r,\ L=\log R,\ X=L-\log y_0,\ \Delta=2r-m(r),\ D_r=\Delta RL/r`$ oraz $`y_0=\pi/\sqrt8,\ d=y_0-1`$.

**Wynik warunkowy.** Przy przesłankach etapu 78 dla całkowitych $`r\to\infty`$ mamy

```math
 \boxed{
 \begin{aligned}
 D_r={}&4Lz(X)+\frac{4dL+{\cal C}(L)}R\\
       &+\frac{4dL^2+C_{77}L+{\cal D}(L)}{R^2}
            +O(R^{-2-1/10}).
 \end{aligned}}
```

Funkcja $`{\cal D}`$ z §15 jest jawna i analityczna w odwrotności argumentu w pobliżu zera. Jej wyraz stały wynosi $`C_0+16H_2`$ jak w etapie 78. Dokładniej

```math
 {\cal D}(L)=1{,}63998959864539\ldots
   -\frac{1{,}11661102615901\ldots}{L}+O(L^{-2}).
```

**Metoda.** Zachowujemy zależność trzech śladów i normy od przesunięcia rzędu. W części dolnej trzeba przeliczyć równanie siodła przy rzeczywistym poziomie $`m`$. W części górnej ten sam wynik pochodzi z trzech zmian w oknie. Uwzględniamy ruch punktu stacjonarnego normalizacji, dokładny iloraz modułów na okręgu i dodatkowe przesunięcie środka częstotliwości. Pozwala to zwiększać stałą określającą wysokość pionu wraz z rzędem.

Dowód wykorzystuje wyniki analityczne etapów 75–78 i wymaga niezależnego audytu.

## Etap 79. Skala

### 1. Równanie dla całej grupy

*Strona 2 w PDF*

W oznaczeniach etapu 78 §1 kładziemy $`S=S(v)=\sqrt{y_0^2+v^2},\ y=Y(v)=S-v,\ t_v=y/4`$. Niech

```math
 \begin{aligned}
 B_0&=Y_{74}(1/2)+Z_{74}(1/2)/2\\
    &=-3-\log2+(\log2)^2/2+\pi^2/12,\\
 f&=g/2-v,\qquad f_2=g_2/2+3v/2-vg-f^2/2,\\
 G_{12}(v)&=N_3+v(B_0/2-N-1/2)+2v^2-2v^3/3,\\
 G_2(v)&=G_{12}(v)+yf_2+\frac{vy f^2}{2S}
              +(8/3-4v)t_v^2-8t_v^3/3 .
 \end{aligned}
```

W szczególności $`G_2(0)=H_2`$ z etapu 78. Definiujemy $`u_a`$ jako małe dodatnie zero

```math
 \Theta_a(v)=a{\cal R}_a(v)+G(v)+G_2(v)/a.
```

Mamy $`u_a\sim d/\log a`$, a zero jest jedno na $`[0,1/4]`$ dla dużych $`a`$, przez $`\Theta_a'(v)=-a(\log a+O(1))`$. Piszmy

```math
 \delta_a=a^{-1/10},\quad\delta=\delta_A,\quad V=\nu/A^2,\quad v=u_A .
```

Udowodnimy

```math
 \boxed{\Delta=\nu v+O(\delta V/\ell).} \tag{1}
```

Na poziomie $`m`$, przy $`m=\pi a e^{L_s},\ 16s=L_s^2-2L_s a,\ \alpha=a/L_s`$, będziemy stosować $`p\sim d/\log a,\ {\cal R}_a(p)=O(1/a)`$. Dokładny wybór podamy w §3. W §2 piszemy $`q=\lfloor m(1+p/a)/2\rfloor`$.

## Etap 79. Dolna strona

### 2. Normy, ślady i całka gamma

*Strona 3 w PDF*

W §3 etapu 78 zachowujemy w $`\log P_q`$ przy $`m/a^3`$ cały współczynnik

```math
 N_3(\alpha)+B(\alpha) p/2+p^2-p^3/6,
 \qquad B(\alpha)=Y_{74}(1/2)+\alpha Z_{74}(1/2) .
```

Tu $`B(1/2)=B_0`$ z §1, gdzie indeks 0 oznacza $`s=0`$. Istotnie przy $`h=1/2+u`$ mamy $`\log(h(1-h))=-2\log2-4u^2+O(u^4)`$ oraz $`b_h-1=2\log2+8u+O(u^2)`$. Całkujemy do $`p/(2a)`$. Błąd w logarytmie wynosi $`O(m/a^4+\log m)`$ przez (2) etapu 78.

W §4 tamtej pracy z przedłużenia do $`q`$ dostajemy

```math
 \begin{aligned}
 2T_1/m&=1+g/a+(g_2(\alpha)+2p-p^2)/a^2+O(\rho+a^{-3}),\\
 T_2/m&=(1/3-p/2)/a+O(\rho+a^{-2}),\\
 T_3/m&=-1/8+O(\rho+a^{-1}).
 \end{aligned}
```

Na dodatkowym odcinku przekątna wynosi $`1/a-2u+O(a^{-2})`$, a przekątna kwadratu $`-1/2+O(a^{-1})`$ poza pozycją brzegową.

W §5 etapu 78 podstawiamy te trzy ślady i $`d'/m=1+p/a+O(\rho+1/m)`$. Wzór Stirlinga wnosi jeszcze $`-mp^3/(6a^3)`$. Wystarcza zmienić tamte $`B(x),n_\alpha`$ o

```math
 -px^2/(12a)+p(1-g/2)x/a^2,\qquad
 (B(\alpha) p/2+p^2)/a
```

odpowiednio. Reszta to $`O(m\rho+m/a^4+\log m)`$ wraz z kosztem wahań. Po pochłonięciu $`O(m\rho)`$ możemy użyć $`\varepsilon=\delta_a/(16a)`$.

### 3. Minimum na drodze zmiany końca

*Strona 4 w PDF*

W §6 etapu 78 wprowadzamy przy $`y\in[1/10,y_0]`$ do $`F_2`$ w miejsce $`-\eta/4`$ wyrażenie

```math
 -\delta_a/8+B_0p/2+p^2-py^2/12+p(1-g/2)y.
```

Wkład $`\alpha-1/2`$ nadal pochłania $`4s/y`$. Niech $`y=Y(p),\ S=y+p,\ L_0(p)=N+p\log2+gy/2`$. W punkcie minimum $`J`$ mamy

```math
 \begin{aligned}
 J&={\cal R}_a(p),\quad J''=S/y^2,\qquad
 F_1=L_0(p)-p{\cal R}_a(p)+O(a^{-2}),\\
 F_1'&=g/2-pS/y+O(a^{-1}).
 \end{aligned}
```

Definiujemy

```math
 \begin{aligned}
 T(p)={}&N_3+B_0p/2+p^2+(1/6-p/4)y^2\\
        &+(g_2/2+p-pg/2)y-y^3/24+p^3/3
            -\frac{(gy/2-pS)^2}{2S}.
 \end{aligned}
```

Wybieramy małe dodatnie rozwiązanie

```math
 a{\cal R}_a(p)+L_0(p)+T(p)/a=\eta_a/a,\qquad \eta_a=\delta_a/2. \tag{2}
```

Ma ono żądane własności przez tę samą ocenę pochodnej co w §1. W minimum z §7 etapu 78 używamy $`-p{\cal R}_a(p)=pL_0(p)/a+O(a^{-2})`$. Ponieważ $`y-C_y=-p+{\cal R}_a(p)`$, dostajemy

```math
 F_2+pL_0(p)-F_1'^2/(2J'')=T(p)-\delta_a/8+O(a^{-1}).
```

Minimum wynosi więc $`3\delta_a/(8a^2)+O(a^{-3})`$. Zapas w pasie rzędu $`\delta_a/a^2`$ nadal kosztuje najwyżej potęgę $`a`$ w szeregu theta. Otrzymujemy te same ścisłe znaki i błędy macierzy $`O(\exp(-c_1\delta_a m/a^3))`$ jak w §7 etapu 78.

### 4. Przejście z poziomu na rząd

*Strona 5 w PDF*

Niech $`v'=u_A-\delta/(A^2\ell)`$. Dla ciągłego poziomu $`m'=M-\nu v'`$ i $`a=A_{m'}`$ połowie rzędu $`M/2`$ odpowiada

```math
 \begin{aligned}
 a&=A-v'/(2A)+O(A^{-2}),\\
 p'&=av'/(A-v')=v'+v'^2/A+(v'^3-v'^2/2)/A^2+O(A^{-3}).
 \end{aligned}
```

Przy ocenie lewej strony (2) piszemy chwilowo $`x=v',\ S=S(x)`$, $`B=X(A)+\operatorname{arsinh}(x/y_0)`$. Mamy

```math
 \begin{aligned}
 a{\cal R}_a(p')={}&A{\cal R}_A(x)-x^2 B\\
 &+\frac{(x^2/2-x^3)B-x^4/(2S)+x^2/2}A+O(\ell/A^2).
 \end{aligned}
```

Korzystając z $`xB=S-1-{\cal R}_A(x)`$ oraz $`A{\cal R}_A(x)=-G(x)+O(1/A)`$, dostajemy w sumie z $`L_0(p')+T(p')/a`$ wyrażenie $`\Theta_A(x)+O(\ell/A^2)`$. Wykorzystana tu tożsamość

```math
 G_2(x)=T(x)-xL_0(x)+x(S-1)/2+x^2/2-x^4/(2S)+x^2L_0'(x)
```

wynika przez podstawienie §1.

Wartość lewej strony (2) przy $`p'`$ jest więc $`(1+o(1))\delta/A`$. Z pochodnej mamy $`p(a)-p'\ge\delta/(3A^2\ell)`$. Stąd $`m'p(a)/a\ge\nu v'+\delta V/(4\ell)`$. Ten zapas zachowuje dodatni stały ułamek przy zmianie $`m'`$ o $`O(\delta V/\ell+1)`$, gdyż pochodna $`m p(A_m)/A_m`$ jest $`O(1/(A\ell))`$ z (2). Ponadto $`p(a)/a`$ i $`u_a-\delta_a/(a^2\log a)`$ są ostatecznie malejące przez różniczkowanie.

## Etap 79. Górna strona

### 5. Dane przy końcu drogi

*Strona 6 w PDF*

Wybieramy $`v_0=u_A-\delta/(A^2\ell)`$ oraz

```math
 h_0=2\lfloor\nu v_0/2\rfloor,\quad h=\lceil\nu u_A+\delta V/\ell\rceil,\quad
 s_1=h-h_0,\quad m_0=M-h_0 .
```

Z §§3–4 mamy $`\Delta\ge h_0+2`$ oraz znaki dla $`2i\le m+h_0`$ na $`m_0-2s_1-2\le m\le m_0`$. Otrzymujemy też znaki na drodze stopni etapu 76 §6, bo $`v_0\le u_a-\delta_a/(a^2\log a)`$ dla $`a=A_{2j}\le A`$ od ustalonego dużego indeksu wzwyż. Do przejścia na wyższe poziomy używamy przy $`a=A_m`$

```math
 \frac{d}{dm}\frac{mp(A_m)}{A_m}
 =\frac{p(a)}a\left[1+\frac{p'(a)/p(a)-1/a}{2+1/a}\right]>0,
```

bo $`p'(a)/p(a)=O(1/(a\log a))`$ przez (2).

Przy $`s=0,\ m=M-\nu v+O(s_1+1)`$, w §5 etapu 76 mamy teraz

```math
 \Lambda=-\nu-h_0\log2+G_1(v)U+G_{12}(v)V
```

z błędem $`O(s_1+1+V/A+\log M)=o(\delta V)`$. Istotnie w §2 podstawiamy

```math
 \frac m{A_m}=\nu\left(1-\frac vA+\frac v{2A^2}\right)+O(V/A+s_1+1),
 \quad\frac{w_m}w=1-\frac vA+\frac v{A^2}+O(A^{-3}).
```

Składnik $`(m-2i)\log(w/w_m)`$ wnosi $`-v^2U+(v^2-v^3/2)V`$ z tym samym błędem. W składniku $`p\log2`$ używamy $`p=A_m(2i-m)/m`$ dla badanego indeksu $`i`$. Na drodze statycznej $`D_j=\nu-\nu_j\le L_1U`$ z ustalonym $`L_1`$ możemy stosować tę samą poprawkę z błędem $`O(D_j/A)+o(\delta V)`$, bo $`A_{2j}-A=O(D_j/\nu)`$. Pomijamy niedodatni składnik od $`w_j\le w`$.

### 6. Ślady statyczne i ruchome

*Strona 7 w PDF*

Niech $`K=A^{1/9},\ c=KV,\ T_*=20\nu/c`$. Wybór zapewnia $`K^8/A=1/K=o(\delta)`$, co wykorzystamy w §§11–12. W zakresie $`D_j\le L_1 U`$ dla dwóch macierzy na drodze statycznej z §12 etapu 78 mamy

```math
 \begin{aligned}
 S_1&=\xi_*^2/4-4\nu D_j+O_{L_1}(\nu D_j/A+\nu V/A),\\
 S_2/(2\nu^2 V)&=8/3-4v+O_{L_1}(1/A),\\
 S_3/(3\nu^3 V)&=-8/3+O_{L_1}(1/A),\\
 \xi_*&=2\sqrt2\,\nu(1+f/A+f_2/A^2).
 \end{aligned}
```

W pierwszej linii mnożymy $`2T_1/m`$ z §2 przez $`2\nu_j^2 (m/(2j))(w_m/w_j)`$. Przy $`j=n`$ mamy

```math
 (m/(2n))(w_m/w)=1-2v/A+(v+v^2)/A^2+O(A^{-3}).
```

Zmiana $`p-v=O(1/A)`$ dotyczy tylko składnika drugiego rzędu. Pozostałe linie wynikają z §2 przez mnożenie przez $`w_m^2,w_m^3`$.

Na pionie w chwili $`0\le s\le T_*`$ mamy $`A/2\le a\le A_m`$ i $`w_s\ge w_m`$, bo $`a L_s=a\log(m/(\pi a))`$ rośnie z $`a`$. Dla $`p=a(M-m)/m`$ stąd

```math
 \begin{aligned}
 S_1&\ge2\nu^2[1-O(1/A)],\\
 S_2/(2\nu^2V)&\ge 8/3-4v-O(1/A),\quad
 S_3=O(\nu^3V).
 \end{aligned}
```

Istotnie $`T_2/m=1/(3a)-(M-m)/(2m)+O(A^{-2})`$. Stałe są jednostajne przy rosnącym $`K`$. Porównania norm i znaków z etapów 76–78 nadal kosztują $`O(s_1+\log M)=o(\delta V)`$.

## Etap 79. Okno

### 7. Kalibracja i normalizacja

*Strona 8 w PDF*

Przyjmijmy dla sprzeczności na podciągu rzędów nieujemność znaków na trójkącie z §13 etapu 75 do chwili $`T_*`$. Stosujemy rozkład $`\Phi=E+D`$ z §§13–18 tamtej pracy na $`|u|\le\sqrt{T_*}`$, z osłonami §§5–6 powyżej. Niech

```math
 \begin{aligned}
 b&=\pi/8,\quad t_0=b/\sqrt2=y_0/4,\quad w=4U,\quad k=h-1,\quad \eta=\delta/100,\\
 a_*&=4K+8/3-4v,\quad d_3=8/3,\quad B=2(a_*-\eta)/(3d_3),\\
 \mu&=2(a_*-\eta)B^2,\quad H=\mu/B+2Kv,\quad m'=\lfloor\mu V\rfloor,\\
 \xi_0&=\xi_*+HV/\sqrt2,\quad \xi=\xi_0+PV,\qquad 3\delta/2\le P\le2\delta.
 \end{aligned}
```

Bierzemy $`Y(x),{\cal P},W,Z_\beta,\Omega`$ z §13 etapu 78, z tłumieniem $`e^{-A^{-3}Y}`$ i $`C_B=\sqrt2 B`$. Mamy $`B\asymp K,\ \mu\asymp K^3,\ m'/k=O(K^3\ell/A^2)`$.

Niech $`y'=b\xi_0/\nu`$. Na maksimum $`x_*`$ fazy $`k\log Y-bx`$, dla $`Y_*=Y(x_*)`$ zachodzi

```math
 \frac{k}{C_B Y_*}=\frac{t_0}{B(1+x_*/\xi_0)}
 =\frac{t_0}B\frac{\sqrt{y'^2+(k/\nu)^2}-k/\nu}{y'}
 =\frac{t_v}B+O(1/(AB)).
```

Zatem w §14 etapu 78 na odcinku $`[Y_*,Y_*+1]`$ iloczyn wnosi do logarytmu $`\mu V\log(1+t_v/B)+o(\delta V)`$. Błąd wynosi najwyżej

```math
 O(1+m'[1/A+\sqrt{m'/k}])=o(\delta V)
```

przez $`r_i=k+O(\sqrt{km'})`$. Tłumienie i wzór Stirlinga kosztują $`O(k/A^3+\log\nu)=o(\delta V)`$.

### 8. Obrót i średnia przy rosnącym stopniu

*Strona 9 w PDF*

Z §7 oraz definicji $`{\cal F}_{y'}`$ w §7 etapu 76 otrzymujemy

```math
 \begin{aligned}
 \log(k!/Z_b)\le{}&k\log b+\nu[{\cal F}_{y'}(k/\nu)-(y'-1)]\\
 &-\mu V\log(1+t_v/B)+o(\delta V).
 \end{aligned}
```

Jak w §14 etapu 78 mamy $`Z_0/Z_b\le e^{(3d+o(1))\nu}<e^\nu`$. Dla $`b-1/\nu\le\beta\le b`$ zachowujemy osłonę pochodnej $`H_\beta'\ge b/2`$ z tamtego paragrafu. Rzeczywiście teraz $`s=r_i/C_B\asymp k/K`$ i $`sY'/(Y+s)^2=O(K/k)`$ przez $`Y'\le1+Y/\xi_0`$. Cały koszt w pochodnej poza $`\beta`$ i dodatnim tłumieniem to $`O(k/\xi_0+m'K/k)=o(1)`$. Średnia i wariancja są więc $`O(k)`$, a $`Z_{b-1/\nu}/Z_b=e^{O(k/\nu)}`$.

Na konturach z §§21–22 etapu 75 kładziemy $`q=2c-p,\ r'=\nu/q,\ \omega=A^{-3}+\xi_0/(2q)`$. W osłonie §15 etapu 78 zachowujemy

```math
 \frac{k!}{Z_b}\left(\frac{2|q|}{\xi_0}\right)^k
 e^{-\xi^2\Re(1/q)/4}\exp[\mu V\log|1+r'/B|+o(\delta V)].
```

Po obrocie promienia zastąpienie $`r_i`$ przez $`k`$ i $`1+\omega/C_B`$ przez $`1+r'/B`$ kosztuje w logarytmie $`O(m'[\sqrt{m'/k}+1/A])`$ przez dodatnie części rzeczywiste. Czynnik $`\max(1,k/u)^{m'}`$, zaokrąglenie i $`|\omega|^{-1}`$ kosztują łącznie

```math
 O(1+m'^2/k+\log A)=O(1+VK^6\ell/A^2+\log A)=o(\delta V),
```

bo $`|r'|\le\nu/c`$.

## Etap 79. Wykładniki

### 9. Porównanie dwóch stopni

*Strona 10 w PDF*

Dla $`l_0=h_0`$ na okręgu i $`l_0=h`$ na pionie piszemy

```math
 \begin{aligned}
 {\cal B}(l_0)={}&\nu\left[{\cal F}_{y'}(l_0/\nu)
   -(l_0/\nu)\log(2Ay'/y_0^2)\right]\\
 &+G_1(v)U+G_{12}(v)V.
 \end{aligned}
```

Jak w §16 etapu 78 jest to połączenie normy, pierwszej linii osłony $`k!/Z_b`$, potęg oraz $`b\xi_0`$. Na pionie $`k=h-1`$ i zamiana $`h_0`$ na $`h`$ przy $`\log2`$ kosztują $`O(\log\nu+s_1)=o(\delta V)`$.

Na okręgu dla potęgi $`l\le k`$ z §18 etapu 75 mamy dokładnie

```math
 \begin{aligned}
 &(w/2)^l(2b/\xi_0)^k |q|^k/|p|^l\\
 &\qquad=(2/A)^l(2b\nu/\xi_0)^k(|p|/\nu)^{k-l}
            (1+4K/A^2)^{k/2}.
 \end{aligned}
```

Różnica $`k-h_0`$ mnoży tylko ograniczone $`\log(2b\nu/\xi_0)`$ i ograniczoną pochodną $`{\cal F}_{y'}`$. Koszt obu zmian to $`O(s_1)=o(\delta V)`$. Ostatni czynnik wnosi $`2Kv V+o(\delta V)`$, bo $`k/\nu=v+O(\delta/(A^2\ell))`$. Ponieważ $`|p|\le\nu+c`$ i $`k-l\le s_1+v_0 D_j+O(1)`$, poprzedni czynnik kosztuje najwyżej $`O(K(s_1+1+D_j)/A^2)`$.

Stąd dla $`D_j\le L_1U`$ poza wskazanym $`2Kv V`$ wzrost względem $`{\cal B}(h_0)`$ od zmiany norm i potęg jest najwyżej

```math
 D_j[1+v_0\log(A/2)+O(1/A)]+o(\delta V)\le 3D_j/2+o(\delta V)
```

przez §5 i $`l\ge\nu_jv_0-O(1)`$.

### 10. Wspólna poprawka i dwa kontury

*Strona 11 w PDF*

Niech $`F_0(z)=(8/3-4v)z^2-d_3z^3,\ F(z)=F_0(z)+4Kz^2`$. Rozwijamy §9 względem $`y'`$. Dla

```math
 Q(u,x)={\cal F}_u(x)-x\log(2Au/y_0^2)
```

mamy $`y_0Q_u(y_0,v)=y,\ y_0^2 Q_{uu}(y_0,v)=vy/S`$. Ponieważ $`y'/y_0=1+f/A+(f_2+H/4)/A^2`$, dostajemy

```math
 \begin{aligned}
 {\cal B}(l_0)={}&\nu{\cal R}_A(l_0/\nu)+G(v)U\\
 &+[G_2(v)-F_0(t_v)+Ht_v]V+o(\delta V).
 \end{aligned}
```

Reszta Taylora i iloczyny pominięte w kwadracie kosztują $`O(V(1+K^2)/A)`$. Zmiana argumentu $`l_0/\nu`$ na $`v`$ w pochodnych kosztuje $`O((s_1+1)/A)`$. Ponieważ $`\Theta_A(v)=0`$ i $`{\cal R}'_A(v)=-\ell+O(1)`$,

```math
 {\cal B}(l_0)/V=\pm\delta-F_0(t_v)+Ht_v+o(\delta),
```

gdzie plus dotyczy okręgu.

Niech $`\lambda=1`$ na okręgu, $`\lambda=0`$ na pionie oraz $`z=-\nu/p`$. Dla $`|r'|\le K^2`$ zachodzi

```math
 \Re z=\lambda-K|z|^2/A^2,\quad z=\frac{r'}{1-2Kr'/A^2},\quad
 |z-r'|+|\Re r'-\lambda|=O(K^5/A^2).
```

Poza wyrazami §9 dodajemy do wykładnika wkład Gaussa i odwrotności wyznaczników $`{\cal J}`$ z §17 etapu 78 oraz

```math
 V\left[bP-4Kt_0^2+\mu\log\left|\frac{1+r'/B}{1+t_v/B}\right|\right]+o(\delta V).
```

Tu wysokość przesunięcia to $`b-1/\nu`$.

## Etap 79. Wyznaczniki

### 11. Trzy potęgi w rosnącym obszarze

*Strona 12 w PDF*

Dla $`|r'|\le K^2`$ mamy jak w §17 etapu 78

```math
 {\cal J}=\Re\left[\frac{S_1 z-\xi^2r'/4}{\nu}
       +\frac{S_2 z^2}{2\nu^2}+\frac{S_3 z^3}{3\nu^3}\right]+O(VK^8/A).
```

Istotnie szereg od czwartej potęgi kosztuje $`O(n(K^2/A)^4)`$. Na okręgu przy $`D_j\le K^4V`$ mamy

```math
 \begin{aligned}
 \xi^2/4&=\xi_*^2/4+(H+\sqrt2P)\nu V+O(\nu VK^2/A),\\
 S_1(z-r')/\nu&=4KV(r')^2+O(VK^8/A).
 \end{aligned}
```

W drugiej linii użyliśmy $`S_1=2\nu^2(1+O(1/A))`$ oraz $`z-r'=2K(r')^2/A^2+O(K^8/A^4)`$. Przez §6 i §10 dostajemy

```math
 {\cal J}=-4D_j+V\Re[F(r')-(H+\sqrt2P)r']+o(\delta V).
```

Błąd od zastąpienia $`\Re r'`$ przez 1 przy $`D_j`$ to $`O(VK^9/A^2)`$.

Na pionie $`|z|=|r'|,\ \Re z=-\Re r'=-K|r'|^2/A^2`$. Pierwszy wyraz szeregu jest najwyżej $`-4KV|r'|^2+O(VK^5/A)`$ przez dolną osłonę $`S_1`$. Mamy $`\Re z^2=-|r'|^2+O(K^{10}/A^4)`$ i $`\Re z^3=O(K^9/A^2)`$. Z rzeczywistości śladów i §6 wynika

```math
 {\cal J}\le V\Re[F(r')-(H+\sqrt2 P)r']+o(\delta V).
```

Używamy tu $`H\Re r'=O(K^7/A^2)`$. Nie przybliżamy $`w_s/w`$ przez 1 w wyrazie rzędu $`KV`$, bo oszacowanie $`1+O(1/K)`$ pozostawiłoby błąd rzędu $`V`$.

## Etap 79. Kasowanie poprawki

### 12. Usunięcie zależności od wysokości pionu

*Strona 13 w PDF*

Przyjmujemy

```math
 \Psi(z)=F(z)-(\mu/B)z+\mu\log(1+z/B),\qquad \Re z\ge0.
```

W §§9–11 czynnik $`2Kv\lambda`$ po podzieleniu przez $`V`$ znosi $`-2Kv\Re r'`$ z błędem $`O(K^6/A^2)`$. Z tożsamości $`y^2+2vy=y_0^2`$ mamy

```math
 4K(t_v^2-t_0^2)+2Kvt_v=0.
```

W szczególności stała $`-F_0(t_v)+Ht_v-4Kt_0^2-\mu\log(1+t_v/B)`$ wynosi dokładnie $`-\Psi(t_v)`$.

Odrzucając niedodatni wkład od $`D_j`$, dostajemy wspólną osłonę w jednostkach $`V`$

```math
 \pm\delta+\Re\Psi(\lambda+\mathrm{i}\Im r')-\Psi(t_v)
          +P(b-\sqrt2\lambda)+o(\delta).
```

Zastąpienie $`\Re r'`$ przez $`\lambda`$ kosztuje $`O(K^9/A^2)`$ przez $`|\Psi'|=O(K^4)`$ w rozpatrywanym obszarze. Dla $`0\le x\le1`$ i rzeczywistego $`u`$ jak w §19 etapu 78 mamy

```math
 \begin{aligned}
 \Psi(x)&=\eta x^2+O(1/K),\\
 \Re\Psi(x+\mathrm{i} u)-\Psi(x)
 &\le[-a_*+3d_3x+\mu/(2(B+x)^2)]u^2\\
 &=(-\eta+O(1/K))u^2.
 \end{aligned}
```

Istotne jest $`1/K=o(\delta)`$. Zatem na pionie osłona wynosi najwyżej $`(-1+2b)\delta+4\eta+o(\delta)`$, a na okręgu $`[1+3(b-\sqrt2)/2]\delta+4\eta+o(\delta)`$. Obie są mniejsze niż $`-\delta/10`$.

## Etap 79. Osłony jednostajne

### 13. Pozostałe moduły i stopnie

*Strona 14 w PDF*

Stosujemy §§3–6 etapu 77 z ustalonym progiem $`M_1`$. Stałe są jednostajne przy $`K\to\infty`$, gdyż $`c\le U,\ a\ge A/2`$ na ruchomych poziomach, a dolne osłony $`\Re(p/w')`$ w małym zakresie rosną przy wzroście $`K`$. Bieguny pozostają wewnątrz okręgu. Przy $`|p|\ge M_1\max(w'_1,w'_2)`$ dla skal macierzy z §3 tamtej pracy, przez §20 etapu 78 mamy dokładnie nierówność

```math
 {\cal J}\le \lambda\frac{S_1-\xi^2/(4\gamma)}\nu
      -\frac{c\xi^2}{4|q|^2},\qquad\gamma=1+4\lambda K/A^2 .
```

Drugi wyraz jest najwyżej $`-KV|r'|^2`$. Na pionie pierwszy znika. Na okręgu przy $`D_j\le L_1 U`$ pierwszy jest równy $`-4D_j+O_{L_1}(D_j/A+K^2V)`$ przez §6. Łącznie z §§8–10 w obu przypadkach mamy osłonę

```math
 -2\lambda D_j-KV|r'|^2+O_{L_1}(VK^3\log A),
```

gdzie na pionie przyjmujemy $`D_j=0`$. Użyliśmy $`|r'|\le\nu/c`$. Dla $`|r'|>K^2`$ lub $`D_j>K^4V`$ otrzymujemy więc zapas większy niż $`\delta V`$.

Na okręgu dla $`D_j>L_1U`$ stosujemy $`S_1=2\nu_j^2+O(\nu U)`$ i osłonę norm z §18 etapu 75. Wtedy pierwszy wyraz jest najwyżej $`-2D_j+O(U)`$, a pozostały wzrost poza $`{\cal J}`$ najwyżej $`3D_j/2+O(U)`$ przez rachunek §9. Tu $`VK^3\log A=o(U)`$. Stałe w tych dwóch osłonach są niezależne od $`L_1`$, więc wystarczy przyjąć duże $`L_1`$.

## Etap 79. Sprzeczność

### 14. Całe pasmo i sygnał theta

*Strona 15 w PDF*

Dla $`|p|\le M_1\max(w'_1,w'_2)`$ oba wyznaczniki mają moduł co najmniej 1 przez §6 etapu 77. Jak w §21 etapu 78 mamy $`{\cal J}\le-c_1K\nu`$ z $`c_1>0`$, a pozostały koszt jest $`O(\nu+VK^3\log A)`$. To kończy osłony punktowe. Na pionie pozostaje całkowalne $`|p|^{-3/2}`$, na okręgu koszt długości, potęg i sumowania wynosi $`O(\log\nu)=o(\delta V)`$. Ustalony składnik początkowy i ogony traktujemy jak w §21 etapu 78 przez $`(8U/c)^h\le e^{(d+o(1))\nu}`$, §8 i $`cT_*=20\nu`$.

Dla $`b'=b-1/\nu`$ oraz

```math
 f_0(u)=e^{-2cu^2}\Omega(u)\Phi(u),\qquad
 G_0(x)=e^{-2c(b')^2}f_0(x+\mathrm{i} b')
```

otrzymujemy $`|\widehat G_0(\xi)|\le e^{-\delta V/20}`$ na całym paśmie §7. Stosujemy test §22 etapu 78 ze środkiem $`(\xi_0+7\delta V/4)/\nu`$, połową szerokości $`\delta/(4A^2)`$ i parametrem $`2c/\nu=2K/A^2`$. Dokładną średnią z §8 włączamy do fazy. Norma sygnału wynosi $`O(A^{3/2})`$, a wyciek poza pasmo

```math
 O(A^{11/2}\delta^{-2}/\sqrt\nu)=o(\nu^{-1/3}).
```

Stąd jak tam $`\nu^{-4}\int_{\rm pasmo}|\widehat G_0|^2\ge c_2\nu^{-1/3}`$ z $`c_2>0`$, co daje sprzeczność. Naruszenie znaków daje przez §24 etapu 75

```math
 h_0+2\le\Delta<h+3+s_1=\nu u_A+3\delta V/\ell+O(1).
```

To dowodzi (1).

## Etap 79. Zmiana skali

### 15. Pełny wzór w zmiennej fizycznej

*Strona 16 w PDF*

Od teraz $`H`$ oznacza funkcję z etapu 77. Piszmy $`X=L-\lambda,\ \lambda=\log y_0,\ t=L-\beta,\ \beta=\log(4/\pi)`$. Przy $`Z=z(X)`$ z etapu 75 definiujemy

```math
 \begin{aligned}
 B_X&=X+\operatorname{arsinh}(Z/y_0),\qquad H(X)=G(Z)/B_X,\\
 J(X)&=[G_2(Z)+G'(Z)H(X)-H(X)^2/(2S(Z))]/B_X .
 \end{aligned}
```

Z równania §1 przy $`X_a=\log(2a/y_0)`$ mamy

```math
 u_a=z(X_a)+H(X_a)/a+J(X_a)/a^2+O(a^{-3}/\log a).
```

Istotnie po podstawieniu do $`\Theta_a`$ składniki stałe i rzędu $`1/a`$ znikają, bo $`{\cal R}_a''(v)=-1/S(v)`$. Resztę $`O(a^{-2})`$ dzielimy przez dolną osłonę modułu pochodnej.

Przez (1) i §§8–9 etapu 77 przy $`B_r=2A`$ otrzymujemy

```math
 D_r=4L(R/B_r)[z(X_A)+2H(X_A)/B_r+4J(X_A)/B_r^2]
                +O(R^{-2-1/10}).
```

Współczynnik przy $`1/R`$ wynosi $`4dL+{\cal C}(L)=4Lt[Z-z'(X)]+8LH(X)`$. Współczynnik przy $`1/R^2`$ ma postać

```math
 \begin{aligned}
 4dL^2+C_{77}L+{\cal D}(L)
   =4L[&(t^2-t)Z+(t-3t^2/2)z'(X)+t^2z''(X)/2\\
   &+4tH(X)-2tH'(X)+4J(X)] .
 \end{aligned}
```

Wystarczy użyć $`B_r=R-t+t/R+O(L^2/R^2)`$ jak w etapie 77. Reszta rozwinięcia jest $`O(L^4/R^3)`$, co mieści się w podanym błędzie. Funkcje $`z,H,J`$ są analityczne w $`1/X`$ przy zerze, a oba bieguny w $`1/L`$ znikają po odjęciu dwóch wyrazów z etapu 77.

## Etap 79. Współczynniki

### 16. Pierwsze liczby i dokładność wyniku

*Strona 17 w PDF*

Dla $`s=1/L,\ H_*=N+gy_0/2,\ c_*=G'(0)`$ piszemy

```math
 \begin{aligned}
 Z&=ds+z_2s^2+z_3s^3+z_4s^4+O(s^5),\\
 H&=H_*s+h_2s^2+h_3s^3+O(s^4),\\
 J&=H_2s+j_2s^2+O(s^3).
 \end{aligned}
```

Z etapu 78 §8 i poprzedniego paragrafu mamy

```math
 \begin{aligned}
 z_2&=d\lambda,\quad z_3=d\lambda^2-d^2/(2y_0),\quad
 z_4=d\lambda^3-3\lambda d^2/(2y_0),\\
 h_2&=\lambda H_*+c_*d,\quad
 h_3=(\lambda^2-d/y_0)H_*+2\lambda c_*d+gd^2/(4y_0),\\
 j_2&=\lambda H_2+G_2'(0)d+c_* H_* .
 \end{aligned}
```

Korzystając z $`\partial_X=-s^2\partial_s`$, dostajemy

```math
 \begin{aligned}
 {\cal D}(L)&=C_0+16H_2+C_{79}/L+O(L^{-2}),\\
 C_{79}/4={}&z_4+(7/2-2\beta)z_3+(\beta^2-5\beta+1)z_2\\
             &+(3\beta^2/2-\beta)d+4h_3+(4-4\beta)h_2-2\beta H_*+4j_2.
 \end{aligned}
```

Stąd $`{\cal D}(L)=1{,}63998959864539\ldots-1{,}11661102615901\ldots/L+O(L^{-2})`$. Dokładniejszy błąd na stronie tytułowej wymaga zachowania pełnych funkcji. Dla samej liczby całkowań odpowiada mu skala $`O(r/(R^{3+1/10}L))`$. Rośnie ona bez ograniczenia i nie uzasadnia zaokrąglania do liczby całkowitej.

Skrypty next79.py i scale79.py sprawdzają tożsamości i wartości w modelu. Dowód wymaga niezależnej kontroli analitycznej wraz z założeniami §1 etapu 75. Nie zakładamy RH ani nie wyprowadzamy jej z powyższych wzorów.
