# Potęgowa osłona błędu liczby całkowań

[Wersja ze składem matematycznym (PDF)](Sra_etap92.pdf) · [Źródło (TeX)](Sra_etap92.tex) · [Kod i instrukcja](README.md)

**Etap 92**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Niech $`m(r)`$ będzie minimalną liczbą całkowań jądra Sry $`S(s)=\Phi(\sqrt s)`$ wymaganą dla znaków wszystkich minorów do rzędu $`r`$, w sensie §1 etapu 81. Piszemy

```math
 \Delta=2r-m(r),\qquad 2(r-1)=\pi A e^{2A},\qquad
 \nu=\pi e^{2A},\quad\ell=\log A .
```

Niech $`p_0(a)`$ będzie małym dodatnim rozwiązaniem $`p_0\log a={\cal Q}_0(1/a,p_0)`$ z §12 etapu 81. Definiujemy $`a_\star`$ i $`h_\star`$ przez

```math
 2(r-1)=\pi(a_\star+p_0(a_\star))e^{2a_\star},\qquad
 h_\star=\pi e^{2a_\star}p_0(a_\star).
```

**Twierdzenie przy założeniach §1.** Istnieje stała $`\delta>0`$, przy której dla całkowitych $`r\to\infty`$

```math
 \boxed{\displaystyle
 |\Delta-h_\star|=O\left(\frac{\nu}{\ell}
              \exp(-\delta A)\right)=O(r^{1-\delta/2}).}
```

W szczególności dopuszczalny błąd jest mniejszego rzędu niż $`r^{1-\delta/2}`$, jak wynika z przeliczenia w §23. Nie podajemy wartości liczbowej $`\delta`$ ani progu stosowalności. Osłona nadal rośnie i nie uzasadnia zaokrąglania.

**Najważniejsze zmiany od etapu 88.** Zwiększamy promień przybliżenia do stałej części $`A`$. Dopasowujemy rosnącą liczbę nieparzystych potęg fazy. Skutkiem jest przesunięcie środka masy wagi. Uwzględniamy je przy odwracaniu transformaty Laplace’a, w stycznej do funkcji tłumiącej i w teście energii. W drugiej całce dobieramy punkt podziału oddzielnie dla każdego argumentu konturu.

Argument wymaga niezależnego audytu analitycznego wraz z wejściami. Nie został sformalizowany w Lean i nie rozstrzyga RH.

## Etap 92. Założenia

### 1. Przesłanki i parametry

*Strona 2 w PDF*

Przyjmujemy wejścia z §1 etapów 81 i 82. Korzystamy z dolnej osłony etapu 81 §12, znaków i oszacowań macierzy z etapów 75, 77 i 81, sposobu rozkładu jądra z etapu 75 i testu z etapów 69–73. Zachowujemy definicje, tożsamości i wskazane dalej osłony etapów 82, 87 i 88. Nie zakładamy potęgowej dokładności modelu ani potęgowej granicy dla żadnej strony porównania.

Kładziemy $`n=r-1,\ M=2n,\ b=\pi/8,\ y_0=\pi/\sqrt8,\ d=y_0-1`$. Ustalamy stałe $`\epsilon_0\in(0,10^{-4}),\ \kappa\in(0,1)`$ i $`C_T>0`$ w kolejności z §23. Przyjmujemy

```math
 \begin{aligned}
 B&=\kappa A,\quad R_1=40B,\quad U=\nu/A,\quad V=\nu/A^2,\\
 K&=\epsilon_0/\kappa^2,\quad c=KV=\epsilon_0\nu/B^2,\quad
 T=C_T\nu/c,\\
 \delta&=10^{-5}\kappa,\qquad
 e=\nu\exp(-\delta A),\qquad \tau=A^{-4}e/\nu,\\
 v_0&=h_\star/\nu-e/(\nu\ell),\qquad h_0=2\lfloor\nu v_0/2\rfloor,\\
 h&=\lceil h_\star+e/\ell\rceil,\quad k=h-1,\quad
 s_1=h-h_0,\quad m_0=M-h_0 .
 \end{aligned}
```

Mamy $`e/\nu\to0,\ A^4e/c\to0,\ \log\nu=o(e),\ k\sim d\nu/\ell`$ i $`s_1=2e/\ell+O(1)`$. Litera $`e`$ bez wykładnika oznacza skalę błędu. Wielkość $`K`$ będzie dużą stałą. Stałe w lokalnych oszacowaniach numerujemy w obrębie paragrafu, chyba że podajemy odwołanie. Uzasadnimy, czemu można zachować osłony przy $`T`$ proporcjonalnym do $`A^2`$.

Dla sprzeczności na podciągu zakładamy nieujemność $`F_i,F_{i+1}`$ z §1 etapu 81 na $`0\le s\le T`$ w trójkącie

```math
 0\le i\le n,\quad m_0-2s_1-2\le m\le m_0,\quad m-i\ge n-h_0-s_1-1 .
```

## Etap 92. Poziomy

### 2. Przedział proporcjonalny do kwadratu skali

*Strona 3 w PDF*

Narzucamy $`K\ge32C_T`$, zatem $`T\le A^2/32`$. W trójkącie §1 mamy jak w §1 etapu 85

```math
 A_m=A+O(1/(A\ell)),\qquad mp(A_m)/A_m>h_0.
```

Używamy ostatniego wariantu §12 etapu 81. Przy $`m=\pi A_m e^{2A_m}`$ mamy $`mp(A_m)/A_m=H_0(m)-O(A/\ell)`$, a $`H_0(m)-h_\star=O((1+s_1)/(A\ell))=o(e/\ell)`$. Stąd $`\Delta\ge h_0+2`$. Funkcja $`v_0(A)`$ maleje dla dużych $`A`$ przez pochodne z §12 etapu 81. Zatem jak w §2 etapu 82 przy $`a_j=A_{2j},\ \nu_j=2j/a_j,\ l_j=2\lfloor\nu_jv_0/2\rfloor`$ mamy wymagane znaki od poziomu $`2j-l_j`$ do $`2j`$ dla $`j_*\le j\le n`$ z dostatecznie dużym stałym $`j_*`$.

Dla argumentu $`0\le s\le T`$ piszemy $`L_s=2A_m+\log(A_m/a)`$, $`a=L_s/2-8s/L_s`$ jak w §3 etapu 77. Ponieważ $`a\le A_m`$ i $`L_s\ge2A_m`$, mamy

```math
 A/2\le A_m-4s/A_m\le a\le A_m,\quad
 L_s=2A+O(1),\qquad w_s/w=2m/(L_s a U)\asymp1 .
```

Z monotoniczności $`p(a)/a`$ działają osłony etapu 81 do wszystkich znanych indeksów. W (3) etapu 75 przy $`2i\le m+h_0`$ mamy $`i/m\le1/2+O(1/(A\ell))`$. Stąd $`D_i\ge c_0/A`$ w skali $`w`$, bo $`\Gamma(1/2)=1`$. Na ustalonym poziomie i przy tym samym $`s`$ różnice sąsiednich $`B_i,D_i`$ są $`O(A^{-2})`$. Zatem działa indukcja dla $`r_i`$ z §14 etapu 75 i $`\partial_s\log P_i=-wD_i<0`$. Porównania norm w §§14–17 etapu 75 kosztują $`O(s_1+\log M)=o(e)`$, bo $`w/c=4A/K`$ występuje w (15) tylko raz.

Dostajemy rozkład $`\Phi=E+D`$ dla rzeczywistych $`|u|\le\sqrt T`$ oraz (15) etapu 75 z osłoną $`w^h\exp(\Lambda+o(e))`$, gdzie $`w=4U`$ i $`\Lambda=\log P_n(m_0,0)`$ w tej skali. Zmiany norm porównujemy w zerze według §2 etapu 82.

## Etap 92. Wyznaczniki

### 3. Stały próg przesunięcia i dwa kontury

*Strona 4 w PDF*

Na drodze statycznej z §2 przyjmujemy $`w'=4\nu_j/a_j`$, a w przypadku ruchomym $`j=n,\ w'=w_s`$. Przez §2 stałe w §3 etapu 77 są wspólne dla $`T\le A^2/32`$. W szczególności $`w'=O(U)`$ i $`w'/a_j=O(U/A)`$ w obu przypadkach. Na pionie możemy użyć wyznacznika przy zerze przez §3 etapu 82, bo $`\partial_s\log|\chi_s(-1/p)|\ge0`$ z nieujemnej części hermitowskiej odwrotności $`p+J_n(s)`$. Całkowanie po $`0\le s\le T`$ z czynnikiem $`\exp(-cs)`$ kosztuje najwyżej $`1/c`$.

Przy dużych modułach w §4 etapu 77 po wyłączeniu $`\operatorname{tr}J/|p|^2`$ reszta ma osłonę $`C_2 c(M_{\rm cut}^{-2}+K^{-1})`$. Ustalamy $`M_{\rm cut}`$ i następnie dolny próg $`K`$, by była co najwyżej $`c/2`$. Działa wtedy (16) etapu 75 oraz §20 etapu 78. Przy $`|p|\le M_{\rm cut}\max(w'_1,w'_2)`$ wystarczają §§5–6 etapu 77. Po zwiększeniu progu mamy $`\Re p\ge c/2`$, bieguny są wewnątrz okręgu, koszt normy operatorowej w §6 etapu 77 jest $`O(1/K)<1/2`$ i przewaga średniej rzędu $`K/A`$ pokrywa błąd $`O(1/A)`$. Dla sąsiednich macierzy stosujemy tu $`2M_{\rm cut}`$ jak w §6 etapu 77. Dlatego oba moduły wyznaczników są co najmniej 1.

Przypominamy kontury z §§21–22 etapu 75. W części $`D`$ mamy pion $`\Re p=c`$ i $`\lambda_0=0`$. Dla składników statycznych $`E`$ poza ustalonym początkiem mamy okrąg $`\Re p=c-|p|^2/\nu`$ i $`\lambda_0=1`$. Kładziemy

```math
 \begin{aligned}
 q&=2c-p,\quad t=\nu/q,\quad z=-\nu/p=t/(1-\alpha t),\quad\alpha=2c/\nu,\\
 \gamma&=1+4\lambda_0 c/\nu,\quad |q|^2=\gamma |p|^2,\quad
 \Re t=\lambda_0/\gamma+c|t|^2/\nu .
 \end{aligned}
```

Dla $`|p|\ge M_{\rm cut}\max(w'_1,w'_2)`$ logarytm modułu iloczynu Gaussa i odwrotności obu wyznaczników spełnia przez §20 etapu 78

```math
 {\cal I}\le\lambda_0\frac{S_1-\xi^2/(4\gamma)}\nu
                 -\frac{c\xi^2}{4|q|^2},
```

gdzie $`S_1`$ oznacza sumę śladów. Dla mniejszych modułów zachowujemy samą osłonę Gaussa. W obu zakresach na pionie wystarczy macierz w zerze.

## Etap 92. Ślady

### 4. Parzyste współczynniki wszystkich rzędów

*Strona 5 w PDF*

Poniższe osłony dotyczą macierzy naturalnej $`J_n`$ na poziomie $`m_0`$ przy zerze. W oznaczeniach §3 etapu 82

```math
 \chi(\zeta)=\det(I-\zeta J_n),\qquad {\cal G}(z)=-2\log\chi(z/\nu).
```

Logarytm wybieramy równy zero w zerze.

Rozwijamy $`{\cal G}(z)=\sum_{l\ge1}g_lz^l`$. Ze wzoru na ślady mamy

```math
 g_1=2\nu+O(U),\qquad
 |g_l|\le\begin{cases}
 \nu(C/A)^l&l\ge2\text{ parzyste},\\
 \nu A(C/A)^l&l\ge3\text{ nieparzyste}.
 \end{cases}
```

Istotnie skala macierzy to $`O(U)`$, a rozmiar $`n=A\nu/2`$. Dla parzystych $`l`$ korzystamy z §4 etapu 77, gdzie ślad potęgi po podzieleniu macierzy przez jej skalę ogranicza $`nlC_0^l/A`$. Dla nieparzystych wystarcza norma macierzy w tamtej bazie. Stała $`C`$ nie zależy od $`l`$.

Piszemy $`{\cal G}(z)=g_1 z+E_2(z)+O_3(z)`$, gdzie $`E_2`$ jest parzysta, a $`O_3`$ nieparzysta. Na $`|z|\le 4R_1`$ z $`4CR_1/A<1/2`$ dostajemy

```math
 |E_2(z)|\le C'V|z|^2,\qquad
 |O_3(z)|\le C'V|z|^3,\qquad |O_3'(z)|\le C'V|z|^2.
```

To wynik sumowania zbieżnych szeregów z bezwzględnymi stałymi.

Z §3 przy $`|t|\le10B`$ mamy $`|z|\le2|t|`$ dla dużych $`A`$. Odpowiednie szeregi dla wszystkich pozostałych stopni z przedziału $`\nu/2\le\nu_j\le\nu`$ przy tym samym $`z`$ są również zbieżne po zmniejszeniu $`\kappa`$, gdyż ich macierze mają normę $`O(U)`$ w bazach z §3 etapu 77.

## Etap 92. Faza

### 5. Zmiana argumentu i część nieparzysta

*Strona 6 w PDF*

Niech $`z=t/(1-\alpha t)`$ i

```math
 L_0(t)=-{\cal G}(z)+(g_1+k\alpha)t+k\log(1-\alpha t).
```

Przy $`|t|\le20B`$ mamy $`|z|\le2|t|`$ i $`|z-t|\le2\alpha |t|^2`$. Stąd

```math
 \begin{aligned}
 L_0(t)&=-4ct^2-O_3(t)+E_0(t),\\
 |E_0(t)|&\le C_1\big[U\alpha B^2+\nu\alpha^2 B^3+
             VB^2+V\alpha B^4+k\alpha^2 B^2\big]\\
 &\le C_2\nu\big[(B/A)^2+\epsilon_0/A+\epsilon_0^2/B\big].
 \end{aligned}
```

Pierwsze dwa składniki pochodzą z $`-g_1(z-t)`$, bo $`2\nu\alpha=4c`$. Trzeci ogranicza $`E_2(z)`$, czwarty zmianę $`O_3(z)-O_3(t)`$, ostatni logarytm po odjęciu części liniowej. W szczególności tę osłonę zachowuje część parzysta $`L_0+4ct^2`$.

Niech $`a_l=[t^l]L_0(t)`$. Mamy też

```math
 \sum_{l\ge3}l^2|a_l|R_1^l\le C_3VR_1^3 .
```

Istotnie na $`|t|\le2R_1`$ mamy wciąż $`|z|\le4R_1`$. Z $`L_0`$ odejmujemy wyraz kwadratowy. Reszta jest $`O((\nu\alpha^2+V+V\alpha+k\alpha^3)R_1^3)`$ przez §4 i rozwinięcie $`g_1 z,\ g_2 z^2,\ \log(1-\alpha t)`$. Tutaj $`\nu\alpha^2=o(V)`$, bo $`A^2/B^4\to0`$. Wystarcza oszacowanie Cauchy’ego i zbieżność $`\sum l^2 2^{-l}`$. Stałe są niezależne od małych $`\epsilon_0,\kappa`$ po przejściu do dostatecznie dużego $`A`$.

## Etap 92. Siatka

### 6. Jednoczesne dopasowanie współczynników

*Strona 7 w PDF*

Stosujemy kąty $`\theta_j`$ i czynniki $`b_j`$ z §9 etapu 88 przy $`J=2\lceil\log A\rceil+1,\ n_0=J+1`$. Mamy

```math
 \theta_j=-\pi/2+(j+1/2)\pi/n_0,\quad
 b_j(t)=\frac{1-t/(R_1e^{\mathrm{i}\theta_j})}{1+t/(R_1e^{-\mathrm{i}\theta_j})}
 \quad(0\le j<n_0).
```

Dla $`\Re t\ge0`$ mamy $`|b_j(t)|\le1`$, bo zero i biegun są symetryczne względem osi urojonej. Sumy po $`l`$ biegną po liczbach nieparzystych. Ustalamy

```math
 \begin{aligned}
 M_l&=-l a_l R_1^l/2\qquad (3\le l\le J),\\
 M_1&=\sum_{3\le l\le J} l |M_l|,\qquad
 w_j=\frac2{n_0}\sum_{1\le l\le J}M_l\cos(l\theta_j).
 \end{aligned}
```

Dla $`|\theta|\le\pi/2`$ i nieparzystych $`l`$ mamy $`|\cos(l\theta)|\le l\cos\theta`$ przez $`|\sin(lu)|\le l|\sin u|`$. Z §5 zatem

```math
 0\le w_j\le\frac{4M_1}{n_0}\cos\theta_j,\qquad
 M_1=O(VR_1^3).
```

Przy $`{\cal J}=\prod_j b_j^{\lfloor w_j\rfloor},\ H=\log{\cal J},\ H(0)=0`$, na $`|t|\le20B`$ mamy

```math
 \left|H(t)-H'(0)t-\frac{L_0(t)-L_0(-t)}2\right|
 \le C_4(VR_1^3\,2^{-J}+n_0)=o(\nu).
```

Przed zaokrągleniem ortogonalność z §9 etapu 88 daje dokładnie $`a_l`$ dla $`3\le l\le J`$. Parzyste wyrazy znikają również po zaokrągleniu przez symetrię wag. W obu szeregach ogony na połowie promienia ograniczamy przez §5 i $`\sum w_j\le4M_1`$. Błąd zaokrągleń jest $`O(n_0)`$ jak w §10 etapu 88. Wystarcza $`VR_1^3=O(\nu A)`$ oraz $`A\,2^{-J}\to0`$. Wyraz liniowy pozostawiamy dokładny.

## Etap 92. Osłony

### 7. Faza po dopasowaniu i kliny przy osi

*Strona 8 w PDF*

Z §§5–6 dla $`\widetilde L_0=L_0-H+H'(0)t`$, na $`|t|\le10B`$ i przy $`j=0,1,2`$, przez wzór Cauchy’ego mamy

```math
 \left|(\widetilde L_0(t)+4ct^2)^{(j)}\right|
 \le cB^{2-j}\big[O((B/A)^2/\epsilon_0)+o(1)\big].
```

Wybieramy kolejno duże $`D`$ z §2 etapu 87, małe $`\epsilon_0`$ i na tyle małe $`\kappa`$, aby $`O(\kappa^2/\epsilon_0)`$ było mniejsze od obu zapasów, rzędu $`D^{-3}`$ w wyborze kąta i $`10^{-5}`$ w osłonie pochodnych. Wtedy działa konstrukcja $`R_0`$ z §3 etapu 88. Na $`|t|\le R_1/2`$ przez sumę krotności z §6, symetrię wag i szereg logarytmów jak w §10 etapu 88

```math
 |H'(t)|=O(VR_1^2),\qquad |H''(t)|=O(V|t|).
```

Dla $`\pi/2\le|\arg t|\le\pi/2+\psi,\ \psi=1/A`$, odległość od zera i bieguna $`b_j`$ jest co najmniej $`c_1(R_1+|t|)\cos\theta_j`$, gdyż $`\psi=o(1/n_0)`$ i kąt z osią jest co najmniej $`\pi/(2n_0)`$. Zatem pochodna kątowa $`\log|b_j|`$ jest $`O(1/\cos\theta_j)`$. Przez §6 i równość modułu 1 na osi mamy

```math
 \log|{\cal J}(t)|\le C_5\psi\sum_j\frac{\lfloor w_j\rfloor}{\cos\theta_j}
        \le C_6\psi V R_1^3=O(\nu(B/A)^3).
```

To wystarcza do osłony sektora w §5 etapu 88. Przy $`\psi=A^{-2}`$ ten koszt jest nawet $`o(\nu)`$, a $`k\log(1/\psi)=O(\nu)`$.

## Etap 92. Funkcja wymierna

### 8. Kompensacja logarytmu wyznacznika

*Strona 9 w PDF*

Odtwarzamy §§2–5 etapu 87, z $`\widetilde L_0`$ w miejscu $`L_0`$. Przy $`m_d=\lfloor8cB^2\rfloor`$ kładziemy

```math
 \begin{aligned}
 Q(t)&=1+2\cos\theta\, t/(DB)+(t/(DB))^2,\quad 0\le\theta\le\pi/4,\\
 \xi_0^2/(4\nu)&=g_1+k\alpha+H'(0)-m_dQ'(0),\qquad \xi_0>0,\\
 L(t)&=L_0(t)+(H'(0)-m_dQ'(0))t,\qquad \widetilde L=L-H,\\
 L_d(t)&=\widetilde L+m_d\log Q
       =\widetilde L_0+m_d(\log Q-Q'(0)t).
 \end{aligned}
```

Wybór kąta w §2 etapu 87 daje $`\Re L_d'(\mathrm{i} B)=0`$ przez §7 powyżej. Jak w §§3–4 tamtej pracy dla $`M'=\lfloor\mathrm{i} B L_d'(\mathrm{i} B)\rfloor`$ kładziemy

```math
 \begin{aligned}
 F(t)&=L_d(t)-10^4c\sum_{\pm}\exp[-10^{-4}(B+2\pm\mathrm{i} t)],\\
 P(t)&=\sum_{l=0}^{M'}t^l[z^l]\exp F(z).
 \end{aligned}
```
 Na stałych dyskach $`F-L_d=o(e)`$, gdyż $`10^{-4}B=10\delta A`$. Niech

```math
 \begin{aligned}
 R_0(t)&=P(t)/Q(t)^{m_d},\quad D_0(t)=cB^2(5+9\log^+(|t|/B)),\\
 {\cal S}&=\{|\Re t|\le2,\ |t|\le10B\},\quad H_D=5+9\log(2D).
 \end{aligned}
```

Piszemy $`\widetilde D_*=\Re\widetilde L,\ D_*=\Re L`$ w $`{\cal S}`$, a poza tym obszarem oba symbole oznaczają $`D_0`$. Na $`\Re w,\Re t\ge0`$ mamy z §5 etapu 87

```math
 \begin{aligned}
 \log|R_0(w)|&\le H_D\epsilon_0\nu,\\
 \log|R_0(w)|&\le\widetilde D_*(t)+o(e)+C_P cB^2|w-t|/\max(B,|t|).
 \end{aligned}
```

Stała $`C_P`$ jest niezależna od małych $`\epsilon_0,\kappa`$, bo w §7 narzucamy te same liczbowe ograniczenia pochodnych co w etapie 87.

## Etap 92. Odwrotna transformata

### 9. Przesunięty środek wagi

*Strona 10 w PDF*

Korzystamy z §8. Przyjmujemy uzyskane osłony $`R_0,{\cal J}`$, w tym $`H_D\epsilon_0<d/10`$, gdzie $`d=\pi/\sqrt8-1`$. Używamy definicji $`R(s)=R_0(\beta_0s){\cal J}(\beta_0s)`$ i $`{\cal P}`$ z §4 etapu 88. Niech

```math
 \begin{aligned}
 X&=2\sqrt{\nu({\cal G}'(0)+k\alpha)},\qquad \beta_0=2\nu/\xi_0,\\
 d_0&=-\beta_0(H'(0)-m_dQ'(0))
        =\frac{X^2-\xi_0^2}{2\xi_0},\quad Z=Y-d_0.
 \end{aligned}
```

Z $`H'(0)\le0,\ |H'(0)|=O(VR_1^2),\ m_dQ'(0)=O(cB)`$ mamy $`X=2\sqrt2\,\nu+O(\nu/A)`$, $`0\le d_0\le C\kappa^2\nu+o(\nu)`$, $`2\nu\le\xi_0\le4\nu`$ dla małego $`\kappa`$. Dla $`x(Y)=\xi_0(\sqrt{1+2Y/\xi_0}-1)`$ zachodzi dokładnie

```math
 x(d_0)=X-\xi_0,\qquad x'(d_0)=\xi_0/X .
```

W szczególności $`x'(d_0)>3/4`$ po zmniejszeniu $`\kappa`$.

Na dowolnym ustalonym dysku jak w §4 etapu 88 mamy

```math
 \begin{aligned}
 R(z)&=\exp[-d_0z+f_0(z)](1+O(\exp(-5cB^2))),\\
 f_0(z)&=d_0 z+F(\beta_0 z)-m_d\log Q(\beta_0 z)+H(\beta_0 z)\\ &
          =L_0(\beta_0z)+o(e).
 \end{aligned}
```

Na takich dyskach $`f_0`$ i pierwsze trzy pochodne są $`o(k)`$, przez $`L_0(t)=O(c+V)`$ przy ograniczonym $`t`$, wzór Cauchy’ego i $`e=o(k)`$. Wyraz liniowy pozostawiamy w całości w przesunięciu $`d_0`$.

Rzeczywista funkcja $`{\cal P}`$ jest sumą wyrazów wielomianowo-wykładniczych o transformacie Laplace’a $`k!R(z)/z^{k+1}`$ według §6 etapu 87. Iloczyn $`{\cal J}`$ dodaje jednakowe stopnie w liczniku i mianowniku, a $`2m_d>M'`$. Wszystkie bieguny poza zerem leżą w lewej półpłaszczyźnie. Zera $`Q`$ mają argument bezwzględny co najmniej $`3\pi/4`$, a bieguny $`{\cal J}`$ co najmniej $`\pi/2+\pi/(2n_0)`$.

### 10. Piony o ograniczonej części rzeczywistej

*Strona 11 w PDF*

Ustalmy dużą stałą $`S>1`$ z następnego paragrafu i wybierzmy $`\kappa`$ tak małe, by $`S d_0<d\nu/10`$. Dla $`0<s\le S,\ z=s+\mathrm{i} v,\ |z|\le\sqrt B`$ mamy

```math
 \log |R(z)|+d_0 s\le o(k).
```

Istotnie dla $`R_0(\beta_0 z)`$ wystarcza osłona $`O(cB^{3/2})=o(k)`$ na logarytm modułu z §§4, 6 etapu 87. Z szeregu logarytmów czynników Blaschkego i osłony sumy ich krotności przez $`O(VR_1^3)`$ mamy

```math
 H(t)-H'(0)t=O(V|t|^3)\qquad (|t|\le R_1/2).
```

Daje to koszt $`O(V B^{3/2})=o(k)`$, a $`m_d Q'(0)S=O_S(cB)=o(k)`$.

Na pozostałej części pionu stosujemy $`|R|\le\exp(H_D\epsilon_0\nu)`$. W całce odwrotnej z §6 etapu 87 po wydzieleniu $`k!\exp(s Z)`$ koszt tej części jest najwyżej

```math
 C\exp(H_D\epsilon_0\nu+Sd_0)(2/\sqrt B)^k
 \le\exp[-(3d/10+o(1))\nu],
```

gdyż $`\log B\sim\ell,\ k\sim d\nu/\ell`$. Stąd dla każdego $`Y\ge0`$

```math
 |{\cal P}(Y)|\le k!s^{-k}\exp(sZ+o(k)),\qquad 0<s\le S.
```

Na $`a_1 k\le Z\le a_2 k`$, przy ustalonych $`0<a_1<1<2<a_2,\ S>2/a_1`$, mamy też

```math
 {\cal P}(Y)=\frac{k!\exp(Zs+f_0(s))}{s^k\sqrt{2\pi(k+s^2f_0''(s))}}
 (1+o(1)),\quad s(Z+f_0'(s))=k,\quad s\sim k/Z .
```

To §7 etapu 87 z $`Z,f_0`$ w miejscu $`Y,f`$. Część $`1\le|v|,\ |z|\le\sqrt B`$ pochłania połowa potęgi $`(s/|z|)^k`$ przez pierwszą osłonę tego paragrafu. Tym samym waga jest dodatnia na wskazanym odcinku.

### 11. Bezwzględne ogony i skupienie masy

*Strona 12 w PDF*

Niech $`g(Y)=\beta x(Y)`$ przy $`b-1/\nu\le\beta\le b=\pi/8`$ lub $`g(Y)=\lambda Y`$ przy $`b/2\le\lambda\le b`$. Rozpatrujemy wagę $`\exp(-g(Y)-\tau Y){\cal P}(Y)\,dY`$. Po wyłączeniu $`\exp(-g(d_0)-\tau d_0)`$ jej masa na $`k\le Z\le2k`$ wynosi co najmniej $`k^k e^{-C_1 k}`$ przez §10 ze stałą niezależną od małego $`\kappa`$.

Przy dowolnym zadanym $`C_2>C_1+1`$ masę bezwzględną poza $`a_1k\le Z\le a_2k`$, także z czynnikiem $`1+Y^2`$, po takim samym wyłączeniu ograniczamy przez $`k^k e^{-C_2 k}`$. Dla $`Z\le a_1 k`$ bierzemy $`s=1/a_1`$ w §10. Gdy $`Z<0`$, mamy $`g(Y)-g(d_0)\ge b Z`$, więc zysk $`\exp[(s-b-\tau)Z]`$ wystarcza. Gdy $`0\le Z\le a_1k`$, koszt to najwyżej $`k! a_1^k \exp(k+o(k))`$ na jednostkę długości. Wybieramy małe $`a_1`$ i $`S>2/a_1`$ przed ostatecznym wyborem $`\kappa`$. Dla $`Z\ge a_2k`$ bierzemy $`s=k/Z`$, otrzymując $`Z^k\exp(o(k))`$. Ze wzoru na $`x`$ mamy $`g(Y)-g(d_0)\ge c_1 k\sqrt{Z/k}`$ dla $`Z\ge k`$. To daje żądanie przy dużym $`a_2`$. Czynniki wielomianowe w $`\nu`$ kosztują $`\exp(o(k))`$.

Na środkowym odcinku pochodne głównego wykładnika po $`Z`$ wynoszą

```math
 s-\tau-g'(Y),\qquad
 -\frac{s^2}{k+s^2 f_0''(s)}-g''(Y).
```

Pierwsza zmienia znak z dodatniego na ujemny, druga jest ujemna o module porównywalnym z $`1/k`$, bo $`|g''|=O(1/\nu)`$. Jak w §8 etapu 82 po normalizacji średni kwadrat odchylenia od maksimum wynosi $`O(k)`$ także dla modułu wagi.

Dalej oznaczamy $`Y=x+x^2/(2\xi_0),\ W(x)=\exp(-\tau Y){\cal P}(Y)Y'(x)`$ oraz

```math
 Z_\beta=\int_0^\infty W(x)e^{-\beta x}\,dx,\qquad
 \Omega(u)=Z_b^{-1}\int_0^\infty W(x)e^{\mathrm{i} xu}\,dx .
```

## Etap 92. Normalizacja

### 12. Styczna i średnia testu

*Strona 13 w PDF*

Bierzemy $`t_*`$ i $`\lambda=\xi_0t_* /(2\nu)`$ z §10 etapu 82. Mamy

```math
 \frac{\lambda}{b x'(d_0)}
 =\frac{X t_*}{2b\nu}
 =1-p_*/y_0+O(p_*^2+1/A),\qquad p_*\sim d/\ell .
```

Stąd $`b/2<\lambda<b`$. Prosta $`I(\lambda)+\lambda Y`$ styczna do $`bx(Y)`$ ma przy $`d_0`$ nadwyżkę

```math
 I(\lambda)+\lambda d_0-bx(d_0)
 =\frac{X^2}{2\xi_0\lambda}(\lambda-b\xi_0/X)^2
 =O(\nu/\ell^2)=o(k).
```

Zatem obie osłony ogonów z §11 są wykładniczo małe wobec pełnej całki z tłumieniem liniowym po pomnożeniu jej przez $`\exp[-I(\lambda)]`$. Na dodatnim środku korzystamy z wklęsłości $`bx`$. Z dokładnej transformaty $`k!R(\lambda+\tau)/(\lambda+\tau)^{k+1}`$, przybliżenia z §9 oraz $`(\nu+k)\tau=o(e)`$ wynika

```math
 \log(k!/Z_b)\le k\log\lambda+I(\lambda)-L(t_*)+o(e).
```

Pozostaje więc dokładna tożsamość z §10 etapu 82. W osłonie ogonów na osi rzeczywistej stosujemy $`Z_b\ge k^k\exp[-b(X-\xi_0)-O(k)]`$ przez §11.

Dla $`y=b-1/\nu`$ średnia $`\mu_y=Z_y^{-1}\int_0^\infty xW(x)e^{-yx}dx`$ wynosi $`X-\xi_0+O(k)`$ przez §11 i $`0<x'\le1`$. Drugi moment względem średniej przy module wagi jest $`O(k)`$, a masa modułu po dzieleniu przez $`Z_y`$ wynosi $`1+O(\exp(-c_2 k))`$. Z pochodnej $`\log Z_\beta`$ i rozwinięcia wykładnika przy średniej na zwartych odcinkach $`u`$

```math
 \begin{aligned} \Omega(u/\sqrt\nu+\mathrm{i} y)&
 =\frac{Z_y}{Z_b}e^{\mathrm{i}\mu_y u/\sqrt\nu}(1+O(k/\nu)),\\
 Z_y/Z_b&=\exp[(X-\xi_0)/\nu+O(k/\nu)].\end{aligned}
```

Iloraz jest ograniczony z dołu i góry, a $`(\xi_0+\mu_y)/\nu\to2\sqrt2`$. W teście z §§20–21 etapu 73 zachowujemy dokładną średnią oraz ten stały względem $`u`$ mnożnik.

## Etap 92. Obrót

### 13. Przeniesienie nachylenia do fazy całki

*Strona 14 w PDF*

Zastępujemy §§6–7 etapu 88. W paśmie badamy całkę z §6a etapu 82. Po wydzieleniu $`\exp(-\xi^2/(4q))`$ na mocy §8 etapu 87 pozostaje

```math
 k!\sqrt{\frac{a\xi_0}{2\pi}}\int_0^\infty
 u^{-3/2}e^{-a\xi_0(u-1)^2/(2u)}
               \frac{R(\omega+au)}{(\omega+au)^{k+1}}\,du .
```

Używamy tu definicji z §9 oraz tożsamości całkowej z §11 etapu 80. Całki można zamienić jak w §8 etapu 87, gdyż $`{\cal P}`$ na półosi ma wzrost co najwyżej wielomianowy dla ustalonych parametrów.

Na obu konturach piszemy jak w §8 etapu 87

```math
 \omega=\tau+\xi_0/(2q),\quad
 a=(\xi-\xi_0)/(2q),\quad 3e/2\le\xi-\xi_0\le2e .
```

Mamy $`\Re q\ge c`$ i $`|a|\le e|t|/\nu`$. W pasie $`{\cal S}=\{|\Re t|\le2,\ |t|\le10B\}`$ kładziemy $`d_t=-\beta_0 H'(\mathrm{i}\Im t)`$, a poza nim $`d_t=0`$. Dla czynnika z zerem $`x_j+\mathrm{i} y_j,\ x_j>0`$, i biegunem $`-x_j+\mathrm{i} y_j`$ pochodna logarytmu w $`\mathrm{i} y`$ wynosi $`-2x_j/(x_j^2+(y-y_j)^2)`$. Zatem $`0\le d_t=O(VR_1^2)`$.

Niech $`u_t=(1+2d_t/\xi_0)^{-1/2}\in[1/2,1]`$. Dla $`u=u_t h'`$ zachodzi dokładnie

```math
 \boxed{\frac{\xi_0(u-1)^2}{2u}+d_t u
   = \xi_0(1/u_t-1)+\frac{\xi_0}{2u_t}\frac{(h'-1)^2}{h'}.}
```

Po pomnożeniu przez $`a`$ pierwszy wyraz ma nieujemną część rzeczywistą. Podział całki w $`u_t`$ usuwa koszt liniowy przy punkcie stacjonarnym.

### 14. Obie drogi i reszta po odjęciu nachylenia

*Strona 15 w PDF*

W całce §8 etapu 87 bierzemy $`h'=1+v`$ lub $`h'=(1+v)^{-1}`$, następnie $`v=e^{-\mathrm{i}\arg a}s,\ s\ge0`$. Na pierwszej drodze w całym sektorze obrotu $`\Re(av)\ge0`$. Na drugiej $`|u|\le1`$, więc

```math
 \Re(\omega+au)\ge\tau+\frac{\xi_0 c}{2|q|^2}-\frac e{|q|}
 \ge\tau-\frac{e^2}{2\xi_0 c}\ge\tau/2 .
```

Obrót jest dozwolony. Na dużym łuku $`\Re(av)\ge |v|\Re a`$, a $`(u-1)^2/u`$ wynosi $`u_t v+O(1)`$ lub $`v/u_t+O(1)`$. Funkcja wymierna nie ma biegunów w prawej półpłaszczyźnie. Po obrocie na pierwszej drodze $`|\omega+au|\ge|\omega|`$, gdyż $`au=u_t(a+|a|s)`$ i $`\Re(\omega\overline a)>0`$. Na drugiej $`|\omega+au|\ge|\omega|(1-O(e/\nu))`$.

Kładziemy $`w=\beta_0(\omega+au)=t+\beta_0(\tau+au)`$. Gdy $`t\in{\cal S},\ 0\le s\le1`$, mamy $`|w-t|\le\tau+2|a|`$. Z $`|H''(z)|\le C V|z|`$ dla $`|z|\le R_1/2`$ dostajemy przez całkowanie po odcinku

```math
 |H(w)-H(t)+d_t(\tau+au)|
 \le C'VB |w-t|(2+|w-t|)=O(e B^2/A^2).
```

Istotnie odległość od $`\mathrm{i}\Im t`$ jest najwyżej $`2+|w-t|`$, a $`|w-t|=O(e B/\nu)=o(1)`$.

Dla $`s\ge1,\ t\in{\cal S}`$ wystarcza osłona

```math
 \log|{\cal J}(w)|-\Re H(t)+d_t\Re(\tau+au)
 \le O(VR_1^2(\tau+|a|s)).
```

Na $`|w|\le R_1/2`$ wynika z $`|H'|=O(VR_1^2)`$. Dalej $`|a|s\gg B`$, więc wystarcza $`|{\cal J}(w)|\le1`$ i $`|H(t)|=O(VR_1^2 B)`$.

### 15. Jednostajna osłona całki

*Strona 16 w PDF*

Niech $`D_*=\Re L`$ w $`{\cal S}`$ i $`D_*=D_0`$ poza nim jak w §8. Przy $`|w-t|\le\tau+|a|(1+s)`$ osłona przesunięcia $`R_0`$ kosztuje najwyżej

```math
 4C_P\epsilon_0e+o(e)+O(cB|a|s)\mathbf1_{s\ge1}
```

ponad $`\widetilde D_*(t)`$. Dodajemy §14, w pasie wykorzystując $`\Re\widetilde L(t)+\Re H(t)=\Re L(t)`$, a poza nim $`|{\cal J}(w)|\le1,\ d_t=0`$. Ponieważ $`d_t\tau\ge0`$ oraz $`VR_1^2\tau=o(e)`$, dostajemy

```math
 \begin{aligned}
 \log |R(\omega+au)|+d_t\Re(au)
 &\le D_*(t)+(4C_P\epsilon_0+C_a B^2/A^2)e+o(e)\\
 &\quad + C_b(cB+VR_1^2)|a|s\,\mathbf1_{s\ge1}.
 \end{aligned}
```

Stałe $`C_a,C_b`$ nie zależą od $`\kappa`$. Wybieramy $`\kappa`$ tak małe, by $`C_b(cB+VR_1^2)\le\xi_0/16`$ dla dużych $`A`$. Jest to możliwe przez $`cB/\nu=\epsilon_0/B\to0,\ VR_1^2/\nu\le1600\kappa^2`$.

Stosując §13 przy $`(h'-1)^2/h'=v^2/(1+v)`$ otrzymujemy na obu drogach spadek co najmniej $`|a|\xi_0s/8`$ dla $`s\ge1`$ i nieujemny spadek dla $`s\le1`$, przez §9 etapu 87. Stąd jak tam pozostała całka po wyłączeniu czynników kosztuje $`O(1+\sqrt{|a|\xi_0})`$, bo $`|u^{-3/2}du|\le 3(1+s)^{-1/2}ds`$. Mamy $`|t|\le\nu/c`$, więc logarytm tego kosztu to $`O(\log\nu)=o(e)`$. Potęga mianownika poza $`|\omega|^{-k-1}`$ kosztuje $`\exp(O(ke/\nu))=\exp(o(e))`$, a $`\log(1/\tau)=o(e)`$. Dostajemy §6a etapu 82 z dodatkowym kosztem najwyżej $`(4C_P\epsilon_0+C_a\kappa^2)e`$ w wykładniku.

Dokładniej dla $`a_* = 4C_P\epsilon_0+C_a\kappa^2`$ osłona licznika całki wagi ma postać

```math
 \begin{aligned}
 &\left|\int_0^\infty W(x)\exp[-(\xi+x)^2/(4q)]\,dx\right|\\
 &\quad\le k!(2|q|/\xi_0)^k\exp[-\xi^2\Re(1/q)/4+D_*(t)+a_*e+o(e)] .
 \end{aligned}
```

Stosujemy tu $`|\omega|^{-k-1}\le\tau^{-1}(2|q|/\xi_0)^k`$.

## Etap 92. Porównanie stopni

### 16. Zanik całej części parzystej w granicy

*Strona 17 w PDF*

W §12 etapu 82 przy $`x=\nu_j\in[\nu/2,\nu],\ a=\frac12\log(x/\pi),\ m'=x(a-v_0)`$ i stopniu $`xa/2`$ kładziemy lokalnie

```math
 u=1/a,\qquad w=xz/(a\nu).
```

Z §5 etapu 81 model jednego ujemnego logarytmu wyznacznika ma postać

```math
 xa\,\mathcal F(u,v_0,w).
```

Funkcja jest analityczna w pobliżu zera. W istocie $`m'/(xa)=1-uv_0`$, argument szeregu śladów to $`4(1-uv_0)(a/A_{m'})^2 w`$, zaś $`A_{m'}-a`$ zależy analitycznie od $`u,v_0`$ przez §12 etapu 82.

Przy $`u=0`$ dla każdego małego $`v_0`$ otrzymujemy $`h=1/2`$ i $`\epsilon=0`$ w modelu etapu 81. Wówczas $`{\cal T}_{2j}(1/2)=0`$ dla $`j\ge1`$. Istotnie przez §5 tamtej pracy po podstawieniu $`X=1-2h`$ mamy połowę średniej potęgi

```math
 (X+\mathrm{i}\sqrt{1-X^2}\cos\theta)^{2j},
 \quad 0\le X\le1,\quad 0\le\theta\le2\pi .
```

To średnia na półsferze z mnożnikiem $`1/2`$. Po odbiciu środkowym średnia nie zmienia się, a na całej sferze znika przez obrót w płaszczyźnie pierwszych dwóch współrzędnych. Stąd szereg parzysty dzieli się przez $`u`$. Ponieważ $`{\cal T}_1(1/2)=1/4`$ przy zerze, dostajemy

```math
 {\cal F}=w(1+uF_1)+u w^2 F_2(u,v_0,w^2)+w^3 F_3(u,v_0,w^2),
```

gdzie $`F_1=F_1(u,v_0)`$, a wszystkie funkcje są analityczne i rzeczywiste na argumentach rzeczywistych.

W tym i następnym paragrafie $`w`$ jest argumentem szeregu. W pozostałych oszacowaniach norm i potęg $`w=4U`$ jest stałą skalą z §2.

### 17. Pochodna przy ustalonym argumencie

*Strona 18 w PDF*

Różniczkujemy $`xa{\cal F}`$ po $`x`$ przy ustalonych $`z,\nu,v_0`$. Mamy $`xu'=-u^2/2,\ xw'=(1-u/2)w`$. Otrzymujemy z §16

```math
 \partial_x(xa{\cal F})
 = 2xz/\nu + O(u)\,xz/\nu
       + w^2 G_2(u,v_0,w^2)+a w^3 G_3(u,v_0,w^2).
```

Współczynnik $`O(u)`$ jest rzeczywisty, a $`G_2,G_3`$ mają te same własności analityczne co $`F_2,F_3`$. Na okręgu przy $`|t|\le10B`$ mamy $`|z|\le20B,\ 1-400\epsilon_0\le\Re z\le1`$, więc $`|w|=O(B/A)`$, $`|\Re w|=O(1/A)`$. Ostatni wyraz jest czysto urojony na osi urojonej w zmiennej $`w`$. Przez ograniczenie pochodnej po $`w`$ wzdłuż krótkiego odcinka poziomego

```math
 |\Re(a w^3 G_3)|\le C_7 a |w|^2|\Re w|=O(B^2/A^2).
```

Zatem błąd części rzeczywistej pochodnej względem $`2xz/\nu`$ wynosi $`O(1/A+B^2/A^2)`$. To obejmuje cały szereg bez oszacowania ogona przez $`B^4/A^3`$.

Zmiany indeksu o stałą kosztują $`O(1+B)`$, jak w §13 etapu 82, gdyż argument szeregu pozostaje w ustalonym mniejszym dysku. Błąd zastąpienia rzeczywistego logarytmu modelem jest $`O(|w|)`$ z §5 etapu 81, bo argument znormalizowanej macierzy jest rzędu $`|w|`$. Wobec $`B=O(A)`$ ten koszt jest $`o(e)`$ przy $`\log e\ge A`$. Po scałkowaniu dla obu macierzy z $`\epsilon_0<10^{-4}`$ i odpowiednio małym $`\kappa`$ otrzymujemy względem $`{\cal G}`$ spadek co najmniej $`5(\nu-\nu_j)/2-o(e)`$, ponieważ $`3(1-400\epsilon_0)-1/4>5/2`$.

Zmianę rzeczywistej części mierzymy przy stałym $`z=z(t)`$ na okręgu z §3. W istocie $`z=-\nu/p`$, więc $`\Re z=1-c|z|^2/\nu`$. Wkład liniowy w porównaniu wynosi dla dwóch macierzy $`-2(1+\nu_j/\nu)(\nu-\nu_j)\Re z`$.

## Etap 92. Minimum

### 18. Dokładne dopasowanie i koszt przesunięcia

*Strona 19 w PDF*

Jak w §10 etapu 82 bierzemy $`a=A_{m_0},\ p_*=ah_0/m_0,\ w_0=4m_0/a^2`$. Niech $`\rho_*`$ minimalizuje $`\varphi_a(p_*,\rho;1/2)`$ z §6 etapu 81. Parametry §12 są dane przez

```math
 z_*=\frac{\nu\rho_*}{a w_0},\qquad t_*=\frac{z_*}{1+\alpha z_*},
 \qquad \lambda=\frac{\xi_0t_*}{2\nu}.
```

W szczególności $`t_*=(y_0-p_*)/4+O(p_*^2+1/A)`$. To uzasadnia rozwinięcie ilorazu w §12. Ponieważ $`H_0(m_0)-h_0=(1+o(1))e/\ell`$, z pochodnej $`-\ell+O(1)`$ w modelu etapu 81 i $`O(\log M)=o(e)`$ wynika jak w etapie 82

```math
 \begin{aligned}
 &\Lambda+h_0\log(wz_*/\nu)+b^2\nu/z_*+{\cal G}(z_*)\\
 &\qquad=m_0\min_\rho\varphi_a(p_*,\rho;1/2)+O(\log M)=e+o(e).
 \end{aligned}
```

Zmiana skali normy to $`-h_0\log(w/w_0)`$, a $`w_0z_*/\nu=\rho_*/a`$. Przy zmianie $`h_0`$ na $`h`$ w lewej stronie otrzymujemy $`-e+o(e)`$, bo $`\log(wz_*/\nu)=-\ell+O(1)`$. Z $`I(\lambda)=\xi_0(b-\lambda)^2/(2\lambda)`$ i definicji $`L`$ z §8 dla nowego $`\xi_0`$ zachodzi dokładnie

```math
 \begin{aligned}
 &k\log(2\lambda/\xi_0)+I(\lambda)+b\xi_0-2cb^2-L(t_*)\\
 &\qquad=k\log(z_*/\nu)+b^2\nu/z_*+{\cal G}(z_*).
 \end{aligned}
```

Istotnie $`L(t)=-{\cal G}(z)+\xi_0^2 t/(4\nu)+k\log(1-\alpha t)`$ i $`1/t_*=1/z_*+2c/\nu`$.

Piszemy $`\xi=\xi_0+Pe,\ 3/2\le P\le2`$, gdzie $`P`$ bez argumentu jest liczbą. Z §3 przy $`|t|\le10B`$ mamy $`0\le\Re t\le1+100\epsilon_0<2`$. Ponieważ $`|q/p|=|1-\alpha t|^{-1}`$, dostajemy

```math
 \begin{aligned}
 &-\xi^2\Re t/(4\nu)+D_*(t)+\Re{\cal G}(z)+k\log|q/p|\\
 &\quad=-(\xi^2-\xi_0^2)\Re t/(4\nu)
 \le-\sqrt2\,Pe\lambda_0+C_\xi\kappa^2e+o(e).
 \end{aligned}
```

Korzystamy z $`\Re t\ge\lambda_0/\gamma`$ i $`\xi_0/(2\nu)=\sqrt2+O(\kappa^2)+o(1)`$ z §9. Na pionie prawa strona może być zastąpiona przez zero.

## Etap 92. Transformata

### 19. Wykładniki na obu konturach

*Strona 20 w PDF*

Stosujemy §§21–22 etapu 75 z §15 powyżej w miejsce (17). Włączamy mnożnik $`\exp(y\xi-2cy^2)`$, który przesuwa transformatę jak w §21. Dla statycznych składników z §18 etapu 75 piszemy

```math
 a_j=A_{2j},\quad \nu_j=2j/a_j,\quad D_j=\nu-\nu_j,\quad
 l_j=2\lfloor\nu_jv_0/2\rfloor.
```

Jednostajnie dla potęg $`l_j-2\le l\le k`$ mamy $`0\le k-l\le s_1+v_0D_j+O(1)`$. Zatem na okręgu $`|p|^{k-l}\le\nu^{k-l}\exp[o(e)+o(D_j)]`$ przez $`|p|\le\nu+c`$.

Dla $`|t|\le10B,\ D_j\le\nu/2`$ osłona współczynnika statycznego $`e_j`$ z §12 etapu 82 wynosi

```math
 \log|e_j|\le\Lambda+l\log w+(1+o(1))D_j+o(e).
```

Tam wystarcza §2 dla składników dodanych oraz pochodna $`-1+o(1)`$ w modelu logarytmu normy. Przejście od $`l`$ do $`h_0`$ kosztuje najwyżej $`(h_0-l)\log(\nu/w)\le(d+o(1))D_j+O(\ell)`$. Te koszty pokrywa §17, gdyż $`1+d<5/2`$.

Piszemy $`l_0=h_0`$ na okręgu i $`l_0=h`$ na pionie. Na pionie z §2 mamy $`w^h\exp(\Lambda+o(e))`$, a z §3 mianownik przy zerze. Dodając §§12, 15, 18 otrzymujemy po wyłączeniu czynników całkowania logarytm osłony najwyżej

```math
 \begin{aligned}
 &\Lambda+l_0\log(wz_*/\nu)+b^2\nu/z_*+{\cal G}(z_*)\\
 &\qquad+\big[(b-\sqrt2\lambda_0)P+a_*+C_\xi\kappa^2+o(1)\big]e .
 \end{aligned}
```

Zmiana $`k`$ na $`l_0`$ przy $`\log z_*`$ i dodatkowa potęga $`\nu`$ kosztują $`O(s_1+\log\nu)`$. Także $`y\xi-2cy^2=b\xi-2cb^2+O(1)`$. Po podzieleniu przez $`e`$ dostajemy odpowiednio

```math
 1+\tfrac32(b-\sqrt2),\qquad -1+2b
```

z dodatkiem najwyżej $`a_*+C_\xi\kappa^2+o(1)<1/12`$. Obie osłony są mniejsze od $`-1/10`$.

### 20. Dalekie stopnie i pozostałe moduły

*Strona 21 w PDF*

Dla $`|p|\ge M_{\rm cut}\max(w'_1,w'_2)`$ z §3, przez $`S_1=2\nu_j^2+O(\nu U)`$ na okręgu oraz §9, mamy

```math
 {\cal I}\le-2\lambda_0D_j-c|t|^2+O(\kappa^2\nu)+o(\nu).
```

Na pionie przyjmujemy tu $`D_j=0`$, gdyż pierwszy wyraz osłony w §3 znika. Jak w §14 etapu 82, po doliczeniu wszystkich pozostałych czynników, poza czynnikami całkowania, dostajemy najwyżej

```math
 -\lambda_0 D_j/2-c|t|^2+D_*(t)+C_8\kappa^2\nu+o(\nu).
```

Istotnie z §18 etapu 75 korzystamy z $`\log|e_j|\le-\nu_j+l\log(w/2)+O(U)`$ i porównujemy z $`\Lambda=-\nu-h_0\log2+O(U)`$. Po wydzieleniu $`\nu^{k-l}`$ różnica kosztuje najwyżej $`D_j+(h_0-l)\log(2\nu/w)+O(U)\le3D_j/2+O(U)`$. W §18 stosujemy dokładną tożsamość z $`L(t_*)=O(\kappa^2\nu)+o(\nu)`$, a $`k\log|q/p|=O(kc/\nu)`$.

Dla $`|t|>10B`$ mamy $`D_*(t)\le c|t|^2/2`$, bo $`5+9\log s\le s^2/2`$ dla $`s\ge10`$. Dostajemy spadek co najmniej $`40\epsilon_0\nu`$ przy $`C_8\kappa^2<\epsilon_0`$. Jeżeli $`|t|\le10B,\ D_j>\nu/2`$, to $`\Re H(t)\le0`$ i z §§7–8 mamy $`D_*\le\Re\widetilde L\le C_9\epsilon_0\nu`$. Tu wystarcza $`C_9\epsilon_0<1/10`$.

Dla mniejszych $`|p|`$ w §3 mamy $`|q|=O(U)`$, więc sam Gauss daje najwyżej $`-c_1 K\nu`$. Na drogach z §9 etapu 87 używamy bezpośrednio $`\log |R(\omega+au)|\le H_D\epsilon_0\nu`$ przez §14 z $`u_t=1`$ i §§6, 8. Dzięki temu omijamy koszt $`O(\nu\ell)`$. Z §12 mamy $`k!/Z_b\le\exp(O(\nu))`$ niezależnie od małego $`\kappa`$. Na okręgu $`w^l\nu^{k-l}(2/\xi_0)^k\le1`$ dla $`l\ge0`$, a przy $`l=-1,-2`$ koszt jest co najwyżej $`(\nu/w)^2`$. Na pionie $`w^h(2/\xi_0)^k\le w`$. Iloraz $`|q/p|^k`$ kosztuje $`\exp(O(kc/\nu))`$. Wraz z $`\exp(y\xi-2cy^2)`$ wystarcza więc ustalone duże $`K`$.

Na pionie po §§2 i 15 zostaje $`|p|^{-3/2}`$, a na okręgu długość, pozostałe potęgi i sumowanie kosztują $`O(\log M)`$ jak w §15 etapu 82. Początek przesuwamy na wysokość 2 jak w §23 etapu 75 przez bezwzględną masę w §12.

## Etap 92. Ogony

### 21. Jednostajny koszt na osi i przesunięcie

*Strona 22 w PDF*

W §5 etapu 88 bierzemy $`\psi=A^{-2}`$. Na $`|\arg s|\le\pi/2+\psi`$ mamy $`\log|R(s)|\le C_D\nu`$ ze stałą niezależną od $`\kappa`$. Dla $`R_0`$ wystarcza tamten argument z $`cB^2=\epsilon_0\nu`$ i $`|Q(t)|\ge c_0(1+|t|/(DB))^2`$. Dla $`{\cal J}`$ w klinach po lewej od osi wystarcza §7. Obrót $`Y=e^{\mathrm{i}\psi}y`$ dla rzeczywistych $`u\ge1`$ i pion w zmiennej $`e^{\mathrm{i}\psi}s`$ są dopuszczalne jak w etapie 88, gdyż $`\psi<\pi/(2n_0)`$, a wszystkie bieguny poza zerem pozostają po lewej stronie obróconej osi. Dają

```math
 |{\cal P}(Y)|\le y^k\exp(O_D(\nu)),\qquad
 \Im x(Y)\ge c_3 A^{-2}\min(y,\sqrt{\nu y}) .
```

Przez $`Z_b\ge k^k\exp(-C_4\nu)`$ z §12 ze stałą niezależną od $`\kappa`$, całka do $`\nu`$ i ogon po podstawieniu $`\sqrt{\nu y}`$ kosztują poza $`\exp(O_D(\nu))`$ najwyżej

```math
 k^{-k}\left[\nu^{k+1}
     +2\nu^{-k-1}(A^2/c_3)^{2k+2}(2k+1)!\right].
```

Logarytm jest $`O(\nu)`$, gdyż $`k\sim d\nu/\ell`$ i $`k\log A=O(\nu)`$. Dostajemy $`|\Omega(u)|\le\exp(C_\Omega\nu)`$ przy $`|u|\ge1`$ przez sprzężenie. Na osi nadal $`|E|+|D|\le\exp(cu^2+4\nu)`$ jak w §16 etapu 82 przez §3 i $`(8U/c)^h\le\exp[(d+o(1))\nu]`$. Ustalamy $`C_T>C_\Omega+20`$, więc $`cT=C_T\nu`$ wystarcza do usunięcia ogonów.

Wracamy do $`y=b-1/\nu`$. Ogon $`\Phi,E,D`$ po dodaniu obu wag poza $`|u|\le\sqrt T`$ kosztuje w normie całkowej najwyżej $`\exp(-3\nu)`$. Z $`y\xi\le5b\nu<2\nu`$ nie zmienia to osłony w paśmie. Kładziemy

```math
 f(u)=\Phi(u)\Omega(u)e^{-2cu^2},\qquad G(x)=e^{-2cy^2}f(x+\mathrm{i} y).
```

Przy znaku dodatnim w unitarnej transformacie Fouriera z przesunięcia w pasie jak w §19 etapu 73 i z §§19–20 mamy

```math
 |\widehat G(\xi)|=e^{y\xi-2cy^2}|\widehat f(\xi)|\le\exp(-e/20),
 \qquad 3e/2\le\xi-\xi_0\le2e .
```

Przesunięcie jest dozwolone przy każdym ustalonym $`A`$, bo $`\Omega`$ ma skończoną masę bezwzględną w swojej reprezentacji na osi.

## Etap 92. Test energii

### 22. Sprzeczność w wąskim paśmie

*Strona 23 w PDF*

Niech $`b=\pi/8,\ y=b-1/\nu,\ N_*=\sqrt\nu,\ \eta=2K/A^2`$. Dla $`U_*(v)=\nu^{-9/4}G(v/N_*)`$ użyjemy następujących osłon z §12

```math
 \begin{aligned}
 Z_y/Z_b&\asymp1,\qquad (\mu_y+\xi_0)/\nu\to2\sqrt2,\\
 Z_y^{-1}&\int_0^\infty |W(x)|e^{-yx}
        (1+(x-\mu_y)^2/k)\,dx=O(1).
 \end{aligned}
```

Na wysokości co najmniej $`y`$ mamy $`|\Omega|=O(1)`$. Na zwartych przedziałach $`v>0`$ z definicji średniej przez resztę drugiego rzędu

```math
 \Omega(v/N_*+\mathrm{i} y)
   =(Z_y/Z_b)e^{\mathrm{i}\mu_y v/N_*}(1+O(k/\nu)).
```

Stosujemy §§20–21 etapu 73 przy $`a_0=\pi/4,\ \alpha_*=(\xi_0+7e/4)/\nu`$, połowie szerokości $`e/(4\nu)`$ i $`w_*=\nu^{-1/3}`$. Punkt stacjonarny $`v_*=\sqrt{a_0/[4(\alpha_*-2\eta b+\mu_y/\nu)]}`$ ma dodatnią skończoną granicę. Amplitudy mnożymy przez $`Z_y/Z_b`$, więc dolna granica pierwszego wkładu pozostaje dodatnią stałą razy $`w_*`$. Dalsze fazy zachowują odstęp pochodnych.

Przez §15 etapu 69 norma sygnału wynosi $`O(\eta^{-3/4})`$, bo $`\eta\nu\gg\log\nu`$ z ilorazem dążącym do nieskończoności. Poza pasmem iloczyn tej normy i normy transformaty testu wynosi

```math
 O\left(\frac{\eta^{-3/4}}{\sqrt\nu}(\nu/e)^2\right)
 =O_K\big(A^{3/2}\exp((-1+2\delta)A)\big)=o(w_*)
```

dla $`\delta<1/6`$. Dostajemy więc $`\nu^{-4}\int_{\text{pasmo}}|\widehat G|^2\ge c_6\nu^{-1/3}`$ jak w §16 etapu 82.

Ten wynik przeczy §21, bo z góry energia po przeskalowaniu wynosi najwyżej $`e\exp(-e/10)/\nu^4`$. Zatem dla dostatecznie dużych $`r`$ mamy naruszenie znaków z §1 na pewnym poziomie $`m`$ i przy $`i=n-j`$. Ponieważ dla $`2i\le m+h_0`$ znaki są znane, z $`m-i\ge n-h_0-s_1-1`$ wynika $`j\le s_1`$. Jak w §24 etapu 75

```math
 \begin{aligned}
 m(r)&\ge m(r-j)>m\ge M-h-1-j,\\
 h_0+2&\le\Delta<h+3+s_1=h_\star+3e/\ell+O(1).
 \end{aligned}
```

To kończy porównanie obu stron.

## Etap 92. Stałe

### 23. Domknięcie wyborów i przeliczenie błędu

*Strona 24 w PDF*

**Kolejność wyboru.** Najpierw ustalamy $`M_{\rm cut}`$ z §3 i $`D>100`$ z §7 na tyle duże, by wkład $`O(D^{-5})`$ w wyborze kąta był mniejszy od połowy głównego wyrazu na obu końcach, a wkład $`O(D^{-2})`$ w trzech osłonach pochodnych był mniejszy od $`10^{-5}/2`$. Ustalamy $`\epsilon_0>0`$ spełniające

```math
 \epsilon_0<10^{-4},\quad H_D\epsilon_0<d/10,\quad
 4C_P\epsilon_0<1/24,\quad C_9\epsilon_0<1/10 .
```

Stałe $`C_P,C_9`$ wykorzystują tylko powyższe docelowe osłony pochodnych oraz $`D`$.

Wybieramy $`a_1,a_2,S`$ w §11. Stałe potrzebne do dolnego oszacowania masy na $`k\le Z\le2k`$ można ustalić już przy $`S=5`$, biorąc najpierw $`a_1=1/2,\ a_2=3`$ w §10. Wymaga to $`5d_0<d\nu/10`$, co zapewniamy przy ostatecznym wyborze $`S\ge5`$ i $`\kappa`$. W §21 używamy $`C_T>C_\Omega+20`$ niezależnego od małego $`\kappa`$.

Teraz zmniejszamy $`\kappa>0`$. Zapewniamy zbieżność szeregów w §§4–5 i 16–17, osłony z §§7–8, warunki $`x'(d_0)>3/4,\ Sd_0<d\nu/10`$, zapas obrotu z §15, spadek z §17 i nierówności

```math
 (C_a+C_\xi)\kappa^2<1/24,\qquad C_8\kappa^2<\epsilon_0,\qquad
 K=\epsilon_0/\kappa^2\ge32C_T .
```

Wymagamy także, aby $`K`$ przekraczało stałe progi §§3 i 20. Po ustaleniu $`\kappa`$ bierzemy $`\delta=10^{-5}\kappa`$, a następnie dostatecznie duże $`A`$.

**Skala błędu.** Z $`A\nu=2(r-1),\ \nu=\pi\exp(2A)`$ wynika

```math
 \frac e\ell=\frac{\pi^{\delta/2}[2(r-1)]^{1-\delta/2}}
                    {A^{1-\delta/2}\ell}=o(r^{1-\delta/2}).
```

Obliczenia w bl92.py i weight92.py sprawdzają wybrane elementy konstrukcji. Nie potwierdzają jednostajności osłon ani całego dowodu.
