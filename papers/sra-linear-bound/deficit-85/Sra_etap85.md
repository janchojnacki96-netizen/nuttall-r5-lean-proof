# Przesunięty środek przybliżenia

[Wersja ze składem matematycznym (PDF)](Sra_etap85.pdf) · [Źródło (TeX)](Sra_etap85.tex) · [Kod i instrukcja](README.md)

**Etap 85**  ·  15 grudnia 2026  ·  Suplement do etapów 81–82

Zachowujemy definicje $`m(r),\Delta=2r-m(r),h_\star`$ oraz $`2(r-1)=\pi A e^{2A},\ \nu=\pi e^{2A},\ \ell=\log A`$ z etapu 82. Wszystkie wejścia analityczne są te same co w tamtej pracy.

**Twierdzenie warunkowe.** Istnieje stała $`\delta>0`$, przy której dla całkowitych $`r\to\infty`$

```math
 \boxed{\displaystyle
 |\Delta-h_\star|=O\left(\frac{\nu}{\ell}
                \exp(-\delta A^{2/3}/\ell)\right).}
```

W §10 wzmacniamy wykładnik do $`-\delta_*(A/\ell)^{2/3}`$. Dopuszczalny błąd bezwzględny rośnie. Nie uzasadnia on zaokrąglania $`h_\star`$ do liczby całkowitej. Dowód wymaga niezależnego audytu.

**Co ograniczało promień.** W §3 etapu 82 przybliża się $`\exp L(t)`$ wielomianem. Rozwinięcie wokół zera ma trudność przy rosnącym promieniu $`B`$. Na okręgu wyraz sześcienny w $`L`$ przesuwa maksimum $`\Re L`$ w poziomie nawet o rząd $`B^2/K`$, podczas gdy na konturach liczy się pas o stałej szerokości.

Przesuwamy więc środek rozwinięcia, zachowując miejsca styczności przy $`\pm\mathrm{i} B`$. Wybieramy także stopień z pochodnej pełnej funkcji w tych miejscach. Potrzebne osłony w pasie i na okręgu wynikają z tego samego warunku stacjonarności. Aby uzyskać ścisły zapas na okręgu, korzystamy z potęg ułamkowych w dwóch sektorach.

## Etap 85. Parametry

### 1. Dobór promienia i skali błędu

*Strona 2 w PDF*

W §§1–3 etapu 82 przyjmujemy

```math
 \begin{aligned}
 K&=A^{2/3},\quad B=K/\ell,\quad V=\nu/A^2,\quad c=KV,\\
 e&=\nu\exp(-\delta B),\qquad \tau=A^{-4}e/\nu,\\
 T&=100(B+10)\nu/c,\qquad v_0=h_\star/\nu-e/(\nu\ell).
 \end{aligned}
```

Stałą $`0<\delta<1`$ ustalimy w §4. Mamy

```math
 T=o(A^2),\quad cB^2=\nu/\ell^2,\quad cB^2=o(k),\quad
 \log e=2A-o(A),\quad k\sim d\nu/\ell .
```

W ostatnim wariancie etapu 81 §12 przy $`\sigma_a=C_0 e^{-2a}`$ mamy $`mp(A_m)/A_m=H_0(m)-O(A/\ell)=H_0(m)+o(e/\ell)`$. W całym trójkącie §1 etapu 82 zmiana $`H_0(m)`$ od $`h_\star`$ kosztuje $`o(e/\ell)`$. Stąd $`h_0+2\le\Delta`$, a niezbędne znaki na poziomach $`2i\le m+h_0`$ są znane, z zapasem. Dla drogi statycznej $`v_0`$ maleje przy dużym $`A`$, bo pochodna poprawki jest mniejsza od dowolnej ustalonej odwrotnej potęgi $`A`$. Stosujemy §2 etapu 82.

Z §3 tamtej pracy, również na $`|t|\le20B`$, dla $`U_L(t)=L(t)+4ct^2`$ mamy

```math
 \sup_{|t|\le 10B}|U_L^{(j)}(t)|=O(c B^{2-j}/\ell),\qquad j=0,1,2.
```

Istotnie $`B/K=1/\ell,\ B/A=o(1),\ c^2/\nu\le V,\ c/A\le V`$. Stosujemy tamto rozwinięcie, a następnie oszacowanie Cauchy’ego. Stałe są jednostajne przy $`\nu^{1/2}\le e\le \nu A^{-4}`$, co pozwala ustalić $`\delta`$ po ich wyborze. Na każdym stałym dysku $`L=O(c)`$.

## Etap 85. Geometria

### 2. Stacjonarność na przesuniętym okręgu

*Strona 3 w PDF*

Niech $`L'(\mathrm{i} B)=u+\mathrm{i} v`$. Przez §1 mamy $`u=O(c B/\ell)`$, $`v=-(8+o(1))c B`$. Definiujemy

```math
 a_0=Bu/v,\quad R_0=|\mathrm{i} B-a_0|,\quad
 N=(\mathrm{i} B-a_0)L'(\mathrm{i} B),\quad M'=\lfloor N\rfloor .
```

Wówczas $`|a_0|=O(B/\ell)`$, $`R_0\sim B`$ oraz $`N=-Bv-a_0u\sim8cB^2`$ jest rzeczywiste. Obie pochodne rzeczywiste funkcji

```math
 H(t)=\Re L(t)-N\log(|t-a_0|/R_0)
```

znikają przy $`t=\pm\mathrm{i} B`$. Wykorzystaliśmy rzeczywistość $`L`$ na osi rzeczywistej.

Piszmy $`x=\Re t,\ y=\Im t,\ H_0=\Re L(\mathrm{i} B)`$. Na $`|t-a_0|=R_0`$ zachodzi

```math
 \Re L(t)\le H_0-7c x^2 .
```

Istotnie $`y^2=B^2+2a_0x-x^2`$, więc część kwadratowa wynosi $`4cB^2+8ca_0x-8cx^2`$. Dla $`|x|\ge B/2`$ oba błędy od $`U_L`$ oraz wyraz liniowy w sumie kosztują $`O(cB^2/\ell)`$. Dla $`|x|\le B/2`$ na obu łukach mamy $`y'=O(1),\ y''=O(1/B)`$, zatem druga pochodna $`\Re U_L(x+\mathrm{i} y(x))`$ wynosi $`O(c/\ell)`$. Ponieważ pierwsza pochodna całej funkcji na łuku znika przy $`x=0`$, druga pochodna $`(-16+o(1))c`$ wystarcza.

### 3. Nierówność w pasie

*Strona 4 w PDF*

Oznaczmy

```math
 {\cal S}=\{|\Re t|\le2,\ |t|\le10B\},\qquad
 d(t)=\max(1/10,|t-a_0|/R_0).
```

Wówczas

```math
 \Re L(t)\ge H_0+N\log d(t)-100c,\qquad t\in{\cal S}.
```

Po odjęciu dwóch pierwszych wyrazów prawej strony i podzieleniu przez $`cB^2`$ dostajemy jednostajnie, dla $`s=|y|/B`$,

```math
 4s^2-4-8\log\max(1/10,s)+o(1).
```

Wyrażenie graniczne jest dodatnie poza $`s=1`$. Wystarcza to dla $`|s-1|\ge1/10`$ przez zwartość.

Dla $`|s-1|<1/10`$ logarytm nie jest obcięty. W tym obszarze $`H`$ z §2 spełnia

```math
 12c\le H_{yy}=-H_{xx}\le20c,\qquad H_{xy}=o(c).
```

Wynika to z $`L''(t)+N/(t-a_0)^2=-8c-8c/s^2+o(c)`$ oraz harmoniczności. Stosujemy wzór Taylora wzdłuż odcinka od $`\operatorname{sgn}(y)\mathrm{i} B`$ do $`t`$, korzystając ze stacjonarności. Mamy

```math
 H(t)-H_0\ge -10c x^2+6c(|y|-B)^2-o(c)|x|\,\big||y|-B\big|
           \ge -11c x^2 .
```

Ponieważ $`|x|\le2`$, otrzymujemy żądaną osłonę. Zastąpienie $`H`$ funkcją z obciętym logarytmem daje dodatkowo na całej płaszczyźnie

```math
 |N\log d(t)-N\log d(w)|=O(cB|t-w|).
```

## Etap 85. Potęgi ułamkowe

### 4. Zapas przy punktach styczności

*Strona 5 w PDF*

Wybierzmy stałą $`C_0\ge1`$ tak dużą, by $`|a_0|/B\le C_0/\ell`$ przez §1. Kładziemy

```math
 \begin{aligned}
 \gamma&=1-2C_0/\ell,\qquad \lambda_1=10^{-4},\qquad
 \delta=\lambda_1\exp(-2C_0)/8,\\
 Z_\pm(t)&=B+2\pm\mathrm{i} t,\qquad
 g(t)=\exp(-\lambda_1 Z_+(t)^\gamma)+\exp(-\lambda_1 Z_-(t)^\gamma),\\
 F(t)&=L(t)-10^4 c g(t).
 \end{aligned}
```

Stosujemy potęgi główne. Na dysku $`{\cal B}=\{|t-a_0|\le R_0\}`$ mamy $`|y|\le B+a_0 x/B`$ przez styczne z §2. Zatem $`\Re Z_\pm\ge2-|a_0 x|/B`$, $`|\Im Z_\pm|=|x|`$ i $`|Z_\pm|\ge1`$. W szczególności

```math
 |\arg Z_\pm|\le\pi/2+\arctan(|a_0|/B),\qquad
 \gamma|\arg Z_\pm|\le\pi/2 .
```

Stąd $`F`$ jest holomorficzna w otoczeniu dysku, $`|g|\le2,\ |g'|\le2\lambda_1`$ i $`|F'|=O(cB)`$ na dysku.

Na każdym stałym dysku $`\Re Z_\pm^\gamma=(1+o(1))B^\gamma`$ oraz $`B^\gamma\ge B\exp(-2C_0)`$, więc $`F-L=o(e)`$. Na $`{\cal S}\cap{\cal B}`$ mamy $`\Re Z_\pm\ge1`$, zatem $`|\Im Z_\pm^\gamma|\le|x|\le2`$ przez całkowanie po pionie. To daje $`\Re g\ge0`$, czyli $`\Re F\le\Re L`$.

## Etap 85. Wielomian

### 5. Błąd obcięcia wokół nowego środka

*Strona 6 w PDF*

Na brzegu $`{\cal B}`$ mamy

```math
 \Re F(t)\le H_0-1000c .
```

Dla $`|x|\ge100`$ wystarcza §2 i $`|g|\le2`$. Dla $`|x|\le100`$ mamy $`|y|=B+o(1)`$. Jedna z liczb $`Z_\pm`$ ma moduł co najwyżej 103, więc odpowiadająca jej wykładnicza ma część rzeczywistą co najmniej $`0{,}9`$. Druga wykładnicza ma moduł $`o(1)`$.

Definiujemy rzeczywisty wielomian

```math
 P(t)=\sum_{l=0}^{M'} \frac{(t-a_0)^l}{l!}
                    (\exp F)^{(l)}(a_0).
```

Niech $`E=P-\exp F`$ na $`{\cal B}`$ i $`E=P`$ poza dyskiem. Dla $`u=|t-a_0|/R_0`$ jak w §5 etapu 82 otrzymujemy

```math
 |E(t)|\le(M'+2)\exp(H_0-1000c)
 \begin{cases}
 u^{M'+1}&u\le1,\\
 u^{M'}&u>1.
 \end{cases}
```

Wewnętrzna osłona wynika z zasady maksimum po podzieleniu przez $`(t-a_0)^{M'+1}`$, a zewnętrzna z nierówności Cauchy’ego. W szczególności

```math
 \log |E(t)|\le H_0-900c+N\log d(t).
```

Na $`|t|\le B/4`$ mamy $`u\le1/4+o(1)`$, $`H_0\sim4cB^2`$ i $`N\sim8cB^2`$. Przez $`4-8\log4<-6`$ dostajemy $`|E(t)|\le\exp(-6cB^2)`$. Przy tym $`\Re F(t)\ge-cB^2`$ na tym mniejszym dysku przez §§1 i 4.

## Etap 85. Pochodne

### 6. Jednostajność w stopniu pochodnej

*Strona 7 w PDF*

Z §5 oraz $`|t-a_0|/R_0\le \max(1,|t|/B)(1+o(1))`$ mamy na całej płaszczyźnie

```math
 \log |P(t)|\le D(t)=5cB^2+9cB^2\log^+(|t|/B).
```

Niech $`D_*(t)=\Re L(t)`$ na $`{\cal S}`$, a poza tym obszarem $`D_*(t)=D(t)`$. Dla $`0\le l\le M'`$ połóżmy $`h_l=\max(B,|t|)l/M'`$. Przy $`|\zeta|\le C\tau,\ |w-t-\zeta|\le h_l`$ zachodzi

```math
 \log |P(w)|\le D_*(t)+O(l)+o(e).
```

Poza $`{\cal S}`$ wystarcza $`D(w)`$ przez $`cB\tau=o(e)`$. Dla $`t\in{\cal S}`$ wkład $`E(w)`$ szacujemy przez §§3 i 5, płacąc $`O(cB|t-w|)=O(l)+o(e)`$.

Gdy $`t\in{\cal S},\ w\in{\cal B}`$, dochodzi $`\exp F(w)`$. Dla $`|t-w|<1`$ mamy $`|\Re w|\le3`$, a dowód §4 daje nadal $`\Re F(w)\le\Re L(w)`$. Dla $`|t-w|\ge1`$ koszt $`O(c)`$ z $`|g(w)|\le2`$ mieści się w $`O(cB|t-w|)`$. Zatem zawsze

```math
 \Re F(w)\le\Re L(t)+O(c B|t-w|)
```

przez ograniczenia na $`F'`$ w $`{\cal B}`$ i na $`L'`$ na $`|t|\le10B`$.

## Etap 85. Waga

### 7. Osłony w oknie

*Strona 8 w PDF*

Ze wzoru Cauchy’ego w promieniach z §6, jak w §6 etapu 82, dostajemy dla każdej ustalonej stałej $`C>0`$

```math
 \sum_{l=0}^{M'}|P^{(l)}(t+\zeta)|[C(|t|+\tau)]^l
                    \frac{(k-l)!}{k!}\le\exp(D_*(t)+o(e)).
```

Po wyłączeniu wspólnego wykładnika wystarcza szereg geometryczny z ilorazem $`O(M'/k)=O(1/\ell)`$. Przez $`M'<k,\ \log(1/\tau)=4\ell+\delta B=o(e),\ k e/\nu=o(e)`$ otrzymujemy więc §6a etapu 82.

W §§7–9 tamtej pracy $`P`$ ma rzeczywiste współczynniki. Potrzebne są tam tylko osłona błędu względnego na stałych dyskach, $`F-L=o(e)`$, $`F=O(c)=o(k)`$ na takich dyskach oraz $`k\tau+c\tau=o(e)`$. Wynikają z §§1, 4 i 5. Po rozwinięciu $`R(z)=P(2\nu z/\xi_0)`$ w zerze, ze wzoru Cauchy’ego na promieniu 1 zachowujemy osłonę $`\sum_l |[z^l]R(z)|\tau^l\le\exp(O(c))`$. W całej górnej półpłaszczyźnie daje to

```math
 \log|\Omega|\le(k+1)(4\ell+\delta B)+O(k+c)\le (B+10)\nu.
```

Na wysokościach co najmniej $`b-1/\nu`$ wystarcza ograniczona masa bezwzględna z §9 etapu 82.

Przez §10 tamtej pracy mamy tę samą tożsamość z minimum dolnej fazy. Oba kontury przy $`|t|\le10B`$ leżą w $`{\cal S}`$, gdyż $`cB^2/\nu=1/\ell^2`$. W §11 etapu 82 nadal uzyskujemy pełne skrócenie $`{\cal G}`$ z kompensatą $`L`$.

## Etap 85. Ślady

### 8. Zanik drugiego momentu

*Strona 9 w PDF*

Trzeba zaostrzyć §13 etapu 82, bo teraz $`B^2/A\to\infty`$. W modelu §5 etapu 81 dla $`\epsilon=0`$ mamy $`{\cal B}(h)=h(1-h),\ {\cal D}(h)=1-2h`$, a więc

```math
 {\cal T}_2(1/2)=\int_0^{1/2}(1-6h+6h^2)\,dh=0.
```

W §12 etapu 82 dla $`x=\nu_j\in[\nu/2,\nu]`$, $`a_j=\frac12\log(x/\pi)`$, $`m'=x(a_j-v_0)`$ i indeksu $`xa_j/2`$ część modelu od drugiej potęgi ma zatem postać

```math
 \frac{x^3z^2}{a_j^2\nu^2}H_2(1/a_j,v_0)+
 \frac{x^4z^3}{a_j^2\nu^3}H_3(1/a_j,v_0,xz/(a_j\nu)).
```

Funkcje $`H_2,H_3`$ są analityczne w pobliżu zera. Istotnie współczynnik kwadratowy dzieli się przez $`1/a_j`$ z racji wykazanego zera przy każdym małym $`v_0`$. Zmiana skali jest analityczna jak w §12 tamtej pracy. Dla $`|t|\le10B`$ mamy $`|z|\le2|t|`$ i pochodna tego wyrażenia po $`x`$ wynosi

```math
 O((|z|^2+|z|^3)/A^2)=o(1).
```

Ponieważ $`B^3/A^2=\ell^{-3}`$, odzyskujemy dla obu wyznaczników łącznie zmianę

```math
 -2(1+\nu_j/\nu)D_j\Re z+o(D_j)+o(e).
```

Błąd pochodnej liniowej jest $`O(|z|/A)=o(1)`$, a przesunięcia indeksów o stałą kosztują $`O(1+|z|)=o(e)`$. Na okręgu $`\Re z=1+o(1)`$. Dalsze porównanie norm i stopni z §§12–13 etapu 82 daje te same ścisłe znaki wykładników.

## Etap 85. Zakończenie

### 9. Pozostałe moduły i sprzeczność

*Strona 10 w PDF*

Dla $`|t|>10B`$ mamy $`D_*(t)\le c|t|^2/2`$ przez $`5+9\log s\le s^2/2`$ dla $`s\ge10`$. W §14 etapu 82 przy dużym $`|p|`$ w sensie tamtej pracy wystarczają od razu zgrubne osłony, bo $`cB^2/U=A/\ell^2\to\infty`$. Dla $`|t|\le10B,\ D_j>\nu/2`$ wystarcza koszt $`O(cB^2)=o(\nu)`$. Przy małych $`|p|`$ spadek rzędu $`K\nu`$ dominuje przez

```math
 \sup_{|t|\le\nu/c} D(t)=O(cB^2\ell)=o(\nu).
```

Mamy $`c\le U,\ K\to\infty,\ T=o(A^2)`$ jak wymaga stosowanie wcześniejszych osłon.

Kończymy przez §§15–16 etapu 82. Dla ustalonego składnika początkowego korzystamy z osłony §7 na wysokości 2. Na rzeczywistej osi $`cT=100(B+10)\nu`$ pochłania koszt z §7 na ogonach. W teście z $`\eta=2c/\nu`$ mamy

```math
 \eta^{-3/4}(\nu/e)^2/\sqrt\nu
 =\exp(-A+o(A))=o(\nu^{-1/3}).
```

Pozostaje więc sprzeczność pomiędzy dolnym oszacowaniem energii w paśmie a osłoną $`\exp(-e/20)`$ na tym samym paśmie. Wynika stąd

```math
 h_0+2\le\Delta<h+3+s_1=h_\star+3e/\ell+O(1),
```

co dowodzi twierdzenia.

**Kontrola.** Plik guard85.py sprawdza symbolicznie równanie stacjonarności, część kwadratową na okręgu i zanik drugiego momentu. Dodatkowo próbuje osłony z §§2–5 na siatkach dla dziewięciu faz wielomianowych. Ta część testu korzysta z arytmetyki zmiennoprzecinkowej i nie zastępuje dowodu jednostajnych oszacowań.

## Etap 85. Wzmocnienie

### 10. Stopień proporcjonalny do rzędu wagi

*Strona 11 w PDF*

Istnieje stała $`\delta_*>0`$, dla której przy tych samych założeniach

```math
 \boxed{\displaystyle
 |\Delta-h_\star|=O\left(\frac{\nu}{\ell}
                \exp[-\delta_*(A/\ell)^{2/3}]\right).}
```

W §§1–9 bierzemy $`K=\kappa A^{2/3}\ell^{1/3},\ B=K/\ell`$ przy małej stałej $`\kappa>0`$. Wtedy $`cB^2=\kappa^3\nu/\ell`$ oraz $`M'/k\to8\kappa^3/d`$.

W §7 potrzebna jest jedna ustalona stała $`C`$ z §6a etapu 82. Można wziąć $`C=4`$, bo $`2\nu/\xi_0\to1/\sqrt2`$, przesunięcie to $`\zeta=2\nu\tau/\xi_0`$, a czynnik przy pochodnej to $`2|t+\zeta|`$. Stała $`C'`$ przy $`l`$ w §6 może być wybrana niezależnie od $`\kappa`$. Istotnie w pasie stałe Lipschitza dla $`L,F,N\log d`$ są najwyżej $`200cB`$ przez §§1–4, a $`cB h_l\le 10cB^2l/M'\le2l`$. Poza pasem przyrost $`D`$ jest najwyżej $`9cB^2(l/M'+4\tau/B)`$. Próg dla $`A`$ może zależeć od $`\kappa`$.

Zatem po wyłączeniu wspólnej osłony w §7 stosujemy dla $`l\ge1`$

```math
 \frac{l!}{(k-M')^l}
 \left(\frac{8\exp(C')M'}l\right)^l
 \le\left(\frac{8\exp(C')M'}{k-M'}\right)^l .
```

Ustalamy $`\kappa`$ tak małe, by granica ilorazu była poniżej $`1/2`$. W szczególności $`M'<k`$. Po tym wyborze ustalamy $`\delta`$ jak w §4 i $`\delta_*=\kappa\delta`$.

Mamy nadal $`T=o(A^2),\ cB^2=o(\nu),\ B^3/A^2=\kappa^3/\ell^2\to0`$. Przy małych $`|p|`$ w §9 koszt $`O(cB^2\ell)=O(\nu)`$ jest $`o(K\nu)`$. Dla $`\eta=2\kappa A^{-4/3}\ell^{1/3}`$ mamy $`\log(\eta^{-3/4})=O(\ell)`$, więc wyciek to $`\exp(-A+o(A))`$. Pozostałe osłony §§1–9 pozostają w mocy.
