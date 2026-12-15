# Test z funkcją wymierną

[Wersja ze składem matematycznym (PDF)](Sra_etap87.pdf) · [Źródło (TeX)](Sra_etap87.tex) · [Kod i instrukcja](README.md)

**Etap 87**  ·  15 grudnia 2026  ·  Suplement do etapów 81–82 i 85

Zachowujemy przesłanki i oznaczenia z etapu 82. W szczególności $`m(r)`$ jest minimalną liczbą całkowań, $`\Delta=2r-m(r)`$, a $`h_\star`$ wyznacza równanie z etapu 81. Piszemy

```math
 2(r-1)=\pi A e^{2A},\quad \ell=\log A,\quad \nu=\pi e^{2A}.
```

**Twierdzenie warunkowe.** Istnieje stała $`\delta>0`$, przy której dla całkowitych $`r\to\infty`$

```math
 \boxed{\displaystyle
 |\Delta-h_\star|=O\left(\frac{\nu}{\ell}
               \exp(-\delta A^{2/3})\right).}
```

Prawa strona nadal rośnie do nieskończoności. Wniosek nie uzasadnia zaokrąglania wyniku modelowego. Argument wymaga niezależnego audytu.

**Co zmieniamy.** W §10 etapu 85 stopień wielomianu jest mniejszy od $`k\sim d\nu/\ell`$, gdzie $`d=\pi/\sqrt8-1`$. To pozwala przenieść pochodne przez całkowanie przez części. Teraz wielomian będzie miał stopień rzędu $`\nu`$. Wprowadzamy mianownik o jeszcze wyższym stopniu, a wagę wyznaczamy z odwrotnej transformaty Laplace’a. Kontrolę całego pasma daje wzór z §11 etapu 80 po deformacji dwóch części drogi.

Mianownik ma też inne zastosowanie. Ustawiając kąt pary sprzężonych biegunów, wymuszamy jednocześnie dwa warunki stacjonarności na okręgu o środku zero.

## Etap 87. Parametry

### 1. Trzy stałe i dwie skale

*Strona 2 w PDF*

Dobierzemy kolejno dużą stałą $`D`$, dużą $`C`$ zależną od $`D`$ i małą $`\kappa>0`$. W §§1–3 etapu 82 kładziemy

```math
 \begin{aligned}
 B&=\kappa A^{2/3},\quad K=CB,\quad V=\nu/A^2,\quad c=KV,\\
 \epsilon_0&=C\kappa^3=cB^2/\nu,\quad e=\nu\exp(-10^{-5}B),
 \quad \tau=A^{-4}e/\nu,\\
 T&=100(B/\ell+10)\nu/c,\quad v_0=h_\star/\nu-e/(\nu\ell).
 \end{aligned}
```

Mamy $`T=o(A^2),\ cB=o(k),\ \log e=2A-o(A)`$. Stąd jak w §1 etapu 85 na mocy §12 etapu 81 zachowujemy znaki na poziomach odniesienia, dolne ograniczenie $`\Delta\ge h_0+2`$ i rachunek norm. Zakładamy dla sprzeczności znaki w trójkącie §1 etapu 82 aż do $`T`$.

Niech $`{\cal G},\alpha,z(t)=t/(1-\alpha t)`$ będą jak w §3 etapu 82. Kładziemy

```math
 L_0(t)=-{\cal G}(z(t))+({\cal G}'(0)+k\alpha)t+k\log(1-\alpha t).
```

Przez tamto rozwinięcie na $`|t|\le20B`$

```math
 L_0(t)=-4ct^2+O(V(|t|^2+|t|^3)).
```

Stała jest niezależna od naszych trzech stałych dla dostatecznie dużego $`A`$, bo $`K\le A,\ B/A\to0`$. Na $`|t|\le10B`$ dla $`j=0,1,2`$ pochodne reszty mają rozmiar $`O(cB^{2-j}/C)`$ przez wzór Cauchy’ego.

## Etap 87. Bieguny

### 2. Ustawienie kąta

*Strona 3 w PDF*

Przy $`0\le\theta\le\pi/4`$ definiujemy

```math
 \begin{aligned}
 Q(t)&=1+2\cos\theta\, t/(DB)+(t/(DB))^2,\quad m_d=\lfloor8cB^2\rfloor,\\
 \xi_0^2/(4\nu)&={\cal G}'(0)+k\alpha-m_d Q'(0),\qquad \xi_0>0,\\
 L(t)&=L_0(t)-m_d Q'(0)t,\qquad L_d(t)=L(t)+m_d\log Q(t).
 \end{aligned}
```

Gałąź logarytmu znika w zerze. Mamy $`\xi_0=2\sqrt2\nu+O(U+cB)`$, $`U=\nu/A`$, oraz $`L_d(0)=L_d'(0)=0`$. Wzór na $`L`$ z §3 etapu 82 obowiązuje z tym nowym $`\xi_0`$.

Wybieramy $`\theta`$ tak, by $`\Re L_d'(\mathrm{i} B)=0`$. Istotnie przez rozkład $`Q`$ na dwa czynniki

```math
 \log Q(t)=2\sum_{j\ge1}
       \frac{(-1)^{j+1}\cos(j\theta)}j(t/(DB))^j .
```

Stąd

```math
 \frac{\Re L_d'(\mathrm{i} B)}{cB}
 =O(1/C)-(16+o(1))\cos(3\theta)D^{-3}+O(D^{-5}).
```

Po wyborze dużego $`D`$ i dostatecznie dużego $`C`$ wartości w obu końcach przedziału mają przeciwne znaki. Jednocześnie dla $`j=0,1,2`$ możemy zapewnić

```math
 \sup_{|t|\le10B}|(L_d(t)+4ct^2)^{(j)}|\le10^{-5}cB^{2-j}.
```

Użyliśmy §1 i kosztu $`O(cB^{2-j}/D^2)`$ od szeregu zaczynającego się od drugiej potęgi. Ustalamy takie $`D>100,\ C`$. Nie zależą one od późniejszego wyboru małej $`\kappa`$.

## Etap 87. Wielomian

### 3. Zapas na okręgu o środku zero

*Strona 4 w PDF*

Bierzemy $`N=\mathrm{i} B L_d'(\mathrm{i} B)`$, $`M'=\lfloor N\rfloor`$, $`H_0=\Re L_d(\mathrm{i} B)`$. Wtedy $`N`$ jest rzeczywiste, $`|N/(cB^2)-8|\le10^{-5}`$, $`|H_0/(cB^2)-4|\le10^{-5}`$. Z §§2–3 etapu 85 z $`a_0=0`$ dostajemy dla $`x=\Re t`$

```math
 \begin{aligned}
 \Re L_d(t)&\le H_0-7cx^2 &&(|t|=B),\\
 \Re L_d(t)&\ge H_0+N\log\max(1/10,|t|/B)-100c &&(t\in{\cal S}),
 \end{aligned}
```

gdzie $`{\cal S}=\{|x|\le2,\ |t|\le10B\}`$.

Podajemy kontrolę stałych. Na okręgu przy $`|x|\ge B/2`$ koszt obu reszt to najwyżej $`2\cdot10^{-5}cB^2`$. Dla $`|x|\le B/2`$ mamy $`|y'|\le1,\ |y''|\le2/B`$ na obu łukach $`y=\Im t`$, więc druga pochodna kosztuje najwyżej $`4\cdot10^{-5}c`$ poza głównym wyrazem $`-16c`$. Pierwsza pochodna w zerze znika. W pasie przy $`s=|y|/B,\ |s-1|\ge1/10`$ funkcja $`4s^2-4-8\log\max(1/10,s)`$ przekracza $`0{,}07`$. Błąd w tych jednostkach to najwyżej $`5\cdot10^{-5}+o(1)`$. Dla $`|s-1|<1/10`$ funkcja $`H=\Re L_d-N\log(|t|/B)`$ spełnia $`12c\le H_{yy}=-H_{xx}\le20c,\ |H_{xy}|\le c`$ przez §2. Obie pierwsze pochodne znikają w $`\pm\mathrm{i} B`$, więc jak tam $`H-H_0\ge-11cx^2`$.

### 4. Od wielomianu do funkcji wymiernej

*Strona 5 w PDF*

Kładziemy $`\lambda_1=10^{-4}`$ oraz

```math
 \begin{aligned}
 F(t)&=L_d(t)-10^4c\sum_{\pm}\exp[-\lambda_1(B+2\pm\mathrm{i} t)],\\
 P(t)&=\sum_{l=0}^{M'} t^l[z^l]\exp F(z),\qquad
 R_0(t)=P(t)/Q(t)^{m_d}.
 \end{aligned}
```

Na $`|t|\le B`$ suma ma moduł najwyżej 2. Na okręgu przy $`|x|\le100`$ jedna część rzeczywista przekracza $`0{,}9`$, a drugi składnik ma moduł $`o(1)`$. W $`{\cal S}`$ części rzeczywiste są dodatnie. Stąd na okręgu $`\Re F\le H_0-1000c`$, na $`{\cal S}`$ mamy $`\Re F\le\Re L_d`$, a na każdym stałym dysku $`F-L_d=o(e)`$.

Z §5 etapu 85 dla błędu $`E=P-\exp F`$ na $`|t|\le B`$ i $`E=P`$ poza dyskiem dostajemy

```math
 \log|E(t)|\le H_0-900c+N\log\max(1/10,|t|/B).
```

Na $`|t|\le B/4`$ mamy $`|E|\le\exp(-6cB^2)`$, $`\Re F\ge-cB^2`$. W szczególności $`R_0(t)`$ na tym dysku równa się $`\exp(F(t)-m_d\log Q(t))`$ z błędem względnym $`O(\exp(-5cB^2))`$.

Na $`\Re t\ge0`$ mamy $`|Q(t)|\ge1`$. Dla $`t=\mathrm{i} y`$ wynika to z $`2\cos(2\theta)\ge0`$ przy drugiej potędze $`y/(DB)`$ w kwadracie modułu. Przy wzroście $`x`$ oba czynniki rosną w module. Na całej tej półpłaszczyźnie

```math
 \log|R_0(t)|\le D_0(t)=5cB^2+9cB^2\log^+(|t|/B).
```

## Etap 87. Półpłaszczyzna

### 5. Dwa oszacowania po przesunięciu

*Strona 6 w PDF*

Na $`\Re t\ge0`$ mamy jeszcze

```math
 \log|R_0(t)|\le H_D cB^2,\qquad H_D=5+9\log(2D).
```

Do $`|t|=2DB`$ wystarcza §4. Dalej $`|Q(t)|\ge(|t|/(2DB))^2`$, więc odejmujemy $`2m_d\log(|t|/(2DB))`$ od $`D_0`$, przy $`2m_d>9cB^2`$.

Niech $`D_*(t)=\Re L(t)`$ na $`{\cal S}`$, a poza tym obszarem $`D_*(t)=D_0(t)`$. Dla $`\Re t,\Re w\ge0`$ zachodzi z pewną stałą $`C_1`$ niezależną od $`\kappa`$

```math
 \log|R_0(w)|\le D_*(t)+o(e)+
          C_1\frac{cB^2}{\max(B,|t|)}|w-t|.
```

Poza $`{\cal S}`$ wystarcza $`\log(1+u)\le u`$ przy $`u\ge0`$ w osłonie §4. W $`{\cal S}`$ wystarczy koszt $`O(cB|w-t|)`$. Przez §§3–4 dla błędu $`E(w)`$ porównujemy obcięty logarytm z jego wartością w $`t`$, korzystając ze stałej Lipschitza $`10N/B`$. Dla $`\exp F(w)`$ przy $`|w|\le B`$ rzut $`t_0`$ punktu $`t`$ na dysk nadal należy do $`{\cal S}`$. Używamy $`\Re F(t_0)\le\Re L_d(t_0)`$ i $`|t-t_0|\le|t-w|`$. Pochodne $`F`$ na dysku oraz $`L_d`$ na $`|t|\le10B`$ są $`O(cB)`$. Pozostaje odjąć $`m_d\log|Q(w)|`$, którego stała Lipschitza na półpłaszczyźnie jest $`O(cB)`$ przez odległość obu zer od osi urojonej. W punkcie $`t`$ otrzymujemy więc $`\Re L(t)`$.

## Etap 87. Odwrotna transformata

### 6. Konstrukcja wagi

*Strona 7 w PDF*

Niech $`\beta_0=2\nu/\xi_0,\ R(s)=R_0(\beta_0 s)`$. Definiujemy rzeczywistą funkcję $`{\cal P}`$ przez rozkład na ułamki proste

```math
 \frac{k! R(s)}{s^{k+1}}=\sum_{\rho,j}\frac{b_{\rho,j}}{(s-\rho)^j},
 \qquad
 {\cal P}(Y)=\sum_{\rho,j} b_{\rho,j}\frac{Y^{j-1}}{(j-1)!}e^{\rho Y},\qquad Y\ge0.
```

Mamy $`\Re\rho\le0`$, a część wielomianowa rozkładu znika przez $`2m_d>M'`$. Zatem dla $`\Re s>0`$

```math
 \int_0^\infty {\cal P}(Y)e^{-sY}dY=\frac{k!R(s)}{s^{k+1}}.
```

Przez całkowanie po pionie $`\Re z=s>0`$ i zamknięcie w lewo dla $`Y>0`$

```math
 {\cal P}(Y)=\frac{k!}{2\pi}\int_{\mathbb R}
             \frac{e^{(s+\mathrm{i} v)Y}R(s+\mathrm{i} v)}
                  {(s+\mathrm{i} v)^{k+1}}\,dv .
```

Całka po lewym półokręgu znika dzięki stopniom wielomianów.

Załóżmy $`H_D\epsilon_0<d/10`$, co zapewnimy małym $`\kappa`$. Dla każdego ustalonego $`C_2>0`$ jednostajnie przy $`0<s\le C_2`$

```math
 |{\cal P}(Y)|\le k!e^{sY+o(k)}s^{-k}.
```

Istotnie do $`|z|\le\sqrt B`$ mamy $`\log|R(z)|\le O(cB^{3/2})=o(k)`$ przez §§2 i 4. Całka z $`|z|^{-k-1}`$ jest $`O(s^{-k})`$. Dalej §5 daje koszt $`\exp(H_D\epsilon_0\nu)`$, a całka od $`|v|\ge\sqrt B/2`$ jest najwyżej $`2(2/\sqrt B)^k=\exp(-(d/3+o(1))\nu)`$. Wystarcza $`s^{-k}\ge\exp(-O(k))`$ na tym zakresie.

### 7. Dodatniość w środku i normalizacja

*Strona 8 w PDF*

Przy $`a_1 k\le Y\le a_2 k`$ dla dowolnych stałych $`0<a_1<a_2`$ zachodzi wzór §7 etapu 82 z

```math
 f(z)=F(\beta_0 z)-m_d\log Q(\beta_0 z).
```

Na stałych dyskach ta funkcja wraz z trzema pochodnymi jest $`O(cB)=o(k)`$. Siodło $`s>0`$ rozwiązujące $`s(Y+f'(s))=k`$ leży w zwartym podprzedziale dodatniej półosi.

W całce §6 dla $`|v|\le1`$ zastępujemy $`R`$ przez $`\exp f`$ przez §4. W zmiennej $`u=v/s`$ zmiana wykładnika $`Yz+f(z)-k\log z`$ ma postać

```math
 -\tfrac12(k+s^2f''(s))u^2+O(k|u|^3)
```

przy zerze. Na całym tym odcinku spadek części rzeczywistej wynosi co najmniej $`k\log(1+u^2)/2-o(k)u^2`$. Pozostały czynnik w całce to $`du/(1+\mathrm{i} u)`$. Dla $`|v|\ge1`$ do $`|z|\le\sqrt B`$ wyłączamy połowę potęgi $`(s/|z|)^k`$ z wykładniczym zyskiem, a potem stosujemy §6. Całka Gaussa daje wzór i dodatniość.

Teraz stosujemy §§8–10 etapu 82. Osłonę z §6 bierzemy przy $`s=1/a_1`$ oraz $`s=k/Y`$ dla obu ogonów i $`s=\tau/2`$ dla całkowitej masy z tłumieniem $`\tau`$. W górnej półpłaszczyźnie

```math
 \log|\Omega|\le(k+1)\log(2/\tau)+O(k)\le(B/\ell+10)\nu.
```

Do normalizacji liniowej stosujemy dokładną transformatę z §6 i §4. Ponieważ $`cB\tau+k\tau=o(e)`$ oraz $`cB/\nu=o(1/\ell)`$, zachowujemy nierówność dla $`Z_b`$, wybór stycznej i tożsamość z minimum fazy. Teraz $`\lambda=b-p_*/(2\sqrt2)+O(p_*^2+1/A+cB/\nu)<b`$.

## Etap 87. Obrót

### 8. Dwa odcinki dla całki pomocniczej

*Strona 9 w PDF*

Na konturach z §11 etapu 82 niech $`q=2c-p,\ t=\nu/q,\ \xi=\xi_0+Pe,\ 3/2\le P\le2`$. Piszemy

```math
 \omega=\tau+\xi_0/(2q),\qquad a=(\xi-\xi_0)/(2q),\qquad
 \phi=\arg a,\qquad b_a=|a|\xi_0 .
```

Po wydzieleniu Gaussa i zmianie na $`Y=x+x^2/(2\xi_0)`$ całka przed normalizacją jest równa

```math
 \int_0^\infty e^{-\omega Y}{\cal P}(Y)e^{-a x(Y)}\,dY
 = k!\sqrt{\frac{a\xi_0}{2\pi}}\int_0^\infty
 u^{-3/2}e^{-a\xi_0(u-1)^2/(2u)}
               \frac{R(\omega+au)}{(\omega+au)^{k+1}}\,du .
```

To tożsamość z §11 etapu 80 oraz §6 powyżej. Wymiana całek jest dozwolona, bo $`\Re a,\Re\omega>0`$ i $`{\cal P}`$ ma wzrost co najwyżej wielomianowy przy ustalonych parametrach.

Dzielimy całkę w 1. Na obu częściach stosujemy $`u=1+v`$ lub $`u=(1+v)^{-1}`$, a następnie obrót $`v=e^{-\mathrm{i}\phi}s,\ s\ge0`$. Łuk nie napotyka biegunów. Dla $`u=1+v`$ mamy na całym sektorze $`\Re(av)\ge0`$. Dla odwrotności $`|u|\le1`$ i przez $`\Re q\ge c`$

```math
 \Re(\omega+au)\ge\tau+\frac{\xi_0 c}{2|q|^2}-\frac{e}{|q|}
 \ge\tau-O(e^2/(\nu c))\ge\tau/2.
```

W ostatnim kroku strata wynosi najwyżej $`e^2/(2\xi_0 c)`$, a $`e^2/(\nu c\tau)=A^4 e/c\to0`$. Gałęzie są jednoznaczne, gdyż $`\Re(1+v)>0`$. Na dużym łuku zachodzi $`\Re(av)\ge |v|\Re a`$, a $`(u-1)^2/u=v^2/(1+v)=v+O(1)`$. To uzasadnia obrót dla każdego $`q`$.

### 9. Jednostajność w całym paśmie

*Strona 10 w PDF*

Po obrocie czynnik $`|u^{-3/2}du|`$ jest co najwyżej $`2(1+s)^{-1/2}ds`$ na obu drogach, a

```math
 \Re\frac{a v^2}{1+v}
   =|a|s^2\frac{s+\cos\phi}{|1+se^{-\mathrm{i}\phi}|^2}
   \ge\begin{cases}0&s<1,\\ |a|s/4&s\ge1.\end{cases}
```

Na dłuższej drodze $`au=a+|a|s`$, a $`\Re(\omega\overline a)>0`$, więc $`|\omega+au|\ge|\omega|`$. Na drugiej $`|\omega+au|\ge|\omega|(1-O(e/\nu))`$ przez $`|q\omega|\ge\xi_0/2`$. Koszt obu mianowników poza $`|\omega|^{-k-1}`$ wynosi $`\exp(o(e))`$, bo $`ke/\nu=o(e)`$.

W §5 bierzemy $`w=\beta_0(\omega+au)`$. Mamy $`|w-t|\le 2\tau+2|a|(1+s)`$, gdzie $`|a|\le e|t|/\nu`$. Stąd z pewną stałą $`C_3`$ niezależną od $`\kappa`$

```math
 \log|R(\omega+au)|\le D_*(t)+o(e)+C_3\epsilon_0 e
        +O(cB |a|s)\,\mathbf1_{s\ge1}.
```

Można wziąć $`C_3=4C_1`$, gdyż $`2C_1cB\tau=o(e)`$ i $`|t|/\max(B,|t|)\le1`$. Ostatni koszt pochłania $`b_a s/16`$ przez $`cB=o(\nu)`$. Pozostała całka wraz z pierwiastkiem jest rzędu co najwyżej

```math
 O\left(\sqrt{b_a}
   \left(1+\int_1^\infty s^{-1/2}\exp(-b_as/16)\,ds\right)\right)
 =O(1+\sqrt{b_a}).
```

Istotnie po pomnożeniu przez $`\sqrt{b_a}`$ sama całka jest najwyżej $`4\sqrt\pi`$, również przy $`b_a\to0`$. Łączny koszt w logarytmie wynosi $`O(\log\nu)=o(e)`$, bo $`|t|\le\nu/c`$. Wobec $`|\omega|^{-k-1}\le\tau^{-1}(2|q|/\xi_0)^k`$ odzyskujemy §6a etapu 82 z jedynym dodatkowym kosztem $`C_3\epsilon_0 e`$ w wykładniku.

## Etap 87. Wykładniki

### 10. Część główna obu konturów

*Strona 11 w PDF*

Dla $`|t|\le10B`$ z §11 etapu 82 przy $`\lambda_0=1`$ na okręgu i $`\lambda_0=0`$ na pionie mamy

```math
 \Re t=\lambda_0/(1+4\lambda_0 c/\nu)+c|t|^2/\nu.
```

Wybieramy $`\epsilon_0<10^{-4}`$. Wówczas $`t\in{\cal S}`$ i $`\Re t\ge\lambda_0-o(1)`$. Zatem po skróceniu $`L`$ z pełną fazą otrzymujemy

```math
 -(\xi^2-\xi_0^2)\Re t/(4\nu)\le-\sqrt2\,Pe\lambda_0+o(e).
```

Korzystny znak wystarcza pomimo stałego rozmiaru wyrazu $`cB^2/\nu`$.

Na okręgu dla $`D_j\le\nu/2`$ mamy $`|z|\le2|t|`$, $`\Re z=1-c|z|^2/\nu\ge1-400\epsilon_0`$. W §8 etapu 85 koszt pochodnej po $`x`$ od wyższych śladów to $`O(B^2/A^2+B^3/A^2)=o(1)+O(\kappa^3)`$, ze stałą niezależną od $`\kappa`$. Bierzemy $`\kappa`$ tak małe, by koszt $`O(\kappa^3)`$ dla obu śladów był poniżej $`1/4`$. Ponieważ $`3(1-400\epsilon_0)-1/4>5/2`$, spadek od obu wyznaczników wynosi więc co najmniej $`5D_j/2-o(e)`$. Pokrywa to wzrost od normy i zmiany potęgi, który wynosi najwyżej $`(1+d+o(1))D_j+o(e)`$ przez §§12–13 etapu 82.

Jak w §13 etapu 82 po normalizacji i przesunięciu mamy zatem jako osłony wykładnika podzielonego przez $`e`$

```math
 1+3(b-\sqrt2)/2+C_3\epsilon_0+o(1),\qquad
 -1+2b+C_3\epsilon_0+o(1).
```

Przy $`C_3\epsilon_0<1/20`$ obie są poniżej $`-1/10`$.

## Etap 87. Zakończenie

### 11. Pozostałe moduły i wybór stałych

*Strona 12 w PDF*

Odnotujmy zmiany w §§14–16 etapu 82. Teraz $`\xi=2\sqrt2\nu+O(U+cB)`$ i $`|L(t_*)|=O(cB)`$ w punkcie stycznej. Zatem należy dodać $`O(cB)`$ do kosztów $`O(U)`$ w §14 tamtej pracy. Przy dużych $`|p|`$ w jej znaczeniu po wydzieleniu składnika $`D_*(t)`$ mamy osłonę

```math
 -\lambda_0 D_j/2-c|t|^2+O(U+cB)+C_3\epsilon_0 e+o(e).
```

Dla $`|t|>10B`$ wystarcza $`D_*(t)\le c|t|^2/2`$, bo $`cB^2=\epsilon_0\nu\gg U+cB`$ z ilorazem dążącym do nieskończoności. Dla $`D_j>\nu/2,\ |t|\le10B`$ mamy $`|D_*(t)|=|\Re L(t)|\le C_4\epsilon_0\nu`$ z §2, ze stałą niezależną od $`\kappa`$. Wybieramy $`C_4\epsilon_0<1/10`$. Przy małych $`|p|`$ koszt $`O(cB^2\ell)=O(\nu\ell)`$ jest $`o(K\nu)`$, więc wystarcza ubytek §14.

Wymagania §§6, 10–11 dotyczą tylko górnych ograniczeń na $`\kappa`$ przy ustalonych $`D,C`$. Po ustaleniu $`\kappa`$ stosujemy §§15–16 etapu 82 z osłoną masy z §7 oraz $`cT=100(B/\ell+10)\nu`$. Koszt wycieku jest $`\exp(-A+o(A))`$. Jak tam sprzeczność osłony wykładniczej na paśmie z dolną granicą energii daje

```math
 h_0+2\le\Delta<h+3+s_1=h_\star+3e/\ell+O(1).
```

To dowodzi twierdzenia z $`\delta=10^{-5}\kappa`$.

**Powrót do zmiennej fizycznej.** Z §1 etapu 83 przy $`R=\log r,\ L=\log R`$ oraz $`A\sim R/2`$ istnieje $`\delta'>0`$, dla którego

```math
 |D_r-{\cal A}(1/L,L/R)|=O(\exp(-\delta' R^{2/3})).
```

Skrypt rat87.py kontroluje tożsamości i cztery przykładowe całki z §§8–9. Jednostajność w parametrach pozostaje częścią argumentu analitycznego.
