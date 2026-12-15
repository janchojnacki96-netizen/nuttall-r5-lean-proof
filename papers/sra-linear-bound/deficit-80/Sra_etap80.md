# Mniejszy błąd dzięki parze sprzężonych czynników

[Wersja ze składem matematycznym (PDF)](Sra_etap80.pdf) · [Źródło (TeX)](Sra_etap80.tex) · [Kod i instrukcja](README.md)

**Etap 80**  ·  15 grudnia 2026  ·  Suplement do etapów 75–79

Rozważamy minimalną liczbę całkowań $`m(r)`$ z etapu 75 §1 dla jądra $`S(t)=\Phi(\sqrt t)`$. Piszemy

```math
 R=\log r,\quad L=\log R,\quad D_r=(2r-m(r))RL/r,
 \quad y_0=\pi/\sqrt8,\quad d=y_0-1 .
```

**Twierdzenie warunkowe.** Przy przesłankach etapu 75 i z wykorzystaniem rachunku z etapów 76–79 dla całkowitych $`r\to\infty`$ dostajemy

```math
 \boxed{\displaystyle
 \begin{aligned}
 D_r={}&4Lz(L-\log y_0)+\frac{4dL+{\cal C}(L)}{R}\\
       &+\frac{4dL^2+C_{77}L+{\cal D}(L)}{R^2}+O(R^{-5/2}).
 \end{aligned}}
```

Pełne funkcje określa §15 etapu 79 wraz z jego §1. W porównaniu z resztą $`O(R^{-21/10})`$ z tamtej pracy zmniejszamy skalę błędu o czynnik $`R^{2/5}`$. Dla samego minimum odpowiada temu błąd $`O(r/(R^{7/2}L))`$.

**Metoda.** Zmieniamy wielomian w dodatniej wadze. Para sprzężonych czynników zeruje czwarty wyraz logarytmu i zachowuje wklęsłość w kwadracie części urojonej. W §4 przenosimy pochodne na funkcję wykładniczą przed wzięciem modułu. W §§8–9 wykorzystujemy ujemny wyraz kwadratowy, aby pokryć błąd zależny od położenia na konturze.

Pozostaje to projektem dowodu do niezależnego audytu. Brakuje formalizacji w Lean, jawnej stałej błędu i efektywnego progu. Argument nie używa RH i nie rozstrzyga jej prawdziwości.

## Etap 80. Okno

### 1. Para sprzężonych czynników

*Strona 2 w PDF*

Zachowujemy oznaczenia etapu 79 z nowym wyborem

```math
 K=A^{1/4},\qquad \delta=C_2/K^2,\qquad \eta=\delta/100.
```

Stałą $`C_2`$ wybierzemy dostatecznie dużą. W osłonach z $`O(V/K^2)`$ stałe są niezależne od $`C_2`$, a próg dla $`A`$ może od niej zależeć. Jak w §§5–7 etapu 79 przyjmujemy $`v=u_A,\ c=KV,\ k=h-1,\ a_*=4K+8/3-4v,\ d_3=8/3`$. Kładziemy

```math
 \begin{aligned}
 \theta&=\pi/8,\quad \gamma_j=\cos(j\theta),\qquad
 Q(z)=1+2\gamma_1 z/B+z^2/B^2,\\
 B&=\frac{2\gamma_3(a_*-\eta)}{3\gamma_2 d_3},\qquad
 \mu=\frac{(a_*-\eta)B^2}{\gamma_2},\qquad m'=\lfloor\mu V\rfloor,\\
 H&=2\mu\gamma_1/B+2Kv,\quad \xi_0=\xi_*+HV/\sqrt2,\\
 \xi&=\xi_0+PV,\qquad 3\delta/2\le P\le2\delta .
 \end{aligned}
```

Dla $`Y=x+x^2/(2\xi_0)`$ stosujemy

```math
 {\cal P}(Y)=Q(\partial_Y/\sqrt2)^{m'}Y^k,\quad
 W(x)=e^{-A^{-3}Y}{\cal P}(Y)Y'(x),\qquad x\ge0.
```

Definicje $`Z_\beta,\Omega`$ pozostają jak w §13 etapu 78. Mamy $`B\asymp K,\ \mu\asymp K^3`$ oraz $`2m'=o(k)`$, więc wszystkie współczynniki przy potęgach od $`k-2m'`$ do $`k`$ są dodatnie. W szczególności $`W(x)>0`$ dla $`x>0`$. Tutaj $`b=\pi/8,\ t_0=b/\sqrt2`$ jak w §7 etapu 79. Będziemy korzystać z $`K^2/A=K^{-2}`$, $`K^3\log A=o(A)`$ oraz $`m'/k=O(K^3\ell/A^2)`$.

## Etap 80. Normalizacja

### 2. Styczna do funkcji odwrotnej

*Strona 3 w PDF*

Niech $`R(z)=Q(z/\sqrt2)^{m'}=\sum a_j z^j`$ oznacza w §§2–4 wielomian, $`(k)_j=k!/(k-j)!`$ i $`\tau=A^{-3}`$. Dla $`\Re\omega>0`$ zachodzi dokładnie

```math
 \int_0^\infty e^{-\omega Y}{\cal P}(Y)\,dY
 =\frac{k!}{\omega^{k+1}}R(\omega),\qquad
 {\cal P}(Y)=Y^k\sum_j a_j (k)_jY^{-j}.
```

Wynika to z całkowania każdego wyrazu. Nie zastępujemy $`(k)_j`$ przez $`k^j`$, bo przy tym wyborze parametrów koszt $`m'^2/k`$ może przekroczyć budżet.

Dla $`b=\pi/8,\ y'=b\xi_0/\nu`$ bierzemy $`x_*,Y_*`$ z §7 etapu 79. Funkcja odwrotna $`x(Y)=\xi_0(\sqrt{1+2Y/\xi_0}-1)`$ jest wklęsła, a $`\alpha=b x'(Y_*)=k/Y_*`$. Zatem $`b x(Y)\le bx_*+\alpha(Y-Y_*)`$. Dodatniość daje

```math
 Z_b\ge e^{k-bx_*}\frac{k!}{(\alpha+\tau)^{k+1}}R(\alpha+\tau).
```

Jak w etapie 79 mamy $`\alpha/\sqrt2=t_v+O(1/A)`$, przy czym $`\alpha\to b`$. Ponieważ $`Q'/Q=O(1/B)`$ na dodatniej półosi, logarytm $`R(\alpha+\tau)`$ wynosi $`\mu V\log Q(t_v)+O(1+VK^2/A)`$. Z $`k\log\alpha+bx_*-k=k\log b+\nu[{\cal F}_{y'}(k/\nu)-(y'-1)]`$ otrzymujemy

```math
 \begin{aligned}
 \log(k!/Z_b)\le{}& k\log b+\nu[{\cal F}_{y'}(k/\nu)-(y'-1)]\\
 &-\mu V\log Q(t_v)+O(V/K^2).
 \end{aligned}
```

Tu $`k\tau=o(V/K^2)`$. W górnej półpłaszczyźnie mamy $`|\Omega|\le Z_0/Z_b\le e^{(3d+o(1))\nu}<e^\nu`$, bo $`Z_0=k!R(\tau)/\tau^{k+1}`$. Wykładnik kwadratowy zapewnia całkowitość $`\Omega`$.

## Etap 80. Średnia

### 3. Rozrzut stopni i częstotliwości

*Strona 4 w PDF*

Dla $`Y>0`$ nadajmy indeksom $`j`$ prawdopodobieństwa proporcjonalne do $`a_j(k)_jY^{-j}`$. Niech $`J`$ ma ten rozkład. Wtedy

```math
 \operatorname{Var}J\le C m'\min(1,BY/k).
```

Aby to wykazać, dobierzmy $`z>0`$ tak, by $`zY+zR'(z)/R(z)=k`$. Drugi składnik to średnia $`u`$ rozkładu pomocniczego z wagami $`a_jz^j/R(z)`$. Rośnie z $`z`$, gdyż jego pochodna po $`\log z`$ jest wariancją. Mamy $`z\asymp k/Y`$. Rozkład ten opisuje sumę $`m'`$ niezależnych zmiennych o wartościach $`0,1,2`$ z wagami proporcjonalnymi do $`1,\sqrt2\gamma_1 z/B,z^2/(2B^2)`$. Jego wariancja jest najwyżej $`m'`$, a także $`O(m'B/z)`$ dla $`z\ge B`$ przez drugi moment odległości od 2 dla jednego składnika.

Przejście do $`J`$ mnoży wagi przed normalizacją przez $`L_j=(k)_j/(k-u)^j`$. Iloraz $`L_{j+1}/L_j=(k-j)/(k-u)`$ daje maksimum przy $`\lceil u\rceil`$. W odległości do $`2\sqrt{m'}`$ od $`u`$ mamy $`L_j\ge e^{-O(m'/k)}\max L_j`$ przez sumowanie logarytmów. Ten odcinek ma pomocniczą masę co najmniej $`3/4`$. Zatem $`{\mathbb E}(J-u)^2`$ jest najwyżej stałą razy wariancja pomocnicza.

W §14 etapu 78 dla $`H_\beta=x(\beta-W'/W)`$ różniczkujemy

```math
 x\partial_x\log{\cal P}(Y)=(xY'/Y)(k-{\mathbb E}J).
```

Pochodna wynosi $`O(k/\xi_0+m'B/k)=o(1)`$, bo $`\partial_{\log Y}{\mathbb E}J=-\operatorname{Var}J`$ i $`Y'\le1+Y/\xi_0`$. Nadal $`H'_\beta\ge b/2`$, więc średnia i wariancja są $`O(k)`$ jak w §8 etapu 79.

## Etap 80. Obrót

### 4. Przeniesienie pochodnych

*Strona 5 w PDF*

Dla $`q=2c-p,\ r'=\nu/q,\ \omega=\tau+\xi_0/(2q)`$ w całce okna z §8 etapu 79 wyłączamy $`e^{-\xi^2/(4q)}`$ i przechodzimy na $`Y`$. Niech $`g(Y)=e^{-(\xi-\xi_0)x(Y)/(2q)}`$. Przez $`2m'<k`$ całkowanie przez części nie ma wyrazów brzegowych i daje

```math
 \int_0^\infty e^{-\omega Y}{\cal P}(Y)g(Y)\,dY
 =\int_0^\infty e^{-\omega Y}Y^k
   \sum_{j=0}^{2m'}\frac{R^{(j)}(\omega)}{j!}(-1)^j g^{(j)}(Y)\,dY .
```

Obracamy do $`Y=u/\omega`$ jak w §15 etapu 78. Dla ustalonego $`q`$ zanik wykładniczy przeważa wzrost pochodnych przy nieskończoności, co wynika też z reguły łańcuchowej i wzoru na $`x`$.

Dla $`|Z-Y|\le|Y|/2`$ mamy $`|\arg Z|\le2\pi/3`$ i $`|x(Z)|\le2|Z|`$. Ponieważ $`|q\omega|\ge\xi_0/2`$, oszacowanie Cauchy’ego daje

```math
 |g^{(j)}(Y)|\le j!(2|\omega|/u)^j \exp(C\delta Vu/\nu).
```

Każde zero $`z_i`$ wielomianu $`R`$ spełnia $`|\omega-z_i|\ge c_0(B+|\omega|)`$ przez jego kąt i $`\Re\omega>0`$. Z różniczkowania iloczynu

```math
 |R^{(j)}(\omega)|\le |R(\omega)|[C m'/(B+|\omega|)]^j.
```

Po całkowaniu względem $`u`$, przy $`\epsilon=C\delta V/\nu`$, dostajemy osłonę

```math
 \frac{k!|R(\omega)|}{|\omega|^{k+1}(1-\epsilon)^{k+1}}
 \sum_{j=0}^{2m'}\frac{(C'm')^j(k-j)!}{k!}.
```

Suma jest najwyżej 2 dla dużych $`A`$, bo $`m'=o(k)`$. Koszt $`\epsilon k`$ jest $`o(\delta V)`$.

## Etap 80. Wklęsłość

### 5. Kontrola na obu pionach

*Strona 6 w PDF*

Definiujemy dla $`\Re z\ge0`$, z logarytmem zerującym się w zerze,

```math
 \Psi(z)=a_*z^2-d_3z^3-(2\mu\gamma_1/B)z+\mu\log Q(z).
```

Oba zera $`Q`$ leżą ściśle po lewej stronie. Dla $`|z|<B`$ mamy

```math
 \log Q(z)=2\sum_{j\ge1}\frac{(-1)^{j+1}\gamma_j}{j}(z/B)^j.
```

Ponieważ $`\gamma_4=0,\ \mu\gamma_2/B^2=a_*-\eta,\ 2\mu\gamma_3/(3B^3)=d_3`$, na $`0\le x\le1`$ otrzymujemy

```math
 \Psi(x)=\eta x^2+O(K^{-2}),\qquad
 \Psi''(x)=2\eta+O(K^{-2}).
```

W obu resztach szereg zaczyna się od piątego wyrazu przed różniczkowaniem.

Niech $`w=x+B e^{\mathrm{i}\theta}`$, gdzie $`x\ge0`$. Dla każdego rzeczywistego $`u`$

```math
 \log|Q(x+\mathrm{i} u)|-\log Q(x)
 =\tfrac12\log(1+2\cos(2\arg w)s+s^2),\qquad s=u^2/|w|^2 .
```

Prawa strona jest wklęsła w $`s\ge0`$, gdyż dla $`a'=\cos(2\arg w)\ge1/\sqrt2`$ licznik drugiej pochodnej wynosi $`1-2(a')^2-2a's-s^2\le0`$. Część rzeczywista wielomianu stopnia trzy w $`\Psi(x+\mathrm{i} u)`$ jest afiniczna w $`u^2`$. Styczna w zerze daje więc dla $`0\le x\le1`$

```math
 \Re\Psi(x+\mathrm{i} u)\le\Psi(x)-\tfrac12\Psi''(x)u^2
 \le\Psi(x)+[-\eta+O(K^{-2})]u^2.
```

Po zwiększeniu $`C_2`$ zachowujemy ubytek co najmniej $`\eta u^2/2`$, jednostajnie dla wszystkich $`u`$.

## Etap 80. Wykładniki

### 6. Wspólny wykładnik i koszt nowego okna

*Strona 7 w PDF*

Stosujemy §§1–6 etapu 79 z $`\delta_a=C_2/\sqrt a`$. W (2) tamtej pracy bierzemy $`\eta_a=\delta_a/2`$. Reszty $`O(a^{-3})`$ w minimum i $`O(\ell/A^2)`$ przy przeliczeniu nadal są odpowiednio $`o(\delta_a/a^2)`$ i $`o(\delta/A)`$. Zachowujemy dodatnią pochodną z §5. Mamy więc znaki na drodze statycznej i w znanej części trójkąta, w tym

```math
 \Delta\ge h_0+2,\quad
 h_0=2\lfloor(\nu v-\delta V/\ell)/2\rfloor,\quad
 h=\lceil\nu v+\delta V/\ell\rceil,\quad s_1=h-h_0.
```

Zakładamy dla sprzeczności jak w §7 tamtej pracy nieujemne znaki na całym trójkącie do $`T_*=20\nu/c`$. Używamy jej osłon norm i śladów. Są jednostajne, bo $`c\le U`$, $`a\ge A/2`$ na rozważanych poziomach, a $`s_1+\log M+V/A=o(\delta V)`$.

Na obu konturach z §8 etapu 79 mamy z §4 po przywróceniu Gaussa górne ograniczenie modułu całki okna

```math
 \frac{k!}{Z_b}(2|q|/\xi_0)^k e^{-\xi^2\Re(1/q)/4}
 |R(\omega)|\exp[o(\delta V)].
```

Używamy $`|\omega|^{-1}\le A^3`$ dla ostatniej potęgi. Oznaczmy $`u=|r'|`$. Na całym konturze

```math
 \log|R(\omega)|\le C VK^3[1+\log(1+u/K)].
```

Dla $`u\le C_1 K`$, przy ustalonym $`C_1`$, dokładniej

```math
 \log|R(\omega)|=\mu V\log|Q(r')|+O_{C_1}(V(1+u)/K^2).
```

Istotnie $`\omega/\sqrt2=r'(1+O(1/A))+O(A^{-3})`$, zaś $`|Q'/Q|=O(1/B)`$ dla nieujemnej części rzeczywistej. Użyliśmy $`K^2/A=K^{-2}`$.

### 7. Wyznaczniki w głównej części konturów

*Strona 8 w PDF*

Piszemy $`z=-\nu/p,\ q=2c-p,\ r'=\nu/q`$. Jak w etapie 79 przyjmujemy $`\lambda=1`$ na okręgu oraz $`\lambda=0,\ D_j=0`$ na pionie. Na razie

```math
 u=|r'|\le C_1K,\quad D_j\le C_3K^3V,\qquad
 E_0=V(1+u^2)/K^2.
```

Stałe oszacowań mogą zależeć od $`C_1,C_3`$. Z §10 etapu 79 mamy $`|z|\le2u`$ oraz

```math
 |z-r'|+|\Re r'-\lambda|=O(Ku^2/A^2).
```

W §11 tamtej pracy sumę od czwartej potęgi ograniczamy osobno dla każdego $`u`$. Ponieważ $`u\le C_1 K`$, jej koszt wynosi

```math
 O(n(u/A)^4)=O(Vu^4/A)=O(E_0).
```

Niech $`F(z)=a_* z^2-d_3 z^3`$. Na okręgu z §6 etapu 79

```math
 \begin{aligned}
 (S_1-\xi^2/4)/\nu
   &=-4D_j-(H+\sqrt2 P)V+O(D_j/A+VK^2/A),\\
 S_1(z-r')/\nu
   &=4KV(r')^2+O(E_0).
 \end{aligned}
```

W pierwszym wierszu po pomnożeniu przez $`r'`$ bierzemy część rzeczywistą. Ponieważ ślady są rzeczywiste, człon $`O(D_j/A)`$ mnoży ograniczoną $`\Re r'`$ i pozostaje $`o(D_j)`$. Zastąpienie $`\Re r'`$ przez 1 przy $`D_j`$ kosztuje $`O(D_jKu^2/A^2)=o(D_j)`$. Drugi wiersz wynika z $`S_1=2\nu^2(1+O(1/A))`$ oraz $`z-r'=2K(r')^2/A^2+O(K^2u^3/A^4)`$. Zmiany w drugim i trzecim śladzie kosztują $`O(V[(u^2+u^3)/A+K(u^3+u^4)/A^2])=O(E_0)`$. Stąd

```math
 {\cal J}\le-4D_j+V\Re[F(r')-(H+\sqrt2 P)r']+O(E_0)+o(D_j).
```

### 8. Zachowanie ujemnego wyrazu kwadratowego

*Strona 9 w PDF*

Na pionie $`\Re z=-\Re r'=-Ku^2/A^2,\ |z|=u`$. Z dolnych osłon $`S_1,S_2`$ w §6 etapu 79 pierwszy składnik w $`{\cal J}`$ wynosi najwyżej $`-4KVu^2+O(VKu^2/A)`$, drugi najwyżej

```math
 -(8/3-4v)Vu^2+O(V[u^2/A+K^2u^4/A^4]).
```

Trzeci ma moduł po wzięciu części rzeczywistej $`O(VKu^4/A^2)`$. Mamy $`H=O(K^2)`$, więc $`(H+\sqrt2 P)\Re r'=O(K^3u^2/A^2)`$. Zatem końcowa osłona §7 obowiązuje również na pionie.

W §§9–10 etapu 79 nie zmienia się żaden czynnik poza środkiem okna oraz parametrami $`K,\delta`$. Resztę $`O(V(1+K^2)/A)`$ z rozwinięcia po $`y'`$ włączamy do $`O(V/K^2)`$. Mamy nadal

```math
 {\cal B}(l_0)/V=\pm\delta-F_0(t_v)+Ht_v+O(K^{-2})+o(\delta)
```

z plusem na okręgu i $`F_0(z)=F(z)-4Kz^2`$. Koszt zmiany stopnia w §9 etapu 79 jest najwyżej $`3D_j/2+o(\delta V)`$ po wyłączeniu $`2Kv\lambda V`$.

Łączymy §2 i §§6–7. W miejsce logarytmu czynnika liniowego z §10 etapu 79 wchodzi

```math
 \mu V\log|Q(r')/Q(t_v)|+O(E_0).
```

Znów $`4K(t_v^2-t_0^2)+2Kvt_v=0`$. Na $`|r'|\le C_1K`$ mamy $`|\Psi'|=O(K^2)`$, więc w $`\Psi`$ zmiana części rzeczywistej na $`\lambda`$ kosztuje $`O(K^3u^2/A^2)`$. Po odrzuceniu ujemnego wkładu od stopnia dostajemy wspólną osłonę z §9 poniżej.

## Etap 80. Jednostajność

### 9. Wybór stałych i pozostałe zakresy

*Strona 10 w PDF*

W zakresie §7, dla $`w'=\Im r'`$, wykładnik po przesunięciu, podzielony przez $`V`$, jest najwyżej

```math
 \begin{aligned}
 \pm\delta&+\Re\Psi(\lambda+\mathrm{i} w')-\Psi(t_v)+P(b-\sqrt2\lambda)\\
          &+O_{C_1,C_3}((1+(w')^2)/K^2)+o(\delta).
 \end{aligned}
```

Stałe w dużym $`O`$ są niezależne od $`C_2`$. Dla każdego ustalonego $`C_2`$ wystarcza $`\delta\le1`$, a wyrazy z $`s_1+1`$ traktujemy jako $`o(\delta V)`$. Przez §5 składnik kwadratowy wnosi $`-\eta(w')^2`$ z błędem tej samej postaci. Po ustaleniu $`C_1,C_3`$ możemy zwiększyć $`C_2`$, by cały błąd z dużego $`O`$ był co najwyżej $`\eta(1+(w')^2)/2`$. Jak w §12 etapu 79 wynik na obu konturach jest mniejszy niż $`-\delta/10`$.

**Dlaczego można tak wybrać stałe.** W dużym zakresie modułów $`p`$ w §13 etapu 79 dla $`D_j\le L_1U`$, gdzie $`L_1`$ jest ustalone i duże, po użyciu ogólnego oszacowania §6 dostajemy w jednostkach $`V`$

```math
 -2\lambda D_j/V-Ku^2+C K^3[1+\log(1+u/K)].
```

Wszystkie koszty środka okna poza logarytmem wielomianu są $`O(K^2)`$ po wyłączeniu zmiany stopnia. Wystarczy najpierw wybrać $`C_1`$ tak duże, by dla $`s\ge C_1`$ zachodziło $`s^2>C[1+\log(1+s)]+1`$. Potem wybieramy $`2C_3>C[1+\log(1+C_1)]+1`$. To pokrywa $`u>C_1K`$ albo $`D_j>C_3K^3V`$. Mamy $`K^3V=o(U)`$. Stała $`C`$ powyżej zależy od $`L_1`$, ale jest niezależna od $`C_1,C_2,C_3`$.

## Etap 80. Wniosek

### 10. Od transformaty do liczby całkowań

*Strona 11 w PDF*

Dla $`D_j>L_1U`$ z §13 etapu 79 wystarcza nadal $`-D_j/2+O(U)`$, bo $`u\le\nu/c`$ i $`K^3 V\log A=o(U)`$. Pozwala to ustalić $`L_1`$ przed wyborem stałych w §9. Dla małego $`|p|`$ w §14 etapu 79 mamy spadek $`-c_1K\nu`$ przy koszcie $`O(\nu+VK^3\log A)`$. W tych osłonach dolna granica wyznacznika z §§4–6 etapu 77 nadal działa. Używamy $`K\to\infty,\ c\le U`$ i $`a\ge A/2`$ w ruchomej części.

Z §6 na pionie pozostaje całkowalne $`|p|^{-3/2}`$, również dla $`|p|\to\infty`$. Stosujemy §14 etapu 79 z nowymi parametrami. Osłona $`|\Omega|\le e^\nu`$, nierówność $`(8U/c)^h\le e^{(d+o(1))\nu}`$ i $`cT_*=20\nu`$ wystarczają na ogonach. Przez §3 używamy dokładnej średniej wagi z wariancją $`O(k)`$. Wyciek $`O(A^{11/2}\delta^{-2}/\sqrt\nu)`$ nadal jest $`o(\nu^{-1/3})`$. Na tym samym paśmie co w §1 mamy więc sprzeczność osłony wykładniczej $`e^{-\delta V/20}`$ z dolną granicą energii z §14 etapu 79.

Zatem przy wyborze stałych w kolejności $`L_1,C_1,C_3,C_2`$

```math
 \begin{aligned}
 h_0+2&\le\Delta<h+3+s_1,\\
 \Delta&=\nu u_A+O(V/(\sqrt A\ell)).
 \end{aligned}
```

Ponieważ $`A\sim R/2,\ \ell\sim L`$, w §15 etapu 79 otrzymujemy błąd $`O(R^{-5/2})`$. To kończy argument. Błąd bezwzględny dopuszczony dla $`m(r)`$ nadal rośnie. Aby uzyskać kolejny wyraz przy $`R^{-3}`$, trzeba zejść poniżej jego skali i ponownie przeliczyć zmienną z siodła.

## Etap 80. Kontur

### 11. Drugi dowód oszacowania z §4

*Strona 12 w PDF*

Podajemy niezależny wariant kroku z §4. Niech $`q=2c-p,\ r'=\nu/q,\ \omega=\tau+\xi_0/(2q),\ a=(\xi-\xi_0)/(2q)`$. Po wyłączeniu $`e^{-\xi^2/(4q)}`$ pozostaje w liczniku średniej

```math
 \int_0^\infty e^{-\omega Y}{\cal P}(Y)e^{-a x(Y)}\,dY .
```

Przy $`\Re a>0`$ zachodzi

```math
 e^{-a x(Y)}=\sqrt{\frac{a\xi_0}{2\pi}}
 \int_0^\infty u^{-3/2}e^{-a\xi_0(u-1)^2/(2u)-aYu}\,du .
```

Dla dodatniego $`a`$ podstawiamy $`u=t/\sqrt{1+2Y/\xi_0}`$. W całce z wykładnikiem proporcjonalnym do $`-(t+1/t-2)`$ uśredniamy $`t^{-3/2}dt`$ z obrazem przez inwersję, co daje $`d(\sqrt t-1/\sqrt t)`$ i zwykłą całkę Gaussa. Przedłużenie wynika z lokalnej dominacji. Zamiana całek jest dozwolona przez zanik przy $`u=0,\infty`$ i $`\Re\omega>0`$.

Z §2 pojawia się $`k!R(w)/w^{k+1}`$, $`w=\omega+au`$. Przy wzroście $`u`$ rosną $`|w|`$ i $`|\arg w|`$, gdyż $`w=\tau+(\xi_0+(\xi-\xi_0)u)/(2q)`$. Dla $`\Re z\ge0`$ przy stałym module $`|Q(z)|`$ maleje z $`|\arg z|`$, a na stałym kierunku $`|Q(z)|/|z|^2`$ maleje z $`|z|`$, przez rozwinięcie kwadratu modułu. Zatem $`|R(w)/w^{k+1}|\le |R(\omega)|/|\omega|^{k+1}`$. Całka z modułu w powyższym wzorze przy $`Y=0`$ kosztuje $`\sqrt{|q|/\Re q}`$. Ponieważ

```math
 |\omega|^{-k-1}\sqrt{|q|/\Re q}
 \le(2|q|/\xi_0)^k A^6\xi_0/(2c),
```

otrzymujemy tę samą osłonę co w §6 z błędem $`O(\log A)`$ w wykładniku. W nierówności powyżej dla dwóch potęg stosujemy $`|\omega|^{-2}\le A^6`$, dla reszty $`|\omega|^{-1}\le 2|q|/\xi_0`$. Dla $`a=0`$ wystarczy §2. Skrypt subordination80.py sprawdza ten wariant numerycznie, a pair80.py sprawdza tożsamości wielomianowe.
