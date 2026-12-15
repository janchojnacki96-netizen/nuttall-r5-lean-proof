# Usunięcie wyrazu sześciennego z fazy

[Wersja ze składem matematycznym (PDF)](Sra_etap88.pdf) · [Źródło (TeX)](Sra_etap88.tex) · [Kod i instrukcja](README.md)

**Etap 88**  ·  15 grudnia 2026  ·  Suplement do etapu 87

Przyjmujemy przesłanki i oznaczenia etapów 81–82. Dla minimalnej liczby całkowań $`m(r)`$ piszemy

```math
 \Delta=2r-m(r),\qquad 2(r-1)=\pi A e^{2A},\qquad
 \nu=\pi e^{2A},\qquad \ell=\log A .
```

Próg $`h_\star`$ pozostaje określony równaniem z §12 etapu 81.

**Twierdzenie warunkowe.** Dla całkowitych $`r\to\infty`$ mamy przy $`\delta=10^{-5}`$

```math
 \boxed{\displaystyle
 |\Delta-h_\star|=O\left(\frac{\nu}{\ell}
              \exp(-\delta A^{69/100})\right).}
```

W etapie 87 potęga wynosiła $`2/3`$. W §§9–12 wzmacniamy wynik do $`3/4`$ z mniejszą stałą dodatnią w wykładniku. Nadal nie uzyskujemy błędu bezwzględnego pozwalającego na zaokrąglanie. Argument wymaga niezależnego audytu.

**Co ograniczało poprzednią konstrukcję.** Przy zwiększeniu promienia $`B`$ powyżej $`A^{2/3}`$ wyraz sześcienny w logarytmie okna może kosztować więcej niż $`\nu`$. Wydzielamy go za pomocą iloczynu Blaschkego o module 1 na osi urojonej. Powstały wyraz liniowy uwzględniamy w środku pasma.

Dwie dalsze trudności dotyczą całek. Aby zachować zakres argumentu jądra $`T=o(A^2)`$, na ogonach rzeczywistej osi obracamy drogę w zmiennej wagi. Przy przesuwaniu jej transformaty w pobliżu osi urojonej wykorzystujemy zanik trzeciego rzędu na drogach pomocniczych z etapu 87.

## Etap 88. Parametry

### 1. Dwa promienie i współczynniki fazy

*Strona 2 w PDF*

Kładziemy

```math
 \begin{aligned}
 B&=A^{69/100},\quad R_1=A^{3/4},\quad U=\nu/A,\quad V=\nu/A^2,\\
 c&=\epsilon_0\nu/B^2,\quad K=c/V,\quad T=C_T\nu/c,\\
 e&=\nu\exp(-10^{-5}B),\quad \tau=A^{-4}e/\nu .
 \end{aligned}
```

Ustalamy najpierw duże $`D`$ z §3, potem małe $`\epsilon_0>0`$, na końcu duże $`C_T`$ z §5. Mamy $`K\to\infty,\ c\le U,\ T=o(A^2)`$. Przyjmujemy jak w §1 etapu 87

```math
 \begin{aligned}
 v_0&=h_\star/\nu-e/(\nu\ell),\quad h_0=2\lfloor\nu v_0/2\rfloor,\\
 h&=\lceil h_\star+e/\ell\rceil,\quad k=h-1,\quad s_1=h-h_0,\quad
 m_0=2(r-1)-h_0.
 \end{aligned}
```

Ponieważ $`\log e=2A-o(A)`$, działają §§1–2 etapu 82 z uzasadnieniem z §1 etapu 85. Mamy $`\Delta\ge h_0+2`$ i zakładamy dla sprzeczności znaki w trójkącie do $`T`$.

Niech $`{\cal G},\alpha=2c/\nu,\ z=t/(1-\alpha t),\ L_0`$ będą jak w §1 etapu 87. Na $`|t|\le20B`$ mamy

```math
 L_0(t)=(-4c+O(V))t^2+a_3t^3+o(\nu),
 \qquad a_3=[t^3]L_0=(8/3+o(1))V .
```

Istotnie w $`{\cal G}=-2\log\det(I-zJ_n/\nu)`$ współczynniki od pierwszego do trzeciego to $`2\nu+O(U),\ O(V),\ (-8/3+o(1))V`$ przez §12 etapu 78 przy zerze i $`h_0/\nu\sim d/\ell`$, gdzie $`d=\pi/\sqrt8-1`$. Wystarcza tam sumowanie do połowy i dodatkowe $`O(h_0)`$ pozycji jak w §4 tamtej pracy.

## Etap 88. Czynnik wymierny

### 2. Bieguny w lewej półpłaszczyźnie

*Strona 3 w PDF*

Uzupełnijmy oszacowanie §1. Od czwartej potęgi w $`{\cal G}`$ koszt to $`O(\nu B^4/A^3)=o(\nu)`$ przez normę $`O(U)`$ macierzy w odpowiedniej bazie. Wstawiając $`z=t/(1-\alpha t)`$ do trzech pierwszych potęg, mamy $`\alpha B=o(1)`$. Koszt wyrazów od czwartego, wraz z logarytmem w $`L_0`$, to

```math
 O((\nu\alpha^3+V\alpha^2+V\alpha+k\alpha^4)B^4)=o(\nu).
```

Przy trzeciej potędze użyliśmy $`\nu\alpha^2=o(V)`$.

Definiujemy

```math
 \begin{aligned}
 m_b&=\lfloor 3a_3R_1^3/4\rfloor,\quad u=t/R_1,\\
 {\cal J}(t)&=\left(\frac{1-u+u^2}{1+u+u^2}\right)^{m_b},
 \qquad H(t)=\log{\cal J}(t)\quad (|t|<R_1).
 \end{aligned}
```

Gałąź znika w zerze. Zera mają argumenty $`\pm\pi/3`$, a bieguny $`\pm2\pi/3`$. Odbicie względem osi urojonej daje $`|{\cal J}|\le1`$ na prawej półpłaszczyźnie i równość na jej brzegu. Na $`|t|\le R_1/2`$

```math
 H(t)=-2m_b u+4m_b u^3/3+O(m_b|u|^5).
```

Wobec $`V B^5/R_1^2=\nu A^{-1/20}`$ oraz błędu zaokrąglenia $`O(B^3/R_1^3)`$ mamy

```math
 \widetilde L_0(t)=L_0(t)-H(t)+H'(0)t=-4ct^2+o(\nu)
 \quad(|t|\le20B).
```

Na $`|t|\le10B`$ błąd po $`j=0,1,2`$ pochodnych jest $`o(cB^{2-j})`$ przez wzór Cauchy’ego przy ustalonym $`\epsilon_0`$.

## Etap 88. Przybliżenie

### 3. Powrót do konstrukcji z etapu 87

*Strona 4 w PDF*

Niech $`Q(t)=1+2\cos\theta\,t/(DB)+(t/(DB))^2`$, $`m_d=\lfloor8cB^2\rfloor`$. Wybieramy dodatni środek $`\xi_0`$ i fazy

```math
 \begin{aligned}
 \xi_0^2/(4\nu)&={\cal G}'(0)+k\alpha+H'(0)-m_d Q'(0),\\
 L&=L_0+[H'(0)-m_dQ'(0)]t,\qquad \widetilde L=L-H,\\
 L_d&=\widetilde L+m_d\log Q
     =\widetilde L_0+m_d(\log Q-Q'(0)t).
 \end{aligned}
```

Stąd $`\xi_0=2\sqrt2\,\nu+O(U+cB+VR_1^2)`$. Wyrazy w błędzie są $`o(k)`$, bo $`k\sim d\nu/\ell`$.

W §2 etapu 87 zastępujemy $`L_0`$ przez $`\widetilde L_0`$. W równaniu dla $`\Re L_d'(\mathrm{i} B)/(cB)`$ zamiast $`O(1/C)`$ mamy $`o(1)`$. Dla ustalonego dostatecznie dużego $`D>100`$ dostajemy $`\theta\in[0,\pi/4]`$ i tamte trzy osłony z $`10^{-5}`$. Z §§3–5 tej pracy otrzymujemy $`F,P,R_0=P/Q^{m_d}`$ oraz $`D_0`$. Na $`\Re t,\Re w\ge0`$

```math
 \log |R_0(w)|\le \widetilde D_*(t)+o(e)
                 +C_1\frac{cB^2|w-t|}{\max(B,|t|)} .
```

Tu $`\widetilde D_*=\Re\widetilde L`$ w $`{\cal S}=\{|\Re t|\le2,\ |t|\le10B\}`$, poza nim $`\widetilde D_*=D_0`$. Stała $`C_1`$ jest niezależna od $`\epsilon_0`$, bo osłony pochodnych w §2 etapu 87 mają ustalone stałe. Zachowujemy też $`\log|R_0|\le H_D cB^2`$ w prawej półpłaszczyźnie, gdzie $`H_D=5+9\log(2D)`$.

## Etap 88. Odwrotna transformata

### 4. Waga i normalizacja

*Strona 5 w PDF*

Przyjmijmy $`\beta_0=2\nu/\xi_0,\ R(s)=R_0(\beta_0 s){\cal J}(\beta_0 s)`$. Definiujemy $`{\cal P}`$ przez ułamki proste funkcji $`k! R(s)/s^{k+1}`$ jak w §6 etapu 87. Iloczyn $`{\cal J}`$ dodaje jednakowe stopnie w liczniku i mianowniku. Wszystkie bieguny poza zerem mają argument bezwzględny co najmniej $`2\pi/3`$. Dla $`Y\ge0`$ i $`\Re s>0`$ działają tamte wzory transformacji i odwracania.

Wybieramy $`H_D\epsilon_0<d/10`$. W całce odwrotnej na pionie o ograniczonej dodatniej części rzeczywistej przy $`|s|\le\sqrt B`$ stosujemy $`|{\cal J}|\le1`$ i $`\log|R_0(\beta_0 s)|\le O(cB^{3/2})=o(k)`$ jak tam. Dalej koszt $`\exp(H_D\epsilon_0\nu)`$ pochłania

```math
 2(2/\sqrt B)^k=\exp[-(69d/200+o(1))\nu].
```

W §7 etapu 87 używamy na stałych dyskach

```math
 f(s)=F(\beta_0s)-m_d\log Q(\beta_0s)+H(\beta_0s).
```

Przybliżenie $`R=\exp f`$ zachowuje błąd względny z §4 tamtej pracy. Funkcja $`f`$ wraz z trzema pochodnymi jest $`O(cB+VR_1^2)=o(k)`$. To wystarcza do dowodu siodłowego i dodatniości w środku.

Dla $`Y=x+x^2/(2\xi_0)`$ bierzemy wagę $`e^{-\tau Y}{\cal P}(Y)dY`$ oraz $`Z_\beta,\Omega`$ jak w §7 etapu 82. Zachowujemy jego §§8–10, bo $`f(s)=L(\beta_0s)+o(e)`$ na stałych dyskach i $`(k+cB+VR_1^2)\tau=o(e)`$. W szczególności $`\lambda=b-p_*/(2\sqrt2)+o(1/\ell)<b`$, gdzie $`b=\pi/8,\ p_*\sim d/\ell`$. Tożsamość z minimum używa pełnego $`L`$ z §3.

## Etap 88. Ogony

### 5. Obrót w całce na rzeczywistej osi

*Strona 6 w PDF*

Pokażemy $`|\Omega(u)|\le\exp(C_5\nu)`$ dla rzeczywistych $`|u|\ge1`$. Niech $`\psi=1/A`$. W sektorze $`|\arg s|\le\pi/2+\psi`$ mamy $`\log|R(s)|\le O_D(\nu)`$. Istotnie

```math
 |Q(t)|\ge c_0(1+|t|/(DB))^2
```

w tym sektorze przez oddalenie kierunków zer. Dla $`P`$ stosujemy osłonę $`D_0(t)`$ z dowodu §4 etapu 87 i $`2m_d>9cB^2`$. Dla $`{\cal J}`$ w dodatkowych klinach $`\pi/2\le|\arg t|\le\pi/2+\psi`$ odległość od każdego zera i bieguna wynosi co najmniej $`c_1(R_1+|t|)`$. Pochodna kątowa $`\log|{\cal J}|`$ jest tam $`O(m_b)`$, więc koszt to $`O(m_b\psi)=o(\nu)`$.

Dla $`u\ge1`$ obracamy $`Y=e^{\mathrm{i}\psi}y`$. W całce odwrotnej bierzemy $`s=e^{-\mathrm{i}\psi}(\sigma+\mathrm{i} v),\ \sigma=k/y`$. Zamknięcie w lewo w zmiennej $`e^{\mathrm{i}\psi}s`$ obejmuje wszystkie bieguny. Jak w §6 etapu 87

```math
 |{\cal P}(Y)|\le k!\exp(k+O_D(\nu))(y/k)^k\le y^k\exp(O_D(\nu)).
```

Obrót w $`\Omega`$ jest dozwolony przez $`e^{-\tau Y}`$, położenie biegunów w rozkładzie $`{\cal P}`$ i $`\Im x(Y)\ge0`$. Mamy $`\Im x(Y)\ge c_2\psi\min(y,\sqrt{\nu y})`$ z $`x(Y)=\xi_0(\sqrt{1+2Y/\xi_0}-1)`$. Po wyłączeniu $`\exp(O_D(\nu))`$ całka do $`\nu`$ kosztuje najwyżej $`\nu^{k+1}`$, dalej przez $`t=\sqrt{\nu y}`$ najwyżej $`2\nu^{-k-1}(A/c_2)^{2k+2}(2k+1)!`$. Dzielimy przez $`Z_b\ge k^k e^{-O(k)}`$. Wystarcza $`k\log A=O(\nu)`$. Dla $`u\le-1`$ stosujemy sprzężenie.

## Etap 88. Obrót

### 6. Kontrola iloczynu przy przesunięciu

*Strona 7 w PDF*

Na pionie i okręgu z §11 etapu 82 kładziemy $`q=2c-p,\ t=\nu/q,\ \xi=\xi_0+Pe,\ 3/2\le P\le2`$. W §8 etapu 87 mamy nadal $`\Re q\ge c,\ A^4e/c\to0`$. Przy

```math
 \omega=\tau+\xi_0/(2q),\quad a=(\xi-\xi_0)/(2q),\quad
 v=e^{-\mathrm{i}\arg a}s,\quad u=1+v\ \text{lub}\ (1+v)^{-1}
```

cała deformacja zachowuje $`\Re(\omega+au)\ge\tau/2`$. Nowe bieguny leżą po lewej. Obie osłony $`|\omega+au|^{-k-1}`$ z §9 tamtej pracy zachowują koszt $`o(e)`$ poza $`|\omega|^{-k-1}`$.

Niech $`w=\beta_0(\omega+au),\ w_0=\beta_0(\omega+a)`$. Stąd

```math
 w_0=t+\beta_0\tau+\frac{\xi-\xi_0}{\xi_0}t,\qquad
 |w-w_0|\le2|a|s .
```

Dla $`t\in{\cal S}`$ na odcinku od $`t`$ do $`w_0`$ mamy $`|\Re z|\le3,\ |z|\le11B`$. Ponieważ $`H'`$ jest parzysta i rzeczywista na osi urojonej, z §2 i $`|H''(z)|=O(VB)`$ na tym dysku wynika $`|\Im H'(z)|=O(VB)`$ na odcinku. Część rzeczywista przyrostu argumentu ma rozmiar $`O(\tau+e/\nu)`$, urojona $`O(Be/\nu)`$. Zatem

```math
 \Re(H(w_0)-H(t))=O(VR_1^2(\tau+e/\nu))=o(e).
```

Na $`|w|\le R_1/2`$ koszt dalszej zmiany jest $`O(VR_1^2|a|s)`$ przez $`|H'|=O(VR_1^2)`$. Dalej $`|a|s\gg R_1`$, więc ten sam koszt wystarcza przez $`|{\cal J}(w)|\le1,\ |H(t)|=O(VR_1^2 B)`$. Nie różniczkujemy logarytmu przy zerach.

## Etap 88. Wykładniki

### 7. Osłona na obu konturach

*Strona 8 w PDF*

W §9 etapu 87 stosujemy §3 dla $`R_0(w)`$ oraz §6 dla $`{\cal J}(w)`$. W $`{\cal S}`$ suma $`\Re\widetilde L(t)+\Re H(t)=\Re L(t)`$ przywraca pełny wykładnik. Poza $`{\cal S}`$ wystarcza $`|{\cal J}(w)|\le1`$. Otrzymujemy z $`C_3=4C_1`$

```math
 \begin{aligned}
 \log |R(\omega+au)|\le{}&D_*(t)+C_3\epsilon_0 e+o(e)\\
 &+O(cB|a|s){\bf1}_{s\ge1}
      +O(VR_1^2|a|s){\bf1}_{t\in{\cal S}},
 \end{aligned}
```

gdzie $`D_*(t)=\Re L(t)`$ w $`{\cal S}`$ i $`D_0(t)`$ poza nim. Przy $`s\ge1`$ oba koszty pochłania $`|a|\xi_0s/16`$. Przy $`0\le s\le1`$ zachowujemy w tamtej całce spadek $`|a|\xi_0 s^3/8`$, gdyż

```math
 \Re\frac{av^2}{1+v}\ge |a|s^3/4.
```

Dla $`t\in{\cal S}`$ maksimum po $`s`$ różnicy kosztu liniowego i spadku sześciennego jest najwyżej

```math
 O\left(|a|\nu(R_1/A)^3\right)
   =O(e B(R_1/A)^3)=O(e A^{-3/50}) .
```

Wykorzystaliśmy $`|a|\le e|t|/\nu`$. Pozostała całka kosztuje jak tam $`O(1+\sqrt{|a|\xi_0})`$ poza wydzielonym wykładnikiem. Mamy więc §6a etapu 82 z dodatkowym kosztem $`C_3\epsilon_0e`$.

Dla $`|t|\le10B`$ przy $`\epsilon_0<10^{-4}`$ mamy $`t\in{\cal S}`$ i $`\Re t\ge\lambda_0-o(1)`$ jak w §10 etapu 87. Tamte skrócenia na pionie i okręgu są dokładne dzięki §3. Dla innych stopni potrzebne jest jeszcze porównanie śladów.

## Etap 88. Zakończenie

### 8. Różnice śladów i wybór stałych

*Strona 9 w PDF*

Na okręgu przy $`|t|\le10B`$ mamy $`z=-\nu/p,\ |z|\le20B,\ 1-400\epsilon_0\le\Re z\le1`$. Dla $`x=\nu_j\in[\nu/2,\nu]`$ w §8 etapu 85 rozwijamy $`H_3`$ raz względem ostatniej zmiennej, zachowując wartość w zerze i analityczną resztę podzieloną przez argument. Współczynnik $`z^3`$ jest rzeczywisty również po pochodnej po $`x`$, a $`|\Re z^3|=O(B^2)`$. Od czwartej potęgi mamy $`x^5z^4/(a_j^3\nu^4)`$ razy funkcję analityczną tych samych zmiennych. Łączny błąd pochodnej części rzeczywistej względem głównego wyrazu liniowego jest zatem

```math
 O(B/A+B^2/A^2+B^4/A^3)=o(1).
```

Zmiany indeksu o stałą kosztują $`O(1+B)=o(e)`$. Spadek od obu wyznaczników to co najmniej $`5(\nu-\nu_j)/2-o(e)`$ jak w §10 etapu 87. Przy $`C_3\epsilon_0<1/20`$ dostajemy obie osłony poniżej $`-e/10`$.

W §11 tamtej pracy do $`O(U+cB)`$ dodajemy $`O(VR_1^2)`$, nadal $`o(\nu)`$. Na $`{\cal S}`$ w prawej półpłaszczyźnie $`\Re L\le\Re\widetilde L\le C_4\epsilon_0\nu`$ przez §§2–3. Wybieramy $`C_4\epsilon_0<1/10`$ razem z wcześniejszymi ograniczeniami. Dla $`|t|>10B`$ wystarcza $`D_0\le c|t|^2/2`$, przy małych $`|p|`$ koszt $`O(\nu\ell)=o(K\nu)`$.

Na ogonach rzeczywistej osi §5 pozwala wybrać $`C_T>C_5+20`$ w §§15–16 etapu 82. Dla przesunięcia w pasie wystarcza skończona masa przy każdym $`A`$, a na wysokości $`b-1/\nu`$ mamy §4. Wyciek wynosi $`\exp(-A+o(A))`$. Ta sama sprzeczność z dolną granicą energii daje $`h_0+2\le\Delta<h+3+s_1`$, co kończy dowód.

## Etap 88. Więcej biegunów

### 9. Dokładne dopasowanie nieparzystych potęg

*Strona 10 w PDF*

W §§9–12 zastąpimy pojedynczą parę z §2 wieloma parami. W pozycji trzeciej chcemy otrzymać $`a_3`$ i wyzerować następne współczynniki logarytmu aż do nieparzystego $`J\ge3`$. Dla $`n_0=J+1`$ i $`0\le j<n_0`$ kładziemy

```math
 \begin{aligned}
 \theta_j&=-\pi/2+(j+1/2)\pi/n_0,\qquad
 b_j(t)=\frac{1-t/(R_1e^{\mathrm{i}\theta_j})}
              {1+t/(R_1e^{-\mathrm{i}\theta_j})},\\
 M&=3a_3 R_1^3/2,\qquad
 w_j=\frac{2M}{n_0}\,[3\cos\theta_j-\cos(3\theta_j)] .
 \end{aligned}
```

Kąty $`\theta_j`$ są niezależne od kąta $`\theta`$ w §3. Wagi są dodatnie przez wzór na potrójny kąt i $`a_3>0`$. Ich suma wynosi co najwyżej $`8M`$, niezależnie od $`J`$. Dla nieparzystych $`l,m`$ między 1 a $`J`$ mamy

```math
 \frac2{n_0}\sum_j\cos(l\theta_j)\cos(m\theta_j)=\mathbf1_{l=m}.
```

Wystarcza suma geometryczna dla $`l-m,l+m`$, bo $`2J<2n_0`$. Przy logarytmach znikających w zerze oznaczmy $`H_w=\sum_j w_j\log b_j`$. W szeregu parzyste potęgi znikają parami przez symetrię kątów i wag. Współczynnik nieparzystej potęgi $`l`$ wynosi

```math
 -\frac{2}{lR_1^l}\sum_j w_j\cos(l\theta_j) .
```

Do stopnia $`J`$ pozostaje zatem dokładnie $`-6Mt/R_1+a_3t^3`$. Wszystkie czynniki mają moduł 1 na osi urojonej i najwyżej 1 na prawo od niej przez odbicie zera do bieguna.

### 10. Krotności całkowite i ustalone wykładniki

*Strona 11 w PDF*

Bierzemy $`{\cal J}=\prod_j b_j^{\lfloor w_j\rfloor},\ H=\log{\cal J}`$ na $`|t|<R_1`$ z $`H(0)=0`$, w sensie gałęzi logarytmu. Symetria jest zachowana. Dla $`z_0=20B/R_1\le1/2`$ na $`|t|\le20B`$

```math
 \left|H(t)-H'(0)t-a_3t^3\right|
 \le C_6\left(VR_1^3 z_0^{J+2}+n_0 z_0^3\right).
```

Istotnie w $`H_w`$ sumujemy bezwzględnie od potęgi $`J+2`$, używając $`\sum w_j\le8M`$. Różnicę wynikającą z zaokrągleń sumujemy od trzeciej potęgi, gdyż wyraz liniowy zachowujemy dokładnie. Stała jest niezależna od $`J`$. Na $`|t|\le R_1/2`$ z tych samych szeregów mamy

```math
 |H'(t)|=O(VR_1^2),\qquad |H''(t)|=O(V|t|).
```

To wszystkie osłony logarytmu na dysku potrzebne w §§3–7.

Najpierw ustalmy $`2/3<\gamma<3/4`$. Niech $`B=A^\gamma,\ R_1=A^\beta`$, gdzie $`\gamma<\beta<1-\gamma/3`$, a nieparzyste $`J`$ spełnia $`(J+2)(\beta-\gamma)>3\beta-2`$. Poprzednia osłona jest $`o(\nu)`$. W §§1–8 wystarczają $`B^4/A^3=o(1),\ B(R_1/A)^3=o(1)`$. W §4 zanik na pionie daje współczynnik $`\gamma d/2>d/3`$. W §5 odstęp kierunków od osi wynosi $`\pi/(2n_0)>0`$ przy ustalonym $`J`$, a koszt kątowy to $`O_J(VR_1^3/A)=o(\nu)`$. Mamy zatem twierdzenie ze strony tytułowej z $`\gamma`$ w miejsce $`69/100`$.

## Etap 88. Wykładnik graniczny

### 11. Siatka o rosnącej liczbie kątów

*Strona 12 w PDF*

Można również osiągnąć wykładnik $`3/4`$ z odpowiednio małą stałą. Ustalamy

```math
 B=\kappa A^{3/4},\quad R_1=40B,\quad
 J=2\lceil\log A\rceil+1,\quad n_0=J+1,\quad c=\epsilon_0\nu/B^2 .
```

Przywracamy oznaczenia §§1–8 z tymi parametrami. W §10 mamy $`z_0=1/2`$ i $`VR_1^3=O(\nu A^{1/4})`$ dla $`0<\kappa\le1`$. Zatem oba składniki osłony są $`o(\nu)`$, gdyż $`A^{1/4}2^{-J}\to0`$.

**Zbliżenie biegunów do osi.** Każdy biegun pochodzący z $`{\cal J}`$ ma argument bezwzględny co najmniej $`\pi/2+\pi/(2n_0)`$, więc pozostaje na lewo od obróconego pionu w §5. W klinach o szerokości $`\psi=1/A`$ odległość od zera lub bieguna jest co najmniej $`c_7(R_1+|t|)/n_0`$. Wynika to ze wzoru na odległość dwóch liczb zespolonych przy różnicy argumentów co najmniej $`\pi/(4n_0)`$ modulo pełny obrót. Pochodna kątowa logarytmu modułu jednego czynnika ma więc rozmiar $`O(n_0)`$. Z sumy krotności z §9 i równości modułu 1 na osi koszt przejścia przez klin jest co najwyżej

```math
 O(n_0 VR_1^3/A)=O(\nu A^{-3/4}\log A)=o(\nu).
```

To uzasadnia §5 dla tej siatki. W §4 zanik ma współczynnik $`3d/8`$ i do osłony na pionie wystarcza $`|{\cal J}|\le1`$. Rozkład na ułamki proste i zamykanie drogi stosujemy przy każdym ustalonym $`A`$. Jednostajność osłony wynika z całki, bez szacowania współczynników ułamków prostych.

### 12. Kolejność doboru stałych

*Strona 13 w PDF*

Poza kosztami z §11 trzy wyrazy w poprzednim dowodzie wymagają w tym przypadku małości stałej $`\kappa`$. Podajemy ich kontrolę.

**Faza.** W §§1–2 koszt części od czwartej potęgi wynosi $`O(\kappa^4\nu)+o(\nu)`$ na $`|t|\le20B`$. Stała przy $`\kappa^4`$ pochodzi z normy macierzy i jest niezależna od $`\epsilon_0,\kappa`$. Po odjęciu §10 oraz różniczkowaniu do rzędu 2 na $`|t|\le10B`$ koszt w jednostkach $`cB^{2-j}`$ wynosi $`O(\kappa^4/\epsilon_0)+o(1)`$ dla ustalonych parametrów. Najpierw wybieramy $`D`$ tak duże, by składniki od $`Q`$ w §2 etapu 87 kosztowały mniej niż połowę limitu $`10^{-5}`$ i dawały ścisłe przeciwne znaki na końcach zakresu kąta. Przy ustalonym $`D`$ wystarczy $`\kappa^4/\epsilon_0`$ dostatecznie małe względem $`D^{-3}`$, żeby zachować oba warunki.

**Całka i ślady.** W §7 dodatkowy koszt to najwyżej $`C_8\,40^3\kappa^4 e`$, gdyż $`B(R_1/A)^3=40^3\kappa^4`$. W §8 błąd pochodnej części rzeczywistej to $`O(\kappa^4)+o(1)`$. Te stałe są jednostajne przez §§9–10 oraz analityczność modelu śladów. Wybieramy $`\epsilon_0`$ jak w §§4, 7–8, potem $`\kappa>0`$ tak małe, by oprócz wymagań dla fazy koszt całki był poniżej $`e/40`$, a błąd pochodnej poniżej $`1/4`$. Pozostaje $`3(1-400\epsilon_0)-1/4>5/2`$ oraz $`-1+2b+1/20+1/40<-1/10`$. Na końcu wybieramy $`C_T`$ jak w §8.

Wynika stąd z §1 etapu 83 przy $`R=\log r,\ L=\log R`$ i pewnym $`c_*>0`$

```math
 \boxed{|D_r-{\cal A}(1/L,L/R)|=O(\exp(-c_*R^{3/4})).}
```

Nadal potrzeba analizy znaku w skali pojedynczej liczby całkowitej.
