# Dokładne współczynniki przez odwrócenie zmiennych Tody

[Wersja ze składem matematycznym (PDF)](Sra_etap84.pdf) · [Źródło (TeX)](Sra_etap84.tex) · [Kod i instrukcja](README.md)

**Etap 84**  ·  15 grudnia 2026  ·  Suplement do etapu 81

W modelu ciągłym z §§2–6 etapu 81 przy $`\alpha=h=1/2`$ kładziemy

```math
 b=\log 2,\qquad y=\pi/\sqrt8,\qquad
 N_j=[\epsilon^j]\mathcal N(1/2).
```

Tutaj $`b`$ oznacza logarytm, a $`y`$ jest stałą $`y_0`$ z tamtej pracy. Przez $`H_3`$ rozumiemy współczynnik $`\epsilon^3`$ w wartości minimum z §6 poniżej, z parametrem $`p=0`$. Wówczas

```math
 \boxed{\begin{aligned}
 N_4={}&-1+5b/2+11b^2/16+\pi^2/96\\
       &-7b^3/8-5b\pi^2/48,\\
 H_3={}&N_4+y\big(\pi^2 b/32+\pi^2/192+b^3/8\\
       &\hspace{16mm}-b^2/8-109b/64+83/128\big)\\
       &+y^2(5b/12-1/9)-by^3/16 .
 \end{aligned}}
```

Daje to $`N_4=0{,}16197782550454\ldots`$ oraz $`H_3=0{,}00493321598606859\ldots`$.

**Metoda.** Po odwróceniu zmiennych nieliniowe równania sprowadzają się do jednej średniej. Dostajemy również wspólny wzór na wszystkie ślady. Rachunek wymaga skończonej liczby operacji na szeregach. Nie trzeba obcinać całki w zmiennej stopnia. Wynik dotyczy funkcji modelowych. Zastosowanie do minimum liczby całkowań wymaga osobnych oszacowań porównawczych.

## Etap 84. Odwrócenie

### 1. Układ pierwszego rzędu i jego odwrotność

*Strona 2 w PDF*

W §§1–4 pozostawiamy dowolne $`\alpha\in[0,1/2]`$. Piszemy $`s=e^x-1`$ dla zmiennej lokalnej, a $`Q,V,\Lambda`$ bierzemy z etapu 81 §2. Przyjmijmy

```math
 B=h e^{\Lambda(h,x)},\qquad
 D=\frac1V+\int_0^h\partial_s\Lambda(t,x)\,dt .
```

Przy $`s=0`$ są to dokładnie $`\mathcal B,\mathcal D`$ z §5 tamtej pracy. Mamy

```math
 B_s=B D_h,\quad D_s=-B_h,\qquad
 B(0,s)=0,\quad D(0,s)=1/V .
```

Pierwsza równość wynika z definicji. Dla drugiej równanie całkowe etapu 81 po pomnożeniu przez $`h e^{-2x}`$ i dwóch pochodnych w $`h`$ daje $`B_{hh}=-\partial_s^2\Lambda`$. W zerze $`B_h(0,s)=V_s/V^2`$.

Przy $`\epsilon=0`$ mamy $`B=h(1-h)/(1+s)^2,\ D=(1-2h)/(1+s)`$. Jakobian przejścia $`(s,h)\mapsto(D,B)`$ jest niezerowy przy $`s=h=0`$, również dla małych $`\epsilon`$. Odwracając macierz pochodnych otrzymujemy

```math
 h_B=-s_D,\qquad h_D=B s_B,\qquad
 s_{DD}+\partial_B(Bs_B)=0 .
```

Na $`B=0`$ znamy $`s=Y(D)`$, gdzie dla $`z`$ bliskiego 1

```math
 Y(z)=1/z-1+\epsilon Q-\alpha\epsilon^2 Q^2/2,\qquad
 z=e^{-Q}/(1-\alpha\epsilon Q).
```

Gałąź $`Q`$ znika przy $`z=1`$. Te dane wynikają z równania na $`V`$, bo $`z=1/V`$.

### 2. Jedna średnia dla obu zmiennych i normy

*Strona 3 w PDF*

Dla funkcji analitycznej blisko 1 definiujemy przy małych $`|D-1|,|B|`$

```math
 \langle f\rangle=\frac1\pi\int_0^\pi f(\zeta)\,d\theta,\qquad
 \zeta=D+2\mathrm{i}\sqrt B\cos\theta .
```

Po rozwinięciu w punkcie $`D`$ dostajemy

```math
 \langle f\rangle=\sum_{j\ge0}\frac{(-B)^j}{(j!)^2}f^{(2j)}(D),
```

gdyż średnia $`\cos^{2j}\theta`$ wynosi $`4^{-j}\binom{2j}j`$. Jest to jedyne rozwiązanie analityczne ostatniego równania z §1 z wartością $`f(D)`$ na $`B=0`$, przez porównanie współczynników.

Niech $`A'(z)=Y(z)`$, $`A(1)=0`$, $`\Phi=\langle A\rangle`$. Stąd

```math
 s=\Phi_D=\langle Y\rangle,\qquad
 h=B\Phi_B=\tfrac12\langle(\zeta-D)Y(\zeta)\rangle .
```

Druga równość dla $`h`$ wynika z różniczkowania średniej, a pierwsza z $`\partial_B(B\Phi_B)=-s_D`$ oraz $`h(D,0)=0`$. Odtąd $`s=0`$. Mamy $`\langle Y\rangle=0,\ \langle\zeta Y\rangle=2h`$ oraz

```math
 \mathcal N(h)=1-\epsilon+h\log B-\Phi .
```

Istotnie pochodna prawej strony w $`h`$ wynosi $`\log B`$, jak w etapie 81 §5, a granica w zerze jest właściwa. Przez bezpośrednie różniczkowanie

```math
 A(z)=\log z-z+1+\epsilon[z(Q-\alpha\epsilon Q^2/2)+e^{-Q}-1].
```

W szczególności $`\mathcal N=1-2h+h\log B-\langle\log\zeta\rangle-\epsilon\langle e^{-Q}\rangle`$.

## Etap 84. Ślady

### 3. Funkcja tworząca wszystkich śladów

*Strona 4 w PDF*

Niech $`G(z)=\sqrt{(z-D)^2+4B}`$ z gałęzią $`G(z)\sim z`$ w nieskończoności. Dla dużych $`|z|`$ zachodzi

```math
 \boxed{\quad\sum_{l\ge0}\frac{\mathcal T_l(h)}{z^{l+1}}
  =\frac{G(z)}2\left\langle\frac{Y(\zeta)}{z-\zeta}\right\rangle,\qquad
 \mathcal T_0(h)=h.\quad}
```

Wystarczy sprawdzić pochodną w $`h`$, gdyż w zerze obie strony znikają. Dla lewej wynosi ona $`\langle 1/(z-\zeta)\rangle=1/G(z)`$ przez wyraz stały etapu 81 §5 i szereg dwumianowy.

Dla małych $`h`$ średnia z §2 ma też postać

```math
 \langle f\rangle=\frac1{2\pi\mathrm{i}}\oint\frac{f(w)}{G(w)}\,dw
```

na stałym małym okręgu wokół 1, przez rozwinięcie $`1/G(w)`$ w potęgach $`B/(w-D)^2`$. Kropka oznacza pochodną po $`h`$ przy $`s=0`$. Pod całką dla prawej strony różniczkujemy iloraz $`G(z)/G(w)`$. Dla $`Z=z-D,\ t=w-D`$

```math
 \frac{\dot G(z)/G(z)-\dot G(w)/G(w)}{z-w}
 =\frac{(Z+t)(t\dot D-2\dot B)-\dot D G(w)^2}{G(z)^2 G(w)^2}.
```

Po wyłączeniu $`1/(2G(z))`$ całka z ostatniego składnika to $`-\dot D\langle Y\rangle=0`$. Pozostała całka wynosi

```math
 (Z-D)\,\frac{d}{dh}\langle Y\rangle+
 \frac{d}{dh}\langle\zeta Y(\zeta)\rangle=2,
```

bo $`(t\dot D-2\dot B)/G(w)^2=-\dot G(w)/G(w)`$. Dowodzi to wzoru.

## Etap 84. Kontynuacja

### 4. Przejście do połowy stopnia

*Strona 5 w PDF*

Nie podstawiamy $`D=0`$ do całki z osobliwością. Każdy współczynnik względem $`\epsilon`$ w $`Y,A`$ oraz $`\zeta^jY`$ jest skończoną sumą potęg $`\zeta^k`$ razy wielomiany w $`\log\zeta`$. Wynika to z równania $`Q=-\log\zeta-\log(1-\alpha\epsilon Q)`$. Wystarczą zatem pochodne w $`\omega`$ funkcji

```math
 \langle\zeta^\omega\rangle=e^{\omega r}P_\omega(X),\qquad
 e^{2r}=D^2+4B,\quad X=D e^{-r}.
```

Rozdzielenie wynika z jednorodności. Równanie z §1 po podstawieniu daje

```math
 (1-X^2)P_\omega''-2X P_\omega'+\omega(\omega+1)P_\omega=0,
 \qquad P_\omega(1)=1 .
```

Z §2 rozwiązanie jest analityczne przy 1 i całkowite w $`\omega`$. Równanie liniowe przedłuża je z tą zależnością od parametru do otoczenia $`[0,1]`$.

Przy $`\epsilon=0,\ s=0`$ mamy $`r=0,\ X=1-2h`$. Współczynniki $`B,D`$ z etapu 81 są analityczne w $`h`$ na otoczeniu całego odcinka do $`1/2`$. Zatem tożsamości §§2–3 przedłużają się aż do $`h=1/2`$ przez jednoznaczność, współczynnik po współczynniku w $`\epsilon`$, a w §3 także w $`1/z`$. W normie używamy $`h>0`$ z gałęzią rzeczywistą w $`\epsilon=0`$.

Dalej $`\langle\log\zeta\rangle=r+\log((1+X)/2)`$, bo przy $`r=0`$ pochodna równania po $`\omega`$ w zerze daje $`((1-X^2)f')'=-1`$ z $`f(1)=0`$ i regularnością w 1.

## Etap 84. Rachunek

### 5. Rekurencja w połowie stopnia

*Strona 6 w PDF*

Od teraz $`\alpha=h=1/2`$, a $`r,X`$ z §4 mają zerowe wyrazy stałe. Kładziemy $`U=Q-\epsilon Q^2/4`$. Z §2 oraz $`\langle 1/\zeta\rangle=e^{-r}`$ mamy

```math
 0=e^{-r}-1+\epsilon\langle U\rangle,\qquad
 0=-e^r X+\epsilon\langle\zeta U\rangle .
```

W każdym rzędzie nowe współczynniki $`r,X`$ mają mnożnik $`-1`$ w odpowiednich równaniach. Przy $`\ell=-\log\zeta`$

```math
 U=\ell+(\epsilon/2+\epsilon^2/4)(\ell-\ell^2/2)
                +(\epsilon^3/8)(\ell-\ell^3/6)+O(\epsilon^4).
```

W normie $`B=e^{2r}(1-X^2)/4`$ daje

```math
 \mathcal N(1/2)=-\operatorname{artanh} X
                 -\epsilon\langle\zeta(1-\epsilon Q/2)\rangle.
```

Dla $`0<X\le1,\ r=0`$ w średniej mamy $`\Re\zeta>0`$. Funkcja z całki jest analityczna także przy $`X=1`$ przez §2. Dane przy $`X=0`$ uzyskujemy dla $`\Re\omega>1`$ przez przejście do granicy w całce z §2 i wzór beta dla potęg cosinusa, potem przez analityczność. Otrzymujemy po wzorze odbicia

```math
 P_\omega(0)=\frac{\sqrt\pi}{\Gamma((1-\omega)/2)\Gamma(1+\omega/2)},
 \qquad P_\omega'(0)=\omega P_{\omega-1}(0).
```

Z równania §4 dla $`p_j=[X^j]P_\omega`$ mamy

```math
 (j+1)(j+2)p_{j+2}=(j-\omega)(j+1+\omega)p_j .
```

Przy małym $`t`$ wystarcza $`P_t(0)=1-bt+(b^2/2-\pi^2/12)t^2+O(t^3)`$ ze wzoru podwojenia i szeregu $`\log\Gamma`$. Używamy też $`P_{t-1}(0)=P_{-t}(0)`$ i $`P_{\omega+1}(0)=-\omega P_{\omega-1}(0)/(\omega+1)`$.

## Etap 84. Współczynniki

### 6. Wartość w przesuniętym minimum

*Strona 7 w PDF*

Skrypt hodo84.py wykonuje działania §5 na wielomianach. Wystarczy $`X`$ do rzędu czwartego i $`r`$ do trzeciego. Wyraz z $`\ell^3`$ jest potrzebny tylko w $`\langle\zeta U\rangle`$ przy $`X=r=0`$. Ponieważ $`P_{1+t}(0)=-tP_{-t}(0)/(1+t)`$, wystarcza rozwinięcie z §5. Z normy otrzymujemy $`N_4`$ podane na początku. Dla $`T_{ij}=[\epsilon^j]\mathcal T_i(1/2)`$ wzór §3 daje

```math
 \begin{aligned}
 192T_{13}&=51-186b-6b^2+\pi^2+24b^3+4\pi^2b,\\
 36T_{22}&=21b-1,\qquad 64T_{31}=-3-12b,\qquad T_{40}=0.
 \end{aligned}
```

Ostatnia równość wynika też z symetrii parzystych momentów etapu 77.

Niech $`\sum F_j(\rho)\epsilon^j`$ będzie rozwinięciem $`a\varphi_a(0,\rho;1/2)`$ z §6 etapu 81. Przez $`\rho=4t,\ 4(\pi/8)^2=y^2/2`$ i powyższe ślady

```math
 \begin{aligned}
 F_0&=-1+y^2/(2\rho)+\rho/2,\qquad F_1=N_2+g\rho/2,\\
 F_2&=N_3+g_2\rho/2+\rho^2/6-\rho^3/24,\\
 F_3&=N_4+2T_{13}\rho+T_{22}\rho^2+2T_{31}\rho^3/3,
 \end{aligned}
```

gdzie $`g,g_2`$ są z etapu 78. Ponieważ $`F_0''(y)=1/y`$, minimum leży w $`y-\epsilon gy/2+O(\epsilon^2)`$. Składnik od drugiej poprawki położenia znika przez stacjonarność. Z $`F_0'''(y)=-3/y^2`$ dostajemy

```math
 H_3=F_3(y)-gy F_2'(y)/2+g^3y/16.
```

To daje drugą formułę z początku pracy.

## Etap 84. Wszystkie rzędy

### 7. Z jakich stałych powstają współczynniki

*Strona 8 w PDF*

Dla $`c_{n,j}=[v^n u^j]\mathcal A`$ w modelu etapu 83 otrzymujemy dla każdych $`n,j\ge0`$

```math
 c_{n,j}\in\mathbb Q\big[\sqrt2,\pi,\pi^{-1},\log2,\log\pi,
                  \ \zeta(m)\ (3\le m\le j+1,\ m\ {\rm nieparzyste})\big].
```

W tym paragrafie $`\zeta(m)`$ oznacza wartość funkcji dzeta Riemanna. Nie zakładamy niezależności tych stałych.

Wzór podwojenia i szereg logarytmu funkcji gamma dają

```math
 \log P_t(0)=-bt+
 \sum_{m\ge2}\left[\frac{1-(-1)^m}{2^m}-1\right]\frac{\zeta(m)}m t^m.
```

Wyrazy ze stałą Eulera znikają, a dla parzystych $`m`$ stosujemy wzór Eulera na $`\zeta(m)`$. Rekurencje §5 przenoszą ten opis na pochodne $`P_\omega(X)`$ przy $`X=0`$ i całkowitych $`\omega\ge0`$.

Dla $`2h=1+\epsilon p`$ po prawej stronie drugiego równania §5 odejmujemy $`\epsilon p`$. Współczynniki $`r,X`$ w każdym rzędzie są więc wielomianami w $`p`$. Do rzędu $`j+1`$ wystarcza tyle samo pochodnych po wykładniku, bo w $`\epsilon U`$ współczynnik przy potędze $`k`$ ma stopień w $`-\log\zeta`$ co najwyżej $`k`$ przez równanie §4. Tak samo liczymy normę z §2 i ślady z §3.

W $`a\varphi_a+p\log a`$ dzielimy przez $`\epsilon`$, więc znamy wyrazy do rzędu $`j`$. Rozwinięcie w $`\rho-y`$ wprowadza $`\log y=\log\pi-3b/2`$ i odwrotność $`y`$. Równanie minimum ma pochodną $`1/y`$ przy $`p=\epsilon=0`$. Rekurencja minimum i podstawienia etapu 83 pozostają w podanym pierścieniu, bo zarówno $`p`$, jak i $`\epsilon`$ są podzielne przez $`u`$.

## Etap 84. Algorytm

### 8. Jak obliczyć wybrany współczynnik

*Strona 9 w PDF*

Skrypt all84.py przyjmuje nieujemne indeksy $`n,j`$ i opcjonalną precyzję w bitach. Stosuje dwie interpolacje wielomianowe na węzłach całkowitych. Obie odzyskują współczynniki skończonych szeregów formalnych.

**Minimum lokalne.** Oznaczmy przez $`Q_*(\epsilon,p)`$ wartość minimum $`a\varphi_a+p\log a`$ przy $`\alpha=1/2`$. Podstawiamy $`\epsilon=t,\ p=kt`$ dla $`k=0,\ldots,j`$. Z §§2–5 i 7 liczymy $`r,X,\mathcal N`$ do stopnia $`j+1`$ i ślady do $`\mathcal T_{j+1}`$. Dla

```math
 F=\mathcal N/t+p\log\rho+y^2/(2\rho)
       +2\sum_{l=1}^{j+1}t^{l-1}\rho^l\mathcal T_l/l
```

iterujemy $`\rho\mapsto\rho-y\partial_\rho F`$ od $`y`$. Przy $`t=0,\rho=y`$ pochodna odwzorowania znika, więc każdy krok poprawia zgodność o jedną potęgę $`t`$. Wartość $`[t^i]Q_*(t,kt)`$ jest wielomianem w $`k`$ stopnia do $`i`$. Interpolacja dla $`i\le j`$ daje rozwinięcie $`Q_*`$ do stopnia łącznego $`j`$.

**Skala fizyczna.** Podstawiamy $`v=t,\ u=kt`$, teraz dla $`k=0,\ldots,n+j`$. W równaniach etapu 83 iterujemy $`S,p/u`$ od $`1-v,d`$ do stopnia $`n+j`$. Przyrosty prawej strony mają czynnik $`u`$. Pominięte wyrazy $`Q_*`$ zawierają $`u^{j+1}`$ po podstawieniu. Dlatego interpolacja $`[t^{n+j}]\mathcal A(kt,t)`$ zachowuje szukany współczynnik przy $`k^j`$.

Przy 360 bitach przedziały Arb dają

```math
 \begin{aligned}
 c_{3,3}&=-2{,}43597618623437246389\ldots,\\
 c_{4,4}&=-9{,}58750808891320891683\ldots,\\
 c_{5,5}&=\phantom{-}3{,}86675605446884382469\ldots .
 \end{aligned}
```
