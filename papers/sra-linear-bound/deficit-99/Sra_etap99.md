# Liczenie wyjątków przez pole trójkąta

[Wersja ze składem matematycznym (PDF)](Sra_etap99.pdf) · [Źródło (TeX)](Sra_etap99.tex) · [Kod i instrukcja](README.md)

**Etap 99**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Używamy oznaczeń i przesłanek etapu 98. Na $`R\le r\le2R`$ kładziemy $`T=T_\star(r)`$, $`x=\operatorname{dist}(T,\pi/2+\pi\mathbb Z)`$. Przedłużamy definicję $`g_0,g_1`$ z A1 etapu 98 do $`x\ge R^{-1/3}`$. Niech $`j_0=0`$ dla $`(-1)^{r-1}\cos T>0`$, a $`j_0=1`$ w przeciwnym przypadku.

**Twierdzenie.** Dla dostatecznie dużego stałego $`J`$, jeśli

```math
 x\ge R^{-1/3},\qquad
 \operatorname{dist}(g_{j_0}(r),\mathbb Z)>
       (\log R)^J\left(R^{-1/3}+\frac1{x\sqrt R}\right),
```

to dla dużych $`R`$

```math
 \boxed{m(r)=2(r-1)-\lfloor g_{j_0}(r)\rfloor .}
```

Oba warunki łącznie wyłączają do $`R`$ co najwyżej

```math
 O(R^{2/3}(\log R)^C)
```

rzędów dla pewnej stałej $`C`$, przy stosowaniu warunków na kolejnych przedziałach dwukrotnych.

Policzymy bliskie trafienia w liczby całkowite na wykresie każdej z dwóch funkcji $`g_j`$. Na krótkim odcinku trzy takie punkty kratowe muszą leżeć na jednej prostej. Wykorzystamy ograniczenia ruchu jej nachylenia z dwóch źródeł. Globalnie kontrolujemy pochodną $`h_\star`$, a w obrębie jednego okresu fazy kontrolujemy krzywiznę $`g_j`$. Przy przegięciu potrzebna jest dodatkowo trzecia pochodna.

## Etap 99. Próg

### 1. Zakres ważności progu

*Strona 2 w PDF*

Zapis $`U\ll_* V`$ oznacza $`|U|\le C(\log R)^C V`$ dla pewnej ustalonej stałej. Zapis $`\asymp_*`$ stosujemy przy obu osłonach. Dla $`x\ge R^{-1/3}`$ mamy $`-\log x\le2A/3+O(\ell)`$. Z etapów 94 A2 oraz 98 A1–A3 zera $`g_j=h_\star+b_j`$ są nadal jednoznaczne, bo

```math
 \mathcal L_j=D_A b-3A/2+\log x+O(\ell),
 \qquad \partial_b\mathcal L_j=D_A+o(1).
```

Przy $`|b|=3A/\ell`$ znaki na końcach pozostają przeciwne. Dostajemy $`b_j=(3A/2-\log x)/D_A+O(1)`$. W szczególności $`x>1/N_\star`$, więc przy $`|h-g_{j_0}|\le1`$ nadal obowiązuje etap 97.

Powtarzamy etap 98 A4–A5. Mamy

```math
 \begin{aligned}
 M&\ll_*1/x,\qquad M|W|\ll_*1,\qquad |W-W_c|\ll_* R^{-1/2},\\
 |L_1|+|V|+|L_0+MW|&\ll_* 1/(x\sqrt R).
 \end{aligned}
```

W rezultacie błąd wyrażenia z A4 tamtej pracy jest jednostajnie $`\ll_*1/(x\sqrt R)`$. Dotyczy to obu bloków z etapu 97, z modelem skalarnym na całej półosi parametru $`t`$, bo $`e^{-t},te^{-t}`$ są ograniczone. Zatem po wybraniu $`J`$ większego od wykładników błędów warunek ze strony tytułowej wystarcza do przeniesienia znaków jak w A5. Pozostaje policzyć wyjątki.

## Etap 99. Pochodne progu

### 2. Część bez szybkiej fazy

*Strona 3 w PDF*

Ustalmy $`j\in\{0,1\}`$ i piszmy $`g=g_j,\ b=b_j`$. Wprowadzamy $`\delta=d_c(r)\asymp1/\ell`$ z A1 etapu 98 i funkcję $`H(\theta,\delta)=\log|W(\theta,\delta)|`$. Niech

```math
 F(r,B)={\cal L}_j(r,h_\star+B)-H(T,\delta).
```

Przez etap 98 A1–A3 funkcja $`F`$ nie zawiera $`T`$. Dla $`k+l\le3`$, $`|B|\le3A/\ell`$ mamy

```math
 \partial_r^k\partial_B^l F\ll_* R^{-k-\max(l-1,0)},\qquad
 F_B=D_A+o(1)\sim\ell .
```

Podajemy uzasadnienie rzędów. Różniczkowanie po $`\log r`$ zachowuje osłony $`\ll_*1`$ dla $`A,a_\star,p_0(a_\star)`$ i dla każdej ustalonej liczby ich takich pochodnych. Wynika to przez iterację wzorów etapu 96 B1 i niezerowego mianownika $`D(a)`$ we wzorze na $`p_0'`$. Stąd $`m_\star=2n-h_\star\asymp R`$ i $`\partial_r^k m_\star\ll_*R^{1-k}`$. Analogicznie z $`m A_m'=1/(2+1/A_m)`$ dostajemy dla $`m\asymp R`$

```math
 \partial_m^k A_m\ll_* R^{-k},\quad
 \partial_m^k H_0(m)\ll_* R^{1-k},\qquad
 H_0(m)=mp_0(A_m)/A_m .
```

Przy $`m=m_\star-B,\ a=A_m,\ \nu=m/a`$ mieszane pochodne $`a,1/\nu,1/m`$ rzędu $`(k,l)`$ są zatem ograniczone odpowiednio przez $`R^{-k-l},R^{-1-k-l},R^{-1-k-l}`$ z kosztem $`\ll_*`$.

### 3. Złożenie funkcji modelowych

*Strona 4 w PDF*

W etapie 98 A2 wyrażenie tam oznaczone przez $`B`$ zapiszemy jako

```math
 B_1=B+\int_0^B H_0'(m_\star-v)\,dv .
```

Przez §2 dla $`l=0`$ mamy $`\partial_r^k B_1\ll_*R^{-k}`$, także gdy $`B<0`$, bo długość przedziału jest $`\ll_*1`$. Dla $`l\ge1`$ z $`\partial_B B_1=1+H_0'(m)`$ dostajemy $`\partial_r^k\partial_B^l B_1\ll_* R^{1-k-l}`$. Stąd $`p=p_0(a)+B_1/\nu`$ ma osłonę $`R^{-k-l}`$ z kosztem $`\ll_*`$.

W $`F`$ występują $`2\log\nu=4a+2\log\pi`$, gładkie wyrażenia w $`1/a,p,1/m`$, składnik $`D(a)B_1`$ oraz poprawka $`B_1^2 E_2/\nu`$ z A2. Dwa czynniki $`B_1`$ mogą łącznie stracić najwyżej $`R^2`$ przy pochodnych po $`B`$, co z $`1/\nu`$ daje dopuszczalny koszt $`R`$. Dla $`l=0`$ oba zachowują pełną osłonę. Pozostałe logarytmy dotyczą $`C_c,g_c,1+g_c^2`$ zależnych od samego $`r`$. Są gładkie przed zalogarytmowaniem w $`1/a_\star,p_0(a_\star),1/m_\star`$, z odwrotnościami $`\ll_*1`$. To dowodzi osłon §2.

Z tej samej gładkości dla $`\delta`$ i $`T/N_\star`$, gdzie $`N_\star=\sqrt{\pi}\,e^{a_\star}`$, dostajemy

```math
 \delta^{(k)}\ll_* R^{-k},\qquad
 T^{(k)}\ll_*R^{1/2-k},\quad T'\sim T/(2r),\quad T\asymp\sqrt{R/\log R}
```

dla $`1\le k\le3`$, z ostatnimi dwiema relacjami z etapu 94 C3.

### 4. Dwie główne pochodne oscylacyjne

*Strona 5 w PDF*

Na pasmie $`x\asymp X`$, $`R^{-1/3}\le X\le1`$, przez etap 94 A3

```math
 |\partial_\theta^k\partial_\delta^l H(T,\delta)|\ll_*X^{-k},
 \qquad 1\le k+l\le3 .
```

Rzeczywiście przez podzielenie tamtych osłon przez $`|W|`$ każda nieparzysta liczba pochodnych po kącie kosztuje dodatkowo co najwyżej $`1/\min(1,x/\delta)\ll1/X`$ w ilorazie. Liczba takich ilorazów w iloczynie jest najwyżej $`k`$.

Z $`F(r,b)+H(T,\delta)=0`$, przy $`F_B`$ w $`(r,b)`$, mamy

```math
 \begin{aligned}
 b'&\ll_* 1/(\sqrt R X),\\
 b''&=-\frac{(T')^2}{F_B}H_{\theta\theta}
          +O_*\big(R^{-3/2}/X+R^{-2}/X^2\big),\\
 b'''&=-\frac{(T')^3}{F_B}H_{\theta\theta\theta}
          +O_*(R^{-2})\qquad(X\asymp1).
 \end{aligned}
```

Symbol $`O_*`$ dopuszcza ten sam koszt co $`\ll_*`$. Po pierwszym różniczkowaniu używamy §§2–3. Po drugim człony $`F_{rr}, 2F_{rB}b', F_{BB}(b')^2`$ mieszczą się w reszcie, podobnie $`T''H_\theta`$ oraz składniki z $`\delta',\delta''`$. Stąd $`b''\ll_*1/(R X^2)`$. Przy $`X\asymp1`$ w trzeciej pochodnej części $`F`$ poza $`F_B b'''`$ pozostaje $`F_{rrr}+3F_{rrB}b'+3F_{rBB}(b')^2+F_{BBB}(b')^3+3(F_{rB}+F_{BB}b')b''`$. Całość jest $`O_*(R^{-2})`$ przez §2. W $`H`$ wystarcza odłożyć trzy pochodne na pierwszą zmienną za pomocą $`T'`$. Wszystkie pozostałe wyrazy kosztują najwyżej $`O_*(R^{-2})`$.

## Etap 99. Krzywizna

### 5. Dwa wyrażenia na logarytm sumy Gaussa

*Strona 6 w PDF*

Kładziemy $`p_b=\pi/4,\ z=2p_b-x`$. Na każdej połowie okresu odległości $`x`$ i $`z`$ są afiniczne w $`\theta=T`$ z nachyleniami $`\pm1`$. Z etapu 94 A1 dla $`0<x\le p_b`$ mamy

```math
 H=c(\delta)-\frac{x^2+p_b^2}{\delta}
                +\log\sinh(2p_b x/\delta)+E_1 .
```

Dla $`0\le z\le p_b`$ mamy zaś

```math
 H=c(\delta)-\frac{z^2+p_b^2}{\delta}
                +\log\cosh(2p_b z/\delta)+E_2 .
```

Tu $`c(\delta)=\tfrac12\log(\pi/(2\delta))`$, a $`E_1,E_2`$ razem z pochodnymi po kącie do trzeciej są $`O(e^{-c_1/\delta})`$ dla pewnego $`c_1>0`$.

W pierwszym zakresie dzielimy sumę różnic Gaussów przez składnik o środku $`p_b`$. Dla środka $`n p_b,\ n\ge3`$ nieparzystego iloraz bez znaku to

```math
 e^{-[(x-np_b)^2-(x-p_b)^2]/\delta}
          \sum_{l=0}^{n-1}e^{-4l p_b x/\delta}.
```

Różnica kwadratów jest co najmniej $`(n-1)^2p_b^2`$. Różniczkowanie kosztuje potęgi $`n,1/\delta`$, także przy bardzo małym $`x`$. W drugim zakresie wydzielamy parę $`e^{-(z-p_b)^2/\delta}+e^{-(z+p_b)^2/\delta}`$. Pozostałe środki w zmiennej $`z`$ mają moduł co najmniej $`3p_b`$, więc po podzieleniu przez pierwszy składnik działa ta sama osłona. Drugi czynnik dzielnika to $`1+e^{-4p_b z/\delta}\ge1`$. Logarytmowanie obu względnych poprawek zachowuje osłony.

### 6. Pasma z dolną granicą krzywizny

*Strona 7 w PDF*

Przez etap 98 B1 i §2

```math
 h_\star''\sim-\frac{y_0-1}{r A^2\ell},\qquad h_\star'''\ll_*R^{-2}.
```

W szczególności $`h_\star'`$ jest monotoniczna, a $`|h_\star''|\asymp_*1/R`$. Z §3 i $`D_A\sim\ell,\ \delta\asymp1/\ell`$ mamy

```math
 \frac{(T')^2}{F_B\delta}\asymp\frac1{R A}.
```

Ten rząd dominuje $`h_\star''`$ i błędy §4 nawet dla $`X\ge R^{-1/3}`$.

Niech $`k_b=2p_b/\delta`$. Dla $`x\le p_b`$ z §5 otrzymujemy

```math
 H_{\theta\theta}=-2/\delta-k_b^2/\sinh^2(k_b x)+O(e^{-c_1/\delta}).
```

Przy $`x\le\delta`$ drugi składnik ma moduł porównywalny z $`1/x^2`$, a przy $`x>\delta`$ wystarcza pierwszy składnik. Stąd dla $`g=h_\star+b`$

```math
 \boxed{|g''|\asymp_*1/(R X^2)\qquad(x\asymp X,\ x\le p_b).}
```

Istotnie gdy $`x>\delta`$, również $`1/x\ll_*1`$.

Dla $`z\le p_b`$ kładziemy $`v=2p_b^2/(\delta\cosh^2(k_b z))`$. Wtedy

```math
 H_{\theta\theta}=(2/\delta)(v-1)+O(e^{-c_1/\delta}).
```

Poza zakresem $`1/2\le v\le2`$ dostajemy zatem taką samą osłonę w ramce przy $`X=1`$. W pozostałym zakresie potrzebne jest rozdrobnienie przedziałów.

### 7. Kontrola okolicy przegięcia

*Strona 8 w PDF*

Na $`1/2\le v\le2`$ mamy $`\tanh(k_b z)\to1`$ jednostajnie, ponieważ $`\cosh^2(k_b z)\asymp1/\delta`$. Przy stałym $`\delta`$

```math
 \partial_z H_{\theta\theta}
  =-4k_b v\tanh(k_b z)/\delta+O(e^{-c_1/\delta}).
```

Zatem $`|H_{\theta\theta\theta}|\asymp\delta^{-2}`$ i w §4 wyraz wiodący w $`g'''`$ dominuje obie reszty. W tym zakresie

```math
 |g'''|\asymp_*R^{-3/2},\qquad |g''|\ll_*1/R .
```

Na każdej połowie okresu odległości fazy jest co najwyżej jeden odcinek tego rodzaju. Istotnie w pochodnej $`v`$ po $`r`$ wyraz $`-2k_b v\tanh(k_b z)z'`$ ma moduł $`\asymp_*R^{-1/2}`$ i stały znak, bo $`z'=\pm T'`$. Zależność od $`\delta`$ kosztuje najwyżej $`O_*(1/R)`$. Zatem każde przejście przez pasmo odbywa się w tym samym kierunku.

Wewnątrz odcinka $`g''`$ jest monotoniczna. Rozbijamy go według znaku i pasm

```math
 Y\le R|g''|\le2Y,\qquad Y\ge R^{-1/3},
```

podwajając $`Y`$ od $`R^{-1/3}`$ aż do wystarczającej potęgi $`\log R`$. Każde pasmo ma długość $`\ll_*Y\sqrt R`$ przez dolną granicę $`|g'''|`$. Część $`R|g''|<R^{-1/3}`$ ma długość $`\ll_*R^{1/6}`$ w każdej połowie okresu. Okresów jest $`O_*(\sqrt R)`$ przez §3. Wyrzucenie tych części kosztuje więc $`O_*(R^{2/3})`$ rzędów, wliczając końce przedziałów.

## Etap 99. Liczenie

### 8. Długości i grubość pasma

*Strona 9 w PDF*

Na dowolnym odcinku długości $`L`$ zawartym w $`[R,2R]`$ liczba połów okresów fazy przecinających odcinek jest $`\ll_*1+L/\sqrt R`$ przez §3. W każdej takiej części warunek $`x\asymp X`$ ogranicza długość do $`O_*(X\sqrt R)`$. Łącznie jest to

```math
 O_*\big(X(L+\sqrt R)\big)
```

długości oraz $`O_*(1+L/\sqrt R)`$ odcinków. To samo oszacowanie działa przy $`x\le X`$. Zatem usunięcie $`x<R^{-1/3}`$ kosztuje najwyżej $`O_*(R^{2/3})`$ liczb całkowitych.

Na $`R^{-1/3}\le x\le p_b`$ dzielimy zakres na pasma $`X\le x\le 2X`$ przez podwajanie $`X`$ od $`R^{-1/3}`$, z przycięciem ostatniego pasma. Na $`x\ge p_b`$ piszemy $`X=1`$. Na zwykłych odcinkach §6 przyjmujemy $`Y=1`$, w okolicy przegięcia stosujemy §7. Dla każdej ustalonej grupy $`X,Y`$ mamy

```math
 \begin{aligned}
 |g''|&\asymp_*\frac{Y}{R X^2},\qquad
 |g'-h_\star'|\ll_*\frac1{X\sqrt R},\\
 Y&\ll_*1,\qquad Y\ne1\ \Longrightarrow\ X=1 .
 \end{aligned}
```

Każda grupa składa się z ograniczonej liczby odcinków na połowę okresu. Liczymy trafienia $`(r,k)\in\mathbb Z^2`$ z

```math
 |g(r)-k|\le \Delta_X,\qquad
 \Delta_X=2(\log R)^J\left(R^{-1/3}+\frac1{X\sqrt R}\right).
```

Przy $`X=1`$ współczynnik 2 pokrywa $`x\ge p_b`$. Grubość dąży do zera jednostajnie, zatem na jedno $`r`$ przypada najwyżej jedno trafienie.

### 9. Kiedy trafienia muszą leżeć na prostej

*Strona 10 w PDF*

Ustalamy grupę i piszemy $`\Delta=\Delta_X`$. Odcinki dzielimy na bloki długości

```math
 L_0=\frac{R^{1/3}X}{(\log R)^K}
```

z ostatnim blokiem być może krótszym, przy dostatecznie dużym stałym $`K`$. Także dla $`L_0<1`$ podział dotyczy osi rzeczywistej. Z §8 liczba bloków jest

```math
 \ll_* RX/L_0+\sqrt R\ll_*R^{2/3}.
```

W obrębie bloku $`g`$ różni się od swojej stycznej na początku bloku o najwyżej $`\tfrac12 L_0^2\sup|g''|`$. Dla dużego $`K`$ jest to co najwyżej $`\Delta`$, ponieważ $`\sup|g''|\ll_*1/(R X^2)`$. Zarazem

```math
 L_0\Delta=2(\log R)^{J-K}(X+R^{-1/6})=o(1).
```

Każde trzy trafienia w bloku tworzą więc trójkąt o polu $`O(L_0\Delta)<1/2`$, po odjęciu od rzędnych funkcji afinicznej. Ta operacja zachowuje pole. Pole trójkąta o wierzchołkach kratowych jest wielokrotnością $`1/2`$ przez wzór wyznacznikowy. Stąd wszystkie trafienia w bloku są współliniowe.

Bloki z co najwyżej jednym trafieniem są już opłacone. W każdym innym nachylenie prostej ma postać $`p'/q'`$ z liczbami względnie pierwszymi i $`q'\ge1`$. Różnice pierwszych współrzędnych trafień są wielokrotnościami $`q'`$. Niech $`d'`$ będzie różnicą skrajnych pierwszych współrzędnych w bloku. Wtedy

```math
 1\le q'\le d'\le L_0,\qquad
 \#\{\text{trafienia w bloku}\}\le1+d'/q' .
```

### 10. Ustalenie nachylenia i większa tolerancja

*Strona 11 w PDF*

Dzielimy jeszcze według $`Q\le q'<2Q,\ D\le d'<2D`$, gdzie $`Q,D`$ są potęgami 2. Mamy $`Q\le D\le L_0`$. Przez twierdzenie o wartości średniej między skrajnymi trafieniami jest punkt $`r'`$ z

```math
 |g'(r')-p'/q'|\le2\Delta/D .
```

Z §8 i osłony $`h_\star'`$ wynika $`|p'/q'|\ll_*1`$, zatem liczba możliwych nachyleń wynosi $`O_*(Q^2)`$. Na jedno nachylenie policzymy bloki, dopuszczając wiele prostych równoległych.

Załóżmy najpierw $`\Delta/D\ge1/(X\sqrt R)`$. Dla ustalonego nachylenia wszystkie punkty $`r'`$ spełniają

```math
 |h_\star'(r')-p'/q'|\ll_*\Delta/D .
```

Monotoniczność i dolna granica $`|h_\star''|`$ z §6 zamykają je w jednym przedziale długości $`\ll_*R\Delta/D`$. Ponieważ $`R\Delta/D\ge\sqrt R/X`$, część tego przedziału w naszej grupie ma długość $`\ll_* X R\Delta/D`$ przez §8. Liczba bloków zawierających te punkty jest więc

```math
 \ll_* \frac{XR\Delta}{D L_0}+\frac{\sqrt R\Delta}D
 \ll_* \frac{XR\Delta}{D L_0}.
```

Drugi wyraz pokrywa możliwe bloki przecięte na końcach odcinków i ostatnie krótsze bloki. Użyliśmy $`L_0\le X\sqrt R`$.

Sumując po nachyleniach i płacąc za każdy blok $`O(D/Q)`$ trafień, dostajemy

```math
 \ll_* XR\Delta\, Q/L_0\ll_*XR\Delta\ll_*R^{2/3}.
```

Czynnik $`X`$ z długości w §8 pozwala uwzględnić zwiększoną grubość przy małym $`x`$.

### 11. Mniejsza tolerancja i koszt jednego okresu

*Strona 12 w PDF*

Pozostaje przypadek $`\Delta/D<1/(X\sqrt R)`$. Tym razem przy ustalonym nachyleniu punkty $`r'`$ spełniają

```math
 |h_\star'(r')-p'/q'|\ll_*1/(X\sqrt R).
```

Przez §6 wszystkie leżą w przedziale długości $`\ll_*\sqrt R/X`$, czyli przecinamy co najwyżej $`O_*(1/X)`$ połówek okresu.

W każdym z odcinków grupy na danej połowie okresu $`g'`$ jest monotoniczna. Przez dolną osłonę $`|g''|`$ z §8 warunek $`|g'(r')-p'/q'|\le2\Delta/D`$ ogranicza punkty $`r'`$ do jednego przedziału długości

```math
 \ll_* R X^2\Delta/(Y D).
```

Liczba bloków na ustalone nachylenie jest zatem

```math
 \ll_*\frac1X\left(1+\frac{R X^2\Delta}{Y D L_0}\right).
```

Jedynka uwzględnia końce, w tym ewentualny blok krótszy od $`L_0`$. Mnożymy przez $`O_*(Q^2)`$ nachyleń i $`O(D/Q)`$ trafień na blok. Otrzymujemy łącznie

```math
 \ll_*\frac{Q D}X+\frac{R X\Delta Q}{Y L_0}.
```

Pierwszy wyraz jest $`\ll_* R^{2/3}`$, gdyż $`Q,D\le L_0`$. Gdy $`Y=1`$, drugi wyraz nie przekracza z kosztem $`\ll_*`$ liczby $`R X\Delta\ll_* R^{2/3}`$.

Nie zastępujemy $`Y`$ przez jego najniższą dopuszczalną wartość. Małe $`Y`$ występują tylko tam, gdzie odcinki są krótkie przez osłonę trzeciej pochodnej.

## Etap 99. Wniosek

### 12. Krótkie odcinki przy przegięciu

*Strona 13 w PDF*

W pasmach §7 mamy $`X=1,\ \Delta\ll_*R^{-1/3}`$. Wynik §11 ma zatem postać

```math
 \#\{\text{trafienia}\}\ll_* R^{2/3}+R^{1/3}Q/Y .
```

Druga osłona wynika z długości i samego odstępu trafień w blokach. Łączna długość odcinków dla danego $`Y`$ jest $`\ll_* RY`$ przez §7, a ich liczba $`\ll_*\sqrt R`$. Sumujemy po blokach, używając ich rzeczywistych długości. Na bloku długości $`L'`$ jest najwyżej $`1+L'/Q`$ trafień. Suma jedynek jest $`\ll_*R^{2/3}`$ z §9, a suma długości to najwyżej $`O_*(RY)`$. W rezultacie

```math
 \#\{\text{trafienia}\}\ll_* R^{2/3}
          +\min(R^{1/3}Q/Y,\,RY/Q)\ll_* R^{2/3}.
```

Ostatnia nierówność wynika z ograniczenia minimum przez średnią geometryczną.

Wszystkich wyborów $`X,Y,Q,D`$ jest co najwyżej potęga $`\log R`$. Dodajemy odrzucone części z §§7–9 i sumujemy po obu $`j`$. To daje wynik ze strony tytułowej na $`[R,2R]`$. Po zsumowaniu na przedziałach dwukrotnych wykładnik $`2/3`$ pozostaje ten sam.
