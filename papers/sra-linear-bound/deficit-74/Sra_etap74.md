# Drugi wyraz z równania Tody i próg znaków

[Wersja ze składem matematycznym (PDF)](Sra_etap74.pdf) · [Źródło (TeX)](Sra_etap74.tex) · [Kod i instrukcja](README.md)

**Etap 74**  ·  15 grudnia 2026  ·  Suplement do etapu 73

**Pytanie.** Ile wynosi współczynnik przy $`1/\log r`$ w skali $`D_r`$ po odjęciu pełnego modelu etapu 72 oraz poprawki etapu 73?

**Wynik częściowy.** Przy przesłankach z §1 wyznaczamy trzy liczby. Pierwsza pochodzi z przeliczenia skali. Dwie kolejne odczytujemy z jądra na poziomie, na którym znamy już znaki.

```math
 \begin{aligned}
 C_{\rm sk}&=4d\,[1+\log y_0-\log(4/\pi)],\\
 N&=\tfrac12-\tfrac32\log 2,\qquad
 g=\tfrac12+\log 2 .
 \end{aligned}
```

W §6 definiujemy próg porównawczy za pomocą rzeczywistej normy i śladu macierzy momentów. Jego współczynnik wynosi

```math
 \boxed{C_{\rm por}=C_{\rm sk}+8(N+y_0g/2)
             =1{,}36565198348689\ldots}
```

**Granica wniosku.** To kandydat dla minimum $`m(r)`$. Nie wiemy jeszcze, czy rzeczywisty próg znaków i próg porównawczy różnią się dostatecznie mało. W §§9–10 wykazujemy stratę przy szacowaniu przez maksimum na konturze. Nawet przy znajomości obu nowych stałych ta wersja oszacowania nie daje potrzebnej dokładności.

Paragrafy 2–5 zawierają obliczenie drugiego wyrazu z równania Tody, normy i dwóch śladów. W §11 podajemy dokładny test brakującego przejścia oraz zakres kontroli komputerowych. Argument wymaga niezależnego audytu. Nie zakłada RH.

## Etap 74. Skala

### 1. Co dokładnie trzeba wyznaczyć

*Strona 2 w PDF*

Przyjmujemy definicję minimum dla $`S(t)=\Phi(\sqrt t)`$, znaków $`F_j(m;t)`$ i kryterium wrońskianowego z etapu 73 §1. Używamy jego założeń oraz wyników §§2–13 i 22, w tym (2). Wersją odniesienia jest commit 0811864 w PR 240. Piszemy

```math
 \begin{gathered}
 n=r-1,\quad M=2n,\quad \pi A e^{2A}=M,\quad
 \nu=M/A,\quad U=\nu/A,\quad \ell=\log A,\\
 R=\log r,\quad L_r=\log R,\quad y_0=\pi/\sqrt8,\quad d=y_0-1,\\
 X_r=L_r-\log y_0,\quad X(A)=\log(2A/y_0),\\
 {\cal F}(v)=\sqrt{y_0^2+v^2}-1-v\operatorname{arsinh}(v/y_0).
 \end{gathered}
```

Dodatnie rozwiązanie równania $`Xz(X)={\cal F}(z(X))`$ oznaczamy przez $`z(X)`$. Niech $`z_A=z(X(A))`$, $`\Delta=2r-m(r)`$ oraz $`D_r=\Delta R L_r/r`$. Definiujemy

```math
 H_r=\frac{\ell}{U}(\Delta-\nu z_A),\quad
 C_r=R[D_r-4L_r z(X_r)]-4dL_r .
```

Z etapu 73 mamy $`H_r=O(1)`$. Zachodzi dokładniejsze przejście

```math
 \boxed{C_r=C_{\rm sk}+8H_r+O(1/L_r).} \tag{1}
```

Istotnie w §22 etapu 73 podstawiamy

```math
 z(X_r)-z'(X_r)=d/L_r+d(1+\log y_0)/L_r^2+O(L_r^{-3}).
```

Część od zmiany skali po odjęciu $`4dL_r`$ daje $`C_{\rm sk}+O(1/L_r)`$. Mnożnik przy $`H_r`$ wynosi $`R^2L_r U/(r\ell)=8+O(1/L_r)`$, gdyż $`2A=R-L_r+O(1)`$. Istnienie granicy jednej strony (1) jest równoważne istnieniu granicy $`H_r`$.

## Etap 74. Równanie Tody

### 2. Zmienna naturalna i dane początkowe

*Strona 3 w PDF*

Pracujemy przy $`t=0`$. Dla danego dużego poziomu $`m=\pi a e^{2a}`$ ustalamy $`\epsilon=1/a,\ k=4/a,\ w_m=mk/a`$. W notacji etapu 65, część III, przesuwamy argument o $`W/k`$, gdzie

```math
 y=-W/a,\qquad x=\log(1+y),\quad s=e^x.
```

To nowa współrzędna lokalna. Jej związek ze starą omówimy w §4. Dla $`h=i/m`$ definiujemy

```math
 B_i=\frac{F_{i+1}F_{i-1}}{F_i^2},\qquad
 B_i/w_m^2=h\exp L_i .
```

Rekurencja (6) z III §4 po zmianie zmiennych brzmi

```math
 e^{L_p}=e^{L_1}-\partial_y^2
       \sum_{1\le i<p}\frac{p-i}{mp} L_i . \tag{2}
```

Czynniki zależne wyłącznie od indeksu znikają pod pochodną. W pierwszym kroku używamy całki pomocniczej z III §§2–4.

Niech $`v`$ będzie jej siodłem, $`V=v/a`$, a $`q`$ oznacza zmienną nazwaną tam $`U`$. Z $`V=(1-\epsilon q/2)e^q`$ oraz $`V=s-\epsilon q+\epsilon^2 q^2/4`$ otrzymujemy

```math
 q=x+\epsilon(x/2-x/s)+O(\epsilon^2),\quad
 V=s-\epsilon x+\epsilon^2(x/s-x/2+x^2/4)+O(\epsilon^3).
```

Ponieważ $`\partial_W\phi=-1/v`$, mamy $`e^{L_1}=V_y/V^2+O(1/m)`$. Stąd

```math
 \begin{aligned}
 L_1={}&-2x+\epsilon e^{-x}(2x-1)\\
 &+\epsilon^2[e^{-2x}(x^2-3x+1/2)
 +e^{-x}(-x^2+3x-1)/2]+O(\epsilon^3).
 \end{aligned}
```

### 3. Jawne rozwiązanie do drugiego rzędu

*Strona 4 w PDF*

Niech $`u=1-h,\ l=\log u,\ b_h=h/u-2l,\ G=h(1-h)`$. Definiujemy

```math
 \begin{aligned}
 Y&=-1/(2u^2)-2/u+3+4l+l^2-l/u,\\
 Z&=l/h-4l+2\operatorname{Li}_2(h),\qquad
 \operatorname{Li}_2(h)=\sum_{j\ge1}h^j/j^2,\\
 F&=2x-1+b_h,\quad T=x^2+(b_h-3)x+Y,\\
 V_1&=-x^2+(3-b_h)x+Z .
 \end{aligned}
```

W zerze używamy granic, więc $`Y(0)=1/2,\ Z(0)=-1`$. Nasze przybliżenie dla $`L_i`$ to

```math
 L(h,x)=\log u-2x+\epsilon e^{-x}F+
 \epsilon^2(e^{-2x}T+e^{-x}V_1/2). \tag{3}
```

**Sprawdzenie.** Całkowy odpowiednik (2) po pomnożeniu przez $`h`$ i dwóch pochodnych w $`h`$ daje

```math
 \partial_h^2(h e^L)=-\partial_y^2L,\qquad
 \partial_y^2=e^{-2x}(\partial_x^2-\partial_x).
```

Dla $`{\cal P}_j=\partial_x^2-(2j+1)\partial_x+j(j+1)`$ wystarczą trzy tożsamości

```math
 \begin{aligned}
 (GF)''+{\cal P}_1 F&=0,\\
 [G(T+F^2/2)]''+{\cal P}_2 T&=0,\\
 (GV_1)''+{\cal P}_1 V_1&=0.
 \end{aligned}
```

Kreski oznaczają pochodne w $`h`$. Podstawienie daje zera przez $`l'=-1/u`$ oraz $`\operatorname{Li}_2'(h)=-l/h`$. Dane w zerze są dokładnie z §2. Całkując dwukrotnie i dzieląc przez $`h`$, otrzymujemy resztę $`O(\epsilon^3)`$ jednostajnie aż do $`h=0`$.

### 4. Od rozwiązania ciągłego do wyznaczników

*Strona 5 w PDF*

**Dokładność.** Dla $`m`$ i indeksów objętych §6 etapu 73 w punkcie $`t=0`$ zachodzi

```math
 L_i(0)=\log(1-h)+\frac{b_h-1}{a}
                 +\frac{Y(h)+Z(h)/2}{a^2}+O(a^{-3}). \tag{4}
```

Uzasadniamy przejście przy tych samych założeniach o całce pomocniczej i stabilności, których użyto w tamtej pracy.

Oznaczmy starą zmienną III (3) przez $`\zeta`$. Na $`|\zeta|\le1{,}85`$ mamy $`1-W/a=e^\zeta(1+O(1/a))`$. Definiujemy $`x=\zeta+\log((1-W/a)e^{-\zeta})`$ przez gałąź bliską zeru w drugim składniku. Wtedy $`x=\zeta+O(1/a)`$, również dla pochodnych na mniejszym dysku. Rozwinięcia z §2 obowiązują tam jednostajnie, bo $`q=\zeta+O(1/a)`$, a $`s`$ jest oddalone od zera. W starej notacji przybliżeniem dla $`Z_i`$ z III (6) jest

```math
 (W_\zeta/a)^2\exp L(i/m,x(\zeta)).
```

Jest bliskie $`1-h`$ z błędem $`O(1/a)`$. W szczególności jego odwrotność ma w normie mnożenia z III §5 koszt najwyżej $`1/(1-\sup h)+O(1/a)`$ na bloku.

W (2) zamiana całki na sumę kosztuje $`O(1/m)`$ przez ograniczone wahanie funkcji z wagą $`1-s/h`$ na $`0\le s\le h`$, także po pochodnych. Reszta w starej rekurencji jest więc $`O(a^{-3})`$ na dysku $`1{,}8`$. Osłona Cauchy’ego daje ten sam rząd w normie (7) z III, bo używane promienie są mniejsze od $`1{,}71`$. Kontrakcja na 100 blokach z III §§5–6 i etapu 70 §5 przenosi ten błąd na rozwiązanie pomocnicze. Zmiany końca całki z etapu 73 §§3–6 są wykładniczo małe w zerze. To daje (4).

## Etap 74. Norma i ślady

### 5. Które wyrazy przetrwają sumowanie

*Strona 6 w PDF*

Wybieramy $`m=M-h_0`$ jak w etapie 73 §7 albo $`m=M`$. Mamy $`h_0=O(\nu/\ell)`$, przy drugim wyborze kładziemy $`h_0=0`$. Niech $`w=4U`$, $`P_i=w^{m-2i}F_{i+1}/F_i`$ w zerze, a $`J=J_{n,m}`$ będzie naturalną macierzą z etapu 73 §10. Zachodzą

```math
 \begin{aligned}
 \log P_n&=-\nu-h_0\log2+N U+O(U/\ell),\\
 \operatorname{tr}J&=\nu^2(1+g/A+O(1/(A\ell))),\\
 \operatorname{tr}(J^2)&=O(\nu^2 U/A).
 \end{aligned} \tag{5}
```

**Norma.** W skali $`w_m`$ mamy z etapu 70 §13 logarytm $`P_0`$ równy $`m-m/a+O(\log m)`$. Sumujemy (4) z dodanym $`\log h`$. Na odcinku od 0 do $`1/2`$ całki z $`\log(h(1-h))`$ i $`b_h-1`$ wynoszą odpowiednio $`-1`$ oraz 0. Dalej

```math
 \int_0^{1/2}Y\,dh=-\log2,\qquad
 \int_0^{1/2}Z\,dh=1-\log2 .
```

Pierwszą całkę liczymy elementarnie. W drugiej całkujemy $`\operatorname{Li}_2`$ przez części, a składnik $`l/h`$ kasuje wartość brzegową. Suma daje $`N`$. Błąd sumowania wynosi $`O(\log m)`$ przez wzór Stirlinga. Dodatkowe $`h_0/2`$ czynników dają $`-h_0\log2+O(h_0/A)`$. Ponieważ $`a=A+O(1/(A\ell))`$, także zmiana skali o $`-h_0\log(w/w_m)`$ mieści się w błędzie.

**Ślady.** Z (6) etapu 73 poprawkę na przekątnej daje $`g=4\int_0^{1/2}[2h-(1-2h)\log(1-h)]\,dh`$. W kwadracie macierzy iloczyn sąsiednich elementów ma znak ujemny. Całka z $`(1-2h)^2-2h(1-h)`$ na tym odcinku znika. Pozostaje $`O(mw_m^2/A)`$, łącznie z końcowym odcinkiem długości $`O(1/(A\ell))`$ w zmiennej $`h`$.

## Etap 74. Próg porównawczy

### 6. Próg określony bez znajomości minimum

*Strona 7 w PDF*

Niech $`b=\pi/8,\ \sigma=2\sqrt2`$. Używamy teraz tylko $`m=M`$ w (5), tak że dane są ustalone przed badaniem granicy $`H_r`$. Definiujemy

```math
 \xi_*=\sqrt{8\operatorname{tr}J},\qquad
 {\cal R}_A(v)={\cal F}(v)-X(A)v .
```

Wybór $`\xi_*`$ odpowiada dokładnemu zniknięciu różnicy $`\xi^2/4-2\operatorname{tr}J`$ w wykładniku z etapu 73 §17. Ponieważ $`b\sigma=y_0`$, z (5)

```math
 \log P_n+\nu=NU+O(U/\ell),\qquad
 b(\xi_*-\sigma\nu)=y_0 gU/2+O(U/\ell).
```

Próg porównawczy $`\widehat\Delta`$ definiujemy jako dodatnie zero funkcji

```math
 {\cal E}(h)=\nu{\cal R}_A(h/\nu)
       +(\log P_n+\nu)+b(\xi_*-\sigma\nu). \tag{6}
```

Pierwszy wyraz to wykładnik modelowy z etapu 73, dwa następne uwzględniają zmianę normy i położenia częstotliwości. To definicja nowego modelu. Równość (6) nie jest tożsamością dla znaku wyznacznika.

**Wniosek.** Funkcja jest dodatnia w zerze, dąży do minus nieskończoności i ma pochodną $`-X(A)-\operatorname{arsinh}(h/(\nu y_0))`$. Wobec tego zero istnieje i jest jedyne. Przy $`H_*=N+y_0g/2`$ otrzymujemy kolejno

```math
 \begin{aligned}
 {\cal E}(\nu z_A)&=H_*U+O(U/\ell),\\
 \widehat\Delta&=\nu z_A+H_*U/\ell+O(U/\ell^2).
 \end{aligned}
```

Najpierw ograniczamy odległość od $`\nu z_A`$ przez $`O(U/\ell)`$, następnie używamy pochodnej $`-\ell+O(1)`$ na tym odcinku. Z (1) dla progu porównawczego otrzymujemy $`C_{\rm por}`$. Zastąpienie $`\widehat\Delta`$ najbliższą liczbą całkowitą nie zmienia tej granicy.

## Etap 74. Metoda okręgu

### 7. Dlaczego drugi ślad jest istotny

*Strona 8 w PDF*

Sprawdzimy, co daje bezpośrednia metoda z etapu 73 przy dokładności rzędu $`U`$ w wykładniku. Bierzemy $`h_0`$ jak w tamtym §7, zatem

```math
 h_0=\nu z_A-B_0 U/\ell+O(1),\qquad B_0>0 .
```

Niech $`c=KU,\ q=2c-p,\ \xi=\sigma\nu+P U`$, gdzie $`K>10`$ i $`P`$ są ustalone. Dopuszczamy jedną stałą $`t>0`$ w równaniu okręgu

```math
 \Re p=c-t|p|^2/\nu.
```

Tutaj $`t`$ jest parametrem okręgu. Badamy jego ujemny rzeczywisty punkt $`p=-s,\ s=\nu/t+c+O_K(U/A)`$ dla ustalonego $`t`$.

Weźmy dowolne stałe $`L\ge0`$. Wybieramy kroki zwiększenia stopnia z §11 etapu 73, przy których $`\nu-\nu_j=L U+o(U)`$. Dla $`L=0`$ wystarcza $`j=n-1`$. Dla $`L>0`$ istnienie wynika z monotoniczności i ograniczonych przyrostów $`\nu_j`$. W tym zakresie $`l_j\to\infty`$, więc w każdym przejściu jest krok zwiększenia stopnia na stałym poziomie.

Dla obu jego macierzy mamy (5) z parametrami dla właściwego stopnia. Dowód §5 stosuje się bez zmian, bo §11 etapu 73 daje znaki, a $`2j-m=O(\nu_j/\log A^{[j]})`$. Zmiana stopnia o jeden kosztuje $`O(\nu)`$ w śladzie. Dla sumy śladów dostajemy

```math
 S_J=2\nu_j^2+2g\nu^2/A+o(\nu U).
```

Szereg logarytmu dla $`\chi_i(z)=\det(I-zJ_i)`$ daje

```math
 -\log|\chi_1(1/s)\chi_2(1/s)|=S_J/s+o(U).
```

Drugi wyraz jest $`O(U/A)`$ przez (5). Dla wszystkich dalszych wyrazów szeregu łączny koszt to $`O(n(U/\nu)^3)=O(U/A)`$ przez osłonę widma z §13 etapu 73.

### 8. Ile kosztuje oszacowanie przez maksimum

*Strona 9 w PDF*

Przy $`h=\nu z_A+H U/\ell+O(1)`$ całkowitym, $`H>-B_0`$, kładziemy $`k=h-1`$. Używamy okna z etapu 73 §§14–15 przy $`\xi_0=\sigma\nu`$ i $`P\ge0`$. Dla kroku z §7 niech $`l=2j-m`$, a $`e`$ będzie jego współczynnikiem (12) z etapu 73. Po zastosowaniu (16) tamtej pracy oraz przesunięciu do $`y=b-1/\nu`$ logarytm punktowej majoranty w $`p=-s`$ wynosi, z pominięciem $`O(\log\nu)`$,

```math
 \begin{aligned}
 M_E={}&\log|e|-l\log s+\log(k!/Z_b)+k\log(2q/\xi_0)\\
 &-\log|\chi_1(1/s)\chi_2(1/s)|-\xi^2/(4q)+y\xi-2cy^2.
 \end{aligned}
```

To wartość oszacowania pod maksimum po okręgu. Nie jest to dolna granica modułu samej całki.

Z (5) i $`w^{[j]}/w=1+O(1/A)`$ mamy

```math
 \log|e|=-\nu_j+l\log(w/2)+NU+o(U).
```

Mamy $`l=\nu_j v_0+O(1)`$ z etapu 73 §11, więc $`k-l=O(U/\ell)`$. W pierwszej linii $`M_E`$ można zastąpić $`s,q`$ przez $`\nu`$ z błędem $`o(U)`$. Z (15) etapu 73 i porównania w jego §18 ta linia wynosi

```math
 -y_0\nu+[B_0+N+y_0 L]U+o(U).
```

Istotnie przyrost od stopnia to $`(\nu-\nu_j)[1+v_0\log(A/2)]+O(\log A)`$. Z §7 oraz $`q=s+2c`$ mamy

```math
 S_J/s-\xi^2/(4q)=[2tg-4tL+4Kt^2-\sqrt2\,tP]U+o(U).
```

Dodajemy $`y\xi-2cy^2=y_0\nu+(bP-2Kb^2)U+o(U)`$.

### 9. Przeszkoda dla jednego stałego okręgu

*Strona 10 w PDF*

Niech $`t_0=b/\sqrt2=y_0/4`$. Po zsumowaniu §8 dostajemy

```math
 \begin{aligned}
 M_E/U={}&B_0+H_*+(y_0-4t)L\\
   &+(t-t_0)[2g+4K(t+t_0)-\sqrt2 P]+o(1).
 \end{aligned} \tag{7}
```

Dla reszty na prostej pionowej bierzemy schemat (18) etapu 73, uwzględniając przesunięcie $`y\xi-2cy^2`$. Nawet gdy w (9) etapu 73 wstawimy koszt $`NU+o(U)`$ zamiast $`C_gU`$, otrzymamy wykładnik

```math
 M_D/U=N-H+bP-4Kt_0^2+o(1). \tag{8}
```

Wzór (8) opisuje zadaną wersję oszacowania. Wstawienie kosztu normy w miejsce osłony pochodnych jest tu testem metody. Nie przyjmujemy tego wzmocnienia za udowodnione. Oryginalny dodatni $`C_g`$ daje słabszą osłonę, gdyż $`N<0`$.

**Wniosek o metodzie.** Aby uzyskać ujemne wykładniki rzędu $`U`$ przez te dwie majoranty, (7) musi być ujemne dla każdego stałego $`L\ge0`$. Przy $`t<t_0`$ przeszkadza dostatecznie duże $`L`$. Przy $`t=t_0`$ zostaje $`B_0+H_*>0`$. Dla $`t>t_0`$ podstawienie $`L=0`$ wymaga

```math
 \sqrt2 P>2g+4K(t+t_0)+(B_0+H_*)/(t-t_0).
```

Wstawiając do (8), dostajemy koniecznie

```math
 \boxed{H>H_*+4Kt_0t+\frac{t_0(B_0+H_*)}{t-t_0}.} \tag{9}
```

Pozostaje więc ściśle dodatnia strata, nawet po optymalizacji $`t`$. Ten krok dotyczy wspólnego stałego okręgu, maksimum modułu po (16) i wskazanej osłony pionowej. Nie wyklucza kasowania wkładów ani innego oszacowania reszty.

## Etap 74. Optymalizacja

### 10. Osobny okrąg dla każdego stopnia

*Strona 11 w PDF*

Pozwólmy teraz wybierać osobne $`s\ge c/2`$ dla każdego kroku. Wystarczy, że majoranta używa maksimum na zamkniętym konturze otaczającym zero, przechodzącym przez $`-s`$. Przyjmujemy dostatecznie duże stałe $`K`$. Dla ustalonego $`L`$ i $`t=\nu/s`$ w zwartym podprzedziale $`(0,\infty)`$ wzór (7) pozostaje jednostajny. W §8 liczy się tylko graniczne $`t`$, bo główne wyrazy proporcjonalne do $`\nu^2/s`$ kasują się.

**Skrajne promienie.** Gdy $`s/\nu\to0`$, dolna osłona na część z wyznacznikami i Gaussem w $`M_E`$ wynosi

```math
 \frac{4c\nu^2}{s(s+2c)}
 -O(\nu U/s)-O(\nu^2 U/(As^2))-O(\nu^2 U^2/s^3).
```

To ten sam szereg co w §7, przy $`\|{\rm spec}(J_i)\|_\infty/s\le1/2`$, gdzie norma oznacza największy moduł wartości własnej. Ostatni błąd względem pierwszego wyrazu jest $`O(K^{-2})`$ przez $`s\ge c/2`$. Pozostałe są względnie małe. Główny wyraz podzielony przez $`U`$ rośnie do nieskończoności. W pierwszej linii §8 dodatkowo mamy $`(k-l)\log(s/\nu)+k\log(1+2c/s)\ge-O(U)`$. Dla $`s/\nu\to\infty`$ ta poprawka jest dodatnia i pochłania koszt logarytmiczny prefaktorów, gdyż $`k-l\to\infty`$. Część z wyznacznikami i Gaussem jest wtedy $`o(U)`$. W dolnej osłonie można więc uwzględnić graniczne $`t=0`$.

**Wybór stopnia.** Niech $`B=B_0+H_*,\ a=\sqrt2 P-2g-8Kt_0`$. Prawa strona (7) bez reszty to

```math
 B+4K(t-t_0)^2-(a+4L)(t-t_0).
```

Bierzemy $`L=\max(0,-a/4)`$. Minimum po $`t\ge0`$ wynosi $`B-\max(a,0)^2/(16K)`$. Zatem potrzebujemy $`a>4\sqrt{KB}`$. Z (8) wynika koniecznie

```math
 H>H_*+4Kt_0^2+4t_0\sqrt{KB}. \tag{10}
```

To dokładnie kres z (9). Sam wybór różnych promieni nie usuwa straty.

## Etap 74. Dalszy test

### 11. Czego brakuje do twierdzenia o minimum

*Strona 12 w PDF*

Z (1) i §6 mamy równoważność

```math
 C_r\longrightarrow C_{\rm por}
 \quad\Longleftrightarrow\quad
 \Delta-\widehat\Delta=o(U/\ell).
```

Dla ustalonego $`\delta>0`$ kładziemy

```math
 m_\pm=2r-\lfloor\widehat\Delta\pm\delta U/\ell\rfloor.
```

Wystarczy dla każdego takiego $`\delta`$ i wszystkich dostatecznie dużych $`r`$ pokazać ścisłe znaki do rzędu $`r`$ na poziomie $`m_-`$ i jeden ujemny podpisany wyznacznik do rzędu $`r`$ na poziomie $`m_+`$. Wówczas $`m_+<m(r)\le m_-`$ przez §1 etapu 73. Obie strony tego testu są otwarte.

**Co można już pominąć.** Dla $`0<\delta<H_*`$ mamy na obu poziomach $`m=m_\pm`$ ścisłe znaki $`F_{i+1}`$ na całej półosi, gdy $`2i\le m+h_0`$, przez ten sam rachunek co w §7 etapu 73. Rzeczywiście $`m=M-\nu z_A+O(U/\ell)`$ i zachodzi tamta nierówność $`mJ(A_m)>h_0`$. Wystarczy zatem sprawdzić ostatnie

```math
 (B_0+H_*\pm\delta)U/(2\ell)+O(U/\ell^2)
```

rzędów na odpowiednim poziomie, z dokładnością do zaokrąglenia. Liczba ta nadal rośnie. Dla górnej granicy szukamy naruszenia znaku, dla dolnej trzeba objąć wszystkie argumenty $`t\ge0`$.

**Kontrole.** Skrypt check74.py sprawdza rozwinięcie siodła, rekurencję do drugiego rzędu, całki, ślady i eliminację parametru w (9)–(10). Dodatkowo porównuje drugą poprawkę z niezależnym rozwinięciem dokładnej rekurencji dyskretnej dla danych fazowych. Dziennik checks74.log zawiera wyniki i przedziały dla stałych. Testy nie wyznaczają $`m(r)`$. Nowe kroki oraz wcześniejsze założenia wymagają niezależnej weryfikacji. Nie przeprowadzono formalizacji w Lean.
