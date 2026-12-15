# Górna granica zależna od fazy

[Wersja ze składem matematycznym (PDF)](Sra_etap94.pdf) · [Źródło (TeX)](Sra_etap94.tex) · [Kod i instrukcja](README.md)

**Etap 94**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Niech $`n=r-1,\ \pi A e^{2A}=2n,\ \ell=\log A`$. Używamy progu $`h_\star`$ z etapu 81 i $`D_A=D(A)`$ z etapu 90. Niech $`T_\star`$ będzie gładką fazą z C1, $`N_\star=\sqrt{\pi}\,e^{a_\star}`$ przy $`a_\star=A_{2n-h_\star}`$. Piszemy

```math
 x_\star=\operatorname{dist}(T_\star,\pi/2+\pi\mathbb Z),
 \qquad X=\max(x_\star,1/N_\star).
```

**Twierdzenie przy założeniach etapu 93 i kryterium znaków etapu 81.** Dla całkowitych $`r\to\infty`$

```math
 \boxed{\displaystyle
 \Delta=2r-m(r)\le h_\star+\frac{3A/2-\log X}{D_A}+O(1).}
```

W szczególności poprawka po prawej nie przekracza $`5A/(2D_A)+O(1)`$. Jeśli $`x_\star`$ jest większe od ustalonej odwrotnej potęgi $`A`$, to etap 91 daje od razu

```math
 \Delta=h_\star+3A/(2D_A)+O(1).
```

Część A bada znaki sumy Gaussa. W części B dowodzimy lematu o wyborze rzędu i poziomu całkowań. W części C sprawdzamy przesłanki lematu dla rzeczywistej macierzy z etapu 93 i podajemy liczność wyjątków. W obrębie każdej części odwołania samym numerem paragrafu są lokalne. Funkcję $`D(A)`$ należy odróżniać od parametru tłumienia $`D`$ w A i B. Argument opiera się na rozwinięciu macierzy, które wymaga niezależnej kontroli.

## Etap 94. A  ·  Suma Gaussa

### A1. Dwie pary o tym samym znaku

*Strona 2 w PDF*

Dla $`0<D\le1,\ t\in\mathbb R`$ niech $`p=\pi/4`$ oraz

```math
 W(t,D)=\sum_{j\ge0}(-1)^{j(j+1)/2} e^{-D(j+1/2)^2}
                         \cos((2j+1)t).
```

Mamy $`(-1)^{j(j+1)/2}=\sqrt2\cos((2j+1)p)`$. Przez wzór Poissona dla przesunięcia o $`1/2`$

```math
 \sum_{j\ge0} e^{-D(j+1/2)^2}\cos((2j+1)u)
   =\frac{\sqrt\pi}{2\sqrt D}\sum_{n\in\mathbb Z}(-1)^n
          e^{-(u-n\pi)^2/D}.
```

Istotnie lewa strona jest połową pełnej sumy dla $`e^{-Dv^2+2\mathrm{i}uv}`$ na $`v\in\mathbb Z+1/2`$. Sumy i pochodne zbiegają lokalnie jednostajnie przy $`D>0`$.

Przez parzystość i $`W(t+\pi,D)=-W(t,D)`$ wystarczy $`0\le t\le2p`$. Kładziemy $`x=2p-t,\ P_b(x)=e^{-(x-b)^2/D}-e^{-(x+b)^2/D}`$. Stosując ostatni wzór w $`u=t\pm p`$ i parując środki symetryczne względem $`2p`$, otrzymujemy

```math
 W(2p-x,D)=\frac{\sqrt\pi}{2\sqrt{2D}}
     \sum_{n\ge0}(-1)^n\big[P_{(4n+1)p}(x)+P_{(4n+3)p}(x)\big].
```

Niech $`E(x)`$ oznacza część sumy od $`n=1`$ bez czynnika przed sumą. Dla $`b\ge5p`$ funkcja $`v e^{-v^2/D}`$ maleje przy $`v\ge b-2p`$. Stąd

```math
 |E'(x)|\le\frac{4p}D\sum_{l=3,5,\dots}l e^{-l^2p^2/D}
               \le\frac{16p}D e^{-9p^2/D}.
```

Iloraz kolejnych wyrazów wynosi najwyżej $`(5/3)e^{-16p^2/D}<1/4`$. Ponieważ $`E(0)=0`$, ta sama osłona pomnożona przez $`x`$ ogranicza $`|E(x)|`$.

### A2. Znak, zera i pochodne

*Strona 3 w PDF*

Dla $`0\le x\le2p`$ mamy $`P_{3p}(x)\ge0`$, a z wklęsłości $`1-e^{-4px/D}`$

```math
 P_p(x)=e^{-(x-p)^2/D}(1-e^{-4px/D})
 \ \ge\ e^{-p^2/D}\frac{1-e^{-8p^2/D}}{2p}\,x.
```

Mamy $`D^{-1}e^{-8p^2/D}\le e^{-8p^2}<1/80,\ p<1`$. Zatem po odjęciu modułu ogona zostaje co najmniej $`x e^{-p^2/D}/4`$. Dla $`0\le x\le p/2`$

```math
 P_p'(x)\ge \frac pD e^{-p^2/D},\qquad P_{3p}'(x)\ge0.
```

Ogon pochodnej kosztuje najwyżej jedną piątą pierwszej osłony. Wracając do całej osi i pisząc $`\delta(t)=\operatorname{dist}(t,\pi/2+\pi\mathbb Z)`$, otrzymujemy

```math
 \begin{aligned}
 \operatorname{sgn} W(t,D)&=\operatorname{sgn}(\cos t),\\
 |W(t,D)|&\ge\frac{\sqrt\pi}{8\sqrt{2D}}
             e^{-\pi^2/(16D)}\,\delta(t),\\
 (-1)^{n+1}\partial_t W(t,D)&\ge
 \frac{2p\sqrt\pi}{5\sqrt2\, D^{3/2}} e^{-\pi^2/(16D)}
 \quad (|t-\pi/2-n\pi|\le\pi/8).
 \end{aligned}
```

Każde zero jest proste. Przy $`D\ge c_0/\log a`$ czynnik wykładniczy jest co najmniej $`a^{-\pi^2/(16c_0)}`$. Dla ustalonych całkowitych $`m,l\ge0`$ z szeregu początkowego przez sumowanie modułów mamy

```math
 |\partial_t^m\partial_D^l W(t,D)|
 \le C_{m,l}D^{-(m+2l+1)/2}.
```

Istotnie $`v^{m+2l}e^{-Dv^2/2}\le C D^{-(m+2l)/2}`$ dla $`v\ge0`$, a pozostałą sumę Gaussa ogranicza stała razy $`1/\sqrt D`$. Przy $`D`$ zależnym od $`t`$ trzecia linia dotyczy pochodnej cząstkowej.

### A3. Osłony względne również w pobliżu zera

*Strona 4 w PDF*

W oznaczeniach poprzednich dwóch paragrafów kładziemy $`x=\delta(t)`$, $`U=D^{-1/2}\exp[-(x-p)^2/D]`$, $`v=\min(1,x/D)`$. Dla $`0<D\le1`$ mamy

```math
 |W|\asymp Uv,\qquad
 |\partial_t W|\ge c U/D\quad (x\le p/2).
```

Istotnie $`1-e^{-4px/D}\ge(1-e^{-4p})v`$. W osłonie ogona z §1 po wydzieleniu $`\exp[-(x-p)^2/D]`$ zostaje najwyżej

```math
 16p(x/D)e^{-8p^2/D}\le (2/5)v .
```

Przy $`x\le D`$ wystarcza $`e^{-8p^2/D}\le1/80`$, a przy $`x>D`$ używamy $`x\le2p`$ oraz $`D^{-1}e^{-8p^2/D}\le1/80`$. Dla pochodnej przy $`x\le p/2`$ jak w §2 mamy $`P_p'(x)\ge pD^{-1}\exp[-(x-p)^2/D]`$.

Dla ustalonych $`m,l\ge0`$ zachodzi

```math
 |\partial_t^m\partial_D^l W|
 \le C_{m,l}\, U D^{-m-2l}
 \begin{cases}
 v&m\ \text{parzyste},\\
 1&m\ \text{nieparzyste}.
 \end{cases}
```

Po zróżniczkowaniu dowolnej Gaussowskiej składowej ze środkiem $`b'`$ otrzymujemy osłonę przez

```math
 C D^{-1/2-m-2l}(1+|x-b'|)^{m+2l}\exp[-(x-b')^2/D].
```

Dla wszystkich środków $`|x-b'|\ge |x-p|`$. Po wydzieleniu $`U`$ pozostały szereg jest ograniczony przez szereg przy $`D=1`$ jednostajnie w $`x`$. Dla parzystego $`m`$ pochodna znika w $`x=0`$ przez nieparzystość. Gdy $`x\le D`$, całkujemy następną pochodną od zera do $`x`$, korzystając z ilorazu wartości $`U`$ na tym odcinku ograniczonego przez $`e^{2p}`$. Stąd czynnik $`v`$, a w szczególności $`|\partial_DW|\le C D^{-2}|W|`$.

## Etap 94. B  ·  Nachylenie

### B1. Skala w pobliżu zera sumy Gaussa

*Strona 5 w PDF*

Oznaczmy $`n=r-1,\ 2n=\pi A e^{2A},\ \nu=2n/A,\ \ell=\log A`$, a także $`y_0=\pi/\sqrt8,\ d=y_0-1,\ \rho_0=\pi/4`$. Przez $`W`$ rozumiemy sumę z części A etapu 94. Niech

```math
 \begin{aligned}
 x&=\operatorname{dist}(t,\pi/2+\pi\mathbb Z),\\
 D&=\frac{d}{y_0\ell}+O(\ell^{-2}),\qquad
 w_A=\ell^{3/2}A^{-\rho_0^2y_0/d}.
 \end{aligned}
```

Z części A, §3 przy $`U_0=D^{-1/2}\exp[-(x-\rho_0)^2/D]`$ mamy

```math
 |W|\asymp U_0 \min(1,x/D),\qquad
 |W_t|\asymp U_0/D\quad (x\le\rho_0/2).
```

Ponieważ $`|x-\rho_0|\le\rho_0`$ i $`D^{-3/2}\exp(-\rho_0^2/D)\asymp w_A`$, otrzymujemy jednostajnie

```math
 |W(t,D)|\ge c_0 w_A\min(x,D).
```

Gdy $`x\le2/A`$, mamy również $`U_0/D\asymp w_A`$, bo $`x/D=o(1)`$. Wtedy pochodna $`W_t`$ ma moduł porównywalny z $`w_A`$ i stały znak w całym otoczeniu danego zera, także przy zmianie $`D`$ w podanym przedziale. Wynika to z ciągłości i dodatniej dolnej granicy modułu.

Z pierwotnego szeregu mamy globalnie $`|W|+|W_t|+|W_D|=O(\ell^2)`$, przez porównanie sum potęg z wagą Gaussa z całkami. Wszystkie używane tu ilorazy z mianownikiem $`w_A`$ kosztują co najwyżej ustaloną potęgę $`A`$.

## Etap 94. B  ·  Faza

### B2. Dwa przyrosty fazy

*Strona 6 w PDF*

Niech $`q=n-j,\ m=2q-h,\ a=A_m,\ \pi a e^{2a}=m,\ \nu_m=m/a,\ p=h/\nu_m`$. Rozpatrujemy $`0\le j\le A/\ell,\ h=h_\star+O(A/\ell)`$ przy progu etapu 81. Wtedy $`a=A+O(1/(A\ell))`$, $`\nu_m/\nu\to1`$, $`p=d/\ell+O(\ell^{-2})`$. Zatem $`D=p/\sqrt{y_0^2+p^2}+O(1/a)`$ ma postać z §1.

Podajemy warunek wystarczający do wzorów na różnice potrzebnych w §§5 i 7. Niech

```math
 \begin{aligned}
 t&=\sqrt{\nu_m}\,T(1/a,p)+\eta,
 & T(0,p)&=\pi/(2\sqrt{Y(p)}),\\
 Y(p)&=\sqrt{y_0^2+p^2}-p ,
 & |\Delta_q\eta|+|\Delta_h\eta|&\le A^{O(1)}/\nu ,
 \end{aligned}
```

gdzie $`T`$ jest analityczna w pobliżu zera. Wystarczą też ograniczone ciągłe pierwsze pochodne. Mamy $`a'_m=1/[m(2+1/a)]`$, $`\nu'_m=2/(2a+1)`$, $`(1/a)'_m=O(1/(ma^2))`$. Stąd

```math
 \begin{aligned}
 \sqrt{\nu_m}\,\partial_q(t-\eta)
   &=2\nu'_m(T/2-pT_p)+O(A^{-3}),\\
 \sqrt{\nu_m}\,\partial_h(t-\eta)
   &=T_p-\nu'_m(T/2-pT_p)+O(A^{-3}).
 \end{aligned}
```

Przez twierdzenie o wartości średniej

```math
 \Delta_q t=\frac{c_q+o(1)}{A\sqrt\nu},\qquad
 \Delta_h t=\frac{c_h+o(1)}{\sqrt\nu},\quad
 c_q=\frac{\pi}{2\sqrt{y_0}},\quad c_h=\frac{\pi}{4y_0^{3/2}} .
```

Sama równoważność asymptotyczna dla $`t`$ nie wystarcza do brania różnic.

## Etap 94. B  ·  Założenia lematu

### B3. Dane wystarczające do wykrycia znaku

*Strona 7 w PDF*

Niech $`D_A=\log A+O(1)`$, $`h_\star`$ będzie progiem etapu 81, $`q=n-j,\ m=2q-h`$, gdzie $`j\ge0,\ h`$ są całkowite. Przez $`\mathcal P`$ oznaczamy osłonę $`O(A^C)`$ z dowolnym ustalonym wykładnikiem. Potrzebujemy poniższych założeń w otoczeniu

```math
 h=h_\star+\frac{5A}{2D_A}+O(1),\qquad 0\le j\le A/\ell .
```

Wystarczy każdy ustalony zakres $`O(1)`$ z tymi samymi stałymi osłon w granicy. Dla wniosku §8 założenia stosujemy też na wskazanym tam większym przedziale.

Dla danego $`m`$ znak $`F_{q+1}`$ pokrywa się ze znakiem $`\det G/\det S`$, gdzie $`S=\operatorname{diag}((-1)^{q-i})_{0\le i\le q}`$ i

```math
 \begin{aligned}
 G&=S+\lambda(Lbb^\top+bv^\top+vb^\top)+M E,\\
 \lambda&=M/\sqrt\nu>0,\quad L=-\sqrt\nu\,W(t,D)+b_*,\\
 \log\lambda&=D_A(h-h_\star)-5A/2+O(1).
 \end{aligned}
```

Wszystkie dane są rzeczywiste. Zakładamy

```math
 \begin{aligned}
 &b_0=1,\quad \|b-e_0\|\le C/A,\quad
 v_0=0,\quad\|v\|\le C|W_t(t,D)|/A,\\
 &|b_*|\le\mathcal P,\qquad \|E\|_1\le\mathcal P/\nu .
 \end{aligned}
```

Tu $`e_0`$ jest wektorem jednostkowym, $`\|\cdot\|_1`$ normą śladową. Wystarcza nawet osłona tej samej wielkości w normie operatorowej. Nie wymaga się, by $`b_*`$ było małe w porównaniu z nachyleniem $`w_A`$. Jeśli w poprawce wyjściowej pojawia się $`\nu_m^{-1/2}`$, włączamy czynnik $`\sqrt{\nu/\nu_m}`$ do $`b_*,v`$. Jego zmiany o krok są $`O(1/m)`$.

## Etap 94. B  ·  Wyznacznik

### B4. Dokładna redukcja do dwóch wymiarów

*Strona 8 w PDF*

Dla każdej badanej pary mamy $`M\le\sqrt\nu\,\mathcal P`$, stąd $`\|ME\|\le\mathcal P/\sqrt\nu`$. Macierze $`S+sME`$ dla $`0\le s\le1`$ są odwracalne, więc ich wyznaczniki mają ten sam znak. Przez szereg geometryczny $`P=(S+ME)^{-1}=S+O(\mathcal P/\sqrt\nu)`$. Oznaczmy

```math
 U=b^\top P b,\quad V_1=b^\top P v,\quad
 V_2=v^\top P b,\quad Z=v^\top P v .
```

Z tożsamości $`\det(I+AB)=\det(I+BA)`$ otrzymujemy dokładnie

```math
 \begin{aligned}
 \frac{\det G}{\det(S+ME)}
 &=\det\left(I_2+\lambda
   \begin{pmatrix}L&1\\1&0\end{pmatrix}
   \begin{pmatrix}U&V_1\\V_2&Z\end{pmatrix}\right)\\
 &=1+\lambda(LU+V_1+V_2)+\lambda^2(V_1V_2-UZ).
 \end{aligned}
```

Nie trzeba kontrolować iloczynu błędu macierzy z dużym współczynnikiem $`\lambda L`$. Z §3 i zerowej pierwszej współrzędnej $`v`$

```math
 \begin{aligned}
 U&=(-1)^q+O(A^{-2}),\\
 |V_1|+|V_2|&=O(|W_t|/A^2),\qquad |Z|=O(|W_t|^2/A^2).
 \end{aligned}
```

Przy $`(-1)^q L<0`$ warunkiem wystarczającym do $`F_{q+1}<0`$ jest zatem

```math
 |L|>C_2\left(\lambda^{-1}
          +|W_t|/A^2+\lambda |W_t|^2/A^2\right).
```

Stała $`C_2`$ jest niezależna od $`q,h`$ i kolejnych wyborów całkowitych. Redukcja nie wymaga określonego znaku składnika kwadratowego.

## Etap 94. B  ·  Poziomy

### B5. Wybór poziomu i porównanie faz

*Strona 9 w PDF*

Zakładamy $`D`$ z §1, a przy ustalonym $`h`$ dla kolejnych $`q`$

```math
 \begin{aligned}
 t(q+1,h)-t(q,h)&=(c_q+o(1))/(A\sqrt\nu),\qquad c_q>0,\\
 |\Delta_q D|+\nu^{-1/2}|\Delta_q b_*|&\le\mathcal P/\nu .
 \end{aligned}
```

Tu $`c_q`$ oznacza dodatnią stałą, $`\Delta_q`$ różnicę w przód. Przesunięcia $`t`$ rozumiemy na osi rzeczywistej. Nie używamy ciągłości $`M`$. Kładziemy

```math
 z_h=w_A\exp[D_A(h-h_\star)-5A/2].
```

Z §3 mamy $`\lambda w_A\asymp z_h`$ jednostajnie w $`q`$, a $`z_{h+1}/z_h=e^{D_A}\asymp A`$. Niech $`h_c`$ będzie najmniejszą liczbą całkowitą z $`z_{h_c}\ge\sqrt A`$. Wtedy

```math
 \sqrt A\le z_{h_c}\le C_3 A^{3/2},\qquad
 h_c=h_\star+5A/(2D_A)+O(1)
```

przez $`\log w_A=O(\ell)`$.

Jeżeli $`x(n,h_c)\ge 1/A`$, dla $`q=n,n-1`$ mamy $`x(q,h_c)\ge1/(2A)`$, a wartości $`W`$ mają ten sam znak i moduł co najmniej $`c w_A/A`$. W §4 prawa strona rośnie co najwyżej wielomianowo, a składnik $`\sqrt\nu W`$ dominuje ją i $`b_*`$. Wybieramy jedno z dwóch $`q`$ tak, by $`(-1)^qL<0`$.

Gdy $`x(n,h_c)<1/A`$, wszystkie $`q=n-j,\ 0\le j\le A/\ell`$ na tym poziomie pozostają w otoczeniu tego samego zera o promieniu $`2/A`$. Pozostaje rozpatrzyć właśnie tę sytuację.

## Etap 94. B  ·  Rezonans

### B6. Wystarczy przedział długości rzędu pierwiastka

*Strona 10 w PDF*

W otoczeniu zera z §5 mamy $`|W_t|\asymp w_A`$, więc kryterium §4 przy właściwej parzystości jest spełnione, gdy

```math
 |L|/w_A>C_4\left(z_h^{-1}+A^{-2}+z_h/A^2\right).
```

Przy $`h=h_c`$ wystarcza zatem $`|L|/w_A>C_5/\sqrt A`$. Z różnic §5 i twierdzenia o wartości średniej wynika, że przyrosty $`L`$ po $`q`$ mają wspólny znak i

```math
 c_6 w_A/A\le|\Delta_q L|\le C_6 w_A/A .
```

Istotnie ruch $`t`$ przy ustalonym $`D`$ daje taką dwustronną osłonę przez §1. Zmiana $`D`$ oraz $`b_*`$ kosztuje najwyżej $`\mathcal P/\sqrt\nu=o(w_A/A)`$, ponieważ $`w_A^{-1}`$ jest ograniczone potęgą $`A`$. W szczególności nie szkodzi przejście przez samo zero $`W`$.

Ustalmy $`J=\lceil K\sqrt A\rceil`$ z $`K>4C_5/c_6`$. Dla dużego $`A`$ mamy $`J\le A/\ell`$. Na jednym z końców odcinka $`n-J\le q\le n`$ wartość $`|L|`$ jest co najmniej $`c_6Jw_A/(2A)`$. Sąsiedni punkt wewnątrz odcinka ma ten sam znak i również przekracza wymagany próg. Wybieramy parzystość $`q`$ i otrzymujemy $`F_{q+1}<0`$.

Ponieważ $`q+1=r-j`$, kryterium konieczne znaków z etapu 81 §1 daje

```math
 m(r)\ge m(r-j)>2q-h_c,\qquad
 \Delta=2r-m(r)<h_c+2+2j .
```

W szczególności $`\Delta\le h_\star+5A/(2D_A)+O(\sqrt A)`$. W tej części nie korzystaliśmy z porównania faz na różnych poziomach $`h`$.

## Etap 94. B  ·  Sąsiednie poziomy

### B7. Stała liczba rzędów przy drugim przyroście fazy

*Strona 11 w PDF*

Dołączmy przy ustalonym $`q`$ warunki

```math
 |\Delta_h D|+\nu^{-1/2}|\Delta_h b_*|\le\mathcal P/\nu,\qquad
 \Delta_h t=(c_h+o(1))/\sqrt\nu,\qquad c_h\ne0 ,
```

z ustaloną stałą $`c_h`$. W przypadku bliskim zeru z §5 na poziomach $`h_c,h_c\pm1`$ i dla ograniczonego $`j`$ nadal mamy to samo otoczenie. Jak w §6 z §1 otrzymujemy $`|\Delta_h L|\ge c_7 w_A`$. Wybieramy dużą stałą $`K_0`$ i piszemy $`z=z_{h_c}`$.

Gdy $`A/K_0\le z\le K_0 A`$, prawa strona kryterium z §6 jest najwyżej $`3C_4 K_0/A`$. Argument z końcami odcinka działa teraz z ustalonym całkowitym $`J>2+(8C_4 K_0+4C_6)/c_6`$.

Gdy $`z>K_0 A`$, rozpatrujemy $`h'=h_c-1`$. Z §5 mamy $`K_0/C_3\le z_{h'}\le C_8\sqrt A`$. Gdy $`z<A/K_0`$, bierzemy $`h'=h_c+1`$, więc $`c_8 A^{3/2}\le z_{h'}\le C_3 A^2/K_0`$. W obu przypadkach prawa strona kryterium na obu poziomach jest najwyżej $`C_9/K_0+O(A^{-1/2})`$. Wystarcza $`K_0>8C_9/c_7`$. Istotnie przy $`q=n`$ na jednym z dwóch poziomów zachodzi $`|L|\ge c_7 w_A/2`$, a ruch do $`n-1`$ kosztuje $`O(w_A/A)`$. Znów wybieramy parzystość.

We wszystkich przypadkach znaleźliśmy zły znak z $`j=O(1)`$. Przez ostatni krok §6 dostajemy

```math
 \boxed{\displaystyle \Delta\le h_\star+\frac{5A}{2D_A}+O(1).}
```

Wymagany przedział $`h`$ obejmuje tylko $`h_c-1,h_c,h_c+1`$.

## Etap 94. B  ·  Dokładniejsza osłona

### B8. Zależność od odległości od zera

*Strona 12 w PDF*

Załóżmy teraz dane §§3, 5 i 7 na całym odcinku od $`h_a=\lceil h_\star+3A/(2D_A)\rceil`$ do $`h_\star+5A/(2D_A)+O(1)`$, z możliwością zwiększenia górnego końca o dowolną stałą. Kładziemy

```math
 x_a=\operatorname{dist}(t(n,h_a),\pi/2+\pi\mathbb Z),
 \qquad X=\max(x_a,\nu^{-1/2}).
```

Wówczas

```math
 \boxed{\displaystyle
 \Delta\le h_\star+\frac{3A/2-\log X}{D_A}+O(1).}
```

Jeżeli $`x_a\le A^P/\sqrt\nu`$ przy dostatecznie dużym stałym $`P`$, wynik wynika z §7, bo $`\log\sqrt\nu=A+O(1)`$, a $`P\ell/D_A=O(1)`$.

Inaczej wybieramy

```math
 h=\left\lceil h_\star+\frac{3A/2-\log x_a}{D_A}\right\rceil+N
```

dla dużej stałej całkowitej $`N\ge1`$. Na wspomnianym odcinku fazy dla $`q=n,n-1`$ różnią się od $`t(n,h_a)`$ o $`O(A/\sqrt\nu)=o(x_a)`$. Przez §1 mamy jednakowy znak $`W`$ i $`|W|\ge c w_A x_a/\ell`$. Z §3

```math
 c_N A^N/x_a\le M\le C_N A^{N+1}/x_a .
```

Najpierw wybieramy $`N`$ tak duże, by $`A^N w_A/\ell\to\infty`$, następnie $`P`$ tak duże, by $`\lambda |b_*|+\lambda |W_t|=o(1)`$ przez $`\lambda\le C_N A^{N+1-P}`$. Wtedy $`M|W|\to\infty`$, więc w §4 znak ustala składnik $`\lambda L U`$. Wystarcza $`j=0`$ lub 1. Przeniesienie osłony na $`\Delta`$ daje wzór. Dla $`x_a`$ ograniczonego od dołu przez dowolną ustaloną odwrotną potęgę $`A`$ poprawka wynosi co najwyżej $`3A/(2D_A)+O(1)`$.

## Etap 94. C  ·  Zastosowanie

### C1. Gładka faza odniesienia

*Strona 13 w PDF*

Przy $`u=(1+p/a)/2,\ \alpha=1/2`$ niech $`\widetilde\rho(a,p)`$ minimalizuje na $`[1/100,4]`$ funkcję

```math
 p\log\rho+\frac{4\beta^2}{\rho}
 -2a\left[\mathcal C(u,\rho/a)+\frac{\mathcal C_1(u,\rho/a)}{\pi a e^{2a}}\right],
 \qquad \beta=\pi/8 .
```

Używamy funkcji etapu 93 A5. Jest to dokładnie model $`a\phi_d`$ z B1 tamtej pracy po pominięciu stałych i zastąpieniu logarytmu wyznacznika dwoma wyrazami. Wobec jednostajnej krzywizny błąd położenia dla danych całkowitych spełnia

```math
 |\rho_c-\widetilde\rho(a,p)|\le C a/m^2 .
```

Istotnie po wzięciu pochodnej po $`\rho`$ błąd $`O(a/m)`$ dla pochodnej logarytmu w A5 mnożymy przez $`2/m`$.

Niech $`T_0(1/a,p)=\pi/(2\sqrt{\widetilde\rho(a,p)})`$. Funkcję tę można przedłużyć gładko do $`1/a=0`$ z wartością $`\pi/(2\sqrt{Y(p)})`$. Wystarcza analityczność po pominięciu $`1/m`$, płaskość $`e^{-2a}`$ w $`1/a=0^+`$ i niezerowa krzywizna. Zatem dla B2 mamy $`t=T`$ z etapu 93 D5 oraz $`\eta=O(a\sqrt{\nu_m}/m^2)`$, co wystarcza do obu różnic. Przy $`m_\star=2n-h_\star`$ definiujemy

```math
 \rho_\star=\widetilde\rho(a_\star,p_0(a_\star)),\qquad
 T_\star(r)=\frac{\pi N_\star}{2\sqrt{\rho_\star}} .
```

### C2. Kontrola danych wejściowych

*Strona 14 w PDF*

Rozpatrzmy zakres B2. Zachodzi $`m-m_\star=O(A/\ell)`$, skąd przez etap 81 §12

```math
 a=A+O(1/(A\ell)),\quad H_0(m)-h_\star=O(\ell^{-2}),\quad
 |h-H_0(m)|=O(A/\ell).
```

Z etapu 93 B1 i D5, przy $`D'(a)=O(1/a)`$,

```math
 \log M_0=D_A(h-h_\star)-3A/2+O(1).
```

W B3 bierzemy $`M=M_0,\ D=d_\circ`$ oraz poprawki drugiego wyrazu przemnożone przez $`\sqrt{\nu/\nu_m}`$. Znaki wynikają z etapu 75 §§3–6. Zmiana bazy i odwrócenie porządku są kongruencją rzeczywistą, więc czynnik wyznacznika jest dodatni. Znaki macierzy wyjściowej są dokładnie zadane przez $`S`$. Zatem iloraz wyznaczników ma znak $`F_{q+1}`$ w zerze, także przy osobliwości macierzy końcowej.

Sprawdzamy jeszcze B5 i B7. W wyrażeniu krytycznym dla $`\bar U`$ znosi się $`\log P_q/m`$ z $`\sigma_c`$. Po A5 z etapu 93 można zastąpić $`\log\chi_q/m`$ modelem $`\mathcal C+\mathcal C_1/m`$ z błędem $`O(a/m^2)`$ wraz z ustaloną liczbą pochodnych w zmiennej zespolonej. Pozostałe skalarne dane D1–D3 uzyskuje się przez równania na $`r_0,\rho_c,y_c`$, przez pochodne i działania elementarne. Po przeskalowaniu jak w C1 i B2 etapu 93 pochodne równań względem niewiadomych są oddalone od zera. Każdy błąd zostaje więc ograniczony przez $`A^{O(1)}/m^2`$. Dotyczy to również wartości $`\bar U`$, bo logarytm liczymy lokalnie przy $`H=1`$, gdzie $`\bar U\asymp1`$.

### C3. Różnice i częstość wyjątków

*Strona 15 w PDF*

W gładkich wyrażeniach C2 pochodne względem $`a,p`$ kosztują najwyżej $`A^{O(1)}`$. W szczególności z $`\theta^\tau`$ powstaje $`\log\theta=O(\ell)`$. Zmiana $`q`$ lub $`h`$ o jeden zmienia $`a,p`$ o $`O(1/\nu)`$. Dlatego $`D`$ i wszystkie potrzebne pochodne w punkcie styku zmieniają się o najwyżej $`A^{O(1)}/\nu`$. Z D6 etapu 93 oraz B2 także zmiana $`b_*`$ jest najwyżej $`A^{O(1)}/\sqrt\nu`$, z uwzględnieniem szybkiej fazy. Tym samym sprawdziliśmy wszystkie przesłanki B8.

W C1 od danych $`m_\star,h_\star`$ do $`q=n,h=h_a`$ z B8 przechodzimy o $`O(A/\ell)`$ w zmiennych całkowitych, interpolując gładki model. Stąd

```math
 |t(n,h_a)-T_\star|\le A^{O(1)}/\sqrt\nu,\qquad
 N_\star/\sqrt\nu\longrightarrow1 .
```

Odległość od zbioru zer ma stałą Lipschitza równą 1. Po obcięciu od dołu jak w B8 oba argumenty logarytmu różnią się co najwyżej o czynnik $`A^{O(1)}`$ w obie strony. Koszt w osłonie $`\Delta`$ jest ograniczony. Dostajemy tezę.

Dla rzeczywistego $`r`$ z C1, $`a_\star'\sim1/(2r)`$ oraz $`a p_0'(a)=O(1/\log^2 a)`$ mamy

```math
 T_\star\asymp\sqrt{r/\log r},\qquad
 T_\star'\sim T_\star/(2r).
```

W $`[R,2R]`$ liczba rzędów z $`x_\star\le A^{-k}`$ dla ustalonego $`k>0`$ wynosi $`O_k(R/(\log R)^k+\sqrt R)`$. Istotnie sumujemy po $`O(T_\star(R))`$ zerach długości przeciwobrazów oszacowane przez dolną granicę pochodnej, plus 1 na przedział. Otrzymujemy zatem równość ze strony tytułowej poza zbiorem gęstości zero.
