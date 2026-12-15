# Dalsze wyrazy asymptotyki jądra Sry

[Wersja ze składem matematycznym (PDF)](Sra_etap77.pdf) · [Źródło (TeX)](Sra_etap77.tex) · [Kod i instrukcja](README.md)

**Etap 77**  ·  15 grudnia 2026  ·  Suplement do etapów 75–76

Piszemy $`R=\log r,\ L=\log R,\ D_r=(2r-m(r))R L/r`$ dla minimum z §1 etapu 75. Niech $`y_0=\pi/\sqrt8,\ d=y_0-1,\ X=L-\log y_0`$. Przez $`z(X)`$ oraz $`{\cal C}(L)`$ oznaczamy pełne funkcje modelowe z etapu 76, przypomniane w §§1 i 8.

**Twierdzenie warunkowe.** Przy przesłankach etapu 75 otrzymujemy dla całkowitych $`r\to\infty`$

```math
 \boxed{\displaystyle
 \begin{aligned}
 D_r={}&4Lz(X)+\frac{4dL+{\cal C}(L)}R\\
       &+\frac{4dL^2+C_{77}L+O(1)}{R^2}.
 \end{aligned}} \tag{1}
```

Kładąc $`\lambda=\log y_0,\ \beta=\log(4/\pi)`$, mamy

```math
 C_{77}=4d(\lambda+1/2-2\beta)+16H_* ,
 \qquad H_*=\frac{1-3\log2}2+\frac{y_0}2(1/2+\log2).
```

Oba jawne składniki w ostatniej linii rosną po pomnożeniu przez $`R^2`$. Aby je rozdzielić, trzeba obniżyć błąd w skali siodła. W tym celu wykorzystujemy symetrię wszystkich parzystych momentów oraz średnią normę odwrotności macierzy.

**Zakres.** Współczynnik przy samym $`1/R^2`$ pozostaje otwarty. Wynik wymaga niezależnego audytu analitycznego wraz z zależnościami. Nie zakładamy RH. Brakuje jawnego progu liczbowego i weryfikacji w Lean.

## Etap 77. Cel

### 1. Granica dokładności w skali siodła

*Strona 2 w PDF*

Zachowujemy definicje z etapu 76

```math
 \begin{gathered}
 n=r-1,\quad M=2n=\pi A e^{2A},\quad
 \nu=M/A,\quad U=\nu/A,\quad \ell=\log A,\\
 {\cal F}(v)=\sqrt{y_0^2+v^2}-1-v\operatorname{arsinh}(v/y_0),\\
 X(a)=\log(2a/y_0),\qquad {\cal R}_a(v)={\cal F}(v)-X(a)v,\\
 Y(v)=\sqrt{y_0^2+v^2}-v,\quad N=(1-3\log2)/2,\quad g=1/2+\log2,\\
 G_1(v)=N+v(1+\log2)-v^2,\quad G(v)=G_1(v)+(g/2-v)Y(v).
 \end{gathered}
```

Niech $`v_a`$ będzie małym dodatnim rozwiązaniem $`a{\cal R}_a(v_a)+G(v_a)=0`$, a $`Xz(X)={\cal F}(z(X))`$ z dodatnim $`z`$. Wykażemy

```math
 \boxed{\Delta=2r-m(r)=\nu v_A+O(U/(A\ell)).} \tag{2}
```

W etapie 76 dowiedliśmy przy tych samych założeniach wersji z $`A^{1/100}`$ w miejsce $`A`$ w mianowniku błędu. Tu potrzebne są nowe osłony. Wybieramy dostatecznie duże stałe $`K,\ C=100K`$ i przyjmujemy

```math
 \rho=C/A,\quad E_A=\rho U,\quad
 c=K U/A,\qquad T=20\nu/c=20A^2/K .
```

Stałe w $`O(U/A)`$ mają być niezależne od dużego $`K`$. Czynniki o koszcie $`o(E_A)`$ mogą wymagać progu dla $`A`$ zależnego od ustalonego już $`K`$. Najpierw ustalamy stałe oszacowań, potem zwiększamy $`K`$, wreszcie przechodzimy z $`A`$ do nieskończoności.

## Etap 77. Dolna strona

### 2. Kontrola wyrazów odrzuconych po stronie dolnej

*Strona 3 w PDF*

W §§2–4 etapu 76 zastępujemy $`a^{-\tau}`$ przez $`C/a`$. Zatem

```math
 a{\cal R}_a(p)+N+p\log2+gY(p)/2=C/(4a),
 \quad\varepsilon=C/(32a).
```

Dla $`a`$ dostatecznie dużego względem $`C`$ mamy $`p\log a\to d`$, $`a{\cal R}_a(p)=O(1)`$ z bezwzględną stałą. Wszystkie reszty w §§2–3 etapu 76 są jednostajne przy $`p=O(1/\log a),\ C/a\le1`$. W szczególności w logarytmie zmiany formy zostaje ubytek $`\varepsilon m/a^2`$ z błędem $`O(m/a^3+\log m)`$ po pochłonięciu straty od mniejszych stopni. W miejscu kontaktu w §3 tamtej pracy zapas wynosi $`3C/(16a^2)+O(a^{-2})`$. Zwiększając $`C`$, zachowujemy ścisłość obu nierówności i odstęp od brzegu pasa rzędu co najmniej $`a^{-2}`$. Koszt szeregu theta pozostaje wielomianowy.

Niech $`v_-(a)=v_a-C/(a^2\log a)`$. W podstawieniu $`p'=v_-/(1-v_-/a)`$ do lewej strony powyższego równania zachowujemy czynnik $`v_-^3`$ w reszcie

```math
 p'=v_-+v_-^2/a+O(v_-^3/a^2).
```

Koszt po przemnożeniu przez $`a\log a`$ jest $`O(1/a)`$. Pozostałe błędy z §4 etapu 76 są $`O(1/a)`$, bo $`{\cal R}_a(v_-)=O(1/a)`$, a $`v_-=O(1/\log a)`$. Otrzymujemy tam $`a{\cal R}_a(v_-)+G(v_-)+O(1/a)=(1+o(1))C/a+O(1/a)`$. Po zwiększeniu $`C`$ nadal

```math
 (1-v_-/a)p>v_-+C/(2a^2\log a).
```

Zachodzi monotoniczność jak w etapie 76. Dostajemy te same znaki i osłony norm na drodze statycznej oraz na poziomach odniesienia.

## Etap 77. Macierze

### 3. Wspólna postać macierzy

*Strona 4 w PDF*

Przy $`v=v_A,\ v_0=v_-(A)`$ bierzemy

```math
 h_0=2\lfloor\nu v_0/2\rfloor,\quad h=\lceil\nu v+E_A/\ell\rceil,
 \quad s_1=h-h_0,\quad m_0=M-h_0.
```

Mamy $`\Delta\ge h_0+2`$ i $`s_1=2E_A/\ell+O(1)`$. Zakładamy na podciągu rzędów nieujemność znaków w trójkącie z etapu 75 §13 do $`T`$. Dla $`0\le t\le T`$ parametry siodła spełniają

```math
 a=A+O(A/K),\qquad L_{\rm siodła}=2A+O(1/K).
```

Istotnie $`L_{\rm siodła}=2A_{m_0}+\log(A_{m_0}/a)`$ na ruchomym poziomie, a $`a=L_{\rm siodła}/2-8t/L_{\rm siodła}`$. Te same osłony działają na pobliskich poziomach. Stąd $`a\ge A/2`$ i $`w_t/w`$ jest ograniczone z obu stron. W §§13–17 etapu 75 porównujemy współczynniki na tym samym poziomie i przy tym samym $`t`$, więc wystarcza ta porównywalność. W szczególności $`D_i\ge c_0/A`$ oraz $`|r_i-r_{i-1}|=O(A^{-2})`$.

Niech $`J`$ będzie jedną z macierzy naturalnych z §§17–18 etapu 75, rozmiaru $`j`$. Kładziemy $`a_j=A_{2j}`$, $`w'=4\nu_j/a_j`$ na drodze statycznej, a w przypadku ruchomym $`j=n,\ a_j=A,\ w'=w_t`$. Zatem $`w'=O(U),\ w'/a_j=O(U/A)`$. Po podobieństwie z §5 etapu 75 macierz $`B=J/w'`$ ma nieujemną część hermitowską, ograniczoną normę oraz ślad porównywalny z $`j`$. Z (3) etapu 75 jej przekątna i sąsiednie elementy są z błędem $`O(1/a_j)`$ równe

```math
 x_i=1-i/j,\qquad \pm\tfrac12\sqrt{1-x_i^2}\quad(0\le i<j).
```

Dla pary na styku $`i-1,i`$ stosujemy indeks $`i`$ i względny błąd w $`B_i`$.

### 4. Parzyste ślady i duże moduły

*Strona 5 w PDF*

Dzielimy indeksy na kolejne bloki długości porównywalnej z $`B_0=\lceil a_j^6\rceil`$. Stały indeks startowy drogi zwiększamy tak, by $`B_0\ll j`$. Po odcięciu połączeń między blokami otrzymujemy $`B_c`$. Następnie zamrażamy współczynniki z §3 na lewym końcu każdego bloku, otrzymując $`B_f`$. Mamy dla normy śladowej i operatorowej

```math
 j^{-1}\|B-B_c\|_1=O(1/B_0),\qquad
 \|B_c-B_f\|=O(1/a_j+\sqrt{B_0/j}).
```

Blok długości $`m'`$ jest normalny o wartościach własnych $`x+\mathrm{i}\sqrt{1-x^2}\cos(k\pi/(m'+1))`$, $`1\le k\le m'`$, przez podobieństwo diagonalne i bazę sinusów. Średnia funkcji Lipschitza różni się od średniej półsferycznej z §20 etapu 75 o $`O({\rm Lip}(f)(1/B_0+\sqrt{B_0/j}))`$ przez sumy Riemanna.

Dla parzystego $`l\ge2`$ średnia $`(X+\mathrm{i}Y)^l`$ na półsferze jest równa średniej na sferze przez symetrię środkową i znika przez obrót. Rozkładając różnicę potęg na $`l`$ składników i korzystając z obu norm, dostajemy

```math
 |\operatorname{tr}B^l|\le j l C_0^l/a_j .
```

Przy $`|p|\ge M_1 w'`$ dla dużego $`M_1`$ parzyste wyrazy szeregu logarytmu kosztują zatem $`O((w'/a_j)\operatorname{tr}J/|p|^2)`$. Dla nieparzystych $`l\ge3`$ używamy $`|\Re p^{-l}|\le l|\Re p|/|p|^{l+1}`$ i rzeczywistości śladów. Na pionie i okręgu etapu 75 mamy $`|\Re p|\le c+|p|^2/\nu`$. Koszt poza pierwszym śladem wynosi więc najwyżej

```math
 C_2(c/M_1^2+U/A)\operatorname{tr}J/|p|^2.
```

Po wyborze $`M_1`$, a następnie $`K`$, dostajemy (16) etapu 75.

### 5. Średnia norma odwrotności

*Strona 6 w PDF*

Dla $`|p|\le M_1 w'`$ zwiększamy $`K`$ tak, by na okręgu i na pionie $`\Re p\ge c/2`$. Stąd $`w'\ge c/(2M_1)`$, więc $`a_j\ge A/2`$ dla dużych $`A`$. Niech $`z=p/w'`$, $`|z|\le M_1`$ i $`e=\Re z\ge K/(C_3 A)`$. Celem jest

```math
 j^{-1}\log|\det(I+B/z)|
 ={\mathbb E}\log|1+(X+\mathrm{i}Y)/z|+O(1/A) \tag{3}
```

przy średniej z §20 etapu 75. Przy odcinaniu połączeń, jak w tamtym paragrafie, koszt wynosi $`O(1/(e B_0))`$. W kroku zamrażania używamy silniejszej osłony

```math
 j^{-1}\|(zI+B_f)^{-1}\|_1=O(1).
```

Przez normalność i §4 wystarczy ograniczyć średnią $`1/|z+X+\mathrm{i}Y|`$, gdyż błąd sumy Riemanna jest $`O(e^{-2}(1/B_0+\sqrt{B_0/j}))=o(1)`$. Mamy

```math
 |z+X+\mathrm{i}Y|^{-1}
 \le X^{-1/2}|Y+\Im z|^{-1/2}.
```

Współrzędna $`Y`$ jest jednostajna na $`[-1,1]`$. Przy ustalonym $`Y`$, $`X=\sqrt{1-Y^2}\cos\theta`$ z jednostajnym kątem w $`[-\pi/2,\pi/2]`$. Średnia warunkowa $`X^{-1/2}`$ wynosi więc $`C_4(1-Y^2)^{-1/4}`$. Stosujemy nierówność Höldera z wykładnikami $`3`$ i $`3/2`$. Trzecia potęga pierwszego czynnika jest całkowalna, zaś całka z $`|Y+\Im z|^{-3/4}`$ jest jednostajnie ograniczona.

Ta osłona dotyczy średniej wartości singularnych odwrotności. Sama norma operatorowa może tu rosnąć proporcjonalnie do $`A`$.

## Etap 77. Wyznacznik i okno

### 6. Domknięcie osłony i wybór pasma

*Strona 7 w PDF*

Dla $`V=(B_c-B_f)(zI+B_f)^{-1}`$ mamy $`\|V\|\le C_5/K<1/2`$ po zwiększeniu $`K`$, a $`\|V\|_1/j=O(1/A)`$ przez §5. Szereg logarytmu daje

```math
 j^{-1}|\log|\det(I+V)||\le2\|V\|_1/j=O(1/A).
```

Dla logarytmu zamrożonej macierzy błąd sumy Riemanna to $`O(e^{-1}(1/B_0+\sqrt{B_0/j}))=o(1/A)`$. Dostajemy (3). Średnia po prawej jest co najmniej $`e/[2(1+M_1)^2]`$ przez odbicie z §20 etapu 75. Przy dostatecznie dużym $`K`$ mamy zatem $`|\chi(-1/p)|\ge1`$. Dla pary sąsiednich macierzy stosujemy podział przy $`M_1\max(w'_1,w'_2)`$. Na mniejszej części dowód działa z $`2M_1`$, bo skale sąsiednie mają iloraz dążący do 1.

Na pionie mamy osłonę co najmniej 1 również przy większych modułach przez §4. Na okręgu $`\Re p=c-|p|^2/\nu`$ przejście obejmuje bieguny przez $`K`$ większe od stałej w $`|\mu_i|^2/\nu=O(U/A)`$. W mniejszym zakresie modułów czynnik Gaussa z (19) etapu 75 jest najwyżej $`\exp(-c_6 K\nu/M_1^2)`$ przez $`\Re(1/(2c-p))\ge c_7 c/|p|^2`$. To wystarcza do (19) po zwiększeniu $`K`$.

Stosujemy teraz §7 etapu 76 z $`b=\pi/8,\ \sigma=2\sqrt2`$ oraz

```math
 \xi_0=\sigma\nu[1+(g/2-v)/A],\quad \xi=\xi_0+PU,\quad
 3\rho/2\le P\le2\rho,\quad R_*=A^2\nu .
```

Koszt odcięcia okna $`O(k^2/R_*)`$ w logarytmie wynosi $`O(U/(A\ell^2))=o(E_A)`$.

## Etap 77. Oszacowania

### 7. Kontrola stałych w obu wykładnikach

*Strona 8 w PDF*

W §§5–6 etapu 76 błąd sumowania norm jest $`O(U/A)+o(E_A)`$. Wyrazy od przesunięć o $`s_1`$ i koszt odwrotności w (15) etapu 75 to $`O(s_1+\log A)=o(E_A)`$. Przy $`t=0,\ m=M-\nu v+O(s_1+1)`$ mamy $`A_m=A+O(v/A+(s_1+1)/M)`$. W szczególności

```math
 \frac m{A_m}=\nu-vU+O(U/A)+O((s_1+1)/A).
```

Stąd w normie pozostaje $`G_1(v)U`$ z tym samym błędem co wyżej. Dla statycznej drogi i $`D=\nu-\nu_j\le L_0 U`$ z ustalonym $`L_0`$ zachodzi (4) etapu 76 z błędem $`O_{L_0}(U/A)+o(E_A)`$ w pierwszej linii, a $`O_{L_0}(\nu^2/A^2)`$ w drugiej. Istotnie zmiana $`a_j-A`$ to $`O_{L_0}(1/A)`$. W iloczynie norm pomijamy niedodatni wyraz $`l\log(w_j/w)`$.

Dla $`D>L_0 U`$ używamy osłony $`-D/2+O(U)`$ jak w §23 etapu 75. Stała jest niezależna od dużego $`K`$ po przyjęciu $`A`$ dostatecznie dużego względem niego. Wynika to z $`c\le U,\ |v_0-z_A|=O(1/(A\ell))`$, (4) etapu 75 i $`S_J=2\nu_j^2+O(\nu U)`$. Ustalamy najpierw $`L_0`$, by ta osłona była mniejsza od $`-U`$.

Dla $`{\cal B}`$ z §8 etapu 76 mamy

```math
 {\cal B}(h_0)=E_A+O(U/A)+o(E_A),\quad
 {\cal B}(h)=-E_A+O(U/A)+o(E_A).
```

Koszt zmiany pochodnej $`-\ell`$ o $`O(1)`$ wynosi $`O(E_A/\ell)`$. W (19) etapu 75 pozostaje dla bliskich stopni

```math
 (S_J-\xi^2/(4\gamma))/\nu=-4D-\sqrt2 PU+8c+O_{L_0}(U/A)+o(E_A).
```

## Etap 77. Przeliczenie

### 8. Zakończenie oszacowania w skali siodła

*Strona 9 w PDF*

W §§8–9 etapu 76 oba wykładniki po przesunięciu, podzielone przez $`E_A`$, są teraz ograniczone odpowiednio przez

```math
 \begin{aligned}
 &-1+2b+O(1/C)+o(1),\\
 &1+\tfrac32(b-\sqrt2)+0{,}08+O_{L_0}(1/C)+o(1).
 \end{aligned}
```

Obie główne stałe są ujemne. Po wyborze $`K`$ i $`C=100K`$ zachowujemy stały zapas. Na osi rzeczywistej $`(8U/c)^h=\exp[(d+o(1))\nu]`$. To mieści się w osłonie ogonów z etapu 75 §24, gdyż $`\log|\Omega|\le(2d+o(1))\nu,\ cT=20\nu`$. W teście theta parametr $`2c/\nu=2K/A^2`$, połowa szerokości pasma w skali $`\xi/\nu`$ to $`C/(4A^2)`$. Koszt wycieku wynosi $`O_K(A^{11/2}/\sqrt\nu)`$, zatem nadal $`o(\nu^{-1/3})`$. Otrzymujemy sprzeczność i $`h_0+2\le\Delta<h+3+s_1`$ jak w etapie 75. To dowodzi (2).

**Pełne funkcje potrzebne do zmiany zmiennej.** Dla $`X=L-\lambda,\ t=L-\beta`$ niech

```math
 Z=z(X),\qquad H(X)=\frac{G(z(X))}{X+\operatorname{arsinh}(z(X)/y_0)}.
```

Mamy $`z'(X)=-Z/[X+\operatorname{arsinh}(Z/y_0)]`$. Z etapu 76 §10

```math
 {\cal C}(L)=4Lt[Z-z'(X)]+8LH(X)-4dL .
```

Zachowujemy pełne wartości tej funkcji i $`z`$. Obcięcie po dowolnej ustalonej liczbie niezerowych wyrazów szeregu $`z`$ zasłaniałoby badany efekt już w pierwszej skali przez etap 73 §24.

### 9. Dwa wyrazy i granica wniosku

*Strona 10 w PDF*

Oznaczmy $`B=2A`$. Z $`B+\log B=R+\beta+\log(1-1/r)`$ wynika

```math
 \begin{aligned}
 B&=R-t+t/R+O(L^2/R^2),\\
 X(A)&=X-t/R+(t-t^2/2)/R^2+O(L^3/R^3).
 \end{aligned}
```

Z (2) i etapu 76 §1

```math
 D_r=4L(R/B)[z(X(A))+2H(X(A))/B]+O(R^{-2}).
```

Czynnik $`1-1/r`$ mieści się w reszcie. Po rozwinięciu i odjęciu dwóch pierwszych grup z (1), a następnie pomnożeniu przez $`R^2`$, pozostaje

```math
 4L[(t^2-t)Z+(t-3t^2/2)z'+t^2z''/2+4tH-2tH']+O(1).
```

Wszystkie pochodne liczymy w $`X`$. Reszty Taylora są dopuszczalne, bo $`z,H`$ mają szeregi analityczne w $`1/X`$ w otoczeniu zera. Wstawiamy

```math
 Z=d/L+d\lambda/L^2+O(L^{-3}),\qquad
 H=H_*/L+O(L^{-2}),\qquad z'=-d/L^2+O(L^{-3}).
```

Dostajemy $`4dL^2+[4d(\lambda+1/2-2\beta)+16H_*]L+O(1)`$, czyli (1). Współczynniki wynoszą odpowiednio $`0{,}44288293815836\ldots`$ oraz $`2{,}02047281434742\ldots`$.

**Kontrole i ograniczenie.** Skrypt sharp77.py sprawdza parzyste momenty do rzędu 64, wyznaczniki i ślady odwrotności 60 bloków oraz przeliczenie modelu dla ośmiu argumentów. Pozostawione $`O(1)`$ może zawierać dodatkowy wkład od jądra. Aby poznać sam współczynnik przy $`1/R^2`$, trzeba wyznaczyć granicę $`(\Delta-\nu v_A)A\ell/U`$. Obecnie otrzymujemy ograniczoność tego wyrażenia.
