# Kiedy można podać dokładną liczbę całkowań

[Wersja ze składem matematycznym (PDF)](Sra_etap96.pdf) · [Źródło (TeX)](Sra_etap96.tex) · [Kod i instrukcja](README.md)

**Etap 96**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Chodzi o $`S(s)=\Phi(\sqrt s)`$ i minimum $`m(r)`$ z etapu 81 §1. Przyjmujemy przesłanki i rachunek etapów 89–91 i 93–95. Używamy $`A,h_\star,a_\star,p_0`$ z etapu 81, $`D_A=D(A)`$ z etapu 90, fazy $`T=T_\star(r)`$ z etapu 94 C1 i szeregu $`W`$ z jego części A. Kładziemy

```math
 \begin{aligned}
 n&=r-1,\qquad \ell=\log A,\qquad x=\operatorname{dist}(T,\pi/2+\pi\mathbb Z),\\
 d_0&=\frac{p_0(a_\star)}{\sqrt{y_0^2+p_0(a_\star)^2}},
 \qquad K=\frac{2^{9/4}}{\pi^{3/2}},\qquad H=h_\star+\frac{3A}{2D_A},\\
 h_{\rm eff}&=H-\frac{\log(K|W(T,d_0)|)}{D_A},
 \qquad j_0=\mathbf 1_{\{(-1)^n\cos T<0\}} .
 \end{aligned}
```

Wzoru dla $`h_{\rm eff}`$ używamy przy $`x>0`$. Rząd nazywamy normalnym, jeśli

```math
 x>1/A,\qquad \operatorname{dist}(h_{\rm eff},\mathbb Z)\ge1/\sqrt\ell.
```

**Wynik warunkowy.** Dla wszystkich dostatecznie dużych normalnych rzędów

```math
 \boxed{\displaystyle m(r)=2(r-1)-\lfloor h_{\rm eff}\rfloor-2j_0.}
```

Takie rzędy mają gęstość 1. Część A uzasadnia obie strony równości, część B liczy wyjątki i wyznacza rozkład reszty. Nie jest znana efektywna granica stosowalności. Wyznaczenie fazy wymaga wysokiej dokładności. Nie należy stosować samego przybliżenia jej rzędu wielkości.

## Etap 96. A  ·  Próg całkowity

### A1. Stała w skali zmiany macierzy

*Strona 2 w PDF*

Niech $`j\ge0`$ będzie ograniczone, $`q=n-j,\ h=2q-m=H+O(1)`$. Przez etap 94 A3 dla $`x>1/A`$ mamy $`|\log(K|W(T,d_0)|)|=O(\ell)`$, więc również $`h_{\rm eff}=H+O(1)`$. Rozpatrujemy najpierw $`s=0`$. Dla parametru $`a=A_m`$ z etapu 93 B1 mamy dokładniej

```math
 m\sigma=11a/2-D(a)(h-H_0(m))+C_*(1/2)-1+O(1/a),
```

gdzie $`C_*(1/2)=3\log\pi-(5/4)\log 2`$. Istotnie w etapie 89 używamy $`q/m=1/2+O(1/(a\log a))`$. Wkład $`\mathcal C_1`$ z etapu 93 A5 jest $`O(1/a)`$ na całym przedziale minimum, więc osłona działa na wartość minimum. Koszt drugiego rzędu w B1 tamtej pracy jest wykładniczo mały.

Przez C2 etapu 94 i $`D'(a)=O(1/a)`$ zamiana $`a,H_0(m)`$ na $`A,h_\star`$ kosztuje $`O(1/\ell)`$ w tym wykładniku. Ponadto $`C_0=2/(e\sqrt\pi)+O(1/\ell)`$ z etapu 93 D2 i D5. Wobec $`\nu^2=\pi^2 e^{4a}`$ w zerze dostajemy

```math
 M_0(0)=K\exp[D_A(h-h_\star)-3A/2](1+O(1/\ell)).
```

Stała pochodzi z $`K=2\pi^{3/2}e^{-C_*(1/2)}`$. W szczególności

```math
 M_0(0)|W(T,d_0)|=e^{D_A(h-h_{\rm eff})}(1+O(1/\ell)).
```

Ważny jest tu indeks $`h=2q-m`$ właściwy dla danego bloku.

### A2. Jednakowy znak w całym krótkim przedziale

*Strona 3 w PDF*

Rozpatrzmy $`0\le \nu s\le a^2`$ jak w etapie 95. Piszemy $`T_s,d_s`$ dla parametrów oscylacji tego etapu, a $`\mathcal P`$ dla osłony wielomianem w $`A`$. W §6 tamtej pracy

```math
 |T_s-T|\le\mathcal P/N_\star,\qquad d_s=d_0+O(1/A).
```

Druga osłona wynika z $`p=p_0(a_\star)+O(\mathcal P/N_\star^2)`$. Ponieważ $`x>1/A`$, przez A1–A3 etapu 94

```math
 |W(T,d_0)|\ge A^{-C},\qquad
 W(T_s,d_s)=W(T,d_0)(1+O(\ell^2/A)).
```

Stosujemy osłonę $`|W_D/W|\le C\ell^2`$ przy stałej fazie i globalną osłonę $`|W_T|\le C\ell`$ przy zmianie fazy. Z §7 etapu 95 i A1 otrzymujemy $`M_0(s)\le C M_0(0)e^{-c\nu s}`$. Stały mnożnik wystarcza do wyniku ze strony tytułowej.

Ponieważ $`h=H+O(1)`$, $`M_0(s)\le\mathcal P`$. Oznaczając macierz wyjściową przez $`S_q=\operatorname{diag}((-1)^{q-l})`$, z §6 etapu 95 mamy dla pełnej macierzy

```math
 G_q=S_q-M_0(s)W(T_s,d_s)bb^t+E,\qquad
 \|E\|_1\le\mathcal P/N_\star.
```

Pierwszy wpis $`b`$ to 1, pozostałe mają łączną normę $`O(1/A)`$. Wszystkie osłony są jednostajne na badanym odcinku również dla ustalonego $`j>0`$, bo $`m-m_\star=O(A/\ell)`$. Korzystamy z tego samego argumentu $`s`$ i poziomu $`m`$.

### A3. Który blok rozstrzyga

*Strona 4 w PDF*

Macierz $`S_q+E`$ zachowuje znak wyznacznika i jej odwrotność jest $`S_q+O(\mathcal P/N_\star)`$. Z lematu o wyznaczniku po zmianie rzędu jeden mamy dokładnie

```math
 \frac{\det G_q}{\det(S_q+E)}
 =1-M_0(s)W(T_s,d_s)\,b^t(S_q+E)^{-1}b .
```

Ostatni czynnik ma wartość $`(-1)^q+O(A^{-2})`$. Jak w etapie 94 C2 iloraz ma znak $`F_{q+1}`$. W szczególności jeśli $`(-1)^q\cos T<0`$, to znak jest dodatni niezależnie od wielkości wyrazu głównego w A2. Dla parzystości przeciwnej wielkość ma znaczenie.

Niech $`H_I=\lfloor h_{\rm eff}\rfloor`$ oraz $`m_+=2n-H_I-2j_0`$. Dla $`q=n-j_0,\ m=m_+`$ mamy $`h=H_I`$. Wobec normalności

```math
 D_A(h-h_{\rm eff})\le-D_A/\sqrt\ell\longrightarrow-\infty.
```

Przez A1–A2 zmiana w normie na całym krótkim przedziale jest $`o(1)`$. Interpolacja daje wszystkie ścisłe znaki do rzędu $`n-j_0+1`$, również dla wszystkich niższych bloków. Jeśli $`j_0=1`$, sprawdzamy osobno blok $`q=n`$ na tym samym poziomie $`m_+`$. Wtedy $`h=H_I+2=H+O(1)`$, a $`(-1)^q\cos T<0`$. Pierwszy akapit daje brakujący ścisły znak.

Dla $`\nu s\ge a^2`$ w obszarze III wystarczają §§8–9 etapu 95, gdyż $`2n-m_+=h_\star+3A/(2D_A)+O(1)`$. Obszary I–II mają zapas jak tam. Stąd $`m(r)\le m_+`$.

### A4. Wykluczenie jednego całkowania mniej

*Strona 5 w PDF*

Weźmy $`m_-=m_+-1,\ q=n-j_0`$. Teraz $`h=H_I+1`$ i

```math
 D_A(h-h_{\rm eff})\ge D_A/\sqrt\ell\longrightarrow+\infty .
```

Właśnie dla tego $`q`$ zachodzi $`(-1)^q\cos T>0`$, a więc $`(-1)^q W(T,d_0)>0`$. W $`s=0`$ przez A1–A3 iloraz wyznaczników jest równy

```math
 1-\exp[D_A(h-h_{\rm eff})](1+o(1))<0 .
```

Konieczny znak rzędu $`q+1\le r`$ jest naruszony. Przez etap 81 §1 $`m(r)>m_-`$, co wraz z A3 daje równość ze strony tytułowej.

**Dokładność blisko liczby całkowitej.** Jeśli tylko $`x>1/A`$, bez drugiego warunku normalności, te same osłony dają dla pewnej stałej $`C>0`$

```math
 \begin{aligned}
 2+2j_0+\lfloor h_{\rm eff}-C/D_A\rfloor
 &\le\Delta\\
 &\le 2+2j_0+\lfloor h_{\rm eff}+C/D_A\rfloor .
 \end{aligned}
```

Istotnie w A3 zamiast $`H_I`$ bierzemy dolną podłogę, w A4 górną. Wystarczy, by $`e^{-C}`$ pochłonęło stały mnożnik z A2 z zapasem, a $`e^C>2`$. Dla dużego $`A`$ mamy $`2C/D_A<1`$. Zatem nawet blisko liczby całkowitej pozostają najwyżej dwie sąsiednie możliwości. Bez efektywnej wartości stałej nie jest to numeryczny certyfikat danego rzędu.

Etap 95 zapewnia osłonę dla wszystkich pozostałych rzędów, w tym dla $`x=0`$, gdzie logarytm na stronie tytułowej nie jest określony.

## Etap 96. B  ·  Liczenie rzędów

### B1. Dwie różne prędkości

*Strona 6 w PDF*

W tej części $`X`$ jest górnym ograniczeniem rzędu. Indeks dolny w $`A_X,\ell_X`$ oznacza wartość funkcji $`A(r),\ell(r)`$ przy $`r=X`$. Piszemy

```math
 \begin{aligned}
 d&=y_0-1,\qquad y_0=\pi/\sqrt8,\quad p=\pi/4,\quad K=2^{9/4}/\pi^{3/2},\\
 P&=p_0(a_\star),\qquad d_0=P/\sqrt{y_0^2+P^2},\qquad D_A=D(A),\\
 H&=h_\star+3A/(2D_A),\quad T=T_\star(r),\quad
 x=\operatorname{dist}(T,\pi/2+\pi\mathbb Z),\\
 h_{\rm eff}&=H-\frac{\log(K|W(T,d_0)|)}{D_A}\quad(x>0).
 \end{aligned}
```

Nazwiemy rząd normalnym, gdy $`x>1/A`$ oraz $`\operatorname{dist}(h_{\rm eff},\mathbb Z)\ge1/\sqrt\ell`$. Rozpatrujemy rzędy od stałego dostatecznie dużego $`r_0`$.

Przedłużamy parametry na rzeczywiste $`r`$. Na $`R\le r\le2R`$ mamy $`A=A_R+O(1)`$, $`a_\star=A+O(1/(A\ell))`$. Z analityczności w §12 etapu 81 i $`p_0(a)\log a={\cal Q}_0(1/a,p_0(a))`$ wynika

```math
 p_0(a)=\frac{d}{\log a}+O((\log a)^{-2}),\quad
 p_0'(a)=O(1/(a\log^2 a)),\quad D'(a)=O(1/a).
```

Z równania $`2(r-1)=\pi(a_\star+P)e^{2a_\star}`$ otrzymujemy

```math
 \begin{aligned}
 a_\star'&=\frac{1}{(r-1)(2+(1+p_0'(a_\star))/(a_\star+P))},\\
 h_\star'&=\frac{2(2P+p_0'(a_\star))}{2(a_\star+P)+1+p_0'(a_\star)}.
 \end{aligned}
```

Stąd przy $`\lambda_R=2p_0(a_\star(R))/A_R`$ jednostajnie na tym przedziale

```math
 H'=\lambda_R(1+O(1/A_R)),\qquad
 \lambda_R\sim 2d/(A_R\ell_R).
```

W istocie $`P`$ zmienia się o $`O(1/(A_R\ell_R^2))`$, a pochodna dodanej poprawki w $`H`$ jest $`O(1/(R\ell_R))`$.

### B2. Pełne okresy fazy i osłona pochodnej

*Strona 7 w PDF*

Z C1 etapu 94 mamy $`T=\pi^{3/2}e^{a_\star}/(2\sqrt{\rho_\star})`$, gdzie $`\rho_\star=\widetilde\rho(a_\star,P)`$ jest gładką funkcją $`(1/a_\star,P)`$, o wartości $`y_0`$ w zerze. Używamy pełnej fazy z poprawką dyskretną. Zatem $`\rho_\star'=O(1/(rA\ell^2))`$ i

```math
 T\asymp\sqrt{r/A},\qquad T'=\frac{T}{2r}(1+O(1/A)).
```

Niech $`T_R=T(R)`$. Przecinamy $`[R,2R]`$ w punktach $`T\in2\pi\mathbb Z`$. Każdy pełny odcinek ma długość rzędu $`R/T_R`$, a na nim $`T'`$ zmienia się względnie o $`O(1/A_R)`$, bo $`T`$ wzrasta o $`2\pi`$. Oba niepełne końce mają łączną długość $`O(R/T_R)`$.

Przez $`\theta=T\bmod 2\pi`$ rozumiemy wartość w $`[0,2\pi)`$. Dla każdego przedziału $`J\subset[0,2\pi)`$ względna długość zbioru $`\theta\in J`$ w $`[R,2R]`$ wynosi więc $`|J|/(2\pi)+O(1/A_R)`$. Rozkłada się on na $`O(T_R)`$ przedziałów. Odrzucenie zbioru $`x\le1/A_R`$ usuwa $`O(R/A_R)`$ długości, a przy liczeniu rzędów całkowitych tyle samo punktów, gdyż $`T_R=o(R/A_R)`$.

Na reszcie, z A3 etapu 94 oraz $`d_0\asymp1/\ell`$, mamy

```math
 \begin{aligned}
 |\log(K|W|)|&=O(\ell),\qquad |W_T/W|\ll d_0^{-1}+x^{-1}\ll A_R,\\
 |W_{d_0}/W|&\ll d_0^{-2},\qquad |d_0'|\ll1/(rA\ell^2).
 \end{aligned}
```

Wobec $`D_A=\ell+O(1)`$ i $`|D_A'|=O(1/(rA))`$ otrzymujemy

```math
 |h_{\rm eff}'-H'|\ll A_R T_R/(R\ell_R)=o(\lambda_R/A_R).
```

Zatem B1 można stosować do obu pochodnych również tuż przy granicy odcięcia.

### B3. Część ułamkowa, faza i parzystość

*Strona 8 w PDF*

Niech $`I\subset[0,1)`$ będzie przedziałem, $`J`$ jak w B2, a $`\epsilon=0,1`$. Dla $`g=H`$ lub $`g=h_{\rm eff}`$ zachodzi jednostajnie

```math
 \begin{aligned}
 &\#\{r_0\le r\le X:\ x>1/A,\ \theta\in J,\ \{g\}\in I,\ r\bmod 2=\epsilon\}\\
 &\qquad=\frac{X|I||J|}{4\pi}+O(X/A_X).
 \end{aligned}
```

Nawias $`\{g\}`$ oznacza część ułamkową. Można dopuścić dowolne włączenie końców przedziałów.

Rzeczywiście na $`[R,2R]`$ najpierw narzucamy $`x>1/A_R`$, co kosztuje najwyżej $`O(R/A_R)`$ punktów. Przecinając z $`\theta\in J`$, otrzymujemy $`O(T_R)`$ odcinków. Na odcinku długości $`L`$ pochodna $`g'`$ ma postać z B1. Przeciwobraz każdego pełnego przedziału jednostkowego o końcach całkowitych ma długość $`\lambda_R^{-1}(1+O(1/A_R))`$. Część wybrana przez $`I`$ ma długość $`|I|\lambda_R^{-1}(1+O(1/A_R))`$. Liczenie ustalonej parzystości daje połowę tej długości z błędem $`O(1)`$. Skrajne niepełne przedziały kosztują $`O(1/\lambda_R)`$. Otrzymujemy

```math
 \tfrac12 L|I|+O(L/A_R+L\lambda_R+1/\lambda_R).
```

Ponieważ $`T_R/\lambda_R=o(R/A_R)`$, sumowanie i B2 dają żądany rachunek na bloku. Sumujemy bloki $`R=X/2^j`$ do $`\sqrt X`$, niżej wystarcza liczba wszystkich rzędów.

**Wyjątki.** Na bloku $`1/\sqrt\ell=1/\sqrt{\ell_R}+O(1/A_R)`$. Stosujemy ten sam rachunek do obu końców przedziału jednostkowego. Przy sumowaniu można użyć $`|\ell_R-\ell_X|\ll j/A_X`$ dla $`R\ge\sqrt X/2`$ i $`\sum j2^{-j}<\infty`$. Z B2 wynika

```math
 \boxed{\#\{r_0\le r\le X:\ r\ \text{nie jest normalny}\}
       =2X/\sqrt{\ell_X}+O(X/A_X).}
```

W szczególności liczba rzędów, na których wzór z części A może zawieść, wynosi $`o(X)`$.

## Etap 96. B  ·  Rozkład graniczny

### B4. Przesunięcie zależne od fazy

*Strona 9 w PDF*

Na rzędach normalnych z części A, przy $`u=\{h_{\rm eff}\}`$, mamy

```math
 \Delta-H=2+2j_0-u-\frac{\log(K|W(T,d_0)|)}{D_A},
 \qquad j_0=\mathbf 1_{\{(-1)^{r-1}\cos\theta<0\}} .
```

Użyliśmy znaku $`W`$ z części A etapu 94. W B3 faza $`\theta`$, część ułamkowa $`u`$ i parzystość mają wspólnie graniczny rozkład jednostajny na iloczynie swoich zakresów. Dla każdej fazy poza zerami dokładnie jedna parzystość daje $`j_0=1`$. Zatem w granicy $`j_0`$ ma prawdopodobieństwa $`1/2,1/2`$ niezależnie od $`u,\theta`$. Użycie okresu $`2\pi`$ zachowuje informację o znaku.

Piszemy $`v=|x-p|/p`$. Dla fazy jednostajnej na $`[0,2\pi)`$ odległość $`x`$ jest jednostajna na $`[0,2p]`$, a $`v`$ na $`[0,1]`$. Jeśli $`x\ge1/\ell`$, z $`d_0=d/(y_0\ell)+O(\ell^{-2})`$ i części A etapu 94 mamy

```math
 \begin{aligned}
 \log(K|W|)&=-(x-p)^2/d_0-\tfrac12\log d_0+O(1),\\
 -\log(K|W|)/D_A&=\chi v^2+O(\log\ell/\ell),\qquad
 \chi=\frac{\pi^2y_0}{16d}.
 \end{aligned}
```

Rzeczywiście $`\min(1,x/d_0)`$ jest tu ograniczone od dołu przez stałą dodatnią. Dodatkowy zbiór $`x<1/\ell`$ ma $`O(X/\ell_X)`$ rzędów przez B2, po odrzuceniu $`r<\sqrt X`$.

Niech $`U,V`$ będą niezależne, jednostajne na $`[0,1]`$, a $`J_0`$ niezależne od nich i równe 0 lub 1 z jednakowym prawdopodobieństwem. Zatem przy wyborze rzędu jednostajnie wśród normalnych do $`X`$ otrzymujemy zbieżność według rozkładu

```math
 \boxed{\Delta-h_\star-\frac{3A}{2D(A)}
       \ \Longrightarrow\ 2+2J_0-U+\chi V^2.}
```

W B5 podajemy osłonę błędu także dla wszystkich rzędów.

### B5. Dystrybuanta i tempo zbieżności

*Strona 10 w PDF*

Niech $`F`$ oznacza dystrybuantę zmiennej po prawej stronie w B4. Całkując najpierw względem $`U`$, otrzymujemy

```math
 \begin{aligned}
 F(z)&=\tfrac12\sum_{j=0}^1[L(z-1-2j)-L(z-2-2j)],\\
 L(s)&=\int_0^1(s-\chi v^2)_+\,dv
 =\begin{cases}
 0&s\le0,\\
 2s^{3/2}/(3\sqrt\chi)&0<s<\chi,\\
 s-\chi/3&s\ge\chi .
 \end{cases}
 \end{aligned}
```

Dla ustalonego $`V`$ mamy mieszaninę dwóch rozkładów jednostajnych na rozłącznych odcinkach długości 1. Stąd $`F`$ jest funkcją Lipschitza ze stałą $`1/2`$. Nośnikiem rozkładu jest $`[1,4+\chi]`$, gdyż $`\chi>1`$.

Niech $`F_X`$ oznacza dystrybuantę empiryczną $`\Delta-H`$ na wszystkich rzędach $`r_0\le r\le X`$ lub na samych normalnych. Wtedy

```math
 \boxed{\sup_z |F_X(z)-F(z)|=O(1/\sqrt{\ell_X}).}
```

Istotnie przed wycięciem wyjątków z B3, na rzędach $`x>1/A`$, badamy najpierw $`2+2j_0-u+\chi v^2`$. Dzielimy zakres $`v`$ na $`M=\lceil\ell_X\rceil`$ równych odcinków. Każdy odcinek przy zadanym znaku kosinusa odpowiada ograniczonej liczbie przedziałów $`\theta`$. Przy ustalonym $`j_0`$ zastępujemy $`\chi v^2`$ obiema wartościami skrajnymi. Zostaje warunek przedziałowy na $`u`$. Z B3 łączny błąd częstości to $`O(M/A_X)`$, a przesunięcie argumentu $`F`$ o najwyżej $`2\chi/M`$ kosztuje $`O(1/M)`$.

Przejście do rzeczywistej reszty na rzędach z B4 kosztuje $`O(\log\ell_X/\ell_X)`$ przez tę samą stałą Lipschitza dla $`r\ge\sqrt X`$. Usunięcie albo dowolne uzupełnienie wyjątków oraz zmiana mianownika kosztują $`O(1/\sqrt{\ell_X})`$. Nie potrzeba osłony wartości reszty na zbiorze wyjątkowym. Skrypt count96.py kontroluje wzór na dystrybuantę i dyskretny model liczenia.

### B6. Momenty na wszystkich rzędach

*Strona 11 w PDF*

Etap 95 pozwala kontrolować także duże wartości reszty $`Y_r=\Delta-H`$. Niech $`N_\star=\sqrt\pi e^{a_\star}`$ i

```math
 L_r=\max(0,-\log\max(x,1/N_\star)).
```

Mamy $`|Y_r|\le C+L_r/D_A`$. Na bloku $`R\le r\le2R`$ dla $`u>0`$ zachodzi

```math
 R^{-1}\#\{r:\ L_r\ge u\}\ll e^{-u}.
```

Istotnie zdarzenie wymaga $`x\le e^{-u}`$. Przez dolną osłonę $`T'`$ z B2 przeciwobraz wokół każdego z $`O(T_R)`$ zer zawiera $`O(1+R e^{-u}/T_R)`$ liczb całkowitych. Gdy zbiór jest niepusty, $`e^{-u}\gg 1/T_R`$, bo $`N_\star\asymp T_R`$. Stąd $`T_R/R\ll e^{-u}`$.

Dla ustalonego $`B>0`$ mamy ostatecznie $`D_A\ge2B`$. Na $`x\le1/A`$ zachodzi $`L_r\ge\ell_R`$, więc z sumowania po przedziałach długości 1

```math
 \frac1R\sum_{\substack{R\le r\le2R\\x\le1/A}}\exp(B|Y_r|)
 \ll_B\sum_{j\ge0}e^{-(\ell_R+j)/2}\ll_B A_R^{-1/2}.
```

Bloki sumujemy jak w B3. Poniżej $`\sqrt X`$ wystarcza suma $`O_B(\sqrt X)`$ z tej samej osłony i skończonego początku. Na $`x>1/A`$ mamy $`|Y_r|=O(1)`$. Niech $`\mathbb E_X`$ oznacza średnią po wszystkich rzędach od $`r_0`$ do $`X`$. Z B5 przez całkowanie przez części na stałym odcinku obejmującym także nośnik graniczny, dla zespolonych $`|z|\le B`$ otrzymujemy

```math
 \mathbb E_X e^{zY_r}
 =\frac{e^{2z}+e^{4z}}2\,\frac{1-e^{-z}}z
      \int_0^1e^{\chi zv^2}\,dv+O_B(\ell_X^{-1/2}).
```

Przy zerze bierzemy wartość ciągłą. Wzór Cauchy’ego daje to samo tempo dla każdego ustalonego momentu. Przez niezależność w B4 średnia i wariancja $`Y_r`$ mają odpowiednio postać

```math
 \frac52+\frac{\chi}3+O(\ell_X^{-1/2}),\qquad
 \frac{13}{12}+\frac{4\chi^2}{45}+O(\ell_X^{-1/2}).
```
