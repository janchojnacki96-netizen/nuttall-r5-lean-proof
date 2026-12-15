# Wykluczenie zaokrąglania przez dodatnie przesunięcie

[Wersja ze składem matematycznym (PDF)](Sra_etap90.pdf) · [Źródło (TeX)](Sra_etap90.tex) · [Kod i instrukcja](README.md)

**Etap 90**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Stosujemy definicję minimum $`m(r)`$ dla jądra Sry z etapu 81 §1. Niech

```math
 \Delta=2r-m(r),\qquad 2(r-1)=\pi A e^{2A},\qquad \ell=\log A .
```

Próg $`h_\star`$ oraz funkcje $`p_0,{\cal Q}_0`$ pochodzą z etapu 81 §12. Kładziemy $`D(a)=\log a-\partial_p{\cal Q}_0(1/a,p_0(a))`$.

**Twierdzenie przy przesłankach §1.** Dla całkowitych $`r\to\infty`$

```math
 \boxed{\displaystyle
 \Delta\ \ge\ h_\star+\frac{A}{D(A)}-O(1),\qquad
 \liminf_{r\to\infty}\frac{\ell}{A}(\Delta-h_\star)\ge1 .}
```

Różnica rośnie do nieskończoności. W szczególności nie wystarcza żadne zaokrąglenie $`h_\star`$ z ograniczonym błędem. W §10 przechodzimy do wzoru w zmiennej $`r`$ z etapów 83 i 86.

**Metoda.** W §12 etapu 81 użyto oszacowań logarytmów z błędem rzędu $`\log m`$. Zachowamy czynniki odpowiadające temu rzędowi. W logarytmie normy pojawia się dodatkowe $`11L/4`$. Zmianę formy można opłacić już za $`9L/4+O(\log a)`$. Różnicę wykorzystamy do przesunięcia poziomu całkowań. Zysk pochodzi z całkowania w pobliżu jednego punktu i ze wzoru Poissona przy naprzemiennych znakach.

Jest to wynik jednostronny. Nie dowodzi, że współczynnik 1 jest optymalny. Przesłanki i nowy argument wymagają audytu analitycznego. Nie zakładamy ani nie dowodzimy RH.

## Etap 90. Dane wejściowe

### 1. Które wcześniejsze oszacowania są potrzebne

*Strona 2 w PDF*

Korzystamy z założeń §1 etapu 81 i jego §§2–10, odpowiednio modyfikując wybór $`p,\sigma`$ oraz osłony. W szczególności zachowujemy siodło z części III etapu 65, porównanie dyskretne i drogę z §3 etapu 75 do zatrzymania na $`a\theta=2y_0`$, gdzie $`y_0=\pi/\sqrt8`$. Używamy tylko dolnej strony porównania. Etapy 82–88 nie są potrzebne do oszacowania względem $`h_\star`$.

Przy poziomie całkowań $`m`$ oraz argumencie $`s\ge0`$ kładziemy

```math
 m=\pi a e^L,\quad16s=L^2-2La,\quad \alpha=a/L,\quad
 k_0=8/L,\quad w_s=mk_0/a.
```

Mamy $`L\ge2a`$. Dla dostatecznie dużego $`a`$ wybieramy

```math
 \begin{aligned}
 p&=p_0(a)+\frac{a(L/2-80\log a)}{mD(a)},
 &\sigma&=\frac{9L/4+40\log a}{m},\\
 q&=\left\lfloor\frac m2(1+p/a)\right\rfloor,
 &\tau&=2q/m,\quad \widehat p=a(\tau-1).
 \end{aligned}
```

Z analityczności $`{\cal Q}_0`$ mamy $`D(a)=\log a+O(1)`$. Zarówno $`p-p_0(a)`$, jak i $`\sigma`$ są mniejsze od każdej ustalonej odwrotnej potęgi $`a`$, jednostajnie w $`L\ge2a`$. Zatem $`p\log a\to d=y_0-1,\ {\cal R}_a(p)=O(1/a)`$, jak wymaga zatrzymanie wcześniejszej drogi.

Niech $`P_i>0,\ Q_i,\ M_i,\chi_i`$ będą modułami norm, wielomianami monicznymi, macierzami i wyznacznikami w punkcie zatrzymania jak w §§4–5 etapu 75. Wystarczy zachować znaki formy bez dodatkowego czynnika $`X`$ do stopnia $`q`$.

## Etap 90. Norma

### 2. Czynnik z siodła i z sumy logarytmów

*Strona 3 w PDF*

Przy $`h=q/m`$ oraz funkcji $`{\cal N}`$ z §5 etapu 81 zachodzi

```math
 \boxed{\log P_q=m{\cal N}(h)+11L/4+O(1).}
```

Najpierw odtwarzamy $`P_0`$ w skali z §3 etapu 75. Z §2 i (5) części III etapu 65 w zerze zmiennej przesunięcia, po przywróceniu pełnej amplitudy pierwszego składnika,

```math
 \begin{aligned}
 P_0&=\frac{(m/a)^m}{\Gamma(m)}
       2\pi^2 e^{9L/4} e^{m(\log a-1/a)}
       \sqrt{2\pi/(ma)}\,(1+o(1)),\\
 \log P_0&=m(1-1/a)+9L/4-\tfrac12\log a+O(1).
 \end{aligned}
```

Istotnie w siodle mamy $`v=a,\ M_1(0)=1+O(e^{-L})`$ oraz $`-a\phi_{\xi\xi}=1+O(1/a)`$. Ostatni pierwiastek w pierwszej linii zawiera $`1/v`$. Użyliśmy wzoru Stirlinga i wykładniczo małej względnej zmiany przy przejściu od całki pomocniczej do zatrzymania.

Dla $`1\le i\le q`$ potrzebny jest **błąd $`O(1/m)`$ w samym logarytmie** z §4 etapu 81. Daje on

```math
 \sum_{i=1}^q \log B_i
 =\sum_{i=1}^q \log(i/m)+m\int_0^h\Lambda(t,0)\,dt+O(1).
```

Błąd dyskretyzacji części regularnej jest ograniczony przez osłonę pochodnej. Pierwsza suma to $`m(h\log h-h)+\frac12\log m+O(1)`$ przez $`h\to1/2`$. Dodając $`\log P_0`$, dostajemy tezę, bo $`\log(m/a)=L+\log\pi`$. Błąd $`O(1/m)`$ tylko dla $`B_i`$ bez dzielenia przez $`i/m`$ nie wystarczyłby w tej argumentacji.

## Etap 90. Droga końca

### 3. Miejsce kontaktu i zapas

*Strona 4 w PDF*

Stosujemy §§7–10 etapu 81 z $`p,\tau,\sigma`$ z §1. Na $`a^{-2}\le y\le2y_0`$ dla $`\theta=y/a,\ x=\theta H,\ |H|\le1,\ t=e^x-1`$ mamy

```math
 \begin{aligned}
 W&=-at,\qquad {\cal Q}=16s+2L(W+u),\\
 u&=a\theta^\tau \exp[(\log P_q)/m-1-S_*(x)-\sigma]
                     \frac{H+\theta/2}{1+\theta H/2}.
 \end{aligned}
```

Faza $`S_*`$ jest obliczana z dokładnej macierzy stopnia $`q`$. Niech $`\rho_*`$ minimalizuje $`\varphi_a(\widehat p,\rho;1/2)`$ na przedziale z etapu 81 §6. Z definicji $`{\cal Q}_0`$ i $`\widehat p\le p`$ wynika

```math
 m\varphi_a(\widehat p,\rho;1/2)
 \ge -L/2+80\log a+c_1(m/a)(\rho-\rho_*)^2-O(1).
```

Istotnie wartość minimum maleje z $`p`$, a jej pochodna przy $`p_0`$ to $`-D(a)/a`$. Koszt reszty Taylora po pomnożeniu przez $`m`$ wynosi $`O(m(p-p_0)^2/a)=o(1)`$. Krzywizna $`a\varphi_a`$ ma stałą dodatnią dolną granicę.

Przy $`H=1,\ 1/10\le y\le y_0`$ i ograniczonym $`s`$ kładziemy $`\rho=at/r_0(x)`$, jak w §10 etapu 81. W tamtej tożsamości pozostawiamy $`\widehat p`$, więc nie ma błędu zaokrąglenia. Z §2 i osłony $`O(|z|/m)`$ dla znormalizowanego logarytmu wyznacznika z §5 etapu 81 otrzymujemy

```math
 m\log(u/u_{\rm br})\ge m\varphi_a(\widehat p,\rho;1/2)
             +11L/4-m\sigma-O(1+ms/a^2).
```

Tu $`u_{\rm br}=k_0(mt/w_s-b^2),\ b=\pi/8`$. Użyliśmy nieujemności $`j_*-1-\log j_*`$ oraz $`|\alpha-1/2|=O(s/a^2)`$.

### 4. Dwie zmienne lokalizujące kontakt

*Strona 5 w PDF*

Kładziemy $`P=\pi/2`$ i

```math
 E=\Re{\cal Q}+P^2-\frac{(\Im{\cal Q})^2}{4P^2},\qquad
 \delta=\frac{a\log a}{m}.
```

Dla ograniczonego $`s`$, przy $`1/10\le y\le y_0,\ H=e^{\mathrm{i}\omega},\ |\omega|\le\pi`$, zachodzi

```math
 E\ge c_2\big(s+\delta+(\rho(y)-\rho_*)^2+p^2\omega^2\big),
 \qquad
 \rho(y)=\frac{a(e^{y/a}-1)}{r_0(y/a)} .
```

Istotnie przy $`H=1`$ w §3 zostaje $`40\log a-O(1)`$ oraz składnik kwadratowy i błąd $`O(ms/a^2)`$. Ponieważ $`mt/w_s\asymp a`$, używamy jak w §10 etapu 81

```math
 E=16s+16(mt/w_s-b^2)(u/u_{\rm br}-1),
 \qquad e^x-1\ge x .
```

Koszt $`O(s/a)`$ pochłania $`16s`$. Przez §7 tamtej pracy $`\rho'(y)=1+O(1/a)`$.

Dla $`v=\Re H`$ pochodna $`E`$ po $`v`$ wynosi

```math
 -4y C_y+8y^2 C_y^2 v/P^2+O(1/a),\qquad C_y=1+p\log(2a/y).
```

Jak w §9 etapu 81 mamy $`yC_y\le y_0^2-c_3p^2`$, więc pochodna jest najwyżej $`-c_4p^2`$. Wystarcza $`1-\cos\omega\ge2\omega^2/\pi^2`$. Dla $`y_0\le y\le2y_0`$ pozostaje zapas $`E\ge c_5p^2`$, a dla małego $`y`$ zapas stały. Przy dużym $`s`$ i przy $`L>3a`$ działają bez zmian osłony §9 etapu 81. Dzięki zasadzie minimum cała droga leży w dziedzinie theta, również wewnątrz dysków.

## Etap 90. Jądro theta

### 5. Zysk z naprzemiennych znaków

*Strona 6 w PDF*

Dla ograniczonego $`s`$ na zakresie $`1/10\le y\le y_0`$ z §4 mamy

```math
 |S({\cal Q}/16)|\le C p^{-1} E^{-9/4}.
```

Wystarczy rozpatrzyć małe otoczenie punktu $`-P^2`$. Istotnie $`{\cal Q}`$ jest ograniczone, a $`|\Im{\cal Q}|\le C|\omega|`$ przez rzeczywiste współczynniki i ograniczoną pochodną z §9 etapu 81. Stąd

```math
 |{\cal Q}+P^2|\le C(E+|\Im{\cal Q}|)\le C\sqrt E/p .
```

Poza otoczeniem mamy $`E\ge cp^2`$. Absolutna osłona pierwotnego szeregu daje tam $`O(E^{-5/2})`$, bo na tym zwartym zakresie $`\Re\exp\sqrt{\cal Q}\ge cE`$.

W otoczeniu wybieramy $`U=\sqrt{\cal Q}`$ blisko $`\mathrm{i}P`$ i $`z=\exp U-\mathrm{i}`$. Mamy $`|z|\le C\sqrt E/p`$ i $`\Re z\asymp E`$, gdyż

```math
 E=(P^2-(\Im U)^2)(1+(\Re U)^2/P^2).
```

Przy $`\Theta(z)=\sum_{n\in\mathbb Z}(-1)^n e^{-\pi n^2 z}`$ dostajemy

```math
 S({\cal Q}/16)=e^{U/4}\left(e^{2U}\Theta''(z)+\tfrac32 e^U\Theta'(z)\right).
```

Przez wzór Poissona dla Gaussa z częstością $`1/2`$ i przedłużenie analityczne na $`\Re z>0`$

```math
 \Theta(z)=z^{-1/2}\sum_{n\in\mathbb Z} e^{-\pi(n+1/2)^2/z}.
```

Obydwa szeregi wolno różniczkować na zwartych podzbiorach tej półpłaszczyzny. Przesunięcie o połowę usuwa wyraz o zerowej częstości po prawej stronie.

### 6. Całka zamiast kresu górnego

*Strona 7 w PDF*

Dla $`0<|z|\le1,\ b_n=n+1/2`$ obie pochodne szeregu Poissona ogranicza

```math
 C|z|^{-9/2}\sum_{n\in\mathbb Z} b_n^4
              \exp[-cE b_n^2/|z|^2].
```

Użyliśmy $`|b_n|\ge1/2`$. Przy $`u=|z|/\sqrt E>0`$ suma jest $`O(u^5)`$. Dla $`u\ge1`$ wynika to z porównania z całką i maksimum, a dla $`u<1`$ z zaniku wykładniczego w $`1/u^2`$. Zostaje $`O(E^{-9/4}\sqrt u)`$, co dowodzi osłony §5, bo $`u\le C/p`$.

Z §4 po zmianie $`y\mapsto\rho(y)-\rho_*,\ \omega\mapsto p\omega`$ mamy

```math
 \begin{aligned}
 \int_{1/10}^{y_0}\!\int_{-\pi}^{\pi}|S({\cal Q}/16)|\,d\omega\,dy
 &\le C p^{-2}\int_{\mathbb R^2}(\delta+|z'|^2)^{-9/4}\,dz'\\
 &\le C p^{-2}\delta^{-5/4}.
 \end{aligned}
```

Poza tym zakresem $`y`$, dla ograniczonego $`s`$, wystarcza $`O(p^{-5})`$ punktowo przez $`E\ge cp^2`$. Przy dużym $`s`$ mamy ograniczone jądro przez osłony pasa z §9 etapu 75. Na łączniku przy $`y=2y_0`$ przy ograniczonym $`s`$ wystarcza $`E\ge c/a`$ przez §4, zapas starego końca z etapu 75 §11 i wklęsłość $`E`$. Koszt jądra wynosi tu $`O(a^{5/2})`$ przez sumę bezwzględną theta. Przy najniższym $`y`$ argument pozostaje blisko dodatniej półosi.

Zatem łączna całka modułu jądra po parametrach drogi i kącie ma osłonę $`C a^5 m^{5/4}`$, bo $`p^{-1}=O(\log a)`$ i $`\delta^{-1}\le m`$. Końcowe łączniki parametryzujemy liniowo na $`[0,1]`$.

## Etap 90. Całka gamma

### 7. Szerokość siodła i suma po stopniach

*Strona 8 w PDF*

Dla $`i,j\le q,\ l=2q-i-j`$ w §8 etapu 81 przy $`e=0`$ zachodzi dokładniejsza osłona

```math
 |G_{ij,0}(x)|\le C\sqrt m\, e^{m\Re S_*(x)}
                         \theta^{-2q}(C'/a)^l .
```

Istotnie na obróconym promieniu $`r=r_0(x)u,\ 1/16\le u\le8`$ część rzeczywista fazy głównej ma pochodną zerową w 1 i drugą pochodną najwyżej $`-c<0`$. Po wyłączeniu wspólnego wykładnika koszt całki z prefaktorem $`m`$ jest najwyżej

```math
 Cm\int_{1/16}^8 \exp(-cm(u-1)^2/2)\,du=O(\sqrt m).
```

Na tym przedziale obniżenie stopni w wyznacznikach kosztuje $`e^{Cl|t|}`$ jak w §8 tamtej pracy. Czynnik od potęg to $`|t/r|^l\le(C/a)^l`$, więc zachowujemy spadek ze stopniem.

Na obu ogonach kładziemy $`d'=i+j`$. Po wyłączeniu $`\theta^{-d'}e^{O(m/a+\log m)}`$ tamta osłona wynosi $`e^{-1{,}1m}`$ dla $`d'\ge m/2`$, podczas gdy $`\Re S_*=-1+O(1/a)`$. Wystarcza $`\theta^l\le(2y_0/a)^l`$. Dla $`d'<m/2`$ zostaje koszt $`e^{O(m)}`$, lecz $`l\ge m/3`$, więc wystarczy zwiększyć stałą $`C'`$.

W szczególności nie występuje czynnik $`m`$ od liczby wierszy. Mamy

```math
 \sum_{i,j=0}^q (C'/a)^{2q-i-j}\le(1-C'/a)^{-2}
```

dla $`a>C'`$. To wystarczy nawet przy oszacowaniu normy macierzy sumą wszystkich modułów.

## Etap 90. Przeniesienie znaków

### 8. Pełny koszt zmiany formy

*Strona 9 w PDF*

Oznaczmy przez $`v`$ parametr drogi, czyli $`y`$ lub parametr łącznika. Przy stałym $`x`$, równoważnie przy stałym $`z=W/k_0`$, gęstość zmiany końca ma moduł

```math
 |w_s^m\partial_v f(z)|=
 \frac{(m/a)^m}{\Gamma(m)}
 |u|^{m-1}|\partial_v u|\,|S({\cal Q}/16)|.
```

Na brzegu w §3 mamy $`|u|=U_y\asymp y`$, gdzie $`U_y`$ oznacza moduł czynnika przed ułamkiem. Przy stałym $`x`$ mamy $`|\partial_y H|=1/y`$, a pochodna $`U_y`$ to $`\tau U_y/y`$. Stąd $`|\partial_y u|\le C`$. Na łącznikach $`|u|\le U_y,\ |\partial_vu|\le2U_y`$ przez §11 etapu 75. Zatem po użyciu $`U_y^{-1}\le Ca^2`$ oraz wzoru Stirlinga

```math
 |w_s^m\partial_v f(z)|\le
 C a^2\sqrt m\,P_q\theta^{2q}
 e^{-m\Re S_*(x)-m\sigma}|S({\cal Q}/16)|.
```

Całkujemy jak w (6) etapu 75, gdzie $`|dz/z|\le2\,d\omega`$ w sensie miary. W bazie $`Q_i/\sqrt{P_i}`$ mamy $`P_q/\sqrt{P_iP_j}\le1`$. Z §§6–7 norma zmiany formy ma więc osłonę

```math
 Ca^7m^{9/4} e^{-m\sigma}
 =C\pi^{9/4}a^{7+9/4-40}=o(1).
```

Czynniki $`\sqrt m`$ pochodzą ze wzoru Stirlinga i całki gamma, a $`m^{5/4}`$ z całki theta. Pierwotna macierz jest diagonalna o wpisach $`(-1)^i`$. Każdy blok początkowy zachowuje znak wyznacznika przez interpolację liniową. Wystarczą zatem ścisłe znaki do $`F_{q+1}`$ i wszystkie one zachodzą.

## Etap 90. Poziomy całkowite

### 9. Przejście od argumentu do całej półosi

*Strona 10 w PDF*

Niech $`\pi A_m e^{2A_m}=m`$ i $`H_0(m)=mp_0(A_m)/A_m`$. Przy stałym $`m`$ w §1 mamy

```math
 p/a=p_0(a)/a+\frac{L/2-80\log a}{mD(a)},
 \qquad L=\log(m/(\pi a)).
```

Oba składniki maleją przy dużym $`a\le A_m`$. Dla drugiego wystarcza dodatniość licznika, jego ujemna pochodna oraz $`D'(a)=(1+o(1))/a`$ przez analityczność $`{\cal Q}_0`$ i pochodną $`p_0`$ w §12 etapu 81. Najmniejszy zakres znaków z §8 odpowiada więc $`s=0`$, gdzie $`L=2A_m`$. Dla pozostałych obszarów I–II stosujemy wcześniejszą jednolitą nadwyżkę rzędu jak w §6 etapu 73. Kryterium z §1 etapu 81 daje $`m(r)\le m`$, jeżeli

```math
 m+H_0(m)+\frac{A_m-80\log A_m}{D(A_m)}\ \ge\ 2(r-1).
```

Przy $`m_\star=2(r-1)-h_\star`$ zachodzi $`H_0(m_\star)=h_\star`$. Wybieramy

```math
 m=\left\lceil m_\star-\frac{A}{D(A)}+100\right\rceil .
```

Ponieważ $`A_{m_\star}=A+O(1/(A\ell))`$ i $`mA_m'=1/(2+1/A_m)`$, mamy $`A_m=A+o(1)`$. Funkcja $`a/D(a)`$ ma ograniczoną pochodną. Także $`H_0(m)=h_\star+o(1)`$ przez $`H_0'(m)\sim d/(A_m\log A_m)`$. Lewa strona warunku przekracza zatem $`2(r-1)`$ o co najmniej $`100-80+o(1)`$.

Otrzymujemy $`\Delta\ge h_\star+A/D(A)-O(1)`$. Ponieważ $`D(A)\sim\ell`$, wynika stąd dolna granica ze strony tytułowej.

## Etap 90. Znaczenie wyniku

### 10. Żadna ograniczona korekta nie wystarcza

*Strona 11 w PDF*

Niech $`R=\log r,\ L_r=\log R`$ i

```math
 g(r)=\frac{r}{RL_r}{\cal A}(1/L_r,L_r/R).
```

Z samej analitycznej zmiany zmiennych w §1 etapu 83 mamy $`g(r)-h_\star=O(1/(RL_r))`$. Zatem przy przesłankach niniejszej pracy

```math
 \boxed{\displaystyle
 \liminf_{r\to\infty}
 \frac{2r-m(r)-g(r)}{\log r/\log\log r}\ \ge\ \frac12 .}
```

Przez §9 dodatnia różnica przekracza każdą ustaloną stałą dla wszystkich dostatecznie dużych rzędów. Oznacza to, że $`2r-g(r)`$ ostatecznie **zawyża** liczbę całkowań. Ani zaokrąglenie do najbliższej liczby całkowitej, ani podłoga, ani sufit, ani dodatkowa stała nie mogą naprawić tego wzoru.

Jeśli przyjmiemy również warunkowy wniosek §2 etapu 83, to w klasie funkcji analitycznych dwóch zmiennych z §4 etapu 86 jedynym możliwym kandydatem był właśnie $`g`$. Przez powyższy wynik żaden wzór z tej klasy nawet z ograniczoną poprawką nie daje dokładnego minimum. Wynik nie wyklucza innej klasy funkcji lub poprawki rosnącej.

**Zapas kontrolny.** Można pominąć użycie wzoru Poissona w §5 i zastosować bezpośrednio $`O(E^{-5/2})`$. Wówczas całka z §6 ma koszt $`O(a^5m^{3/2})`$. Po zamianie w §1 liczb $`9/4,\ 1/2`$ w $`m\sigma`$ i w liczniku poprawki $`p-p_0`$ odpowiednio na $`5/2,\ 1/4`$ ten sam dowód daje $`\Delta\ge h_\star+A/(2D(A))-O(1)`$. Już ta słabsza wersja wyklucza zaokrąglenie.
