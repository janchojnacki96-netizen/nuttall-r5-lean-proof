# Jedno równanie dla progu znaków

[Wersja ze składem matematycznym (PDF)](Sra_etap81.pdf) · [Źródło (TeX)](Sra_etap81.tex) · [Kod i instrukcja](README.md)

**Etap 81**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Czy w rozwinięciu z etapów 75–80 da się obliczyć dowolnie wiele grup współczynników? Aby pytanie miało treść, narzucamy ich postać. Dla $`R=\log r,\ L=\log R`$ oczekujemy w grupie $`R^{-j}`$ funkcji $`L^j f_j(1/L)`$, gdzie $`f_j`$ jest analityczna w zerze, a te same funkcje służą przy każdym obcięciu.

**Pierwszy wynik.** Wyprowadzamy funkcję analityczną $`\mathcal Q_0(\epsilon,p)`$. Dla dużego $`a`$ równanie

```math
 p_0(a)\log a=\mathcal Q_0(1/a,p_0(a))
```

ma dokładnie jeden mały dodatni pierwiastek. Dla $`n=r-1`$ definiujemy $`a_\star`$ przez

```math
 2n=\pi(a_\star+p_0(a_\star))e^{2a_\star},\qquad
 h_\star=\pi e^{2a_\star}p_0(a_\star).
```

Przy oznaczeniach $`\pi A e^{2A}=2n,\ \nu=2n/A,\ \ell=\log A`$ i przesłankach z §1 dla każdego ustalonego całkowitego $`J\ge4`$

```math
 \boxed{\displaystyle 2r-m(r)\ge h_\star-O_J(\nu A^{-J}/\ell).}
```

W §12 podajemy mocniejszą jednostronną wersję. Równanie jest niezależne od $`J`$. Etap 82 zajmuje się odwrotną nierównością, a etap 83 przejściem do zmiennej $`r`$.

Kluczowy jest §10. W miejscu możliwej utraty znaku pełna faza całki gamma różni się od funkcji progowej o wyrażenie o znanym znaku. To pozwala zachować informację z dowolnej liczby wyrazów naraz.

## Etap 81. Założenia

### 1. Których znaków dotyczy wynik

*Strona 2 w PDF*

Używamy definicji z etapu 75 §1. W szczególności

```math
 \begin{aligned}
 x_j&=\pi j^2 e^{4u},\quad
 \Phi(u)=e^u\sum_{j\ge1}x_j(2x_j-3)e^{-x_j},\\
 S(s)&=\Phi(\sqrt s),\qquad If(s)=\int_s^\infty f(t)\,dt,\quad a_m=I^mS .
 \end{aligned}
```

Dla $`m=-k<0`$ kładziemy $`a_{-k}=(-1)^k S^{(k)}`$. Przy $`\epsilon_i=(-1)^{i(i-1)/2}`$ przez $`m(r)`$ rozumiemy najmniejsze całkowite $`m\ge0`$, dla którego przy $`1\le i\le r`$ mamy

```math
 \epsilon_i\det[a_m(u_j+v_l)]_{j,l=1}^i\ge0
```

dla dwóch ściśle rosnących ciągów nieujemnych węzłów. Wystarczą ścisłe znaki $`F_i=\epsilon_i\det[a_{m-j-l}(s)]_{j,l=0}^{i-1}>0`$ na półosi. Przy $`m\ge m(r)`$ konieczne są znaki słabe.

**Przyjęte wejścia.** Odwołania do etapów 65–80 dotyczą wersji 6274071 w projekcie. Przyjmujemy kryterium znaków i obszary I–II etapu 65, jego część III dla całki pomocniczej i pierwszych odcinków drogi, wraz z korektami i osłonami etapów 66, 70, 72 i 73. Korzystamy z etapów 74 §§2–4 oraz 75 §§3–6 i 9–12 w miejscach wskazanych poniżej. Oszacowania dla wyznaczników na drodze zmiany końca wykorzystujemy tylko do $`a\theta=2y_0`$. Późniejsze kroki wykonujemy od nowa.

Nie przyjmujemy istnienia dalszych grup rozwinięcia ani RH. Cały argument wraz z wejściami wymaga niezależnego audytu analitycznego. Kod kontroluje wybrane obliczenia. Nie przeprowadzono formalizacji w Lean.

## Etap 81. Równanie Tody

### 2. Analityczne rozwiązanie ciągłe

*Strona 3 w PDF*

Piszemy jak w etapie 78 $`\epsilon=1/a,\ \alpha=a/L_s,\ m=\pi a e^{L_s},\ x=\log(1-W/a),\ w_s=8m/(L_s a)`$. Wykażemy zbieżność szeregu w $`\epsilon`$ dla modelu ciągłego. Otrzymamy ją wspólnie z holomorficznością w $`\alpha,h,x`$ dla $`|\alpha|<1,\ |h|<0{,}6,\ |x|<8`$ i wszystkich dostatecznie małych $`|\epsilon|`$. Związek z danymi dyskretnymi podamy w §§4–5. Zbieżność dotyczy funkcji modelowych. W danych dla skończonego $`m`$ pozostanie błąd mniejszy niż dowolna potęga $`1/a`$, bo $`m\ge\pi a e^{2a}`$.

Niech $`Q,V`$ będą określone przez

```math
 V=(1-\alpha\epsilon Q)e^Q=e^x-\epsilon Q+\alpha\epsilon^2Q^2/2,
 \qquad C=e^x V_x/V^2 .
```

Na $`|x|\le34,\ |\alpha|\le1`$ mamy jedno rozwiązanie bliskie $`Q=x`$ dla małych $`|\epsilon|`$. Wynika to z twierdzenia o funkcji uwikłanej i zwartości, gdyż przy $`\epsilon=0`$ pochodna różnicy po $`Q`$ wynosi $`e^x`$. W szczególności $`C=1+O(\epsilon)`$.

Niech $`Tf=h\int_0^1(1-s')f(s'h,x)\,ds'`$, a $`D=\partial_x^2-\partial_x`$. W równaniu całkowym etapu 74 §§2–3 kładziemy

```math
 \Lambda=\log(1-h)-2x+\mathcal U,\qquad
 e^{2x+\Lambda}=C-DT\Lambda .
```

Istotnie $`e^{-2x}C`$ to główny wyraz $`e^{L_1}`$ w (2) tamtej pracy, a $`e^{-2x}D`$ różniczkuje dwukrotnie po $`e^x-1`$. Ponieważ $`DT(-2x)=h`$, pozostaje równanie

```math
 \mathcal U=\log\left(1+\frac{C-1-DT\mathcal U}{1-h}\right).
```

Wybieramy gałąź zerującą się przy $`\epsilon=0`$. Otrzymamy w ten sposób także jednoznaczność wśród rozwiązań z małym $`\mathcal U`$ w normie z §3.

### 3. Osłona obu pochodnych

*Strona 4 w PDF*

Niech $`H=0{,}6,\ r(t)=8+32(\sqrt H-\sqrt t)`$. Dla $`f=\sum f_n(h)x^n`$ ze współczynnikami holomorficznymi na $`|h|<H`$ używamy algebry Banacha z normą

```math
 \|f\|=\sum_n\sup_{|h|<H}r(|h|)^n|f_n(h)|.
```

Podmultiplikatywność wynika ze splotu, a zupełność z zupełności norm supremum. Każdy taki szereg zbiega lokalnie jednostajnie dla $`|x|<8,\ |h|<H`$. Wartość $`r(0)<33`$ daje przez §2 i oszacowanie Cauchy’ego $`\|C-1\|=O(|\epsilon|)`$.

Dla $`t=|h|>0,\ u=16\sqrt t/r(t)`$ mamy $`r(ts')\ge r(t)[1+u(1-s')]`$. W operatorze $`\partial_x^j T,\ j=1,2`$, przejście z $`n\ge j`$ do $`n-j`$ kosztuje co najwyżej

```math
 \frac{t\,n!}{r(t)^j(n-j)!}\int_0^1\frac{w\,dw}{(1+uw)^n}.
```

Dla $`n=j`$ używamy całki co najwyżej $`1/2`$, więc koszt to najwyżej $`H/16`$ dla $`j=1`$ oraz $`H/64`$ dla $`j=2`$. Dla $`j=1,\ n\ge2`$ pomijamy $`w`$ w liczniku i zwiększamy górny koniec do nieskończoności. Koszt wynosi najwyżej $`2\sqrt H/16`$. Dla $`j=2,\ n\ge3`$ samo wydłużenie daje całkę $`1/[u^2(n-1)(n-2)]`$, czyli koszt do $`3/256`$. Stąd $`\|DT\|<0{,}11`$.

Gdy $`\|C-1\|\le0{,}01,\ \|\mathcal U\|\le1/4`$, przyrost względem 1 pod logarytmem ma normę poniżej $`0{,}1`$. Szereg logarytmu odwzorowuje tę kulę w siebie ze stałą Lipschitza najwyżej $`0{,}11/(0{,}4\cdot0{,}9)<1`$. Iteracja od zera daje żądaną holomorficzność przez zbieżność lokalnie jednostajną oraz $`\|\mathcal U\|=O(|\epsilon|)`$. Współczynniki szeregu można wyznaczać kolejno, bo pochodna odwzorowania względem $`\mathcal U`$ przy zerowych $`\epsilon,\mathcal U`$ ma normę mniejszą od 1.

## Etap 81. Dane dyskretne

### 4. Porównanie z całką pomocniczą

*Strona 5 w PDF*

W §§4–5 wracamy do parametrów rzeczywistych, $`0<\alpha\le1/2,\ h_i=i/m`$, aż do $`i=\lfloor m(1+\epsilon p)/2\rfloor`$ dla ograniczonego $`p`$. Przez III rozumiemy część III etapu 65. W jej zmiennej $`\zeta`$ z (3) na $`|\zeta|\le1{,}85`$ mamy $`x=\zeta+O(1/a)`$ i siodło z §2, jak w etapie 74 §4. Do III (6) wstawiamy

```math
 Z_i^*=(W_\zeta/a)^2\exp\Lambda(h_i,x(\zeta)).
```

Przez III (5) i etap 70 §5 wyraz początkowy wynosi $`(W_\zeta/a)^2 e^{-2x} C+O(1/m)`$. W $`T\Lambda`$ zastępujemy całkę sumą z (2) etapu 74. Koszt to $`O(1/m)`$ także po dwóch pochodnych w $`x`$, bo waga $`1-h/h_i`$ ma wahanie 1 na $`[0,h_i]`$, a odpowiednie pochodne $`\Lambda`$ są ograniczone. Ponieważ $`G_0 Z_i^*=e^{\Lambda(h_i,x)}/a^2`$ i $`{\cal P}=(W_\zeta/a)^2 e^{-2x}D`$ w oznaczeniach III, reszta w III (6) wynosi $`O(1/m)`$ na dysku $`1{,}8`$.

Jest to także koszt w normie III (7) bez wagi, przez oszacowanie Cauchy’ego i promienie poniżej $`1{,}71`$. Mamy $`Z_i^*=1-h_i+O(1/a)`$ z tym samym zapasem promienia. W III §§5–6 na 100 blokach zachowujemy zatem koszt odwrotności $`1/(1-\sup h_i)+O(1/a)`$ na bloku i kontrakcję poniżej $`0{,}95`$ przez etap 70 §5. Zmiana skali indeksów ma czynnik $`1+O(1/a)`$. Indukcja po prefiksach jak w III §6 przenosi błąd podstawienia po zdjęciu stałej wagi, bo na każdym bloku po pochłonięciu części liniowej pozostaje ograniczony mnożnik. Otrzymujemy $`Z_i-Z_i^*=O(1/m)`$ dla $`|\zeta|\le0{,}05`$, więc również błąd $`O(1/m)`$ w $`\log(B_i/h_i)-\Lambda(h_i,x)`$ i jego pochodnej po $`x`$ w zerze dla $`i\ge1`$. Przy założeniach §3 etapu 75 o $`p`$ osłona trwa w zerze do zatrzymania konturu dzięki wykładniczo małym zmianom, także dla pochodnej.

## Etap 81. Normy i ślady

### 5. Jedna funkcja dla wszystkich potęg

*Strona 6 w PDF*

Przy skali $`w_s`$ z §2 definiujemy

```math
 \begin{aligned}
 \mathcal B(h)&=h e^{\Lambda(h,0)},\qquad
 \mathcal D(h)=1+\int_0^h\Lambda_x(t,0)\,dt,\\
 \mathcal N(h)&=1-\epsilon+h\log h-h+\int_0^h\Lambda(t,0)\,dt .
 \end{aligned}
```

Z §4, etapu 75 §§4–5 i etapu 78 §4 mamy dla $`h=h_i,\ i\ge1`$

```math
 \begin{aligned}
 B_i&=\mathcal B(h)+O(1/m),\qquad D_i=\mathcal D(h)+O(1/m),\\
 m^{-1}\log P_i&=\mathcal N(h)+O(\log m/m).
 \end{aligned}
```

Istotnie sumujemy $`D_i-D_{i-1}=m^{-1}\partial_x\log B_i`$ i logarytmy $`B_i`$ od $`D_0=1+O(1/m),\ \log P_0=m(1-\epsilon)+O(\log m)`$. Dla $`\log h`$ używamy wzoru Stirlinga.

Niech $`J_i=w_s M_i`$ jak w etapie 75, $`\chi_i(z)=\det(I-zM_i)`$. Kładziemy

```math
 \mathcal T_l(h)=\int_0^h [u^0](\mathcal D(t)+u-\mathcal B(t)/u)^l\,dt,
 \quad \mathcal C(h,z)=-\sum_{l\ge1}\mathcal T_l(h)z^l/l .
```

W bazie monicznej przekątna $`M_i^l`$ sumuje zamknięte drogi. Poza $`2l`$ wierszami brzegowymi zamrożenie wpisów w punkcie startu kosztuje $`O(l^2 C_1^l/m)`$ na wiersz przez §4 i ograniczone pochodne. Zostaje wskazany wyraz stały. Na brzegu wystarcza osłona $`C_1^l`$, gdyż jest najwyżej $`3^l`$ dróg o ograniczonych wagach kroków. Razem z sumą Riemanna daje to dla pewnej stałej $`C_2`$

```math
 m^{-1}\operatorname{tr} M_i^l=\mathcal T_l(h)+O(C_2^l/m),\qquad
 m^{-1}\log\chi_i(z)=\mathcal C(h,z)+O(|z|/m)
```

dla małych $`|z|`$. Wszystkie modele są holomorficzne przy $`h=1/2`$. Wstawienie $`h=(1+\epsilon p)/2`$ zamiast jego zaokrąglenia zachowuje podane błędy. Wnioski obowiązują też po dalszej zmianie obu form o $`o(1/m)`$ w normie operatorowej znormalizowanej bazy, przez §12 etapu 75.

## Etap 81. Dolna strona

### 6. Jedno minimum dla dowolnej dokładności

*Strona 7 w PDF*

Niech $`b=\pi/8,\ y_0=\pi/\sqrt8,\ d=y_0-1`$. Ustalamy całkowite $`J\ge4`$, $`\sigma_a=a^{-J-1}/100`$. W modelu z §5 przy $`\epsilon=1/a,\ h=(1+p/a)/2,\ 1/100\le\rho\le4`$ definiujemy

```math
 \varphi_a(p,\rho;\alpha)=
 {\cal N}(h)+\frac pa\log(\rho/a)
       +\frac{8\alpha b^2}{a\rho}-2{\cal C}(h,\rho/a).
```

Obie funkcje modelowe zależą od $`\epsilon,\alpha`$. Przy $`\alpha=1/2`$ dostajemy dla małych $`p`$

```math
 a\varphi_a=\frac{\rho^2+y_0^2}{2\rho}-1-p\log(2a/\rho)+O(1/a).
```

W istocie $`a{\cal N}(h)=-1-p\log2+O(1/a)`$ oraz $`{\cal T}_1(h)=1/4+O(1/a)`$ przez sumy z etapu 75 §5. Reszta jest analityczna w $`1/a,p,\rho`$ przy $`1/a=0`$ i ma ten sam rząd po ustalonej liczbie pochodnych w $`\rho,p`$.

Część jawna ma drugą pochodną $`(y_0^2-p\rho)/\rho^3`$ ograniczoną od dołu dodatnio. Punkt minimum to $`Y(p)=\sqrt{y_0^2+p^2}-p`$, a wartość to $`{\cal R}_a(p)`$ z §2 etapu 75. Pełne minimum jest więc wewnętrzne, jednoznaczne, w $`Y(p)+O(1/a)`$, z wartością $`a\min_\rho\varphi_a={\cal R}_a(p)+O(1/a)`$. Po dodaniu $`p\log a`$ wartość jest analityczna w $`p,1/a`$ przez twierdzenie o funkcji uwikłanej.

Wybieramy $`p=p(a)`$ przez $`\min_\rho\varphi_a(p,\rho;1/2)=25\sigma_a`$. Istnieje jeden mały dodatni pierwiastek, bo po przemnożeniu przez $`a`$ pochodna po $`p`$ wynosi $`-\log a+O(1)`$, a wartość przy $`p=0`$ dąży do $`d`$. Zatem $`p\log a\to d`$, $`{\cal R}_a(p)=O(1/a)`$ i przez różniczkowanie $`ap'(a)\sim-d/\log^2 a`$.

### 7. Analityczne siodło w całce gamma

*Strona 8 w PDF*

Dla $`s\ge0`$ przyjmujemy

```math
 m=\pi a e^L,\ 16s=L^2-2La,\ \alpha=a/L,\ 
 k_0=8/L,\ w_s=mk_0/a,\ q=\lfloor mh\rfloor .
```

Przy dużym $`a`$ stosujemy §§3–6 etapu 75 z $`p`$ z §6 powyżej, a więc zatrzymujemy zmianę końca na $`a\theta=2y_0`$. Piszemy $`M_i,\chi_i,P_i`$ dla macierzy, wyznaczników i dodatnich modułów norm z punktu zatrzymania w skali $`w_s`$.

Niech $`t=e^x-1,\ z=-at/k_0,\ \tau=2q/m`$. Dla $`i,j\le q,\ e=0,1,\ d'=i+j+e`$ czynnik z (6) etapu 75 wynosi dokładnie

```math
 G_{ij,e}(x)=m\int_0^\infty e^{-m r}(r/t)^{d'}
                         \chi_i(t/r)\chi_j(t/r)\,dr .
```

Jest to tamta całka po podstawieniu $`v=mr`$. Dla indeksu $`q`$ wprowadzamy

```math
 {\cal S}(r,x)=-r+\tau\log r-\tau\log(t/x)
                     +(2/m)\log\chi_q(t/r).
```

Dla $`|r-1|\le1/2`$ i dostatecznie małego $`|x|`$ logarytmy wybieramy z $`r=1,\ x=0`$. Jednostajną analityczność daje $`\|M_q\|\le C`$ w bazie z §5 etapu 75 i szereg logarytmu. Istnieje analityczny $`r_0(x)=\tau+O(x)`$ z $`{\cal S}_r(r_0,x)=0`$, bo $`{\cal S}_{rr}(\tau,0)=-1/\tau`$. Promień można wybrać niezależny od danych przez jednostajne osłony pochodnych.

Niech $`S_*(x)={\cal S}(r_0(x),x)`$. Wtedy $`S_*(0)=-\tau+\tau\log\tau=-1+O(a^{-2})`$ i $`S_*'(0)=-\tau/2-2\operatorname{tr}M_q/(m\tau)=-1+O(1/a)`$. Współczynniki są rzeczywiste.

### 8. Jedna osłona dla wszystkich par stopni

*Strona 9 w PDF*

Przy $`a^{-2}\le y\le2y_0,\ |x|=\theta=y/a`$ otrzymujemy

```math
 \log |G_{ij,e}(x)|\le m\Re S_*(x)-2q\log\theta+O(\log m).
```

Obracamy drogę do $`r=r_0(x)u,\ u>0`$. Czynnik po usunięciu wykładniczej jest wielomianem w $`r`$, a łuk w nieskończoności znika. Na $`1/16\le u\le8`$ przedłużamy logarytmy wzdłuż drogi. Dla $`i=j=q,\ e=0`$ po wyłączeniu $`x^{-2q}`$ faza to $`{\cal S}(r_0u,x)`$. Jej druga pochodna po $`u`$ wynosi $`-\tau/u^2+O(1/a)`$, a pierwsza znika w 1. Moduł ma więc maksimum w 1.

Dla $`l\le q`$ mamy

```math
 |\log\chi_q(t/r)-\log\chi_l(t/r)|\le C(q-l)|t|.
```

Macierz $`M_l`$ to blok początkowy $`M_q`$. Po dopełnieniu zerami różnica macierzy ma rząd najwyżej $`2(q-l)`$ i ograniczoną normę. W szeregu logarytmu różnicę potęg stopnia $`k`$ rozpisujemy na $`k`$ składników. Stąd osłona. Przy obniżeniu stopnia o $`2q-i-j`$ koszt ten pochłania czynnik $`|t/r|^{2q-i-j}`$. Dodatkowe $`e=1`$ kosztuje $`O(\log a)`$ w logarytmie.

Na ogonach moduł całki po wyłączeniu $`\theta^{-d'}e^{O(m/a+\log m)}`$ ograniczamy całką z

```math
 e^{-m(1-C/a)u}(u+C/a)^{d'} .
```

Dla $`d'\ge m/2`$ poza środkowym przedziałem jest ona najwyżej $`e^{-1{,}1m}`$ dla dużego $`a`$, przez wartości na końcach i spadek logarytmu z pochodną $`\le-m/2`$ za 8. Przy $`d'<m/2`$ wystarcza $`e^{O(m)}`$, bo $`\theta^{2q-d'}`$ pochłania ten koszt.

## Etap 81. Geometria końca

### 9. Droga zależna od pełnej fazy

*Strona 10 w PDF*

Dla $`x=\theta H,\ |H|\le1,\ W=-at`$ kładziemy

```math
 \begin{aligned}
 u&=a\theta^\tau
 \exp[(\log P_q)/m-1-S_*(x)-\sigma_a]
              \frac{H+\theta/2}{1+\theta H/2},\\
 {\cal Q}&=16s+2L(W+u),\qquad C_y=1+p\log(2a/y).
 \end{aligned}
```

Na brzegu ostatni ułamek ma moduł 1. Przez §7 i $`(\log P_q)/m=-(1+p\log2)/a+O(a^{-2})`$ z rozwinięcia normy mamy na $`|H|\le2`$

```math
 W+u=(y^2/2-y C_y H)/a+O(y/a^2).
```

Zaokrąglenie w $`\tau`$ kosztuje $`O((\log a)/m)`$ w wykładniku. Przez §6 zachodzi $`C_{y_0}=y_0-p^2/(2y_0)+O(p^4+1/a)`$. Zachowujemy więc cały argument redukcji z §§9–10 etapu 75. Przypominamy najważniejszy krok.

Przy $`P_*=\pi/2`$ minimum funkcji $`\Re{\cal Q}+P_*^2-(\Im{\cal Q})^2/(4P_*^2)`$ występuje na brzegu. Przypadki $`L>3a`$, małego $`y`$ oraz dużego $`s`$ mają stały zapas jak tam. Dla $`s`$ ograniczonego, $`y\ge1/10`$ i $`v=\Re H`$ na brzegu funkcja wynosi

```math
 16s+P_*^2+2y^2-4y C_y v-4y^2 C_y^2(1-v^2)/P_*^2+O(a^{-1}).
```

Błąd po pochodnej w $`v`$ jest tego samego rzędu przez analityczność na podwojonym dysku. Przy $`y\ge y_0`$ mamy $`C_y\le y_0-cp^2`$, więc wystarcza minimum trójmianu na prostej. Przy $`y\le y_0`$ zachodzi $`yC_y\le y_0^2-c'p^2`$, więc pochodna jest ujemna. Pozostaje $`H=1`$.

### 10. Dokładna nierówność w miejscu kontaktu

*Strona 11 w PDF*

Dla $`H=1,\ 1/10\le y\le y_0`$ mamy $`x=\theta`$. Niech

```math
 D=-z=mt/w_s,\qquad P=mr_0(x)/D,\qquad
 \rho=aw_s/P=at/r_0(x).
```

Wówczas $`D\asymp a`$, $`P>0`$ i $`\rho=y+O(1/a)\in[1/100,4]`$ przy ograniczonym $`s`$. Granica paraboli przy $`s=0`$ odpowiada końcowi $`u_{\rm br}=k_0(D-b^2)>0`$. Z definicji drogi w §9 i $`w_s/P=t/r_0(x)`$ dostajemy dokładnie dla $`j_*=P(D-b^2)/m`$

```math
 \begin{aligned}
 \log(u/u_{\rm br})+\sigma_a
 &=\frac{\log P_q}m+(\tau-1)\log(w_s/P)
       +\frac{b^2P}m-\frac2m\log\chi_q(w_s/P)\\
 &\quad+j_*-1-\log j_* .
 \end{aligned}
```

Ostatni wiersz jest nieujemny. Ta nierówność usuwa potrzebę rozwijania przesunięcia punktu minimum oddzielnie przy każdej potędze $`1/a`$.

Ponieważ $`P/m=8\alpha/(a\rho)`$, pierwszy wiersz to $`\varphi_a(p,\rho;\alpha)+O((\log m)/m)`$ przez §5, z uwzględnieniem zaokrąglenia w $`q`$. Mamy $`|\alpha-1/2|=O(s/a^2)`$, a pochodna modelu w $`\alpha`$ jest ograniczona. Stąd

```math
 \log(u/u_{\rm br})\ge 23\sigma_a-Cs/a^2 .
```

Tu $`m\ge\pi a e^{2a}`$. Przez $`e^x-1\ge x`$ dostajemy

```math
 {\cal Q}+P_*^2=16s+16(D-b^2)(u/u_{\rm br}-1)
                   \ge 8s+c a\sigma_a.
```

Punkt o małym dodatnim $`s`$ nie wymaga odrębnego założenia o znakach. Na całym dysku mamy zatem $`|\Im\sqrt{\cal Q}|\le P_*-\kappa a\sigma_a`$ jak w §10 etapu 75.

## Etap 81. Dolna strona

### 11. Zmiana obu form i ścisłe znaki

*Strona 12 w PDF*

Łączymy zatrzymany koniec z drogą §9 przy $`y=2y_0`$ jak w §11 etapu 75. Na brzegu nowa osłona logarytmu modułu po odjęciu $`\log y+\Re x`$ wynosi $`-C_y/a+O(a^{-2})`$. Stary koniec ma zapas $`p\log2/a+O(a^{-2})`$ względem tej wartości. Liniowy łącznik zachowuje osłonę i ograniczenie pasa przez wypukłość. Na drugim końcu drogi, przy $`y=a^{-2}`$, mamy $`|W|+|u|=O(a^{-2})`$. Łączymy tam liniowo z zerem.

Na każdym odcinku różniczkujemy koniec przy stałym $`z`$. Koszt jest wielomianowy w $`a`$, gdyż $`\theta\ge a^{-3}`$ i $`S_*(x)`$ jest jednostajnie analityczna. Zapas $`\kappa a\sigma_a`$ wystarcza do osłony szeregu theta potęgą $`a`$ zależną od $`J`$. Dla gęstości zmiany $`\delta f`$ na odpowiednim brzegu otrzymujemy, jak w §11 etapu 75,

```math
 \log|w_s^m\delta f|\le
 \log P_q+2q\log\theta-m\Re S_*(x)-m\sigma_a+O_J(\log m).
```

Stosujemy osłonę dla $`|u|^{m-1}`$, więc nierówność działa również przy zanikaniu końca. Z §8 po całkowaniu zmiana form dla $`e=0,1`$ ma każdy wpis o module co najwyżej $`P_q e^{-m\sigma_a/2}`$.

Ponieważ $`P_i\ge P_q`$ do $`q`$, argument macierzowy z §§11–12 etapu 75 przenosi na pełne dane ścisłe znaki i współczynniki obu form z błędem $`O(e^{-m\sigma_a/3})`$ w bazie znormalizowanej. W szczególności zachowujemy osłony §5. Funkcja $`p(a)/a`$ maleje przez §6. Z $`a\le A_m`$ oraz przejścia przez obszary I–II jak w §12 etapu 75 dostajemy przy wszystkich dużych $`m`$ na całej półosi ścisłe znaki do rzędu $`1+\lfloor m[1+p(A_m)/A_m]/2\rfloor`$.

## Etap 81. Próg fizyczny

### 12. Model i jedno ograniczenie z błędem wielomianowym

*Strona 13 w PDF*

W §6 dla $`\epsilon=1/a>0`$ kładziemy

```math
 \mathcal Q_0(\epsilon,p)=a\min_\rho\varphi_a(p,\rho;1/2)+p\log a .
```

Używamy analitycznego przedłużenia tej funkcji w $`(0,0)`$, z wartością $`d`$. Stąd $`p_0(a)`$ ze strony tytułowej istnieje, $`p_0\sim d/\log a,\ ap_0'\sim-d/\log^2a`$. Funkcja $`\pi(a+p_0(a))e^{2a}`$ jest ściśle rosnąca dla dużych $`a`$. Mamy $`a_\star=A+O(1/(A\ell))`$.

Dla dużych rzeczywistych $`m`$ przyjmijmy $`\pi A_m e^{2A_m}=m`$ i $`H_0(m)=mp_0(A_m)/A_m`$. Wtedy $`H_0'(m)\sim d/(A_m\log A_m)>0`$ oraz $`m_\star=2n-h_\star`$ spełnia $`H_0(m_\star)=h_\star`$. Z §6

```math
 p_0(a)-p(a)\sim25a\sigma_a/\log a .
```

Zwiększamy $`m_\star`$ o $`C\nu A^{-J}/\ell`$ i zaokrąglamy w górę. Dla dużego stałego $`C`$ mamy $`m+mp(A_m)/A_m\ge2n`$. Z §11 wynika $`m(r)\le m`$, czyli teza.

**Wzmocnienie tylko od dołu.** Można też w §§6–11 wybrać $`\sigma_a=C_0 e^{-2a}`$. Dla $`m\ge\pi a e^{2a}`$ mamy $`m\sigma_a\ge C_0\log m`$ przy dużym $`a`$, bo $`(\log m)/m`$ maleje. W §11 koszt theta w logarytmie wynosi $`O(\log m)`$, bo przy odstępie $`\kappa a\sigma_a`$ szereg jest ograniczony potęgą odwrotności odstępu przez §9 etapu 75. Dla $`C_0\ge1`$ mamy $`\log(1/\sigma_a)\le2a`$. Stałe błędów w §§10–11, w tym koszt sumowania wpisów macierzy, są niezależne od $`C_0`$ dla dostatecznie dużego $`a`$. Wybieramy $`C_0`$ tak duże, by łącznie kosztowały mniej niż $`m\sigma_a/4`$. Pochodna $`a\sigma_a`$ zanika wykładniczo. Ponieważ $`m_\star\sigma_{a_\star}=\pi C_0a_\star`$, otrzymujemy $`2r-m(r)\ge h_\star-O(A/\ell)`$.

## Etap 81. Model ciągły

### 13. Rekurencja na każdym ustalonym rzędzie

*Strona 14 w PDF*

Piszmy $`\epsilon=1/a,\ u=i/m,\ x=\log(1-W/a),\ b_x=\exp(-x)`$. W modelu ciągłym etapu 74 §3 rozwijamy

```math
 L=\log(1-u)-2x+\mathcal L,\qquad
 \mathcal L=\sum_{r\ge1} \epsilon^r\sum_{j=1}^r b_x^j L_{rj}(u,x).
```

Definicje są formalne względem $`\epsilon`$. Skrypt włącza czynniki $`\alpha^{r-j}`$ z etapu 78 do $`L_{rj}`$ przy $`\alpha=1/2`$. Zaczynamy od szeregów

```math
 s=1-b_x \epsilon q+b_x \epsilon^2q^2/4,\qquad
 q=x+\log s-\log(1-\epsilon q/2).
```

Iteracja od $`q=x`$ wyznacza kolejno współczynniki, bo prawe strony zależą od $`q`$ przez $`\epsilon q`$. Dane $`\mathcal L(0,x)`$ to $`\log(s+\partial_x s)-2\log s`$, gdzie $`\partial_x b_x=-b_x`$, przez etap 74 §2. Współczynniki są wielomianami w $`x`$ stopnia najwyżej $`r`$.

Niech $`E_{rj}`$ oznaczają współczynniki $`\exp\mathcal L`$ w tym samym zapisie. Dla $`r>0`$ wyznaczamy

```math
 M_{rj}=E_{rj}-L_{rj}
 =\sum_{i=1}^{r-1}\frac i r\sum_f L_{if}E_{r-i,j-f}.
```

Jest to różniczkowanie względem $`\epsilon`$ z konwencją zer poza dozwolonymi indeksami. Dla $`l_k=[u^k]L_{rj}`$ i $`m_k=[u^k]M_{rj}`$ z etapu 78 §2 mamy

```math
 l_{k+1}=l_k-\frac{(\partial_x^2-(2j+1)\partial_x+j(j+1))l_k}{(k+1)(k+2)}
                  +m_k-m_{k+1}.
```

Każdy rząd wymaga tylko rzędów niższych i danych początkowych.

### 14. Certyfikat obcięcia całek

*Strona 15 w PDF*

W normie sumy modułów współczynników względem $`x,u`$ z wagą $`\rho^k,\ \rho=3/4`$, przy potędze $`u^k`$ sumujemy także po $`j`$. Norma jest podmultiplikatywna. Niech $`C_r`$ ogranicza normę wiersza $`L`$ i $`E_r^*`$ normę wiersza wykładnika. Z §13 przy $`\kappa_r=4r^2+r`$ i $`P_r`$ równym normie wiersza danych w zerze można przyjąć

```math
 \begin{aligned}
 M_r^*&=\sum_{i=1}^{r-1}(i/r)C_i E_{r-i}^*,\\
 C_r&=\frac{3(P_r+2M_r^*)}{1-\rho}
       \prod_{i=1}^{\kappa_r}\left(1+\frac{\kappa_r}{i(i+1)}\right),\quad
 E_r^*=C_r+M_r^*.
 \end{aligned}
```

Istotnie operator w liczniku §13 ma normę najwyżej $`\kappa_r`$, bo działa na wielomianach stopnia do $`r`$. Iteracja i sumowanie po $`k`$ kosztują iloczyn do nieskończoności razy szereg geometryczny z ilorazem $`\rho`$. Ogon iloczynu od $`\kappa_r+1`$ jest mniejszy od $`\exp(\kappa_r/(\kappa_r+1))<3`$.

Wprowadzamy

```math
 D=1-2u+\int_0^u\partial_x\mathcal L(s,0)\,ds,\qquad
 B=u(1-u)\exp\mathcal L(u,0).
```

Przy $`\epsilon^r,\ r>0`$ wystarczają osłony $`2r\rho C_r`$ dla $`D`$ oraz $`\rho(1+\rho)E_r^*`$ dla $`B`$, bo pochodna w $`x`$ działa także na $`b_x^j`$. Dla $`r=0`$ wystarczają $`1+2\rho,\ \rho(1+\rho)`$. Dla każdego szeregu w $`u`$ o normie najwyżej $`M`$ opuszczenie potęg od $`u^n`$ w całce od 0 do $`1/2`$ kosztuje najwyżej

```math
 \frac{M}{2(n+1)}(2/3)^n.
```

Skrypt liczy zachowane współczynniki na ułamkach i dodaje tę osłonę do każdej całki.

### 15. Współczynniki minimum fazy

*Strona 16 w PDF*

Przy $`p=0`$ kładziemy

```math
 \begin{aligned}
 N_r&=\int_0^{1/2}\sum_j L_{rj}(u,0)\,du,\\
 T_{j,k}&=[\epsilon^k]\int_0^{1/2}\sum_{l=0}^{\lfloor j/2\rfloor}
   (-1)^l\binom j{2l}\binom{2l}l D^{j-2l} B^l\,du.
 \end{aligned}
```

W drugim wzorze liczymy zamknięte drogi o $`l`$ krokach w każdą stronę i $`j-2l`$ pozostaniach w miejscu. Iloczyn dwóch przeciwnych kroków wynosi $`-B`$. Jest to ślad w modelu ciągłym, ze znormalizowaniem przez $`m`$. Współczynniki fazy podzielonej przez $`m/a`$ wynoszą dla $`b=\pi/8`$

```math
 F_s(t)=N_{s+1}+\mathbf 1_{s=0}(-1+b^2/t)
       +2\sum_{j=1}^{s+1}\frac{(4t)^j}j T_{j,s+1-j}.
```

Ponieważ $`F_0(t)=-1+b^2/t+2t`$, minimum w rzędzie zerowym wypada w $`t_0=b/\sqrt2`$. W równaniu $`\sum_s \epsilon^s F_s'(t)=0`$ kolejna niewiadoma $`[\epsilon^s]t`$ dla $`s>0`$ ma mnożnik $`F_0''(t_0)=4/t_0`$. Po podstawieniu rozwiązania oznaczamy współczynniki wartości w tym punkcie przez $`H_s`$.

Z $`[\epsilon]t=-gt_0/2`$, $`F_1''=0`$ i $`F_0'''(t_0)=-12/t_0^2`$ wynika

```math
 H_3=F_3(t_0)-g t_0F_2'(t_0)/2+g^3t_0/4.
```

Dla $`n=610`$ skrypt series81.py daje

```math
 \begin{aligned}
 N_4&=0{,}16197782550454\ldots,\qquad H_3=0{,}004933215986068595\ldots,\\
 H_4&=-0{,}0153889600429384\ldots,\qquad H_5=-0{,}00284969245190869\ldots .
 \end{aligned}
```

Liczby $`H_s`$ są współczynnikami $`{\cal Q}_0(\epsilon,0)`$ przy kolejnych potęgach $`\epsilon`$. Ich przejście do zmiennej fizycznej wymaga także pochodnych po $`p`$.

## Etap 81. Stała modelowa

### 16. Dokładna postać czwartej poprawki

*Strona 17 w PDF*

W oznaczeniach §15 przy $`p=0,\ l=\log2`$, otrzymujemy

```math
 \begin{aligned}
 96N_4&=-96+240l+66l^2+\pi^2-84l^3-10\pi^2l,\\
 192T_{1,3}&=51-186l-6l^2+\pi^2+24l^3+4\pi^2l,\\
 36T_{2,2}&=21l-1,\qquad 64T_{3,1}=-3-12l,\qquad T_{4,0}=0.
 \end{aligned}
```

W szczególności dla $`t_0=\pi/\sqrt{128}`$

```math
 \begin{aligned}
 H_3={}&N_4+8t_0T_{1,3}+16t_0^2 T_{2,2}+(128/3)t_0^3T_{3,1}\\
 &-gt_0[g_2+(4/3)(2t_0-3t_0^2)]+g^3t_0/4 .
 \end{aligned}
```

**Certyfikat symboliczny.** Skrypt exact81.py zawiera pełne wzory czterech wielomianów w zmiennej $`x`$ w tablicy Q4 oraz cztery funkcje pierwotne w tablicy primitives. Dla $`h=i/m,\ u=1-h`$ używa funkcji

```math
 w=\log u,\qquad D=\operatorname{Li}_2(1-u),\qquad
 Z=\int_1^u D(v)\,dv/v.
```

Współczynniki są wymierne względem $`u,w,D,Z`$. Różniczkujemy przez $`\partial_u+u^{-1}\partial_w+(w/h)\partial_D+(D/u)\partial_Z`$. Wstawienie do każdego równania Tody oraz odjęcie funkcji podcałkowych od pochodnych daje zera po usunięciu mianowników. Przy $`u=1`$ wystarcza $`w/h\to-1,\ D,Z\to0`$. Przy $`u=1/2`$ współczynnik $`Z`$ znika i korzystamy z $`D=\pi^2/12-l^2/2`$. Ostatnia tożsamość $`T_{4,0}=0`$ wynika z parzystego momentu jak w §4 etapu 77. Etap 84 daje drugą metodę dla tych samych wielkości.
