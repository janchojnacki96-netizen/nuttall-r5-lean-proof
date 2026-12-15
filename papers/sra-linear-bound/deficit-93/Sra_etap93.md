# Znak i wielkość zmiany macierzy w zerze

[Wersja ze składem matematycznym (PDF)](Sra_etap93.pdf) · [Źródło (TeX)](Sra_etap93.tex) · [Kod i instrukcja](README.md)

**Etap 93**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

W części A wyznaczamy pierwszą poprawkę dyskretną. W części B zachowujemy znak całki zmieniającej dolny koniec. Części C i D obliczają dwa pierwsze wyrazy tej całki. Zakładamy wcześniejsze wyniki wskazane w etapie 90 §1, w tym kontrolę zatrzymanej macierzy, oraz stosujemy oszacowania etapów 89–91. Etap 92 nie jest przesłanką. Tu $`s=0`$.

**Wynik do audytu.** Dla całkowitych $`m,q`$ kładziemy

```math
 m=\pi a e^{2a},\; \nu=m/a=N^2,\; h=2q-m,\;
 p=h/\nu,\; |h-H_0(m)|\le C a/\log a .
```

Niech $`\delta M`$ będzie różnicą pełnej i zatrzymanej formy w bazie z B3. Przy oznaczeniach B1–B4 i D1–D6 otrzymujemy

```math
 \begin{aligned}
 \delta M/M_0&=-W(T,d_\circ)bb^t\\
 &\;+N^{-1}(b_*bb^t+bv^t+vb^t)+R,\\
 M_0&=C_0\nu^2 e^{-m\sigma},\qquad \|R\|_1\le a^{O(1)}/\nu .
 \end{aligned}
```

Norma oznacza tu sumę modułów wszystkich wpisów, więc ogranicza również normę śladową. Mamy $`b_0=1,\ v_0=0,\ \|b-e_0\|_1=O(1/a)`$ oraz $`\|v\|_1=O(|W_T|/a)`$. Zerowy indeks odpowiada najwyższemu stopniowi. Skala $`M_0`$ jest dodatnia. Znak wyrazu głównego zmienia się z fazą $`T`$. Reszta jest kontrolowana również tam, gdzie zanika $`W`$. To uzasadnia zachowanie drugiego wyrazu.

## Etap 93. A  ·  Poprawka dyskretna

### A1. Lepsza dokładność w siodle

*Strona 2 w PDF*

Przyjmujemy dane i przesłanki etapu 89, z $`m=\pi a e^L,\ \epsilon=1/a,\ \alpha=a/L,\ h_i=i/m`$. Funkcje modelowe zależą od $`\epsilon,\alpha`$. Ocenimy logarytm wyznacznika $`\chi_i(z)=\det(I-zM_i)`$ z §5 etapu 81 z błędem $`O(a|z|/m)`$ oraz logarytm normy $`P_i`$ z błędem $`O(a/m)`$. Będziemy potrzebować analitycznej zależności obu poprawek od parametrów.

W §2 etapu 89 błąd względny w $`\mathcal A_0`$ można zmniejszyć do $`O(a/m)`$. Rzeczywiście niech $`N=m/a,\ \xi=v+t e^{\zeta/2}`$. Na dysku $`|x|\le35`$ przez analityczność na ustalonym otoczeniu siodła

```math
 m(\phi(\xi,W)-\phi(v,W))
    =N(-g t^2/2+b_3t^3+O(t^4)),\qquad g=e^\zeta H_0=1+O(1/a).
```

Tutaj $`b_3=O(1)`$, bo pochodne fazy względem $`\xi`$ od drugiej w górę są $`O(1/a)`$. Amplituda względem wartości centralnej to $`1+b_1t+O(t^2)`$ z $`b_1=O(1)`$. Pod całką po wyłączeniu czynników centralnych otrzymujemy więc

```math
 e^{-Ng t^2/2}(1+b_1t+Nb_3 t^3)
       +O\big((t^2+Nt^4+N^2t^6)e^{-cNt^2}\big).
```

Wystarcza druga reszta Taylora względem wykładnika, z osłoną na całym odcinku między obiema fazami jak tam. Nieparzyste składniki znikają na symetrycznym odcinku. Błąd ma całkę $`O(N^{-3/2})`$, a wyraz główny ma moduł porównywalny z $`N^{-1/2}`$. Czynnik $`1-3e^Q/(2\pi e^L)`$ w amplitudzie kosztuje również $`O(1/N)`$ względem 1. Przez wzór Cauchy’ego ten sam błąd względny po przejściu do logarytmu zachowujemy z pochodnymi na dysku 34.

### A2. Równanie dla całej pierwszej poprawki

*Strona 3 w PDF*

Piszemy $`D=\partial_x^2-\partial_x,\ (Tf)(h,x)=h\int_0^1(1-s)f(sh,x)\,ds`$ oraz $`T_m`$ jak w §3 etapu 89. Przy $`\mu=-9Q/4-\log V-(\log H_0)/2`$ z tamtej pracy §1 powyżej daje

```math
 C_m=C-\frac{D\mu}{m}+O(a/m^2).
```

Funkcja $`\mu`$ jest holomorficzna w $`x,\epsilon,\alpha`$ na dowolnym ustalonym dysku w $`x`$ przy dostatecznie małym $`|\epsilon|`$ oraz $`|\alpha|<1`$. W szczególności $`H_0=e^{-x}(1+O(\epsilon))`$ na takich dyskach.

Dla rozwiązania $`\Lambda(h,x)`$ z §2 etapu 81 wyznaczamy $`\Sigma(h,x)`$ przez

```math
 \boxed{e^{2x+\Lambda}\Sigma+DT\Sigma
                =D\big(\Lambda(0,x)/2-\mu(x)\big).}
```

Równanie ma jedno rozwiązanie w algebrze z §5 etapu 89 z promieniami $`40+32(\sqrt{0{,}61}-\sqrt{|h|})`$. Prawa strona należy do tej algebry, bo dane w $`h=0`$ są dostępne na większym dysku przez $`e^{2x+\Lambda(0,x)}=C`$. Dla operatora $`DT`$ osłona dowodu §3 etapu 81 daje normę poniżej $`0{,}11`$, a dla odwrotności mnożnika przy $`\Sigma`$ najwyżej $`e^{1/4}/(1-0{,}61)<4`$. Po podzieleniu przez mnożnik stosujemy szereg geometryczny operatorów. To daje również holomorficzną zależność od $`\epsilon,\alpha`$.

Przy $`\epsilon=0`$ mamy $`\Sigma=-7/[4(1-h)]`$, zgodnie z etapem 89. Tutaj zachowujemy dokładną funkcję także dla niezerowego $`\epsilon`$.

### A3. Obie przekątne i norma

*Strona 4 w PDF*

Jak w §5 etapu 89 podstawiamy do rekurencji $`\Lambda(h_i,x)+\Sigma(h_i,x)/m`$. W części od $`\Lambda`$ poprawka wzoru trapezów dla $`DT_m`$ wynosi $`-D\Lambda(0,x)/(2m)`$, w części od $`\Sigma/m`$ wystarcza błąd $`O(m^{-2})`$. Przez §2 reszta podstawienia jest $`O(a/m^2)`$ na dysku 34. Z tej samej kontrakcji dyskretnej

```math
 \Lambda_i(x)=\Lambda(h_i,x)+\Sigma(h_i,x)/m+O(a/m^2)
```

również z pochodnymi w zerze, jednostajnie przy $`1\le i<3m/5`$. Do punktu zatrzymania stosujemy to w zakresie indeksów etapu 75 §3 przez wykładniczo małe zmiany.

Dla $`h=h_i`$ i $`\mathcal B,\mathcal D`$ z etapu 81 §5 otrzymujemy

```math
 \begin{aligned}
 B_i&=\mathcal B(h)+b(h)/m+O(a/m^2),&
 b(h)&=\mathcal B(h)\Sigma(h,0),\\
 D_i&=\mathcal D(h)+d(h)/m+O(a/m^2),\\
 d(h)&=\mu_x(0)+\tfrac12[\Lambda_x(h,0)-\Lambda_x(0,0)]
                      +\int_0^h\Sigma_x(t,0)\,dt .
 \end{aligned}
```

W zerze $`B_0=0`$ oraz $`D_0=m^{-1}\partial_x\log\mathcal A_0(0)`$. Sumujemy $`D_i-D_{i-1}=\partial_x\Lambda_i(0)/m`$ i stosujemy wzór trapezów. Podobnie w §6 etapu 89, przy $`h`$ bliskim $`1/2`$,

```math
 \begin{aligned}
 \log P_i&=m\mathcal N(h)+11L/4+\mathcal N_1(h)+O(a/m),\\
 \mathcal N_1(h)&=\log(2\pi^2)+\tfrac12\log(2\pi^2 h)+\mu(0)\\
 &\quad+\tfrac12[\Lambda(h,0)-\Lambda(0,0)]+\int_0^h\Sigma(t,0)\,dt .
 \end{aligned}
```

Składnik $`\mathcal N_1`$ zawiera dokładną poprawkę zależną od $`\epsilon,\alpha`$.

## Etap 93. A  ·  Wyznacznik

### A4. Ilorazy kolejnych wielomianów

*Strona 5 w PDF*

Rozwijanie względem ostatniego wiersza w bazie monicznej daje dla $`0\le i<q`$

```math
 R_i=\frac{\chi_{i+1}(z)}{\chi_i(z)}
     =1-zD_i+z^2 B_i/R_{i-1},\qquad R_{-1}=1 .
```

Używamy tu $`B_0=0`$. Dla ustalonego małego $`|z|\le z_0`$ prawa strona jako funkcja $`R_{i-1}`$ odwzorowuje dysk $`|R-1|\le1/2`$ w siebie ze stałą Lipschitza mniejszą niż $`1/2`$ przez jednostajne osłony z §3. Indukcyjnie wszystkie ilorazy są określone, a wyznaczniki niezerowe.

Niech $`\rho(h,z)`$ będzie rozwiązaniem bliskim 1 równania

```math
 \rho=1-z\mathcal D+z^2\mathcal B/\rho .
```

Definiujemy

```math
 \rho_1(h,z)=
 \frac{-zd+z^2 b/\rho+z^2\mathcal B\,\partial_h\rho/\rho^2}
         {1+z^2\mathcal B/\rho^2}.
```

Są to funkcje holomorficzne na otoczeniu odcinka indeksów, dla małych $`|z|`$, z $`\rho(h,0)=1,\ \rho_1(h,0)=0`$.

Wstawiamy $`\widehat R_i=\rho(h_i,z)+\rho_1(h_i,z)/m`$. Dla poprzedniego wiersza otrzymujemy przy $`h=h_i`$

```math
 \widehat R_{i-1}=\rho+(\rho_1-\partial_h\rho)/m+O(|z|/m^2).
```

Składnik pierwszego rzędu w rekurencji jest dokładnie $`\rho_1/m`$. Dlatego reszta wynosi $`O(a|z|/m^2)`$. Przy $`i=0`$ czynnik $`\mathcal B(0)=b(0)=0`$ usuwa zależność od poprzedniego wiersza i ta sama osłona działa na początku. Przez kontrakcję $`R_i=\widehat R_i+O(a|z|/m^2)`$ na całym zakresie.

### A5. Składnik brzegowy i jednostajny błąd

*Strona 6 w PDF*

Przy $`h=q/m`$ oraz logarytmach znikających w zerze dostajemy

```math
 \boxed{\log\chi_q(z)
     =m\mathcal C(h,z)+\mathcal C_1(h,z)+O(a|z|/m),}
```

gdzie

```math
 \mathcal C_1(h,z)
  =\frac{\log\rho(0,z)-\log\rho(h,z)}{2}
   +\int_0^h\frac{\rho_1(t,z)}{\rho(t,z)}\,dt .
```

Istotnie sumujemy logarytmy ilorazów z §4 od 0 do $`q-1`$. W pierwszej sumie końce ze wzoru trapezów mają wskazane znaki, bo pomijamy indeks $`q`$. W drugiej wystarcza suma Riemanna. Reszta obu dyskretyzacji ma rząd $`O(|z|/m)`$, bo odpowiednie pochodne w $`h`$ znikają przy $`z=0`$.

Aby utożsamić wyraz wiodący z §5 etapu 81, na $`|u|=1`$ stosujemy faktoryzację

```math
 1-z(\mathcal D+u-\mathcal B/u)
  =\rho(1-zu/\rho)(1+z\mathcal B/(\rho u)).
```

Wyraz stały względem $`u`$ po wzięciu logarytmu to $`\log\rho`$. Rozwijając lewą stronę pod logarytmem i całkując po indeksie otrzymujemy $`\mathcal C(h,z)=\int_0^h\log\rho(t,z)\,dt`$.

Obie funkcje $`\mathcal C,\mathcal C_1`$ są holomorficzne w $`h,z,\epsilon,\alpha`$ przy $`h=1/2,\ z=\epsilon=0,\ \alpha=1/2`$. Można wstawić $`h=(1+\epsilon p)/2`$ przy $`p=a(2q/m-1)`$ bez zaokrąglania. Przez nierówność Cauchy’ego po dowolnej ustalonej liczbie pochodnych w $`z`$ na mniejszym dysku reszta ma rząd $`O(a/m)`$. Nie różniczkujemy błędu względem całkowitych indeksów.

## Etap 93. B  ·  Geometria

### B1. Krytyczna wartość dla macierzy skończonej

*Strona 7 w PDF*

Stosujemy $`L=2a,\ \tau=2q/m=1+p/a,\ P=\pi/2,\ \beta=\pi/8,\ y_0=P/\sqrt2`$. Na $`[1/100,4]`$ definiujemy

```math
 \begin{aligned}
 \phi_d(\rho)&=\frac{\log P_q}{m}+\frac pa\log(\rho/a)
      +\frac{4\beta^2}{a\rho}-\frac2m\log\chi_q(\rho/a),\\
 \rho_c&=\arg\min\phi_d,\qquad \sigma_c=\phi_d(\rho_c),
       \qquad \sigma=\sigma_c-1/m .
 \end{aligned}
```

Dodanie stałej nie wpływa na minimum w sensie położenia. Po odjęciu stałej i pomnożeniu przez $`a`$ funkcja jest modelem etapu 81 §6 z poprawką $`O(1/m)`$ w każdej ustalonej normie pochodnych przez A5. Istnieje więc dokładnie jedno minimum, wewnętrzne, z $`a\phi_d''\ge c>0`$. Mamy

```math
 Y=\sqrt{y_0^2+p^2}-p,\qquad S_0=Y+p,\qquad \rho_c=Y+O(1/a).
```

Przez A3, A5 i etap 81 §12

```math
 m\sigma=11a/2-D(a)(h-H_0(m))+O(1).
```

Rzeczywiście $`H_0(m)=\nu p_0(a)`$, $`D(a)=\log a-\partial_p{\cal Q}_0(1/a,p_0(a))`$, więc reszta drugiego rzędu kosztuje $`O((h-H_0)^2/\nu)=o(1)`$. Różnica funkcji pod minimum po odjęciu $`11L/(4m)`$ jest jednostajnie $`O(1/m)`$. Nie wymagamy dodatniości $`\sigma`$.

### B2. Podwójny kontakt i jego odsunięcie

*Strona 8 w PDF*

Używamy drogi etapu 90 §3 z $`H=e^{\mathrm{i}\psi},\ x=yH/a,\ t=e^x-1`$. Piszemy $`U`$ zamiast $`u`$ oraz $`\bar U`$ dla drogi z $`\sigma_c`$, więc $`U=e^{1/m}\bar U,\ {\cal Q}=4a(U-at)`$. Kreska oznacza tu wartość krytyczną. Przy $`\psi=0`$ kładziemy $`\rho=at/r_0(x),\ U_{\rm br}=at-4\beta^2/a`$. Z równania siodła etapu 81 §7

```math
 j=r_0-4\beta^2/(a\rho)=1+\rho\phi_d'(\rho).
```

Etap 81 §10 daje dokładnie

```math
 \log(\bar U/U_{\rm br})=\phi_d(\rho)-\phi_d(\rho_c)+j-1-\log j .
```

Niech $`y_c`$ oznacza punkt z $`\rho(y_c)=\rho_c`$. Istnieje i jest jedyny na $`[1/10,y_0]`$, bo $`\rho'=1+O(1/a)`$, $`y_c=Y+O(1/a)`$ oraz $`y_0-Y\sim p`$. Wtedy $`j=1`$, więc

```math
 U_c=\bar U(y_c,0)=\rho_c,\qquad
 \bar{\cal Q}(y_c,0)=-P^2,\qquad \bar{\cal Q}_y(y_c,0)=0 .
```

Z wklęsłości logarytmu oraz B1 i etapu 90 §4 dla drogi $`U`$ dostajemy

```math
 E\ge c\,[\nu^{-1}+(y-y_c)^2+p^2\psi^2]\quad(1/10\le y\le y_0).
```

Istotnie $`4aU_{\rm br}\asymp a`$, a dodatkowe $`1/m`$ w logarytmie daje pierwszy składnik. Pozostałe odcinki zachowują osłony etapu 90 §§4,6, bo $`|\sigma|=O(a/m)`$, a $`p-p_0=O(a/\nu)`$.

## Etap 93. B  ·  Macierz

### B3. Iloczyn dwóch wektorów w całce gamma

*Strona 9 w PDF*

Indeks $`l`$ odpowiada stopniowi $`q-l`$. Dla formy bez dodatkowego $`X`$ w bazie $`Q_{q-l}/\sqrt{P_{q-l}}`$ wprowadzamy

```math
 b_l(x,r)=\sqrt{P_q/P_{q-l}}\,(t/r)^l
             \chi_{q-l}(t/r)/\chi_q(t/r),\qquad 0\le l\le q.
```

Na środkowym odcinku obróconego promienia $`r=r_0(x)u,\ 1/16\le u\le8`$ mamy $`|b_l|\le(C/a)^l`$ przez etap 90 §7. Także po ustalonej liczbie pochodnych po $`y,\psi,u`$ osłona zachodzi ze zwiększoną stałą przez holomorficzność na stałym otoczeniu. Piszemy $`b(y,\psi)`$ dla wartości w siodle i $`b=b(y_c,0)`$.

Niech $`G`$ będzie macierzą $`G_{q-l,q-k,0}`$ z etapu 81 §7 po pomnożeniu wpisów przez $`P_q/\sqrt{P_{q-l}P_{q-k}}`$. Wtedy

```math
 \frac{x^{2q}e^{-mS_*(x)}}{\sqrt{2\pi m}}G
 =J_g\, b(y,\psi)b(y,\psi)^t+O_1(1/m),
 \qquad J_g=(-{\cal S}_{rr}(r_0,x))^{-1/2}.
```

Gałąź jest dodatnia dla rzeczywistego $`x`$ bliskiego 0. Pod całką po wyłączeniu wykładnika zostaje dokładnie $`b(x,r)b(x,r)^t`$. Na symetrycznym otoczeniu $`u=1`$ stosujemy dowód A1 z $`m`$ w roli dużego parametru. Czynnik $`r_0`$ z obrotu daje wskazany pierwiastek. Poza otoczeniem mamy zanik wykładniczy przez etap 90 §7, z zachowaniem $`(C/a)^{l+k}`$ po zwiększeniu $`C`$. Sumujemy geometrycznie. Na nieco szerszym pierścieniu w $`x`$ dowód jest ten sam, zatem osłona reszty działa także dla ustalonej liczby pochodnych po $`y,\psi`$ w okolicy kontaktu.

### B4. Orientacja i skala

*Strona 10 w PDF*

Niech $`M_\theta(H)=(H+\theta/2)/(1+\theta H/2)`$, gdzie $`\theta=y/a`$. W pobliżu kontaktu otrzymujemy wkład do różnicy pełna minus zatrzymana

```math
 \begin{aligned}
 \frac{\nu e^{-m\sigma}}{2\pi}\iint
 &e^{\mathrm{i} m(\arg M_\theta-\tau\psi)}S({\cal Q}/16)\\
 &{}\cdot[B(y,\psi)b(y,\psi)b(y,\psi)^t+O_1(1/m)]\,d\psi\,dy,\\
 B(y,\psi)&=a\,(\partial_y\log U)|_x\frac{x e^x}{e^x-1}J_g .
 \end{aligned}
```

Droga biegnie od dużego $`y`$ do małego. Znak minus pochodnej względem dolnego końca w etapie 75 §3 znika po odwróceniu granic. W (6) tamtej pracy $`dz/z=\mathrm{i} xe^x/(e^x-1)\,d\psi`$. Z $`U^m`$ otrzymujemy $`a^m\theta^{2q}P_qe^{-m(1+S_*+\sigma)}M_\theta^m`$. W połączeniu z B3, $`x^{-2q}`$ oraz $`(m/a)^m/\Gamma(m)`$ zostaje powyższy wzór przez Stirlinga. Przy stałym $`x`$

```math
 \partial_y\log U=\frac1y\left(\tau-\frac{H-\theta/2}{H+\theta/2}\right).
```

Zatem $`B_c=B(y_c,0)=S_0/Y+O(1/a)>0`$. Pochodne amplitudy i reszty spełniają te same osłony co w B3.

Poza kontaktem oraz na łącznikach koszty po podzieleniu przez $`\nu^2e^{-m\sigma}`$ wynoszą $`O(a^{O(1)}/\nu)`$ przez etapy 90 §§6–8 i 91 §1. W części C symbole $`x,v`$ oznaczają lokalne zmienne rzeczywiste, $`\sigma_a=\sigma`$. Czynnik $`P_q`$ jest tam już skrócony w znormalizowanej bazie.

## Etap 93. C  ·  Lokalizacja

### C1. Sprowadzenie do skończonego okna

*Strona 11 w PDF*

Piszemy $`\nu=m/a,\ N=\sqrt\nu,\ x=N\psi,\ v=N(y-y_c)`$. Niech $`j\ge0,\ a_j=\pi(j+1/2)^2`$ po złączeniu par w szeregu Poissona. Zakładamy osłony kąta i $`z=\exp(\sqrt{\cal Q})-\mathrm{i}`$ z lematu o kontakcie oraz

```math
 h={\cal Q}(y,0)+P_*^2\ge c[m^{-1}+(y-y_c)^2].
```

Koszty poniżej liczymy po wyłączeniu $`P_q e^{-m\sigma_a}`$ i podzieleniu przez $`\nu^2`$. Symbol $`a^{O(1)}`$ oznacza ustaloną potęgę $`a`$ razy stałą. Wszystkie osłony są jednostajne w indeksach obu form po wyłączeniu czynnika $`(C/a)^{2q-i-l}`$ przy stopniach $`i,l`$.

**Okno.** Z dokładnością $`O(a^{O(1)}\nu^{-1})`$ wystarcza suma po $`j\le a^2`$, całka po $`|v|\le a^7`$ oraz dla dodatniego kąta gładkie odcięcie do $`a^{-2}/2\le x\le2a^4`$, równe 1 na $`[a^{-2},a^4]`$. Bierzemy przeskalowane stałe gładkie funkcje odcięcia. Ujemny kąt obejmujemy przez sprzężenie całego jądra.

Z osłony gamma i wzoru Stirlinga przed normalizacją mamy iloczyn dwóch czynników $`O(\sqrt m\,a^{O(1)})`$. Po wyłączeniu ich resztę zależną od kąta, poza jądrem i fazą $`m\arg M-2q\psi`$, kontrolujemy wraz z pierwszymi trzema pochodnymi przez stałą. Dla znormalizowanej całki gamma wynika to z holomorficzności na szerszym pierścieniu. Wystarczy zatem, by opuszczana całka przed zmianą zmiennych, bez tych czynników, była $`O(a^{O(1)})`$. W obszarach o takim ograniczeniu samego jądra wystarcza moduł. Obejmuje to $`|\psi|\le h^{2/3}`$, gdyż tam $`\Re(1/z)\gg h^{-1/3}`$. Dalej rozpatrujemy dodatni kąt.

### C2. Małe kąty i duże indeksy

*Strona 12 w PDF*

Używamy gładkiego podziału jedności w $`0<\psi\le\psi_c`$ na przedziały dyadyczne $`\psi\asymp\Theta`$ z pochodnymi rzędu $`r\le3`$ ograniczonymi przez $`C_r\Theta^{-r}`$. Odcięcie zewnętrzne wybieramy gładkie, bo dla kątów oddalonych od zera wystarcza moduł. Przy ustalonym $`y`$ całe przedziały z $`h>\Theta^{3/2}`$ pomijamy powyższą osłoną, z dopuszczeniem stałych mnożników przy $`\Theta`$. Nie robimy ostrego cięcia wewnątrz żadnego przedziału w zmiennej kąta.

Na pozostałych przedziałach $`|z|\asymp\Theta`$ i dla $`W=\Re(1/z)`$

```math
 W\gg p^2+h/\Theta^2,\qquad
 |W^{(r)}|\le C_r\Theta^{-r}(1+h/\Theta^2),\quad 1\le r\le3.
```

Różniczkujemy $`\Re z/|z|^2`$, korzystając z $`|(\Re z)'|\le C(h+\Theta)`$ i ograniczoności dalszych pochodnych. Po wydzieleniu fazy

```math
 \Phi_j=m\arg M-2q\psi-a_j\Im(1/z)
```

amplituda z odcięciami i jej pochodne rzędu $`0\le r\le3`$ mają moduł najwyżej

```math
 C(1+a_j)^5\Theta^{-9/2-r}
              \exp[-c_1 a_j(p^2+h/\Theta^2)] .
```

Czynniki od $`a_j h/\Theta^2`$ pochłania połowa zaniku. Po zsumowaniu po $`j`$ i całkowaniu po $`y,\psi`$ wystarcza więc

```math
 a^{O(1)}\Theta^{-5/2}\exp[-c_2/(m\Theta^2)].
```

Ponieważ $`p\asymp1/\log a`$, dla $`j>a^2`$ zyskujemy ponadto $`\exp(-c_3 a^4 p^2)`$. Suma tych kosztów jest ograniczona, gdyż suma po $`\Theta`$ bez dodatkowego zaniku jest $`O(a^{O(1)}m^{5/4})`$, a $`\log m=O(a)`$.

### C3. Trzy całkowania przez części

*Strona 13 w PDF*

Dla $`N\Theta\ll a^{-2}`$ w poprzedniej sumie mamy $`1/(m\Theta^2)\gg a^3`$. Zachowujemy połowę zaniku do zsumowania po $`\Theta`$, reszta pochłania czynnik $`m^{5/4}`$. Przy $`N\Theta\ll a^4`$ i $`|v|>a^7`$ mamy $`(y-y_c)^2/\Theta^2\gg a^6`$, więc znowu koszt jest ograniczony. Gdyby w osłonie $`h`$ zamiast $`1/m`$ występowało $`a^{-K}/\nu`$, wystarczyłoby zmienić dolny próg okna na $`a^{-K-2}`$.

Pozostaje ogon $`N\Theta\gg a^4,\ j\le a^2`$. Na dodatnich kątach kontaktu

```math
 \frac{d}{d\psi}\arg M=
 \frac{1-\theta^2/4}{1+\theta\cos\psi+\theta^2/4},
 \qquad \theta=y/a .
```

Z $`y\ge1/10,\ 2q/m=1+p/a+O(1/m)`$ dla dostatecznie małego $`\psi_c`$ wynika $`(m\arg M-2q\psi)'\le-c_4\nu`$. Kolejne trzy pochodne tego wyrażenia pierwszego rzędu są $`O(\nu)`$. Każda pochodna rzędu $`r\le4`$ składnika $`a_j/z`$ kosztuje $`O(a_j\Theta^{-1-r})`$, a $`a_j/\Theta^2=O(a^{-4}\nu)`$. Stąd

```math
 |\Phi_j'|\ge c_5\nu,\qquad
 |\partial_\psi^r(1/\Phi_j')|\le C_r\nu^{-1}\Theta^{-r},
 \qquad 0\le r\le3.
```

Całkujemy trzy razy przez części z $`(\mathrm{i}\Phi_j')^{-1}\partial_\psi`$ działającym na wykładniczą. Wyrazy brzegowe znikają przez gładkie odcięcia. Osłona amplitudy z poprzedniej strony daje w sumie koszt

```math
 a^{O(1)}\sum_{\Theta\gg a^4/N}\Theta^{-5/2}(\nu\Theta)^{-3}
 \le a^{O(1)}\nu^{-1/4}.
```

W ten sposób całe odrzucenie spełnia zadeklarowaną osłonę.

## Etap 93. C  ·  Faza stacjonarna

### C4. Dwa wyrazy i bezwzględna reszta

*Strona 14 w PDF*

Dla $`F,\lambda`$ w stałym zwartym podprzedziale dodatniej półosi oraz $`0\le j\le a^2`$ kładziemy

```math
 f(x)=Fx+a_j/(\lambda x),\qquad x_0=\sqrt{a_j/(\lambda F)} .
```

Niech $`U`$ klasy $`C^6`$ ma nośnik w rozważanym oknie dodatnim. Definiujemy

```math
 {\cal D}U(x_0)=\frac{1}{4F}
        \left(x_0 U''(x_0)+3U'(x_0)+\frac{3}{4x_0}U(x_0)\right).
```

Wówczas

```math
 \begin{aligned}
 \sqrt N\int_0^\infty U(x)e^{-\mathrm{i}Nf(x)}\,dx
 &=e^{-2\mathrm{i}NFx_0-\mathrm{i}\pi/4}
 \sqrt{\pi x_0/F}\,[U(x_0)-\mathrm{i}{\cal D}U(x_0)/N]
 +{\cal E}.
 \end{aligned}
```

Podstawiamy $`t=(x-x_0)\sqrt{F/x}`$, rosnące od $`-\infty`$ do $`+\infty`$. Dokładnie $`f=2Fx_0+t^2`$. Niech $`B(t)=U(x(t))x'(t)`$. Mamy osłonę

```math
 |{\cal E}|\le\frac{\sqrt\pi}{32\pi N^2}
       \big(\|B\|_1+\|B^{(6)}\|_1\big).
```

Rzeczywiście przy $`\widehat B(\xi)=\int B(t)e^{-\mathrm{i}\xi t}dt`$ po zdjęciu stałej fazy całka ma postać

```math
 \frac{\sqrt\pi e^{-\mathrm{i}\pi/4}}{2\pi}
          \int \widehat B(\xi)e^{\mathrm{i}\xi^2/(4N)}\,d\xi .
```

Stosujemy najpierw tłumienie $`e^{-\varepsilon t^2}`$, całkę Gaussa i przejście przez dominację. Pominięcie wyrazów od drugiego stopnia w $`\xi^2/(4N)`$ kosztuje co najwyżej $`\xi^4/(32N^2)`$. Przy $`|\xi|\le1`$ mamy $`|\widehat B|\le\|B\|_1`$, poza tym $`|\widehat B|\le|\xi|^{-6}\|B^{(6)}\|_1`$. Daje to podany błąd.

### C5. Zastosowanie do amplitudy zależnej od parametrów

*Strona 15 w PDF*

We wzorze Fouriera na poprzedniej stronie pierwsze dwa wyrazy po całkowaniu to

```math
 \sqrt\pi e^{-\mathrm{i}\pi/4}
       \left(B(0)-\frac{\mathrm{i}}{4N}B''(0)\right).
```

Odwrotna zmiana zmiennej ma postać

```math
 x(t)=x_0+\frac{t^2}{2F}+
       \frac{t}{2F}\sqrt{t^2+4Fx_0}.
```

Zatem $`x'(0)=\sqrt{x_0/F},\ x''(0)=1/F`$ oraz $`x'''(0)/x'(0)=3/(4Fx_0)`$. Dwa różniczkowania iloczynu $`U(x(t))x'(t)`$ dają dokładnie operator $`{\cal D}`$.

Ponieważ $`x_0`$ jest ograniczone od dołu przez dodatnią stałą i od góry przez $`C a^2`$, odcięcie w $`x`$ jest równe 1 w otoczeniu siodła. Długość obrazu okna w $`t`$ oraz pochodne $`x(t)`$ do siódmej na tym obrazie są co najwyżej $`a^{O(1)}`$. W szczególności gdy

```math
 U=U_0+N^{-1}U_1+N^{-2}U_2,\qquad
 \max_{0\le i\le2}\|U_i\|_{C^6}\le a^{O(1)},
```

w nawiasie kwadratowym wzoru z poprzedniej strony wystarcza

```math
 U_0(x_0)+N^{-1}\left(U_1(x_0)-\mathrm{i}{\cal D}U_0(x_0)\right).
```

Po zsumowaniu i scałkowaniu po $`|v|\le a^7,\ j\le a^2`$ całkowity błąd jest nadal $`O(a^{O(1)}/\nu)`$. Nie dzielimy błędu przez wartość żadnej sumy oscylacyjnej.

Czynnik $`\sqrt N`$ jest naturalny w tej normalizacji. Dwa czynniki rzędu $`\sqrt m`$ wraz z $`dy\,d\psi=N^{-2}dv\,dx`$, potęgą $`z^{-9/2}=N^{9/2}(Nz)^{-9/2}`$ i dzieleniem przez $`\nu^2=N^4`$ dają łącznie $`a\sqrt N`$. Potęgi $`a`$ pozostają w amplitudzie.

## Etap 93. D  ·  Rozwinięcie

### D1. Pochodne w punkcie styku

*Strona 16 w PDF*

Piszemy znów $`x=yH/a`$, a zmienne części C oznaczamy $`X=N\psi,\ w=N(y-y_c)`$. Niech

```math
 F(y)=a\left(\tau-\frac{1-y/(2a)}{1+y/(2a)}\right),\quad F=F(y_c).
```

Przy $`\bar z=\exp\sqrt{\bar{\cal Q}}-\mathrm{i}`$ z pierwiastkiem bliskim $`\mathrm{i}P`$ wszystkie poniższe pochodne liczymy w $`(y_c,0)`$. Definiujemy

```math
 \begin{aligned}
 J_0&=2U_c/P,\quad \lambda=J_0F,\qquad
 \lambda_1=\mathrm{i}\bar z_{y\psi},\\
 G&=\bar z_{yy}/2,\qquad D_2=\Re\bar z_{\psi\psi}/2.
 \end{aligned}
```

Różniczkując przy $`\psi=0`$ otrzymujemy

```math
 \bar{\cal Q}_\psi=\mathrm{i} y\bar{\cal Q}_y-4\mathrm{i}\bar U F(y).
```

Istotnie różnica pochodnych pochodzi tylko z jawnej zależności od $`y`$ przy stałym $`x`$ z B4. Dla $`\omega={\cal Q}+P^2`$

```math
 \exp\sqrt{\cal Q}-\mathrm{i}=\frac{\omega}{2P}
      +\left(\frac{1}{8P^3}-\frac{\mathrm{i}}{8P^2}\right)\omega^2+O(\omega^3).
```

Ponieważ $`\bar{\cal Q}_y=0`$, mamy $`\bar z_\psi=-\mathrm{i}\lambda`$ i $`\Im\bar z_{\psi\psi}/2=\lambda^2/2`$. Rzeczywistość $`G,\lambda_1`$ wynika z rzeczywistych współczynników $`\bar{\cal Q}`$ w $`H`$ i znikania pochodnej po $`y`$ w środku.

### D2. Dwie skale w zmiennej theta

*Strona 17 w PDF*

Przy $`U=\bar U\exp(\eta^2/a),\ y=y_c+\eta w,\ \psi=\eta X,\ \eta=1/N`$, przyjmujemy współczynniki Taylora przy zamrożonych danych krytycznych. Dla $`z=\exp\sqrt{\cal Q}-\mathrm{i}`$

```math
 \begin{aligned}
 z&=-\mathrm{i}\lambda X\eta+Z_2\eta^2+Z_3\eta^3+O(a^{O(1)}\eta^4),\\
 Z_2&=J_0+Gw^2-\mathrm{i}\lambda_1 wX+(D_2+\mathrm{i}\lambda^2/2)X^2 .
 \end{aligned}
```

Tu $`Z_3`$ jest trzecią pochodną po $`\eta`$ podzieloną przez 6. Stała $`J_0`$ pochodzi z $`4a\bar U(\exp(\eta^2/a)-1)`$. Z etapu 81 §9

```math
 \bar{\cal Q}=2y^2-4y(1+p\log(2a/y))e^{\mathrm{i}\psi}+O(1/a).
```

Rozwinięcie obowiązuje na stałym otoczeniu centrum także z pochodnymi, przez wzór drogi i rozwinięcie $`S_*`$ na większym dysku. Równość $`\bar{\cal Q}_y=0`$ daje $`1+p\log(2a/y_c)=S_0+O(1/a)`$. Stąd z dokładnością $`O(1/a)`$ dla każdej pozycji

```math
 \begin{aligned}
 F&\simeq S_0,\quad F'(y_c)\simeq1,\quad \lambda\simeq2YS_0/P,
 &\lambda_1&\simeq2Y/P,\\
 G&\simeq S_0/(PY),&
 D_2&\simeq YS_0/P-2(Y S_0)^2/P^3 .
 \end{aligned}
```

W szczególności $`G\asymp1,\ D_2\asymp p>0`$, bo $`Y(Y+2p)=P^2/2`$.

## Etap 93. D  ·  Amplituda

### D3. Wyłączenie fazy i definicja pierwszej poprawki

*Strona 18 w PDF*

Dla dodatniego kąta bierzemy z etapu 91 §3 parę indeksów $`j,-j-1`$. Niech $`U_s=\sqrt{\cal Q},\ a_j=\pi(j+1/2)^2`$. Wkład tej pary do $`S`$ wynosi dokładnie

```math
 S_j=2\left(e^{9U_s/4}\partial_z^2+
             \tfrac32 e^{5U_s/4}\partial_z\right)z^{-1/2}e^{-a_j/z}.
```

Pochodne działają tylko na wyrażenie z prawej. Zapiszmy

```math
 \begin{aligned}
 f_j(X)&=FX+a_j/(\lambda X),\\
 {\cal A}_j(\eta)&=\eta^{9/2} B(y,\psi) S_j
   \exp\left[\mathrm{i} a(\arg M_\theta-\tau\psi)/\eta^2+
                    \mathrm{i} f_j(X)/\eta\right].
 \end{aligned}
```

Po wyłączeniu potęgi $`\eta`$ z $`z`$ i połączeniu wykładników osobliwość w zerze jest usuwalna. Gałąź potęgi ma argument podstawy bliski $`-\pi/2`$. Składniki rzędu $`\eta^{-1}`$ znoszą się, gdyż $`\arg M_\theta`$ jest nieparzysty w $`\psi`$ i $`a(\partial_\psi\arg M_\theta(0)-\tau)=-F(y)`$. Otrzymujemy

```math
 \begin{aligned}
 A_{0j}&={\cal A}_j(0)=2 e^{9\mathrm{i}\pi/8} B_c a_j^2(-\mathrm{i}\lambda X)^{-9/2}\\
 &\hspace{18mm}\cdot\exp[-a_j Z_2/(\lambda^2 X^2)-\mathrm{i} F'(y_c)wX],\\
 A_{1j}&=\partial_\eta{\cal A}_j(0).
 \end{aligned}
```

Ta definicja $`A_{1j}`$ wymaga tylko $`Z_3`$, trzeciego rzędu fazy kątowej i pierwszych pochodnych amplitud gładkich. Zawiera też niższe potęgi z obu pochodnych theta.

### D4. Jednostajność reszty i całka rzeczywista

*Strona 19 w PDF*

W oknie C1 wielkości $`|w|,X,1/X,j`$ są ograniczone potęgami $`a`$. Przy $`0\le\eta\le1/N`$ funkcja $`z/\eta`$ ma moduł co najmniej $`\lambda X/2`$ przez D2. Po skasowaniu ujemnych potęg w D3 wykładnik i ustalona liczba jego pochodnych są ograniczone potęgami $`a`$ przez wzór Taylora z całkową resztą. W zerze rzeczywista część wykładnika jest niedodatnia przez D2. Zmienia się o $`O(a^{O(1)}/N)=o(1)`$. Dotyczy to osłony wykładniczej również po sześciu pochodnych po $`X`$. Zatem po odcięciu z C1

```math
 {\cal A}_j=A_{0j}+\eta A_{1j}+O_{C^6}(a^{O(1)}\eta^2).
```

Gładka reszta macierzowa B4 podlega tej samej osłonie drugiego rzędu po pomnożeniu przez przeskalowane jądro z wyłączoną fazą. Dla wektora $`b(y,\psi)`$ pierwszy przyrost to $`\eta(wb_y+Xb_\psi)`$.

Kładziemy

```math
 X_j=\sqrt{a_j/(\lambda F)},\qquad G_*=FG/\lambda,\qquad
 c=F'(y_c)-F\lambda_1/\lambda=O(1/a).
```

W $`X=X_j`$ część wykładnika zależna od $`w`$ jest dokładnie $`-G_*w^2-\mathrm{i} cX_jw`$. Całka na osi wynosi $`\sqrt{\pi/G_*}\exp(-c^2X_j^2/(4G_*))`$. Wstawienie $`w`$ mnoży ją przez $`-\mathrm{i} cX_j/(2G_*)`$. Całki można wydłużyć do całej osi, a sumę po $`j`$ do nieskończoności po zastosowaniu C4. Błędy pochłania zanik $`e^{-c' w^2-c' p a_j}`$, także z dowolnymi ustalonymi potęgami $`w,j,a`$.

## Etap 93. D  ·  Wynik

### D5. Współczynniki rzeczywiste

*Strona 20 w PDF*

Definiujemy

```math
 \begin{aligned}
 T&=N\sqrt{\pi F/\lambda}=\pi N/(2\sqrt{\rho_c}),\\
 d_\circ&=\pi\left(\frac{D_2}{\lambda^2}
               +\frac{c^2}{4G_*\lambda F}\right)=p/S_0+O(1/a),\\
 C_0&=\frac{2B_c F^{3/2}}{e\lambda^{5/2}\sqrt{G_*}}
                  \longrightarrow\frac{2}{e\sqrt\pi},\\
 W(T,d_\circ)&=\sum_{j\ge0}(-1)^{j(j+1)/2}
             e^{-d_\circ(j+1/2)^2}\cos((2j+1)T).
 \end{aligned}
```

Po zmianie zmiennych w B4 i podzieleniu przez $`\nu^2e^{-m\sigma}`$ zostaje $`\sqrt N/(2\pi)`$ przed całką z D3. Ujemny kąt daje sprzężenie całej całki. C4–C5 i D4 dają współczynnik $`-C_0W`$ przy $`bb^t`$. Istotnie

```math
 \begin{aligned}
 2NFX_j&=(2j+1)T,\qquad a_j^2/X_j^4=(\lambda F)^2,\\
 e^{9\mathrm{i}\pi/8-\mathrm{i} a_j/2}&=-(-1)^{j(j+1)/2},
 \qquad e^{-FJ_0/\lambda}=e^{-1}.
 \end{aligned}
```

Faza $`(-\mathrm{i})^{-9/2}`$ znosi $`e^{-\mathrm{i}\pi/4}`$ z C4. Pierwsza zmiana wektora po całce po $`w`$ daje $`\mathrm{i}X_j(b_\psi/\mathrm{i}-c b_y/(2G_*))`$. Stąd po podzieleniu przez $`C_0`$

```math
 v=\frac12\sqrt{\frac{\pi}{\lambda F}}\,W_T(T,d_\circ)
                  (b_\psi/\mathrm{i}-c b_y/(2G_*)).
```

To wektor rzeczywisty z osłoną ze strony tytułowej przez B3.

### D6. Kontrola współczynnika skalarnego

*Strona 21 w PDF*

Pozostała poprawka w nawiasie na stronie tytułowej wynosi

```math
 \begin{aligned}
 b_*=\frac{1}{\pi C_0}\Re\sum_{j\ge0}
 & e^{-\mathrm{i}(2j+1)T-\mathrm{i}\pi/4}\sqrt{\pi X_j/F}\\
 &{}\cdot\int_{\mathbb R}
    (A_{1j}-\mathrm{i}{\cal D}A_{0j})(w,X_j)\,dw .
 \end{aligned}
```

Operator $`{\cal D}`$ działa po $`X`$ według C4, przed podstawieniem $`X_j`$. Pochodna po $`X`$ wektora wiodącego nie występuje, bo przy $`\eta=0`$ wektor jest stały. To kończy rachunek macierzy. Wszystkie reszty po C5 sumują się w normie ze strony tytułowej przez spadek geometryczny B3. Nie użyto dolnej granicy modułu $`W`$.

Traktując $`T`$ i skończony układ wartości oraz pochodnych w D1–D3 jako zmienne, dostajemy $`|b_*|\le a^{O(1)}`$ i taką samą osłonę pochodnych funkcji $`b_*`$. Rzeczywiście po podstawieniu $`X_j`$ każdy wyraz i każda taka pochodna są ograniczone przez

```math
 C(1+a+|w|+j)^C\exp[-c'(w^2+p a_j)] .
```

Różniczkujemy w rzeczywistych parametrach z zachowaniem tożsamości D1 i wydzieleniem fazy $`T`$ jako niezależnej zmiennej. Wystarcza otoczenie, w którym $`F,\lambda,G`$ są ograniczone z dołu dodatnio, a $`D_2\ge c'p`$, przy rzeczywistej fazie. W szczególności nie występują dzielniki $`W`$ ani $`W_T`$. W etapie 94 weryfikujemy zmiany tych danych przy ruchu całkowitych indeksów. Dla tego zastosowania wystarcza osłona bezwzględna różnicy $`b_*`$, nawet jeśli jej wartość główna jest większa niż $`W_T`$.

## Etap 93. D  ·  Geometria wyniku

### D7. Dokładne skrócenie w parametrze tłumienia

*Strona 22 w PDF*

W D7–D8 skracamy $`y=y_c,\ \rho=\rho_c,\ k=\phi_d''(\rho),\ K=1+\rho^2 k`$. Piszemy $`U'=\bar U_y(y_c,0)=e^{y/a}`$ przez B2. Na rzeczywistej drodze przy zmiennym $`y`$ mamy $`U_{\rm br}=\rho j`$, gdzie $`j=1+\rho\phi_d'(\rho)`$. W centrum $`j=1,\ j_\rho=\rho k`$. Pierwsza pochodna $`U_{\rm br}`$ zgadza się z $`U'`$. Druga pochodna po $`\rho`$ logarytmu ilorazu w B2 wynosi $`k+(\rho k)^2=kK`$, a pierwsza znika. Stąd

```math
 U'=K\rho_y,\qquad
 4PG=\bar{\cal Q}_{yy}=4a\rho kK\rho_y^2,\qquad
 G_*=\frac{a k (U')^2}{2K}.
```

Rozszerzamy $`F(y)`$ z D1 do $`\widetilde F=a(\tau-(H-\theta/2)/(H+\theta/2))`$. Wtedy $`\widetilde F_\psi/\mathrm{i}=-y F'(y)`$ przy $`\psi=0`$. Przez B4 na całym otoczeniu mamy

```math
 \bar U_\psi=\mathrm{i} y\bar U_y-\mathrm{i}\bar U\widetilde F/a,\qquad
 \bar{\cal Q}_\psi=\mathrm{i} y\bar{\cal Q}_y-4\mathrm{i}\bar U\widetilde F .
```

Różniczkując drugą tożsamość w centrum otrzymujemy

```math
 \begin{aligned}
 2P\lambda_1&=4U'F+4\rho F'(y)-y\bar{\cal Q}_{yy},\\
 \bar{\cal Q}_{\psi\psi}&=-y^2\bar{\cal Q}_{yy}+8yU'F-4\rho F^2/a .
 \end{aligned}
```

Z D1–D4 mamy więc

```math
 c=2yG_*-U'F/\rho,\qquad
 D_2=-y^2G+2yU'F/P-\rho F^2/(aP)-\lambda^2/(2P).
```

Przy $`\lambda=2\rho F/P`$ i $`G_*=PG/(2\rho)`$ wyrazy w $`y`$ kasują się. Zostaje

```math
 \frac{d_\circ}{\pi}=\frac{(U')^2}{4\rho^2G}
                 -\frac{P}{4\rho a}-\frac1{2P}
       =\frac{P}{4a\rho^3 k}-\frac1{2P}.
```

### D8. Współczynniki wyrażone przez minimum i krzywiznę

*Strona 23 w PDF*

Dla zmiennej $`R`$ bliskiej $`\rho`$ definiujemy wektor

```math
 \mathfrak b_l(R)=\sqrt{P_q/P_{q-l}}\,(R/a)^l
             \frac{\chi_{q-l}(R/a)}{\chi_q(R/a)},\qquad 0\le l\le q .
```

W D5 zachodzą dokładne tożsamości

```math
 \boxed{\begin{aligned}
 d_\circ&=\frac{y_0^2}{a\rho^3 k}-1,\qquad
 C_0=\frac{P^{3/2}\sqrt{1+d_\circ}}{\sqrt2\,e\rho^2},\\
 v&=\frac{2(1+d_\circ)\rho^{3/2}}{\pi}
         W_T(T,d_\circ)\,\mathfrak b'(\rho).
 \end{aligned}}
```

Pierwsza wynika z D7 i $`P=\pi/2,\ y_0^2=P^2/2`$. Aby otrzymać drugą, w fazie z etapu 81 §7 wstawiamy $`R=at/r`$ przy stałym $`x`$. Wtedy

```math
 r{\cal S}_r=-r+1+R\phi_d'(R)+4\beta^2/(aR).
```

Różniczkujemy przy $`R_r=-R/r`$ i podstawiamy centrum, gdzie $`r_0=1+4\beta^2/(a\rho)`$. Zatem $`-r_0^2{\cal S}_{rr}=K`$ oraz $`J_g=r_0/\sqrt K`$. Z B4, D7 i $`at=\rho r_0`$ dostajemy

```math
 B_c=\frac{F U'}{\rho\sqrt K},\qquad
 C_0=\frac{P^{5/2}}{2e\rho^{7/2}\sqrt{ak}} .
```

To daje wzór w ramce. Wreszcie $`b(y,\psi)`$ w B3 zależy tylko od $`x=yH/a`$, zatem $`b_\psi/\mathrm{i}=y b_y`$ i $`b_y=\rho_y\mathfrak b'(\rho)`$ w centrum. Przez D7

```math
 b_\psi/\mathrm{i}-\frac{c b_y}{2G_*}
   =\frac{U'\rho_y F}{2\rho G_*}\,\mathfrak b'(\rho)
   =\frac{F}{a\rho k}\,\mathfrak b'(\rho).
```

Po podstawieniu w D5 otrzymujemy ostatnią tożsamość.
