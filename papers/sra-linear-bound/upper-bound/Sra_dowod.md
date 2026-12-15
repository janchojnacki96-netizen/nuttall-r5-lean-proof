# Ile całkowań wystarcza dla jądra Sry?

[Wersja ze składem matematycznym (PDF)](Sra_dowod.pdf) · [Źródło (TeX)](Sra_dowod.tex) · [Kod i instrukcja](README.md)

**Oszacowanie górne na całej półosi**  ·  15 grudnia 2026

Badamy, ile razy trzeba scałkować jądro $`S(t)=\Phi(\sqrt t)`$ od zmiennego punktu do nieskończoności, aby wszystkie jego minory do rzędu $`r`$ miały wymagane znaki. Ścisłe definicje podajemy na stronach 2–3.

**Proponowane twierdzenie.** Istnieje $`r_0`$ takie, że dla każdego całkowitego $`r\ge r_0`$

```math
 \boxed{\displaystyle m_{\rm Sra}(r)\le 2r-
   \left\lfloor\frac{r}{16\log r\,\log\log r}\right\rfloor .}
```

Wszystkie logarytmy są naturalne. Liczba zaoszczędzonych całkowań w tej granicy rośnie bez ograniczenia. Jej stosunek do $`r`$ dąży do zera. W szczególności otrzymujemy $`m_{\rm Sra}(r)\le 2r-2`$ dla dostatecznie dużych rzędów. Dla tej słabszej wersji wystarczy krótsza część argumentu.

**Pomysł.** Zamiast porównywać bezpośrednio dwa prawie równe wyznaczniki, śledzimy ich ilorazy za pomocą równania Tody. Metoda siodła daje pierwszą wartość. Kolejne rzędy wymagają coraz więcej pochodnych. Kontrolujemy je na malejących dyskach zespolonych. Gdy pełna całka wymaga zbyt dużego dysku, najpierw rozwiązujemy rekurencję dla całki pomocniczej, a potem przywracamy brakujące fragmenty po kawałku.

**Plan lektury**

**I  ·  s. 3–17**  Definicje, redukcja i dowód dla $`96\le z\le B`$. Paragrafy 10–15 zawierają wspólny argument stabilności. Symbolem $`B`$ oznaczamy dowolną ustaloną liczbę skończoną, $`B\ge96`$.

**II  ·  s. 18–29**  Ogon $`0<z\le96`$. Osobno traktujemy granicę $`z\to0`$ i cztery przedziały z certyfikatami komputerowymi.

**III  ·  s. 30–46**  Obszar dużego $`z`$, w tym $`t=0`$. Nowa skala pozwala uniknąć dzielenia przez $`\sqrt t`$. Dowodzimy wersji podstawowej.

**IV  ·  s. 47–50**  Zwiększenie liczby rzędów, wybór wspólnych progów, zaokrąglenie oraz przejście od pochodnych do dowolnych węzłów.

**Status.** Projekt dowodu wspomaganego komputerowo do niezależnego audytu. Nie zakładamy hipotezy Riemanna. Brak efektywnego progu $`r_0`$ i formalizacji w Lean. Obliczenia dotyczą wybranych nierówności i tożsamości. Zakres ich użycia podajemy w części IV.

### Wprowadzenie. Od całki do ilorazów

*Strona 2 w PDF*

Oznaczmy $`f=I^mS`$, gdzie $`I^0S=S`$. Ścisła dodatniość $`S`$ wynika z $`x_l\ge\pi`$ we wzorze w I §1. Szereg wraz z pochodnymi maleje na nieskończoności szybciej niż każda potęga odwrotności argumentu. W zerze analityczność wynika z parzystości $`\Phi`$, dowiedzionej w III §3. Dla $`m\ge1`$ całkowanie po sympleksie daje

```math
 f(t)=\frac{1}{(m-1)!}\int_0^\infty s^{m-1}S(t+s)\,ds>0 .
```

W szczególności wszystkie potrzebne pochodne istnieją także na końcu półosi. Pochodne w zerze rozumiemy przez przedłużenie lokalne.

**Redukcja.** Niech $`D_j=\det[f^{(a+b)}]_{a,b=0}^{j-1}`$, $`D_0=1`$. Różniczkowanie wierszy przesuwa wyłącznie ostatni indeks, bo pozostałe wyrazy mają powtórzony wiersz. Różniczkując następnie kolumny, przesuwamy również ostatni indeks kolumny. Stąd $`D_j,D'_j,D''_j`$ są minorami macierzy rzędu $`j+1`$ powstałymi przez skreślenie odpowiednich indeksów spośród dwóch ostatnich. Tożsamość Desnanota i Jacobiego daje

```math
 D_{j+1}D_{j-1}=D_jD_j''-(D_j')^2.
```

Dla $`F_j=(-1)^{j(j-1)/2}D_j`$ zmienia się znak prawej strony. Tam, gdzie wcześniejsze dzielniki są dodatnie, mamy więc

```math
 B_j=\frac{F_{j+1}F_{j-1}}{F_j^2}=-(\log F_j)'',
 \qquad F_p=f^p\prod_{i=1}^{p-1}B_i^{\,p-i}.
```

Iloczyn otrzymujemy, mnożąc równania dla kolejnych ilorazów $`F_{i+1}/F_i`$. Wynika stąd rekurencja

```math
 B_p=pB_1-\sum_{i<p}(p-i)(\log B_i)'',\qquad B_1=-(\log f)''.
```

Parametry wybrane w punkcie $`t`$ trzymamy stałe podczas różniczkowania w jego otoczeniu. Najpierw konstruujemy rozwiązanie rekurencji na małych dyskach. Gdy w środku $`B_p>0`$, to $`F_{p+1}=B_pF_p^2/F_{p-1}>0`$. Ciągłość daje otoczenie potrzebne w następnym kroku. W ten sposób unikamy zakładania z góry znaku badanego wyznacznika. Dwukrotne użycie kryterium wrońskianowego w IV §4 kończy redukcję.

## I. Przedział zwarty

### 1. Definicje i twierdzenie dla przedziału zwartego

*Strona 3 w PDF*

Niech $`If(t)=\int_t^\infty f(v)\,dv`$, $`S(t)=\Phi(\sqrt t)`$, a dla $`t,u\ge0`$

```math
 \Phi(u)=e^u\sum_{l\ge1}x_l(2x_l-3)e^{-x_l},\quad
 x_l=\pi l^2 e^{4u},\qquad z=\frac{m}{\pi e^{4\sqrt t}} .
```

Piszemy $`F_0=1`$, $`\epsilon_j=(-1)^{j(j-1)/2}`$ i

```math
 F_j(m;t)=\epsilon_j\det[(I^mS)^{(a+b)}(t)]_{a,b=0}^{j-1}.
```

Liczba $`m_{\rm Sra}(r)`$ oznacza najmniejsze całkowite $`m\ge0`$ zapewniające nieujemność wszystkich minorów jądra $`(I^mS)(x+y)`$ rzędów $`j\le r`$, po pomnożeniu przez $`\epsilon_j`$, na dwóch rosnących ciągach węzłów nieujemnych.

**Wynik części I.** Dla każdej ustalonej skończonej liczby $`B\ge96`$ istnieją $`\delta_B>0`$ i $`m_B`$ takie, że

```math
 \boxed{\quad 96\le z\le B,\quad m\ge m_B
 \quad\Longrightarrow\quad F_j(m;t)>0
 \quad(1\le j\le 1+\lfloor(1/2+\delta_B)m\rfloor).\quad} \tag{1}
```

Dowód dla tego przedziału jest w §§2–15. Nie wymaga podania z góry liczbowej wartości $`B`$. Nie twierdzimy, że te same $`\delta_B,m_B`$ działają dla wszystkich $`B`$.

**Wniosek złożony.** Z (1), wyniku II (1) i oszacowań części III rozszerzonych w IV §§1–3 wynika dla dostatecznie dużego $`r`$

```math
 \boxed{\displaystyle
 m_{\rm Sra}(r)\le 2r-\left\lfloor
             \frac{r}{16\log r\,\log\log r}\right\rfloor .} \tag{2}
```

Już podstawowe wersje wyników I–III dają $`2r-2`$. Drugi rachunek daje oszczędność rosnącą bez ograniczenia. Jej część w stosunku do $`r`$ dąży do zera.

**Konwencja.** Numery wzorów i paragrafów są lokalne dla danej części. Dla każdej ustalonej wartości $`m`$ przejście od $`t=0`$ do $`t\to\infty`$ odpowiada spadkowi $`z`$ od $`m/\pi`$ do zera. W części IV wracamy do wzorów (1) i (2) z tej strony.

### 2. Dokładny model na przedziale zwartym

*Strona 4 w PDF*

Niech $`V e^V=z`$, $`V>0`$, $`\eta=1/V`$, $`P=\pi/2`$, $`H=1/2`$. W (1) mamy

```math
 0<\eta_B\le\eta\le 3/10,\qquad
 b=4\sqrt t=\log(m/(\pi z)),\qquad k=8/b .
```

Istotnie $`(10/3)e^{10/3}<96`$. Przez $`\eta_B`$ rozumiemy odwrotność dodatniego rozwiązania $`V_B e^{V_B}=B`$. Wszystkie stałe w dowodzie (1) mogą zależeć od $`B`$. W szczególności $`b\to\infty`$ jednostajnie. Zmienna zespolona $`x`$ określa przesunięcie fizyczne $`t+w/k`$ przez

```math
 v=V e^x,\qquad w=V-v-x,\qquad w_x=-(1+v).
```

Przy środku dysku $`x=0`$ mamy $`w=0`$. Na $`|x|\le P`$ mamy $`\Re v\ge0`$. Zatem wystarcza lokalna zmiana zmiennej. Nie używamy globalnej odwracalności.

Przy $`0\le h\le H`$ niech $`v_h`$ oznacza gałąź wychodzącą z $`v_0=v`$ i określoną przez

```math
 Q=\frac{v_h}{1+v_h},\qquad L=1-hQ,\qquad
 w=\log(zL/v_h)-v_h.
```

Indeks przy $`v_h`$ oznacza wartość funkcji, a nie pochodną. Dla realnego $`w`$ blisko zera wybieramy dodatnie rozwiązanie. Definiujemy

```math
 G=\frac{L}{v_h(1+v_h)},\quad U=\frac{2L-1}{v_h},\quad
 W(h,x)=w_x^2G,\qquad D_h=1-hQ^2(2-Q).
```

Różniczkując przy stałym $`w`$ lub przy stałym $`h`$ dostajemy

```math
 \partial_h v_h=-Q^2/D_h,\qquad
 \partial_h\log(G(0,w)/G(h,w))=Q^3/D_h ,
```

```math
 \partial_h(hG)=\partial_w U,\qquad
 \partial_h U=-\partial_w\log G .
```

Korzystamy z pierwszego równania jako definicji przedłużenia. Dwa ostatnie po całkowaniu dają

```math
 W(h,x)=W(0,x)-{\cal P}\int_0^h(1-s/h)\log G(s,w)\,ds,
 \quad {\cal P}=w_x^2\partial_w^2
             =\partial_x^2-\frac{w_{xx}}{w_x}\partial_x . \tag{3}
```

W zerze całka oznacza granicę 0. Na osi rzeczywistej $`W>0`$. W następnym kroku kontrolujemy odwrotność $`W`$ na dyskach potrzebnych do (3).

### 3. Jednostajna osłona odwrotności

*Strona 5 w PDF*

Niech $`0<\theta\le P`$. Definiujemy

```math
 g(h)=h(1-h),\quad D=\tfrac12\cot\theta,\quad
 r_\theta^0(h)=\int_h^H\frac{ds}{\sqrt{g(s)+D^2}}
             =\arcsin((1-2h)\sin\theta).
```

Dla $`0<h\le H,\ |x|\le r_\theta^0(h)`$ mamy

```math
 \Re v\ge V e^{-r_\theta^0(h)}\cos r_\theta^0(h)>l_h,\qquad
 l_h=-\log(1-h).
```

Dla $`h\le 2/5`$ wystarcza $`V e^{-P}>0{,}69`$, $`\cos r_\theta^0(h)\ge 2\sqrt{h(1-h)}`$ oraz $`l_h\le2h\log 2<1{,}40h`$. Dla $`h\ge2/5`$ mamy $`r_\theta^0(h)\le\arcsin(1/5)<0{,}21`$.

Dopóki $`\Re v_s\ge0`$, $`Q=a+\mathrm{i} d`$ leży w kole $`d^2\le a-a^2`$. Na tym kole

```math
 1-\Re[Q^2(2-Q)]=1-2a^2+a^3+(2-3a)d^2\ge0.
```

Dla $`a\le2/3`$ wystarcza $`d=0`$, a dla $`a\ge2/3`$ dolna granica to $`(1-a)^2(1+4a)`$. Zatem $`\Re D_s\ge1-s`$ i $`|\partial_s v_s|\le1/(1-s)`$. Stąd $`|v_s-v|\le l_s`$ aż do $`s=h`$, gdyż pierwszy kontakt z osią urojoną wyklucza poprzednia nierówność. Rozwiązanie nie ucieka do nieskończoności. W $`h=0`$ nie trzeba go kontynuować. Na rozważanym zbiorze zwartym $`G,W`$ są niezerowe i mają wspólny zapas analityczności, przez ciągłą zależność równania różniczkowego od danych. Dotyczy to też niewielkiego powiększenia zakresu $`h`$ przy $`H`$.

Dla $`r=r_\theta^0(h)`$ i $`s\le h`$ mamy

```math
 |Q(s)|\le(1+M)^{-1/2},\qquad
 M=\frac{2\eta e^{-r}(\cos r-l_h\eta e^r)_++\eta^2e^{-2r}}
            {(1+l_h\eta e^r)^2}.
```

Tu $`u_+=\max(u,0)`$. Wystarczy podstawić $`|Q|^{-2}=1+(2\Re v_s+1)/|v_s|^2`$ i podzielić licznik i mianownik ułamka przez $`|v|^2`$. Przy $`s=0`$ zamiast $`M`$ można wziąć $`M_0=2\eta e^{-r}\cos r+\eta^2 e^{-2r}`$.

### 4. Promień wystarczający do przeniesienia błędu

*Strona 6 w PDF*

Ponieważ $`1/W(0,x)=v/(1+v)`$, całkowanie drugiego równania z §2 przy użyciu $`\Re D_s\ge1-s`$ daje

```math
 \sqrt{(1-h)|1/W(h,x)|}\le a_\theta(h),\qquad
 a_\theta(h)=\frac{\exp[-l_h(1-(1+M)^{-3/2})/2]}{(1+M_0)^{1/4}} . \tag{4}
```

Istotnie mamy

```math
 \log\left|(1-h)/W(h,x)\right|
 \le -\tfrac12\log(1+M_0)-l_h+l_h(1+M)^{-3/2}.
```

W (4) po prawej stronie używamy $`r_\theta^0(h)`$. Dla ustalonego $`h`$ ta osłona jest niemalejąca po $`\theta`$.

**Pierwszy certyfikat.** Niech $`\lambda(\theta)=0{,}54-0{,}18\theta`$ i $`R_\theta=\theta(1-\eta\lambda(\theta))`$. Program radius.py sprawdza

```math
 \int_0^H\frac{a_\theta(s)\,ds}{\sqrt{g(s)+D^2}}
      < R_\theta-0{,}002\,\eta\theta . \tag{5}
```

Opisujemy sprawdzenie, w tym przejście przez $`\eta`$ bliskie zeru. Po podstawieniu $`u=r_\theta^0(s)/\theta`$, $`s=(1-\sin(u\theta)/\sin\theta)/2`$, dzielimy przez $`\theta`$. Wystarcza średnia z $`(1-a_\theta)/\eta`$ większa od $`\lambda(\theta)+0{,}002`$. Dzielimy $`[0,P]`$ i $`[0,1]`$ na 256 i 512 równych części. Funkcja $`s`$ maleje po obu argumentach. Dla $`\theta`$ wynika to z monotoniczności $`v\cot v`$.

Na prostokącie oznaczamy $`r=\max u\theta,\ l=\min l_s,\ L_*=\max l_s`$. Dla $`\eta\in[j,k_*]`$ bierzemy

```math
 X=2e^{-r}\cos r+j e^{-2r},\qquad
 Y_*=\frac{2e^{-r}(\cos r-L_*k_* e^r)_++j e^{-2r}}{(1+L_* k_*e^r)^2}.
```

Wtedy $`M_0\ge\eta X,\ M\ge\eta Y_*`$. Funkcja

```math
 A(q)=(1+qX)^{-1/4}\exp[-l(1-(1+qY_*)^{-3/2})/2]
```

jest wypukła, bo jej logarytm jest wypukły. Ma $`A(0)=1`$. Zatem wymagany iloraz jest od dołu ograniczony przez $`(1-A(k_*))/k_*`$. Sumujemy po $`u`$, odejmując $`\lambda`$ z lewego końca przedziału $`\theta`$. Dla kolejnych zakresów $`[0;0{,}18]`$, $`[0{,}18;0{,}26]`$, $`[0{,}26;0{,}30]`$ dolne granice przekraczają odpowiednio $`0{,}0273`$, $`0{,}0120`$ i $`0{,}00435`$.

### 5. Pierwszy kontur przez siodło

*Strona 7 w PDF*

Faza graniczna ma postać $`\phi(\xi,w)=\log\xi-e^{w+\xi}/z`$, a jej siodłem jest $`v`$. Wybieramy $`c=0{,}62,\ p=1+c\eta x`$. Na $`|x|\le R_P`$ startujemy w $`\xi=v-p/4`$, idziemy do $`v+3p`$ po prostej $`\xi=v+q p`$, a następnie poziomo w prawo. Na odcinku

```math
 |\Im(w+\xi)|\le R_P(1+c\eta/4)<P ,
```

bo $`\lambda(P)>1/4>c/4`$. Pas ten ma dodatni zapas na każdym z rozważanych zbiorów zwartych. Oznaczamy $`x=s+\mathrm{i} y,\ p=p_0+\mathrm{i} d`$. Mamy $`p_0>0{,}70`$, $`|p|<1{,}30`$. Przy $`q\ge0`$, $`\Re(p/v)>0`$, więc $`|\xi|\ge |v|`$. Przy $`-1/4\le q\le0`$ zachodzi $`|qp/v|<1/2`$.

**Drugi certyfikat.** Sprawdzamy

```math
 -\Re\frac{d^2}{dq^2}\phi(v+qp,w)
   =\Re\left[p^2\left(\frac{e^{qp}}v+
                          \frac1{(v+qp)^2}\right)\right]>0 . \tag{6}
```

Wystarcza brzeg dysku przez zasadę minimum dla funkcji harmonicznych i symetria względem osi rzeczywistej. Przy $`u=s/R_P\in[-1,1]`$ mamy $`y=R_P\sqrt{1-u^2}`$. Niech

```math
 C=\cos y,\quad S_y=\sin y,\quad p e^{-\mathrm{i} y}=H_1-\mathrm{i} I_1,
 \qquad K=\eta e^{-s}.
```

Po podzieleniu (6) przez $`K`$ lewa strona jest równa

```math
 e^{q p_0}(A C+\eta B_1 S_y)
 +K\frac{(H_1+qK|p|^2)^2-I_1^2}
          {((1+qKH_1)^2+(qKI_1)^2)^2},
```

```math
 \begin{aligned}
 A&=(p_0^2-d^2)\cos(qd)-2p_0d\sin(qd),\\
 B_1&=cy[(p_0^2-d^2)q\,\mathrm{sinc}(qd)+2p_0\cos(qd)].
 \end{aligned}
```

Tu $`\mathrm{sinc}(x)=\sin x/x`$, a w zerze 1. Gdy $`A>0`$, po dalszym podzieleniu przez $`\eta`$ wolno użyć

```math
 C/\eta\ge P\lambda(P)\,\mathrm{sinc}(P\lambda(P)\eta)
                +s^2\,\mathrm{sinc}(R_P)/(2\eta).
```

Drugi składnik wynika z całkowania $`\sin u\ge u\,\mathrm{sinc}(R_P)`$ od $`y`$ do $`R_P`$. W jego mianowniku wolno użyć górnego końca przedziału $`\eta`$. Plik initial.py zamyka (6) na 2079 podobszarach. W siodle pochodna po $`q`$ znika, więc spadek fazy jest co najmniej kwadratowy.

### 6. Półprosta i właściwa całka theta

*Strona 8 w PDF*

Dla $`\xi=v+3p+r,\ r\ge0`$, pochodna części rzeczywistej fazy względem $`r`$ wynosi

```math
 \Re(1/\xi)-e^{3p_0+r}K\cos(y-3d).
```

Mamy $`|\xi|\ge |v|`$ i $`\Re(1/\xi)\le K[C+(3p_0+r)K]`$. Ponieważ $`3c\eta<1`$, mamy $`\cos(y-3d)\ge\max(C,3c\eta)`$ przez wklęsłość sinusa. Zachodzi $`(e^{3p_0}-1)c>p_0 e^{-s}`$. Dla $`p_0\le0{,}8`$ wystarcza $`(e^{2{,}1}-1)c>0{,}8e^P`$. Dla $`p_0\ge0{,}8`$ używamy $`(e^{2{,}4}-1)c>e^P`$ oraz $`1+c\eta s\le e^s`$ dla $`s\ge0`$. Otrzymujemy zatem ścisły spadek już przy $`r=0`$. Dla $`r>0`$ stosujemy $`e^r\ge1+r`$ i $`3p_0>1`$.

Dokładne podstawienie w $`I^mS(t+w/k)`$ ma argument jądra $`t+(w+\xi)/k`$. Po wyłączeniu stałej $`2\pi^2e^{9b/4} k^{-m}/(m-1)!`$ daje całkę z dolnym końcem 0. Dla zmiennego końca $`u`$ oznaczmy

```math
 {\cal A}[u]=\int_u^\infty \xi^{m-1}e^{-mP_b(w+\xi)/z}M_b(w+\xi)\,d\xi ,
```

```math
 E_b(q)=b(\sqrt{1+2q/b}-1),\quad P_b(q)=e^{E_b(q)},\quad Y=m/z,
```

```math
 M_b(q)=e^{9E_b(q)/4}\sum_{l\ge1}l^4
 \left(1-\frac{3}{2l^2YP_b(q)}\right)e^{-(l^2-1)YP_b(q)} .
```

Na zwartych zbiorach $`P_b(q)=e^q+O(1/b)`$ wraz z ustalonymi pochodnymi. Na poziomych półprostych o $`\Re q\ge-C_B,\ |\Im q|\le P-\varepsilon_B`$ mamy $`\Re P_b,\Re P_b'\ge c_B>0`$ dla dostatecznie dużego $`b`$. Istotnie na pionowym odcinku od osi $`|E_b'|\le1+O(1/b)`$ i $`\arg E_b'=O(1/b)`$. Na osi $`e^{E_b}/\sqrt{1+2q/b}`$ jest rosnąca w rozważanym zakresie. Stąd na całym konturze suma po $`l\ge2`$ po wyłączeniu pierwszego wykładnika jest $`O(e^{-c_B m})`$. Amplituda na ogonie rośnie co najwyżej jak $`C_B e^{C_Br}`$. Łączniki w nieskończoności zanikają, co uzasadnia deformacje w pasie i analityczność całki ze zmiennym końcem.

### 7. Dane początkowe i ruch końca całki

*Strona 9 w PDF*

Niech $`\phi_b=\log\xi-P_b(w+\xi)/z`$ oraz $`u_0=v-p/4`$. Ponieważ $`-v^2\phi_{\xi\xi}(v,w)=1+v\ne0`$, dokładne siodło $`v_b=v+O(1/b)`$ istnieje analitycznie i jednostajnie na dysku $`|x|\le R_P`$ z dodatnim zapasem. Można to uzyskać przez twierdzenie Rouchégo na małych okręgach wokół $`v`$. Zastępujemy odcinek przez $`v_b+qp`$, dokładając krótki łącznik od $`u_0`$. Osłony z §§5–6 przechodzą przez zwartość na ograniczonych częściach. Dalej $`\Re P_b'\ge c_B`$ zapewnia przynajmniej liniowy spadek. Dostajemy

```math
 {\cal A}[u_0]=
 \frac{e^{m\phi_b(v_b,w)}M_b(w+v_b)}{\sqrt m}
 \sqrt{\frac{2\pi}{-v_b^2\phi_{b,\xi\xi}(v_b,w)}}
 (1+O(m^{-1/2})). \tag{7}
```

Pierwiastek jest dodatni na osi. W lokalnym całkowaniu Gaussa czynnik $`p`$ skraca się z pierwiastkiem z $`p^2`$ przez kontynuację. Błąd po wyłączeniu wykładnika centralnego jest ograniczony całką z $`C_B(|q|+m|q|^3)e^{-c_Bm q^2}`$ oraz wykładniczo małymi ogonami. Wynika to z rozwinięcia fazy do drugiego stopnia oraz analitycznej, ograniczonej amplitudy z pochodną w otoczeniu siodła. Pozostały czynnik w (7) po wyłączeniu wykładnika i $`m^{-1/2}`$ jest oddzielony od zera. Przez wzór Cauchy’ego i $`-\partial_w\phi(v,w)=1/v`$ otrzymujemy na nieco mniejszym dysku, obejmującym $`R_P`$,

```math
 -m^{-1}{\cal P}\log{\cal A}[u_0]= W(0,x)+O(1/\log m).
```

**Ruch do lewego końca.** Przy $`\rho=\cos\theta,\ \beta=\rho/\eta`$ wybieramy

```math
 u=v-\beta p,\qquad
 \theta_0=\arccos(\eta/4),\qquad 0<\theta\le\theta_0 .
```

Kąt maleje od $`\theta_0`$. Koniec zaczyna się dokładnie w $`u_0`$. Na $`|x|\le R_\theta`$ mamy

```math
 |\Im(w+u)|\le(1+c\rho)R_\theta<P
```

przez $`\rho\le P-\theta`$ i $`cP<1`$. Pozostaje najważniejsza nierówność

```math
 {\cal L}:=\log|1-\rho p e^{-x}|
      +\eta\Re[e^{-x}(1-e^{-\beta p})]<\log\sin\theta. \tag{8}
```

Porównujemy tu spadek fazy z kosztem rekurencji z §10.

### 8. Usunięcie odejmowania bliskich liczb w (8)

*Strona 10 w PDF*

Wystarcza brzeg dysku, bo $`\exp({\cal L})`$ jest modułem funkcji holomorficznej

```math
 (1-\rho p e^{-x})\exp[\eta e^{-x}(1-e^{-\beta p})].
```

Przyjmujemy

```math
 a=1-\eta\lambda(\theta),\quad R=a\theta,\quad s=R u_*,\quad
 y=R\sqrt{1-u_*^2},\qquad -1\le u_*\le1.
```

Piszemy $`p_0=1+c\eta s,\ d=c\eta y,\ C=\cos y`$. Ponadto

```math
 E=e^{-\beta p_0},\quad
 D_0=cy\sin(y(1+c\rho/2))\,\mathrm{sinc}(c\rho y/2),
```

```math
 T=C-E\cos(y(1+c\rho))=(1-E)C+E\rho D_0 .
```

Mamy $`T\ge0`$. Niech $`\psi(u)=(1-e^{-u})/u`$, $`\psi(0)=1`$ oraz $`J=\psi(2\eta e^{-s}T)`$. Wykładnik w (8) bez logarytmu jest równy $`\eta e^{-s}T`$. Po podniesieniu nierówności modułów do kwadratu obliczamy

```math
 {\cal F}=\frac{\sin^2\theta\,e^{-2\eta e^{-s}T}
               -|1-\rho p e^{-x}|^2}{2\rho e^{-s}\eta\theta^2}.
```

Chcemy wykazać $`{\cal F}>0`$. Wprowadzamy $`A_*=(C-\rho\cosh s)/(\eta\theta^2)`$. Dokładnie

```math
 \begin{aligned}
 {\cal F}={}& A_*p_0(1-\sin^2\theta\,J\psi(\beta p_0))\\
 &+ca^2[\rho u_*^2\,\mathrm{sinhc}(s)+(1-u_*^2)\,\mathrm{sinc}(y)]\\
 &-\rho c^2\eta a^2 e^{-s}/2\\
 &-\mathrm{sinc}^2(\theta)J[(1-E)\cosh s+E D_0].
 \end{aligned} \tag{9}
```

Tu $`\mathrm{sinhc}(s)=\sinh(s)/s`$ z wartością 1 w zerze. Aby sprawdzić tożsamość, po rozwinięciu kwadratu w liczniku najpierw łączymy

```math
 p_0 C+d\sin y-\rho\cosh s-c\eta\rho s e^{-s}
 =p_0(C-\rho\cosh s)+c\eta(\rho s\sinh s+y\sin y).
```

Następnie w $`T`$ podstawiamy $`C=\rho\cosh s+\eta\theta^2 A_*`$ i korzystamy z $`1-E=\beta p_0\psi(\beta p_0)`$. Dzięki (9) nie trzeba rozstrzygać znaku przez odejmowanie dwóch liczb bliskich 1. Współczynnik $`A_*`$ jest nieujemny.

### 9. Trzeci certyfikat, obejmujący całą drogę

*Strona 11 w PDF*

Dla $`0\le |s|\le R\le P`$ mamy

```math
 \cos\sqrt{R^2-s^2}\ge\cos R+(\cosh s-1)\,\mathrm{sinc}(R).
```

Istotnie rozwijamy lewą stronę w $`s^2`$. Dla $`n\ge1`$ współczynnik $`s^{2n}`$, pomnożony przez $`(2n)!`$, jest średnią $`\cos(Rv)`$ na $`[0,1]`$ z wagą $`(1-v^2)^{n-1}`$. Widać to przez rozwinięcie cosinusa i całkowanie jednomianów. Iloraz całek z $`v^{2j}`$ i z 1 przy tej wadze jest iloczynem $`\prod_{i=0}^{j-1}(2i+1)/(2n+2i+1)`$. Ponieważ waga i funkcja są nierosnące, średnia jest co najmniej średnią nieważoną. Ta ostatnia wynosi $`\mathrm{sinc}(R)`$.

Ponadto $`\mathrm{sinc}(R)-\cos R=R^{-1}\int_0^R t\sin t\,dt\ge R^2\,\mathrm{sinc}(R)/3`$. Używając też $`\cosh s-1\ge s^2/2`$, dostajemy

```math
 \begin{aligned}
 A_*\ \ge\ &\frac{\lambda(\theta)(1+a)}2
       \mathrm{sinc}\left(\frac{(1+a)\theta}2\right)
       \mathrm{sinc}\left(\frac{(1-a)\theta}2\right)\cosh s\\
 &+\frac{a^2 u_*^2 R^2\,\mathrm{sinc}(R)}{6\eta}.
 \end{aligned} \tag{10}
```

Pierwsza linia jest dokładnie $`(\cos R-\cos\theta)\cosh s/(\eta\theta^2)`$. W drugiej wolno zastąpić $`\eta`$ w mianowniku przez górny koniec aktualnego przedziału. W (9) stosujemy też $`\mathrm{sinhc}(s)\ge1+s^2/6`$.

Program phase.py sprawdza dolną granicę $`{\cal F}>10^{-4}`$. Dla $`1/4\le\beta\le2`$ dzieli prostopadłościan zmiennych $`(\eta,\beta,u_*)`$ i wylicza $`\theta=\arccos(\eta\beta)`$. Dla $`\beta\ge2`$ dzieli $`(\eta,\theta/P,u_*)`$ i przecina osłonę $`\rho/\eta`$ z $`[2,\infty)`$. Na brzegu $`\eta=0`$ górna osłona $`\beta`$ może być nieskończona, wtedy dolna osłona $`E`$ wynosi 0. Używa malejącej $`\psi`$, dolnej granicy $`T`$ z dwóch nieujemnych składników i maksimum wyrażenia afinicznego w $`E`$ na obu końcach. Drzewa podziału mają 82 007 i 14 788 liści, wliczając części odrzucone jako leżące poza drugą dziedziną. Wynik dotyczy całych przedziałów.

### 10. Koszt zmian danych i dokładna rekurencja

*Strona 12 w PDF*

Na razie zatrzymajmy się przy małym stałym kącie $`\theta_*>0`$ zależnym od $`B`$. Na $`|x|\le R_{\theta_*}`$ mamy $`|w|+|u|\le C_B\theta_*`$. Zmniejszając koniec od $`u`$ do 0 po $`\gamma u,\ 1\ge\gamma\ge0`$, zachowujemy pas oraz (8), bo dla $`u\ne0`$

```math
 \frac{d}{d\gamma}\Re\phi(\gamma u,w)
       =1/\gamma-\Re(u e^{w+\gamma u}/z)>0 .
```

Dla $`u=0`$ nie ma ruchu. Na zwartym zakresie kątów od $`\theta_*`$ do $`\theta_0`$ nierówność (8) ma jednostajny dodatni zapas w wykładniku. Wynika to również z (9) i zasady maksimum.

Dla $`D,g`$ z §3 niech

```math
 f_\theta(h)=2\int_0^h\left[
 \operatorname{arsinh}\frac D{\sqrt{g(s)}}-
 \frac D{\sqrt{g(s)+D^2}}\right]ds .
```

Dla $`D=0`$ jest to 0. Funkcja jest niemalejąca i wklęsła, gdyż $`g`$ rośnie, a $`\operatorname{arsinh} v-v/\sqrt{1+v^2}`$ jest rosnąca dla $`v\ge0`$. Mamy

```math
 f_\theta(H)=\tfrac12\log(1+4D^2)=-\log\sin\theta.
```

Pochodna całki po $`D>0`$ wynosi $`2D^2\int_0^H(g+D^2)^{-3/2}ds=D/(1/4+D^2)`$. Stała wynika z ciągłości w zerze przez całkowalną majorantę logarytmiczną.

**Dyskretne rzędy.** Dopuszczamy stałe $`\tau\ge1`$ dostatecznie bliskie 1. Kładziemy $`N=\tau m,\ h_i=i/N`$ oraz

```math
 (T_N q)_p=\sum_{1\le i<p}\frac{p-i}{Np}q_i,\qquad
 Z_1=-{\cal P}\log{\cal A}/m,\quad
 Z_p=Z_1-\tau{\cal P} T_N[\log(w_x^{-2}Z_i)]_p . \tag{11}
```

Ponieważ $`\tau T_N=T_m`$, jest to dokładna rekurencja dla $`i\le\lfloor NH\rfloor`$. Dla całki właściwej

```math
 B_i=\frac{F_{i+1}F_{i-1}}{F_i^2}=im k^2 w_x^{-2} Z_i .
```

Rzeczywiście kondensacja skrajnych wierszy i kolumn daje $`B_i=-(\log F_i)''`$, gdzie pochodne są fizyczne. Wstawiamy $`F_p=F_1^p\prod_{i<p}B_i^{p-i}`$. Związek stosujemy indukcyjnie po wykazaniu dodatniości wcześniejszych dzielników.

### 11. Wybór promieni i stabilność na pierwszych rzędach

*Strona 13 w PDF*

Gdy $`h_i=i/N`$, rozwiązaniem odniesienia jest $`W_i=W(\tau h_i,x)`$. Podstawienie $`s=\tau u`$ w (3) daje dokładnie czynnik $`\tau`$ w odpowiedniej całce. Wybieramy małe $`\varepsilon,\sigma>0`$ i promienie

```math
 r_\theta(h)=\varepsilon+\int_h^H
      \frac{a_\theta(s)+\sigma}{\sqrt{g(s)+D^2}}\,ds,\qquad
 \ell_\theta(s)=\frac{2(a_\theta(s)+\sigma)}{\sqrt{1-s}} .
```

Są niemalejące po $`\theta`$. Wybieramy najpierw $`\sigma`$, potem $`\varepsilon`$, wreszcie $`\tau-1>0`$ tak małe, by na całym zakresie $`\theta_*\le\theta\le P`$ z jednostajnym zapasem zachodziły

```math
 r_\theta(0)<R_\theta,\qquad
 \frac{4\tau}{\ell_\theta(h)^2}\sup_{|x|\le r_\theta(h)}
                         |1/W(\tau h,x)|<1 . \tag{12}
```

Jest to możliwe przez (4)–(5). Na zbiorze zwartym $`a_\theta(h)<1`$ z zapasem. Dla małego $`\sigma`$ przy $`\varepsilon=0`$ mamy $`r_\theta\le r_\theta^0`$, a czynnik w drugiej nierówności przy $`\tau=1`$ jest co najwyżej $`a_\theta^2/(a_\theta+\sigma)^2`$. Stąd obie nierówności przez ciągłość. Mamy także wspólny zapas analityczności i niezerowości modelu.

**Pierwsze rozwiązanie.** Bierzemy $`\theta=P`$ i dane (7). Po odjęciu (3) od (11) błąd $`e_p=Z_p-W_p`$ ma postać

```math
 e_p=d_p-\tau{\cal P}T_N[\log(1+e_i/W_i)]_p ,
 \qquad d_p=O(1/\log m). \tag{13}
```

Oszacowanie $`d_p`$ działa na nieco większych dyskach. Oprócz (7) używamy błędu $`O(1/N)`$ sumy Riemanna. Czynnik $`1-s/h_p`$ ma wahanie 1, a funkcja mnożona wraz z pochodną po $`s`$ jest jednostajnie ograniczona na odpowiednich dyskach po zastosowaniu $`{\cal P}`$.

Dla małych $`h`$ stosujemy pomocnicze promienie $`R'-K\sqrt h`$, gdzie $`r_P(0)<R'<R_P`$. Dla dużego stałego $`K`$ wybieramy $`h_0>0`$ tak małe, że na $`0\le h\le h_0`$ te dyski są o stałą większe niż $`r_P(0)`$ i leżą z zapasem w dziedzinie danych i modelu. Jest to możliwe przez §2 w $`h=0`$, gdzie $`W(0,x)=1+1/v`$ nie znika.

### 12. Kontrola rozwiązania w normie kwadratowej

*Strona 14 w PDF*

Na pierwszym odcinku używamy normy $`\sum_n\max_i (R'-K\sqrt{h_i})^n|[x^n]e_i|`$. Mnożniki analityczne mają ograniczoną normę dzięki zapasowi dysku. Dla $`s=p-i`$ różnica promieni wynosi co najmniej $`K s/(2N\sqrt{h_p})`$. Wszystkie promienie leżą w stałym dodatnim przedziale. Iloraz ich potęg stopnia $`n`$ jest co najwyżej $`\exp[-c n K s/(N\sqrt{h_p})]`$. Sumując po $`s`$ z wagą $`s/(N^2h_p)`$ i używając $`\sum_{s\ge1}s e^{-as}\le a^{-2}`$, dostajemy po uwzględnieniu obu pochodnych osłonę $`C/K^2`$ dla $`{\cal P}T_N`$. Składnik stopnia 0 znika. Stałą $`C`$ można ustalić przed wyborem $`K`$, bo wystarczają promienie między $`r_P(0)`$ i $`R'`$. Wybieramy $`K`$ wystarczająco duże. Szereg logarytmu i indukcja na prefiksach w (13) dają $`e_i=O(1/\log m)`$ w tej normie.

**Pozostałe rzędy.** Dla $`h_i>h_0`$ oznaczmy $`r_i=r_P(h_i)`$ i stosujmy normę

```math
 \|u\|^2=\frac1N\sum_i e^{-2M\sqrt{h_i}}
   \sum_{n\ge0}(1+\omega n)^4 r_i^{2n}|[x^n]u_i|^2 . \tag{N}
```

Tu $`M`$ jest dużą stałą i $`\omega>0`$ małą stałą. Dla ustalonego $`i`$ piszemy $`S_i(u)`$ na pierwiastek z wewnętrznej sumy i $`L_i(u)=\sum_n r_i^n|[x^n]u_i|`$. Dla mnożnika $`a_i=1/W_i`$ jego norma operatorowa na $`S_i`$ jest co najwyżej $`\sup_{|x|\le r_i}|a_i|+C\omega`$. Rzeczywiście bez wagi stopni wynika to z całki kwadratu modułu po okręgu. Przeniesienie wagi $`(1+\omega n)^2`$ przez mnożenie dla przesunięcia o $`j`$ kosztuje w różnicy najwyżej $`2\omega j+\omega^2 j^2`$ razy moduł unormowanego współczynnika. Suma jest $`O(\omega)`$ przez zapas analityczności.

Nieliniowa reszta logarytmu dla $`b_i=e_i/W_i`$ ma normę $`S_i`$ co najwyżej $`C L_i(b) S_i(b)`$ dla $`L_i(b)<1/2`$. W splocie $`l`$ czynników używamy $`(1+\omega\sum n_j)^2\le l\sum_j(1+\omega n_j)^2`$. Otrzymujemy dla potęgi osłonę $`l^2 L_i(b)^{l-1}S_i(b)`$. Wystarcza więc małość $`L_i(b)`$ na wcześniejszych indeksach. Paragrafy 13–14 uzasadniają tę własność bez straty potęgi $`m`$.

### 13. Operator na bloku i domknięcie pierwszego kroku

*Strona 15 w PDF*

Podajemy rachunek także dla późniejszych korekt. Wtedy w (N) bierzemy $`r_i=r_\theta(h_i)`$, mnożymy wagę pod sumą po $`i`$ dodatkowo przez $`e^{-2Nf_\theta(h_i)}`$ i możemy wziąć $`\omega=0`$. Przy $`\theta=P`$ jest $`f_P=0`$. Na bloku o końcach $`h_-,h_+`$, z promieniami między $`r_{\min},r_{\max}`$, niech $`\ell=\inf\ell_\theta`$ na bloku, $`D_*=D/\sqrt{1-h_+}`$. Dla $`s=p-i\ge1`$

```math
 r_i-r_p\ge\frac{\ell s}{2N\sqrt{h_++D_*^2}},\qquad
 N(f_\theta(h_p)-f_\theta(h_i))\ge s f_\theta'(h_+) .
```

Użyliśmy monotoniczności $`h+D^2/(1-h)`$ i wklęsłości $`f_\theta`$. Styczna do $`2\operatorname{arsinh}(v/\sqrt{h_+})`$ w $`v=D_*`$, oceniona w $`\ell y/4`$, daje

```math
 \sum_{s\ge1}s\exp[-s(f_\theta'(h_+)+\ell y/(2\sqrt{h_++D_*^2}))]
       \le 4h_+/(\ell^2 y^2)
```

przez $`\sum s e^{-su}=1/(4\sinh^2(u/2))`$. Kładąc $`y=n/(N r_{\max})`$ i stosując $`\log(r_i/r_p)\ge(r_i-r_p)/r_{\max}`$, otrzymujemy dla drugiej pochodnej i stopnia wejściowego $`n\ge2`$ osłonę sum zarówno wierszy, jak i kolumn

```math
 \frac4{\ell^2}\frac{h_+}{h_-}\frac{r_{\max}^2}{r_{\min}^2}.
```

Wagi stopni mogą tylko zmniejszyć osłonę. Ta sama granica obowiązuje dla normy kwadratowej przez nierówność Schura, a różne stopnie wyjściowe są ortogonalne. Dla pierwszej pochodnej przy dużym $`n`$ dochodzi czynnik $`O(1/n)`$, zaś przy małym $`n`$ z wagi $`M`$ otrzymujemy $`4nh_+/(M^2h_- r_{\min})`$. Mnożnik $`w_{xx}/w_x`$ ma ograniczoną normę. Stosujemy najpierw duży próg stopni, potem duże $`M`$.

Dla pierwszego rozwiązania $`h\ge h_0`$, więc wystarcza skończony podział na małe bloki. Z (12), ciągłości, wyboru małego $`\omega`$ i §12 uzyskujemy współczynnik mniejszy od 1 dla części (13) z tego samego bloku. Operator ze wszystkich wcześniejszych bloków z $`h_i>h_0`$ ma normę ograniczoną przez ten sam rachunek z kresami z całego przedziału. Wkład z $`h_i\le h_0`$ jest $`O(1/\log m)`$ przez zapas promienia z §11.

### 14. Od normy po indeksach do właściwych znaków

*Strona 16 w PDF*

Aby wyjaśnić użycie indukcji, niech $`E_J`$ będzie normą z (N) na prefiksie bloku, zaś $`E_{<J}`$ na poprzednich blokach po $`h_0`$. Z §13 mamy przy pewnym $`q<1`$

```math
 E_J\le C/\log m+C E_{<J}+q E_J .
```

Wyraz z tego samego bloku używa tylko wierszy poprzedzających ostatni wiersz prefiksu. Stałe są niezależne od długości prefiksu. Ponieważ bloków jest skończenie wiele, otrzymujemy osłonę $`O(1/\log m)`$, o ile wcześniejsze $`L_i(b)`$ są małe. Aby to odtworzyć, dla $`h_i>h_0`$ i ustalonego stopnia $`n\ge1`$ oznaczmy $`u_{i,n}=r_i^n[x^n]u_i`$. Przy przejściu od wszystkich wcześniejszych wierszy do jednego wiersza $`p`$ składnik z dwiema pochodnymi jest ograniczony przez stałą razy

```math
 n^2\sum_{s\ge1}\frac{s}{N^2}e^{-cns/N}|u_{p-s,n}|
 \le C\sqrt n\left(\frac1N\sum_{i<p}|u_{i,n}|^2\right)^{1/2}.
```

Nieobecne indeksy są zerowe. Korzystamy z $`r_i-r_p\ge c(p-i)/N`$ i $`\sum s^2 e^{-as}\le C/a^3`$. Ta sama osłona wystarcza dla pierwszej pochodnej. Sumowanie po $`n`$ daje osłonę $`C_\omega\|u\|`$ w $`L_p`$, bo $`\sum n/(1+\omega n)^4<\infty`$, a stałą wagę $`M`$ można zdjąć. Stosujemy to do wcześniejszych logarytmów z (13). Mamy zatem $`L_p(b)=O(1/\log m)`$. Indukcja jest dozwolona, bo nowy wiersz nie występuje w swojej prawej stronie. To kończy dowód osłony pierwszego rozwiązania na całych dyskach.

**Korekty.** Z (8) na zwartym zakresie mamy $`{\cal L}\le-f_\theta(H)-\gamma`$ z pewnym $`\gamma>0`$. Zmniejszamy w razie potrzeby $`\tau-1>0`$ tak, by $`(\tau-1)f_\theta(H)<\gamma/8`$. Dzielimy drogę na skończenie wiele części, z wahaniem $`f_\theta(H)`$ poniżej $`\gamma/8`$, i używamy dysku z mniejszego kąta. Dyski $`R_\theta`$ są rosnące w $`\theta`$. Ostatni ruch wykonujemy przy $`\theta_*`$. Różniczka całki po końcu ma czynnik $`-u^{m-1}e^{-mP_b(w+u)/z}M_b(w+u)\,du`$. Z (7)–(8), stosując $`m-1`$ kopii różnicy faz także przy $`u=0`$, uzyskujemy względną zmianę względem (7) co najwyżej $`\exp[-Nf_\theta(H)-m\gamma/2]`$ dla dużych $`m`$. Błąd fazy to $`O(1/b)`$. Wszystkie pozostałe czynniki kosztują najwyżej potęgę $`m`$. Na kolejnych mniejszych dyskach wcześniejsze zmiany są nadal wykładniczo małe. Przez wzór Cauchy’ego i zapas w (12) osłona z $`\gamma/3`$ działa dla zmiany $`Z_1`$ na dysku $`r_\theta(0)`$.

### 15. Zakończenie dowodu dla przedziału zwartego

*Strona 17 w PDF*

Dla zmian danych działamy w normie z §13 z $`\omega=0`$, na wszystkich indeksach. Stare $`Z_i`$ różnią się od $`W_i`$ w supremum o $`O(1/\log m)`$. W logarytmie zmiany $`u_i`$ występuje więc mnożnik $`1/Z_i^{\rm stary}`$ z kosztem z (12) powiększonym o $`O(1/\log m)`$. Gdy poprzednie zmiany są małe w supremum, osłona $`|\log(1+b)|\le(1+C|b|)|b|`$ i całka po okręgu zachowują ścisłą kontrakcję na bloku.

Dzielimy indeksy geometrycznie według $`h_i,r_i`$, tak by ilorazy kresów obu wielkości na bloku były dowolnie bliskie 1. Dla kontroli wahań mnożnika i $`\ell_\theta`$ przecinamy ten podział z ustalonym dostatecznie drobnym podziałem po $`h`$. Z (12) i rachunku §13 zachowujemy współczynnik poniżej 1. Mamy $`O(\log m)`$ bloków, bo $`h_i\ge1/N`$ i $`r_i\ge\varepsilon`$. Dla wejścia ze wcześniejszych bloków wystarcza koszt $`m^C`$. Rzeczywiście $`r_i-r_p\ge c/N`$ dla $`i<p`$. Przez Cauchy’ego i Schwarza dwie pochodne z normy kwadratowej na dysku $`r_i`$ do supremum na $`r_p`$ kosztują $`m^C`$. Iloraz wag dla $`p>i`$ jest najwyżej 1, a normalizacja po indeksach kosztuje najwyżej $`\sqrt N`$ na jeden wiersz.

Na każdym prefiksie bloku normę przyrostu szacujemy przez stałą razy sumę normy danych i $`m^C`$ razy normy wcześniejszych bloków. Stosujemy tu kontrakcję tylko do wkładu z tego samego bloku. Iteracja po blokach i zdjęcie wag dają łączny czynnik

```math
 \exp[O(\log^2 m)+Nf_\theta(H)+M].
```

Przy obliczaniu następnego wiersza przejście do supremum kosztuje jeszcze $`m^C`$. Otrzymujemy zatem ograniczenie zmiany przez $`\exp(-m\gamma/4)`$ na każdym prefiksie. Odtwarza ono warunek małości, również po kolejnych zmianach. To uzasadnia zastosowanie normy kwadratowej dla zmian wykładniczych, podczas gdy dla błędu zaledwie $`O(1/\log m)`$ potrzebny był §14.

Po ostatnim ruchu na osi rzeczywistej otrzymujemy wyjściową całkę. Tożsamość w otoczeniu zera gwarantuje zgodność pochodnych. Mamy $`Z_i(0)=W(\tau h_i,0)+o(1)>0`$ jednostajnie, bo dodatni model ma dodatnie minimum na zbiorze zwartym. Z $`F_1>0`$ i (11) dostajemy (1) z $`\delta_B=(\tau-1)/2`$. W szczególności dowód stosuje się do dowolnego ustalonego skończonego $`B`$.

## II. Ogon

### 1. Małe z i zmiana skali przy nieskończoności

*Strona 18 w PDF*

**Twierdzenie dla ogona.** Istnieje $`m_1`$ takie, że

```math
 0<z\le96,\quad m\ge m_1
 \quad\Longrightarrow\quad F_j(m;t)>0
 \quad (1\le j\le1+\lfloor0{,}5001m\rfloor).
 \tag{1}
```

Zaczynamy od wszystkich $`0<z\le z_*`$ z dostatecznie małym stałym $`z_*>0`$. Używamy $`b=4\sqrt t`$, $`Y=\pi e^b=m/z`$, $`k=8/b`$ i funkcji z I §6. Przy $`m\to\infty`$ mamy jednostajnie $`b\to\infty`$. Zmiana $`\xi=zu`$ w $`{\cal A}[0]`$ daje

```math
 {\cal A}[0]=z^m e^{-YP_b(w)}
 \int_0^\infty e^{m\psi_b(u,w)}M_b(w+zu)\,\frac{du}{u},
```

```math
 \psi_b=\log u-\frac{P_b(w+zu)-P_b(w)}{z}
       =\log u-u\int_0^1 P_b'(w+szu)\,ds .
```

Druga postać usuwa osobliwość w $`z=0`$. Dla $`w,z,1/b`$ bliskich zeru na zwartym otoczeniu $`u=1`$ mamy małą perturbację fazy $`\log u-u`$ wraz z pochodnymi. Istnieje więc proste siodło $`u_b(w)`$ bliskie 1, holomorficzne na stałym dysku $`|w|\le 2R`$, przy odpowiednio małym $`R>0`$.

**Jednostajność.** Dla $`u>0`$ zachodzi $`\Re\psi_b\le\log u-cu`$ przez dolną granicę $`\Re P_b'`$ z I §6. Amplituda jest ograniczona przez $`C e^{Czu}`$, co przy dużym $`m`$ pozwala odciąć ogon z jednostajną stratą wykładniczą względem siodła. Przy zerze całkujemy ograniczenie z $`u^{m-1}`$. Na pozostałym zwartym odcinku poza ustalonym otoczeniem 1 ścisła luka dla $`\log u-u`$ pozostaje dodatnia po zmniejszeniu $`R,z_*`$ i zwiększeniu progu na $`m`$.

W małym otoczeniu 1 przesuwamy poziomy odcinek przez $`u_b`$, zostawiając krótkie łączniki w obszarze ścisłej luki. Zachowujemy pas I §6 oraz $`\Re(-\psi_{b,uu})>1/2`$ dostatecznie blisko siodła. Na tym odcinku $`M_b`$ z pochodnymi jest ograniczona, a w siodle oddzielona od zera. Wystarcza teraz to samo oszacowanie reszty Gaussa co w I §7.

### 2. Jedna stała dla całego końca półosi

*Strona 19 w PDF*

Po wyłączeniu $`e^{m\psi_b(u_b,w)}/\sqrt m`$ z całki w §1 pozostaje

```math
 \frac{M_b(w+zu_b)}{u_b}\sqrt{\frac{2\pi}{-\psi_{b,uu}(u_b,w)}}
     +O(m^{-1/2}).
```

Czynnik ten i jego odwrotność są holomorficzne i ograniczone jednostajnie na dysku. Szacując drugie pochodne przez wzór Cauchy’ego na $`|w|\le R`$, dostajemy

```math
 g_1=-Y^{-1}\partial_w^2\log{\cal A}[0]
       =P_b''(w)+O(m/Y+1/Y)
       =e^w+O(z+1/b+1/Y).
```

Tworzymy rekurencję ze wprowadzenia w skali $`g_i=B_i/(ik^2Y)`$. Dla $`h_i=i/m`$ i $`H=0{,}51`$ mamy

```math
 g_p=g_1-z\partial_w^2(T_m[\log g_i])_p,\qquad p\le\lfloor Hm\rfloor .
```

Wystarcza tu funkcja odniesienia $`e^w`$, bo jej logarytm ma zerową drugą pochodną. Bierzemy $`r_i=3R/4-K\sqrt{h_i}`$, gdzie $`K=R/(4\sqrt H)`$. Wszystkie promienie leżą w $`[R/2,3R/4]`$.

Dla rodzin szeregów stosujemy normę $`\sum_n\max_i r_i^n|[w^n]u_i|`$. Jest podmultiplikatywna przez splot. Z pierwszego akapitu I §12 wynika stałe ograniczenie $`C_R`$ operatora $`\partial_w^2 T_m`$ na dowolnym prefiksie rzędów. Rzeczywiście $`r_i-r_p\ge K(p-i)/(2m\sqrt{h_p})`$ i sumujemy geometrycznie po $`p-i`$.

Dla $`e_i=g_i-e^w`$ nieliniowość to $`\log(1+e^{-w}e_i)`$. Dopóki norma $`e`$ na poprzednim prefiksie nie przekracza $`\delta=e^{-R}/4`$, jej koszt jest najwyżej $`2e^R\|e\|`$. Wybieramy $`z_*`$ tak, by $`2z_* C_R e^R<1/2`$ i by norma stałej rodziny $`g_1-e^w`$ była mniejsza niż $`\delta/2`$ dla dużych $`m`$. Ostatni krok wynika z osłony na $`R`$ i szeregu geometrycznego na $`3R/4`$. Indukcja daje $`\|e\|<\delta`$. Zatem $`g_i(0)>0`$ i (1) zachodzi w całym tym zakresie.

### 3. Cztery pozostałe przedziały i wspólny model

*Strona 20 w PDF*

Ograniczamy $`z`$ do $`[z_*,96]`$. Litery A, B, C, D w tej części oznaczają cztery wiersze tabeli. Niech $`Ve^V=z`$, $`V>0`$. Na dysku $`|x|\le R`$ używamy zmiennych

```math
 P'=\tfrac12P^2(1-P^2),\quad v'=Pv,\quad J'=P.
```

```math
 (P,v,J)(0)=(p_0,V,0),\quad p_0^2=V/(1+V),\quad p_0>0.
```

Piszemy $`w=V-v-J`$. Z równań wynika $`v=Ve^J`$, $`P^2=v/(1+v)`$, $`ve^v=ze^{-w}`$ i $`w_x^2=v(1+v)=1/G(0,w)`$. Są to tożsamości lokalne, które przedłużamy analitycznie. W szczególności model I §2 spełnia $`W=G/G(0,w)`$, $`W(0,x)=1`$. Dla $`H,R,\ell`$ stosujemy poniższe wartości. Ostatnia kolumna wskazuje katalog kodu w checks/earlier.

```math
\begin{array}{c|c|c|c|c|c}
 & z & H & R & \ell(h) & \text{kod}\\ \hline
 {\rm A}&[z_*,1]&0{,}51&1{,}48&2{,}06&50\\
 {\rm B}&[1,4]&0{,}51&1{,}51&2{,}11&51\\
 {\rm C}&[4,32]&0{,}51&1{,}61&2{,}25&52\\
 {\rm D}&[32,96]&0{,}5001&1{,}521&2{,}025+0{,}95h-0{,}72h^2&61
\end{array}
```

Dla $`0<\sigma\le1`$ wprowadzamy

```math
 c=\tfrac12\sqrt H(\sigma^{-1}-\sigma),\qquad
 r_c(h)=\varepsilon+\int_h^H\frac{\ell(s)}{2\sqrt{s+c^2}}\,ds,
```

```math
 f_c(h)=2h\operatorname{arsinh}(c/\sqrt h)-2c(\sqrt{h+c^2}-c),
 \qquad f_c(0)=0 .
```

Bierzemy $`\varepsilon=0{,}0001`$ w A, B oraz $`0{,}001`$ w C, D. Gdy $`\sigma`$ maleje, dyski są coraz mniejsze. Przy $`\sigma=1`$ otrzymujemy $`c=0,\ f_0=0`$. Bezpośrednio

```math
 f_c(H)=\mathcal C(\sigma)=H(\sigma^2-1-2\log\sigma).
```

W A wystarcza $`\sigma=1`$. W dalszych wierszach koszt $`\mathcal C`$ zestawimy ze spadkiem fazy podczas zmiany początku całki.

### 4. Warunki użycia argumentu stabilności

*Strona 21 w PDF*

Granice dla dysków początkowych są następujące

```math
 r_c(0)\le r^*(\sigma)=
 \begin{cases}
 R\sigma &\text{w A i B},\\
 0{,}004+1{,}606\sigma &\text{w C},\\
 0{,}001+\sigma(1{,}558-0{,}034\sigma^2-0{,}004\sigma^4)&\text{w D}.
 \end{cases}
```

Dla stałej $`\ell`$ mamy $`r_c(0)=\varepsilon+\ell\sqrt H\,\sigma`$ i w B używamy $`\sigma\ge0{,}35`$. W D podstawienie $`\sqrt{s+c^2}=c+\sqrt H\,\sigma y`$ daje

```math
 r_c(0)-\varepsilon=\sqrt H\,\sigma\int_0^1
 \ell\big(H[(1-\sigma^2)y+\sigma^2y^2]\big)\,dy .
```

Całkując wielomian, otrzymujemy podaną granicę. W każdym przypadku $`r^*\le R`$ i

```math
 r_c(h)\le r_0(h)\le R-\int_0^h\frac{\ell(s)}{2\sqrt s}\,ds=:\widehat r(h).
```

**Warunek modelu.** W §§8–10 weryfikujemy z zapasem analityczność na tych dyskach, $`w_x\ne0`$, $`W\ne0`$ oraz

```math
 \frac{4}{\ell(h)^2}\sup_{|x|\le\widehat r(h)}
                    |1/W(h,x)|<1 . \tag{2}
```

Na osi $`W(h,0)>0`$ przez ciągłość. Stosujemy I §§11–15 z $`\tau=1,\ N=m`$, z $`H`$ z tabeli i $`r_c,f_c`$ zamiast $`r_\theta,f_\theta`$. Wyjaśniamy dokładnie zmianę. Dla $`h>0`$

```math
 f_c'(h)=2[\operatorname{arsinh}(c/\sqrt h)-c/\sqrt{h+c^2}]
```

jest nieujemna i nierosnąca. W I §13 bierzemy $`D_*=c`$. Dolna granica różnicy promieni wynika wprost z całki w §3, a nierówność dla stycznej jest identyczna. Współczynnik kontrakcji zapewnia (2). Dla pierwszego rozwiązania wystarcza zapas ponad $`r_0(0)`$ i $`W(0,x)=1`$. W późniejszych korektach $`\sigma`$ przebiega skończony zbiór wyborów dla każdej komórki parametrów. Możemy brać wspólne stałe, bo zbiór komórek jest skończony.

### 5. Pierwszy kontur w każdym z czterech przedziałów

*Strona 22 w PDF*

Dla fazy $`\phi=\log\xi-e^{w+\xi}/z`$ i całki $`{\cal A}[u]`$ z I §§5–6 zaczynamy w $`u=a_0 v`$. Idziemy po $`\xi=\lambda v`$ do $`\lambda_*=1+\rho/|v|`$, dalej poziomo w prawo. W poniższej tabeli $`\theta=|\arg v|=|\Im J|`$. Nierówności z §§8–9 obowiązują na $`|x|\le R`$ i mają zapas.

```math
\begin{array}{c|c|c|c|c|c}
 &a_0&\rho& |v| & \Re v & \text{warunek dodatkowy}\\ \hline
 {\rm A}&0&0&\text{ograniczony}&>0&\Re(v^{-2}+v^{-1})>0\\
 {\rm B}&0{,}8&1&<4{,}3&>0&\theta<1{,}18\\
 {\rm C}&0{,}98&0{,}42&<11{,}2&>0{,}34&\theta<1{,}43\\
 {\rm D}&0{,}98&0{,}42&<15&>0{,}34&\theta<1{,}40
\end{array}
```

Wszędzie $`|\Im(w+a_0v)|<1{,}569`$. W A stąd także $`\Re v>0`$. Przy pierwszym kontakcie z osią urojoną mielibyśmy $`|\Im w|=|\arg v+\Im v|\ge\pi/2`$, bo $`v\ne0`$ i argument wychodzi z zera. Drugi koniec odcinka ma $`|\Im(w+\lambda_*v)|=\theta-\rho\sin\theta<\pi/2`$. Przez afiniczność pozostajemy w pasie.

Przed siodłem pochodna części rzeczywistej fazy po $`\lambda`$ wynosi $`1/\lambda-\Re e^{v(\lambda-1)}>0`$. W A na wyjściu dla $`s>0`$

```math
 \Re\left(\frac{e^s}v-\frac1{v+s}\right)
 =(e^s-1)\Re(1/v)+\int_0^s\Re(v+y)^{-2}dy>0.
```

Rzeczywiście $`\Re(v+y)^{-2}\ge\min(0,\Re v^{-2})`$ dla $`y\ge0`$, co widać z $`(a^2-b^2)/(a^2+b^2)^2`$ dla $`a=\Re v+y,\ b=\Im v`$. Używamy teraz nierówności w tabeli.

W B–D pochodna fazy rzeczywistej za siodłem jest ujemna do $`\lambda_*`$, gdyż funkcja $`\log\lambda+(\lambda-1)\Re v+\log\cos((\lambda-1)\Im v)`$ jest wklęsła, w 1 znika i na drugim końcu jest dodatnia. Ostatni krok weryfikujemy na stronach 2–3.

### 6. Spadek fazy i odtworzenie całki dla B

*Strona 23 w PDF*

Dla B wystarcza $`1{,}2e^{0{,}38}\cdot0{,}59>1`$, gdyż $`\cos(\sin1{,}18)>0{,}59`$. Dla C i D odpowiednio

```math
 (1+\rho/11{,}2)e^{0{,}14\rho}\cos\rho>1,\qquad
 (1+\rho/15)e^{0{,}16\rho}\cos\rho>1 .
```

Przy $`\xi=\lambda_*v+s,\ s\ge0`$ porównujemy $`\Re(1/\xi)`$ z $`e^s H_\rho(\theta)/|v|`$, gdzie $`H_\rho(\theta)=e^{\rho\cos\theta}\cos(\theta-\rho\sin\theta)`$ maleje. W B mamy $`H_1(1{,}18)>1`$. W C i D używamy

```math
 H_\rho(0{,}95)>1,\quad 2\sin(0{,}95)H_\rho(1{,}2)>1,\quad
 2\sin(1{,}2)H_\rho(1{,}43)>1 .
```

Wystarcza $`\Re(1/\xi)\le1/|v|`$, a od $`0{,}95`$ również $`\Re(1/\xi)\le1/(2|v|\sin\theta)`$. Mamy ścisły spadek.

Przenosimy odcinek na $`v_b=v+O(1/b)`$ z I §7 z krótkim łącznikiem od $`a_0v`$ do $`a_0v_b`$. Spadek przy siodle jest kwadratowy. W A dwa kierunki dają zgodne półcałki Gaussa, bo dla $`a_b=-\phi_b''(v_b)`$ obie liczby $`a_b,a_bv_b^2`$ mają dodatnie części rzeczywiste i $`\sqrt{a_bv_b^2}=v_b\sqrt{a_b}`$ przez ciągłość. Przy zerze wystarcza czynnik $`\xi^{m-1}`$. Dalej stosujemy I §§6–7. Uzyskujemy $`Z_1=1+O(1/\log m)`$ na dysku z zapasem. W A jest to już właściwa całka.

**Ruch w B.** Przesuwamy $`u=av`$ od $`a=0{,}8`$ do 0 w 400 przedziałach długości $`1/500`$. Używamy $`b_0=0{,}38`$ w komórkach z $`p_0\ge0{,}72`$, a w pozostałych $`b_0=0`$. Test potwierdza $`\Re v>b_0`$. Dla $`d=1-a`$ mamy

```math
 \Re[\phi(av,w)-\phi(v,w)]\le\log a+\int_0^d e^{-b_0 s}ds
 \le\log a+D(a),
```

```math
 D(a)=d-b_0 d^2/2+b_0^2d^3/6.
```

Pierwsza nierówność wynika z $`(1-e^{-dv})/v=\int_0^d e^{-sv}ds`$.

### 7. Koszt przesunięcia w B, C i D

*Strona 24 w PDF*

Dla prawego końca $`a_+`$ w B bierzemy $`E(x)=\sum_{j=0}^{12}x^j/j!+10^{-9}`$ i

```math
 \sigma=\max(0{,}35,(a_+ E(D(a_+))+0{,}021)/1{,}02).
```

Mamy $`\sigma<1`$. Przy ruchu w dół wartości te nie rosną, gdyż $`-1\le D'\le0`$ i $`0\le E'\le E`$. Na $`[0,1]`$ mamy $`e^x\le E(x)`$. Z wypukłości $`\sigma^{1{,}02}\ge1{,}02\sigma-0{,}02`$, więc $`a e^{D(a)}\le\sigma^{1{,}02}-0{,}001`$. Stąd

```math
 \log a+D(a)\le1{,}02\log\sigma-0{,}001\le-\mathcal C(\sigma)-0{,}001.
```

Na $`|x|\le R\sigma`$ sprawdzamy pas $`|\Im(w+u)|<1{,}569`$.

**Ruch w C i D.** Piszemy $`u=va(1+(1-a)\lambda x)`$. Przy $`a=0{,}98`$ zwiększamy $`\lambda`$ od 0 do $`0{,}32`$ w C lub $`0{,}38`$ w D co $`0{,}01`$, z $`\sigma=1`$. Potem przy końcowej $`\lambda`$ zmniejszamy $`a`$ do zera w 490 przedziałach długości $`1/500`$. Na $`|x|\le r^*(\sigma)`$ sprawdzamy

```math
 |\Im(w+u)|<1{,}569,\qquad
 \Re(\phi(u,w)-\phi(v,w))+\mathcal C(\sigma)<-0{,}002(1-a)^2. \tag{3}
```

W C dla $`d_+=1-a_+`$ bierzemy

```math
 \sigma=\min(1,a_++0{,}105d_+^2-0{,}106a_+^2d_++o_0).
```

Kolejne $`o_0`$ to $`0{,}114,\ 0{,}060,\ 0{,}024,\ 0{,}004`$ przy podziale $`p_0`$ punktami $`0{,}785,\ 0{,}817,\ 0{,}837`$. Monotoniczność wynika z różniczkowania. W D zaczynamy od poprzedniej wartości $`\sigma`$ i zmniejszamy co $`0{,}001`$ do spełnienia obu testów. W każdym kroku udało się zachować $`\sigma>0{,}1`$.

W B–D otrzymujemy więc stały zapas co najmniej $`8\cdot10^{-7}`$ w wykładniku. Przez I §§14–15 przyrost $`Z_1`$ ma koszt najwyżej $`e^{-m(\mathcal C(\sigma)+\delta)}`$ z pewnym $`\delta>0`$. Użycie $`m-1`$ kopii różnicy faz usuwa dzielenie przez $`a`$ przy zerze. Zatem po ostatniej zmianie $`Z_i(0)=W(h_i,0)+o(1)>0`$. To daje (1) po weryfikacji osłon poniżej.

### 8. Certyfikat zmiany zmiennej

*Strona 25 w PDF*

Pliki check.cpp dla A–C oraz strip/extend.cpp dla D wykonują obliczenia przedziałowe na liczbach całkowitych w jednostkach $`2^{-44}`$ dla A, B i $`2^{-48}`$ dla C, D. Iloczyny i dzielenia korzystają z typu 128-bitowego z zaokrągleniem na zewnątrz. Asercje sprawdzają zakres i dodatniość dzielników. Dla przedziałów liczą się porównania całkowite. Wydruki dziesiętne mają znaczenie pomocnicze.

Z monotoniczności $`p_0\mapsto Ve^V`$ przy $`V=p_0^2/(1-p_0^2)`$ otrzymujemy poniższe pokrycie. Końce można sprawdzić, sumując 13 wyrazów szeregu dla $`e^V`$ i ograniczając resztę geometrycznie od wyrazu $`V^{13}/13!`$ z ilorazem $`V/14`$. Parametr $`n`$ określa stopień obcięcia, a $`\delta`$ to błąd w normie sumy modułów współczynników zmiennej $`X=x/R`$.

```math
\begin{array}{c|c|c|c|c|c|c}
 &p_0& \text{krok}& n&B_*&10^5\delta &\mu\\\hline
 {\rm A}&[0,602]/1000&1/1000&48&0{,}85&1&0{,}21\\
 {\rm B}&[3000,3695]/5000&1/5000&48&1{,}05&2&0{,}24\\
 {\rm C}&[3690,4235]/5000&1/5000&56&1{,}11&2&0{,}26\\
 {\rm D}&[4230,4389]/5000&1/5000&56&1{,}11&2&0{,}249
\end{array}
```

Niech $`S_j(T)=\sum_{k=j}^n|T_k|`$ dla wielomianu. Piszemy $`P,v`$ również dla obcięć, wyznaczonych kolejno z równań §3. Dla $`a=R/(n+1)`$ program sprawdza

```math
 \begin{aligned}
 \|P\|+\delta&<B_*,\quad a(B_*+2B_*^3)<1,\\
 a(B_*+2B_*^3)(S_{n/4}(P)+\delta)&<\delta,\\
 a[(S_{n/2}(P)+\delta)(\|v\|+\delta)+B_*(S_{n/2}(v)+\delta)]&<\delta .
 \end{aligned}
```

Przy sumie stopni co najmniej $`n`$ przynajmniej jeden z czterech czynników ma stopień co najmniej $`n/4`$. Dla dwóch stosujemy $`n/2`$. Całkowanie daje czynnik co najwyżej $`a`$. Nierówności gwarantują zachowanie kul ogonów i kontrakcję dla $`P`$, następnie dla $`v`$ ze stałą $`a B_*`$. Zatem oba ogony mają normę najwyżej $`\delta`$. Ograniczone rozwiązania równań wielomianowych przedłużają się przez każdy punkt brzegu.

### 9. Od obcięcia do nierówności na całym dysku

*Strona 26 w PDF*

Dla $`J`$ dodajemy ogon $`a(|P_n|+\delta)`$. Dla $`q=P^2`$ poza współczynnikami stopni od 1 do $`n`$ dodajemy $`2B_*(S_{n/2}(P)+\delta)`$. Suma jest mniejsza niż $`\mu R`$, stąd

```math
 \|q-p_0^2\|_r=\sum_{j\ge1}r^j|[x^j]q|\le\mu r\qquad (0\le r\le R).
```

Przy zmniejszeniu promienia każdy niezerowy stopień zyskuje co najmniej czynnik $`r/R`$. Dla $`p_0>0`$ zachodzi $`P\ne0`$ przez jednoznaczność równania, zaś $`1+v\ne0`$ przez $`P^2(1+v)=v`$. Zatem $`w_x\ne0`$.

**Brzeg.** Używamy węzłów $`(1+iy)/(1-iy)`$ dla $`y=j/T,\ j=0,\ldots,T`$, odbić względem osi urojonej oraz sprzężenia. Odstęp kątowy nie przekracza $`2/T`$, bo pochodna $`2\arctan y`$ nie przekracza 2. W A mamy $`T=1200`$. Dla wielomianu $`Z`$ błąd od najbliższego węzła jest najwyżej $`\sum j|Z_j|/T`$. Dla $`w=V-v-J`$ dodajemy oba ogony. Przy $`p_0>0`$ używamy ponadto

```math
 J_*=p_0/P,\quad (J_*)_X=-Rp_0(1-q)/2,\qquad
 p_0^4(v^{-2}+v^{-1})=J_*^4-p_0^2J_*^2.
```

Ogon $`J_*`$ jest ograniczony przez $`ap_0(|q_n|+2B_*(S_{n/2}(P)+\delta))/2`$. Łączny błąd mnożymy przez $`4M^3+2p_0^2M`$, gdzie $`M`$ ogranicza normę $`J_*`$ z ogonem. To sprawdza znak bez dzielenia przez małą liczbę.

W B–D mamy $`T=64`$. Błąd interpolacji liniowej wynosi najwyżej $`\sum j^2|Z_j|/(2T^2)`$ z drugiej pochodnej kątowej. Funkcja imag uwzględnia promienie przedziałów współczynników oraz dodaje $`10^{-5}S_1(Z)`$ na sprawdzone szerokości sinusów. W B dla ruchu o $`1/500`$ od prawego końca dodajemy $`S_1(v)/500`$ oraz wspólny ogon. W C, D badamy bezpośrednio część urojoną $`J+(1-a)v(1-a\lambda x)`$. Te testy dają osłony z §§5–7 przez zasadę maksimum i minimum dla funkcji harmonicznych.

### 10. Certyfikat dla równania w zmiennej h

*Strona 27 w PDF*

W I §2 kładziemy $`Q=v_s/(1+v_s)`$, $`\mathcal R_s=1/W(s,x)`$. Mamy $`Q(0)=q`$, $`\mathcal R_0=1`$ i

```math
 Q'=-Q^2(1-Q)^2/D_s,\qquad (\log\mathcal R_s)'=Q^3/D_s,\quad
 D_s=1-sQ^2(2-Q).
```

Pochodne są po $`s\in[0,h]`$. Pracujemy na promieniu $`\widehat r(h)`$. W A oznaczamy $`q_0=p_0^2`$, $`b=\mu\widehat r(h)`$. Test gain dla 715 przedziałów $`\sqrt h`$ i 363 przedziałów $`q_0`$, od 0 co $`1/1000`$, znajduje granicę $`d`$ taką, że dla $`T=q_0+d,\ M=1-hT^2(2-q_0+d)`$

```math
 M>0{,}7,\qquad b+h T^2(1-q_0+d)^2/M<d,\quad h T^3/M<0{,}046.
```

Druga nierówność wyklucza pierwsze osiągnięcie $`d`$ przez normę $`Q-q_0`$. Trzecia ogranicza normę $`\log\mathcal R_h`$.

W B–D śledzimy osobno $`y=Q(s,0)`$, $`u=y(1-y)`$, $`d_0=1-sy^2(2-y)`$, $`l=u^2/d_0=-y'`$. Przy $`\|Q-y\|\le a`$ oznaczamy

```math
 E=|1-2y|a+a^2,\quad F=s[y(4-3y)a+|2-3y|a^2+a^3],\quad M=d_0-F .
```

Wielkości E i F są osłonami zmian $`Q(1-Q)`$ i mianownika. Odejmując ułamki, mamy

```math
 \|Q'-y'\|\le(2uE+E^2+lF)/M=:\Delta,\quad
 \|(\log\mathcal R_s)'\|\le(y+a)^3/M .
```

Startujemy od $`b=\mu\widehat r(h)`$. Dla kroku $`d_s=h/K`$ sprawdzamy $`l<0{,}1`$ na przedziale od $`y_{\rm start}-0{,}1 d_s`$ do $`y_{\rm start}`$ oraz $`M>0,\ b+d_s\Delta<a`$. Ciągłość daje obie osłony na całym kroku. Przenosimy $`b+d_s\Delta`$, przedział $`y_{\rm start}-d_s l`$ i dodajemy $`d_s(y+a)^3/M`$ do osłony logarytmu. Iteracje w kodzie jedynie wybierają próbne $`a`$. O wyniku decyduje ostatnia ścisła nierówność. Ścisłe osłony w algebrze szeregów, ciągła zależność od danych i zwartość dają wspólny zapas analityczności. To przedłuża również wzór I (3).

### 11. Wynik testów modelu i obliczanie fazy

*Strona 28 w PDF*

Dla $`\sqrt h`$ w B i C stosujemy 143 części co $`1/200`$, w D 1415 części co $`1/2000`$, od zera. Dla $`q_0`$ krok wynosi $`1/1000`$. Zestawienie podaje granice sprawdzone przez programy dla $`M`$ i normy logarytmu.

```math
 \begin{array}{c|c|c|c|c}
 &1000q_0&K&M&\|\log\mathcal R_h\|\\\hline
 {\rm B}&[360,547]&36&>0{,}70&<0{,}09\\
 {\rm C}&[544,718]&36&>0{,}65&<0{,}224\\
 {\rm D}&[715,771]&48&>0{,}56&<0{,}39
 \end{array}
```

W A–C wystarczy wziąć wykładnik górnej granicy z §10 i tabeli, a potem pomnożyć przez $`4/\ell^2`$. Wynik jest mniejszy niż 1. W D liczymy na każdej parze przedziałów $`4\exp(\|\log\mathcal R_h\|)/\ell(h)^2`$ z rozwinięciem do stopnia 10 i błędem $`10^{-8}`$. Wszystkie osłony są mniejsze niż $`0{,}997`$, co kończy dowód (2).

**Druga nierówność (3).** Zostaje kontrola fazy dla $`545\cdot522`$ par w C i $`159\cdot528`$ w D. Używamy lokalnych symboli $`X=x/r^*,\ L_*=\lambda r^*,\ d_*=1-a,\ V=v(r^*X),\ P_*=r^*P(r^*X)`$. Definiujemy

```math
 B_*=1-aL_*X,\quad C=VB_*,\quad M=P_* B_*-aL_*,
```

```math
 E=\frac{1-e^{-d_* C}}{d_*},\quad Z=\frac{d_*C+e^{-d_* C}-1}{d_*^2 V}.
```

Ponieważ $`u=v-d_*C`$, zachodzi dokładnie

```math
 \Re(\phi(u,w)-\phi(v,w))
 =\log a+d_*+d_*^2\Re\left[
 L_* X+\frac{\log(1+d_* L_* X)-d_* L_* X}{d_*^2}-Z\right]. \tag{4}
```

Z $`C'=VM,\ E'=C'(1-d_* E),\ Z'=ME-P_* Z`$ obliczamy współczynniki do $`K=28`$. Dla $`y_0=d_*V(0)<3{,}4`$ stosujemy

```math
 g=\sum_{j=0}^{23}\frac{(-y_0)^j}{(j+2)!}
       +[-10^{-9},10^{-9}],\quad Z(0)\in V(0)g,\quad E(0)\in V(0)(1-y_0g).
```

Resztę ogranicza $`3{,}4^{24}/26!<10^{-9}`$ przez wzór Taylora.

### 12. Kontrola ogonów i koniec dowodu dla małego z

*Strona 29 w PDF*

Dla szeregu D piszemy $`D^\circ=\sum_{j=0}^K D_j X^j`$, a $`t_D`$ oznacza ograniczenie sumy modułów od stopnia $`K+1`$. Dla $`P_*,V`$ bierzemy ogony z §8 po przeskalowaniu, z doliczeniem stopni od 29 do 56. Dla C i M używamy

```math
 t_C=t_V+aL_*(|V_K|+t_V),\qquad
 t_M=t_{P_*}+aL_*(|(P_*)_K|+t_{P_*}) .
```

Niech $`k_C=\sum_{j=1}^K j|C_j|`$ oraz

```math
 A_1=\sum_{\substack{1\le i\le K,\ 0\le j\le K\\i+j>K}} i|C_i||E_j|,
 \qquad A_2(D,F)=\sum_{\substack{0\le i,j\le K\\ i+j\ge K}} |D_i||F_j| .
```

Z równania dla E, dzieląc współczynnik rzędu n przez n i używając $`i/n\le1`$ dla $`i>K`$, dostajemy dopuszczalne

```math
 t_E=\frac{t_C(1+d_*\|E^\circ\|)+d_* A_1/(K+1)}
             {1-d_*(t_C+k_C/(K+1))}.
```

W równaniu dla Z po scałkowaniu od stopnia K otrzymujemy

```math
 \begin{aligned}
 D_Z={}&t_M\|E^\circ\|+(\|M^\circ\|+t_M)t_E+t_{P_*}\|Z^\circ\|\\
       &+A_2(M,E)+A_2(P_*,Z),\\
 t_Z={}&D_Z/(K+1-\|P_*^\circ\|-t_{P_*}).
 \end{aligned}
```

Program może w ostatnim mianowniku użyć większej osłony całego $`P_*`$. Dodatniość obu mianowników jest sprawdzana. Funkcje są już holomorficzne z zapasem, więc sumy ogonów są skończone.

Pozostała część nawiasu w (4) ma współczynnik liniowy $`L_*`$ i dla $`n\ge2`$ współczynnik $`(-1)^{n+1}d_*^{n-2}L_*^n/n`$. Jej ogon jest ograniczony przez $`d_*^{K-1} L_*^{K+1}/((K+1)(1-d_*L_*))`$. Program ogranicza część rzeczywistą całego nawiasu przez wyraz stały i sumę modułów pozostałych współczynników albo, gdy potrzeba, przez interpolację kątową z §9. W obu przypadkach dodaje oba ogony.

Dla składnika $`(\log a+d_*)/d_*^2`$ wystarcza od góry $`-\sum_{j=2}^{202} d_*^{j-2}/j`$, także jednostajnie przy $`a\downarrow0`$. Dla $`y=1-\sigma<0{,}9`$ suma reszty od $`j=141`$ w nawiasie jest najwyżej $`0{,}9^{139}/(141\cdot0{,}1)<10^{-6}`$. Mamy więc

```math
 \mathcal C(\sigma)\le2H\,y^2
       \left(1+\sum_{j=3}^{140}\frac{y^{j-2}}j+10^{-6}\right).
```

Suma tych osłon po podzieleniu kosztu przez $`d_*^2`$ jest mniejsza niż $`-0{,}002`$. To dowodzi drugiej nierówności (3). Tym samym weryfikacja zastosowań §4 jest zakończona i otrzymujemy (1).

## III. Duże z i punkt zerowy

### 1. Obszar obejmujący zero

*Strona 30 w PDF*

W tej części dowodzimy, że istnieją stałe $`Z_0,m_0`$ takie, że dla $`m\ge m_0`$

```math
 \boxed{\quad z=\frac{m}{\pi e^{4\sqrt t}}\ge Z_0
 \quad\Longrightarrow\quad F_j(m;t)>0
 \quad(1\le j\le\lfloor m/2\rfloor+1).\quad} \tag{1}
```

W szczególności wynik obejmuje $`t=0`$ i cały przedział do $`\log^2(m/(\pi Z_0))/16`$ dla $`m\ge\pi Z_0`$. W części IV rozszerzymy go na nieco więcej rzędów. Zmienne tej części definiujemy od nowa, zachowując $`t,m,z,F_j,B_i`$ oraz funkcje $`S,\Phi`$ z początku pracy.

**Dlaczego zmieniamy skalę.** W części I użyliśmy $`k=8/(4\sqrt t)`$, a stałe w oszacowaniach zależały od skończonego $`B`$. Tu $`z`$ może rosnąć z $`m`$ aż do $`m/\pi`$. Wybieramy $`k=8/L`$, gdzie $`L`$ wyznacza siodło pierwszego składnika całki. Parametr $`A`$ z §2 mierzy odległość do siodła w nowej skali. Daje to

```math
 Ae^A\le z\le Ae^{2A},\qquad 0<A/L\le1/2 . \tag{2}
```

Stąd wystarczy dowód dla $`A\ge A_0`$ z jednym progiem dla całego zakresu $`A/L`$. W drugą stronę, po wyborze $`A_0`$, argument części I zastosujemy do $`B=\max(96,A_0 e^{2A_0})`$. Taka kolejność nie wymaga kontroli zależności $`m_B`$ od $`B`$.

**Plan argumentu.** W §§2–6 konstruujemy pomocniczą całkę z jednego składnika i kontrolujemy rekurencję na większych dyskach. W §§7–9 oszacujemy zmianę rozwiązania pod wpływem małej poprawki. Potrzebny będzie znak współczynnika przy $`1/A`$ w normie mnożenia. Paragrafy 10–15 kontrolują drogę powrotu do pełnego szeregu w dziedzinie jego zbieżności. W §16 odzyskujemy rzeczywistą całkę z dolnym końcem 0. Paragraf 17 domyka weryfikację stałych.

W tej części symbol $`\alpha=A/L`$ oznacza wyłącznie parametr skali. Przez cały dowód pracujemy z tym samym jądrem $`S(t)=\Phi(\sqrt t)`$.

### 2. Skala wyznaczona przez siodło

*Strona 31 w PDF*

Niech $`L>4\sqrt t`$ spełnia

```math
 A=\frac{L^2-16t}{2L},\qquad \pi e^L A=m,\qquad
 \alpha=A/L,\quad k=8/L,\quad P=\pi/2.
```

Lewa strona drugiego równania rośnie od zera do nieskończoności. Mamy

```math
 0<\alpha\le\tfrac12,\qquad A e^A\le z\le A e^{2A},\qquad
 2A\le L=\log(m/(\pi A)).
```

Rzeczywiście $`L-4\sqrt t=2LA/(L+4\sqrt t)`$. Wystarczy więc dowód dla wszystkich dostatecznie dużych $`A`$, jednostajny w $`\alpha`$. Przy $`t=0`$ zachodzi dokładnie $`\alpha=1/2`$. Każda ustalona potęga $`A`$ jest pomijalna wobec $`m`$.

W $`I^m S(t+w/k)`$ podstawiamy argument jądra równy $`t+(w+\xi)/k`$. Oznaczamy

```math
 Q=16t+2L(w+\xi),\quad p_*=\sqrt Q-L,\quad
 w+\xi=A+p_*+\frac{p_*^2}{2L},\quad
 \phi(\xi,w)=\log\xi-\frac{e^{p_*}}{A}.
```

Dalej $`p_*`$ jest zmienną całkowania, a $`p`$ oznacza indeks całkowity. Z pominięciem stałej dodatniej niezależnej od $`w`$ rzeczywista całka ma postać

```math
 {\cal A}(w)=\int_0^\infty \xi^{m-1}e^{-m e^{p_*}/A}M(p_*)\,d\xi ,
```

```math
 M(p_*)=e^{9p_*/4}\sum_{l\ge1} l^4
 \left(1-\frac{3}{2l^2\pi e^{L+p_*}}\right)
 \exp[-(l^2-1)\pi e^{L+p_*}].
```

Przy ocenie modułu logarytm oznacza $`\log|\xi|`$. W pobliżu siodła wybieramy gałąź przez kontynuację od dodatniej osi. Przy $`w=0`$ siodło jest w $`\xi=A`$, czyli argument jądra wynosi $`L^2/16`$.

**Współrzędna zespolona.** Dla zmiennej $`x`$ połóżmy

```math
 U=x+\frac{(e^{-x}-1)/2+\alpha x}{A},\quad
 v=A(1-U/L)e^U,\qquad w=A-U+U^2/(2L)-v . \tag{3}
```

Wtedy $`\xi=v`$, $`p_*=-U`$ spełniają dokładnie $`\phi_\xi=0`$. Na każdym ustalonym dysku w $`x`$, także po ustalonej liczbie różniczkowań na nieco mniejszym dysku, mamy

```math
 v=A e^x+(1-e^x)/2+O(|x|/A),\qquad
 w_x=-A e^x+e^x/2-1+O(A^{-1}).
```

Czynnik $`|x|`$ w pierwszej reszcie dotyczy wartości funkcji. Składnik $`\alpha x`$ w (3) usuwa zależność pierwszej poprawki $`v`$ od $`\alpha`$. To pozwala zachować tę samą geometrię na całej drodze do zera.

### 3. Dziedzina theta i całka pomocnicza

*Strona 32 w PDF*

**Dziedzina.** Pełne jądro jako funkcja $`Q`$ jest holomorficzne w obszarze

```math
 {\cal D}=\left\{Q:\ \Re Q+P^2>\frac{(\Im Q)^2}{4P^2}\right\},
 \qquad\text{czyli}\qquad |\Im\sqrt Q|<P. \tag{4}
```

Dla $`\Re\sqrt Q\ge0`$ zbieżność lokalnie jednostajna wynika z $`\Re e^{\sqrt Q}>0`$. Aby uzasadnić brak rozgałęzienia, niech
$`\Theta(y)=\sum_{n\in\mathbb Z} e^{-\pi n^2 y}`$, $`\Re y>0`$. Sumowanie Poissona dla Gaussa daje $`\Theta(y)=y^{-1/2}\Theta(1/y)`$, najpierw dla dodatnich $`y`$, następnie przez analityczność. Stąd $`g(u)=e^u\Theta(e^{4u})`$ jest parzysta w pasie i bezpośrednio $`g''-g=16\Phi`$. Zatem $`\Phi(\sqrt Q/4)`$ ma w zerze szereg w $`Q`$, a obie gałęzie dają tę samą wartość. Dziedzina (4) jest wypukła. Przy ruchu końca całki można całkować po każdej drodze wewnątrz niej.

**Dane na większym dysku.** Zostawiamy tylko wyraz $`l=1`$ w $`M`$, oznaczony $`M_1`$, i całkujemy na odcinku

```math
 \xi=v+s e^{x/2},\qquad -d\le s\le d .
```

Wybieramy $`d>0`$ dostatecznie małe, stałe. Otrzymaną funkcję oznaczamy $`{\cal A}_0`$. Jest analityczna na $`|x|\le2{,}1`$ również wtedy, gdy szereg po $`l`$ na tym dysku nie jest zbieżny. Pierwiastek w pobliżu $`L-U`$ jest jednoznaczny. Mamy

```math
 -\phi_{\xi\xi}(v,w)e^x=A^{-1}(1+O(A^{-1})),\qquad
 \phi_{\xi\xi\xi}=O(A^{-1}).
```

Dla pierwszego wzoru wystarczy użyć $`dp_*/d\xi=(1+p_*/L)^{-1}`$. Zatem spadek części rzeczywistej fazy wynosi co najmniej $`s^2/(4A)`$. Jednostajnie

```math
 {\cal A}_0=e^{m\phi(v,w)}
 \frac{M_1(-U)e^{x/2}}{v}
 \sqrt{\frac{2\pi}{-m e^x\phi_{\xi\xi}(v,w)}}\,
 (1+O(\sqrt{A/m})). \tag{5}
```

Po podzieleniu przez wartość centralną amplituda różni się od 1 o $`O(|s|)`$. Całkując po odcinku między wykładnikami, otrzymujemy dla błędu przybliżenia funkcji wykładniczej po wyłączeniu wartości centralnej osłonę

```math
 C(m/A)|s|^3 e^{-c m s^2/A}.
```

Całki tych błędów dają (5). Pierwiastek jest dodatni dla $`x=0`$.

W szczególności $`{\cal A}_0`$ nie znika. Po odjęciu $`m\phi(v,w)`$ i stałej niezależnej od $`x`$ logarytm ma ograniczone pochodne na $`|x|\le2`$. Będziemy potrzebować tego zapasu promienia tylko raz.

### 4. Równanie Tody na dużym dysku

*Strona 33 w PDF*

Dla $`h_i=i/m`$, $`1\le i\le\lfloor m/2\rfloor`$, definiujemy

```math
 G_0=w_x^{-2},\qquad {\cal P}=G_0^{-1}\partial_w^2
       =\partial_x^2-(w_{xx}/w_x)\partial_x,\qquad
 (Tg)_p=\sum_{1\le i<p}\frac{p-i}{mp}g_i .
```

Dowolna niezerowa dana $`{\cal B}`$ wyznacza rekurencję, dopóki wcześniejsze dzielniki nie znikają,

```math
 Z_1=-m^{-1}{\cal P}\log{\cal B},\qquad
 Z_p=Z_1-{\cal P}T[\log(G_0 Z_i)]_p . \tag{6}
```

Dla właściwej całki w $`x=0`$ zachodzi

```math
 B_i:=F_{i+1}F_{i-1}/F_i^2=i m k^2 G_0 Z_i .
```

Rzeczywiście kondensacja skrajnych wierszy i kolumn macierzy pochodnych daje $`B_i=-(\log F_i)''`$, gdzie pochodne są względem $`t`$. Wstawienie $`F_p=F_1^p\prod_{i<p}B_i^{p-i}`$ daje (6). Stosujemy ten rachunek indukcyjnie w otoczeniu zera zmiennej $`x`$, dopiero po uzyskaniu niezerowych wcześniejszych czynników. Stałe w logarytmach znikają po różniczkowaniu.

**Rozwiązanie dla $`{\cal A}_0`$.** Piszemy $`H=1/2`$ i definiujemy

```math
 b(h)=\frac{h}{1-h}-2\log(1-h),\qquad
 Z^a(h,x)=(1-h)\left(1+\frac{b(h)e^{-x}}A\right).
```

Z (3) i (5), ponieważ $`\partial_w\phi(v,w)=-1/v`$, otrzymujemy

```math
 Z_1=-w_x v_x/v^2+O(m^{-1})=1+O(A^{-2}).
```

Na $`|x|\le1{,}9`$ mamy

```math
 \begin{aligned}
 \log(G_0 Z^a)&=-2\log A-2x+\log(1-h)
                  +[1+(b(h)-2)e^{-x}]/A+O(A^{-2}),\\
 w_{xx}/w_x&=1-e^{-x}/A+O(A^{-2}),\\
 {\cal P}\log(G_0 Z^a)&=2+(2b(h)-6)e^{-x}/A+O(A^{-2}).
 \end{aligned}
```

Ponieważ $`[h(1-h)b(h)]''=6-2b(h)`$, a funkcja i jej pochodna znikają w zerze, ostatnia linia po podstawieniu do (6) odtwarza $`Z^a`$ z błędem $`O(A^{-2})`$. W tym rachunku $`T`$ zastępujemy przez całkę $`\int_0^h(1-s/h)\,ds`$ z odpowiednią funkcją podcałkową. Błąd jest $`O(1/m)`$ nawet dla $`p=1`$, przez ograniczone wahanie funkcji z wagą. Wszystkie reszty mają tę samą osłonę z małym zapasem promienia.

### 5. Kontrola rozwiązania pomocniczego

*Strona 34 w PDF*

Dla funkcji analitycznej $`g=\sum g_n x^n`$ stosujemy normę
$`\|g\|_r^2=\sum_{n\ge0}|g_n|^2 r^{2n}`$. Z całki kwadratu modułu po okręgu wynika, że norma mnożenia przez $`q`$ nie przekracza $`\sup_{|x|\le r}|q(x)|`$. Tej własności użyjemy w §7. W tym paragrafie przyjmujemy

```math
 r(h)=0{,}05+1{,}05\int_h^H\frac{ds}{\sqrt{s(1-s)}},
 \qquad r(0)<1{,}71 .
```

Potrzebujemy jednostajnej osłony w normie maksimum na każdym dysku. W tym kroku dla (6) z $`{\cal A}_0`$ mierzymy błędy normą

```math
 \sum_{n\ge0}\max_p e^{-M\sqrt{h_p}}r(h_p)^n |[x^n]g_p|. \tag{7}
```

Nie korzystamy z równoważności norm w rosnącym wymiarze. Przy mnożeniu rodzin jeden czynnik mierzymy w (7), a drugi w tej samej normie z $`M=0`$.

**Oszacowanie na bloku.** Niech $`J`$ będzie przedziałem wartości $`h`$ i $`\ell=\inf_{h\in J}2{,}10/\sqrt{1-h}`$. Ograniczmy wejście i wyjście $`{\cal P}T`$ do tego bloku. Dla $`i=p-s`$ mamy $`r_i-r_p\ge \ell s/(2m\sqrt{h_p})`$, gdzie $`r_i=r(h_i)`$. Dla stopnia wejściowego $`n\ge3`$ korzystamy z

```math
 (r_p/r_i)^n\le\frac1{(n-1)!}\int_0^\infty
 u^{n-1}e^{-u}\exp\left(-\frac{\ell s u}{2m\sqrt{h_p}r_p}\right)du .
```

Sumując z czynnikiem $`s`$ i używając $`\sum_{s\ge1}s e^{-s y}\le y^{-2}`$, dla $`\partial_x^2 T`$ dostajemy po pomnożeniu przez $`n(n-1)/(m^2 h_p r_p^2)`$ co najwyżej $`4n/(\ell^2(n-2))`$. Dla $`\partial_x T`$ dochodzi czynnik $`r_p/(n-1)`$. Mnożnik $`w_{xx}/w_x`$ ma ograniczoną normę bez wagi przez (3). Dla małych $`n`$ zamiast ilorazu promieni używamy $`\sqrt{h_p}-\sqrt{h_i}\ge s/(2m\sqrt{h_p})`$. Osłony wynoszą $`4n(n-1)/(M^2 r_p^2)`$ i $`4n/(M^2 r_p)`$. Wybierając najpierw próg stopni, potem stałe $`M`$, dostajemy normę operatora najwyżej $`4/\ell^2+0{,}005`$. Dla wejścia ze wszystkich wcześniejszych bloków wystarcza stała z całego przedziału.

### 6. Promienie dla zmian danych

*Strona 35 w PDF*

Dokończmy krok pomocniczy. Na bloku $`J`$ mnożenie przez $`1/Z^a`$ kosztuje w (7) co najwyżej $`1/(1-\sup J)+O(1/A)`$, przez szereg geometryczny. Przy podziale $`[0,H]`$ na 100 równych bloków iloczyn tej liczby i ostatniej normy operatora jest mniejszy od $`0{,}95`$ dla dużych $`A`$. Dopóki nieważony błąd jest mały, szereg logarytmu zwiększa tę liczbę o dowolnie małą stałą. Na każdym prefiksie bloku błąd w (7) jest więc ograniczony przez stałą razy sumę błędu podstawienia i normy wcześniejszych bloków. Błąd bez wagi podstawienia jest $`O(A^{-2})`$ przez §4 i oszacowanie Cauchy’ego. Po 100 blokach i zdjęciu stałej wagi otrzymujemy

```math
 Z_i^0=Z^a(h_i,x)+O(A^{-2})\qquad (|x|\le r(h_i)). \tag{8}
```

Indukcja jest dozwolona, bo prawą stronę (6) obliczamy tylko z wcześniejszych wyrazów. Osłona odtwarza warunek małości na każdym prefiksie.

**Zmiany wykładniczo małe.** Teraz potrzebujemy mniejszych promieni i ostrzejszego kosztu. Dla $`A^{-3}\le\theta\le P`$ oznaczmy

```math
 g(h)=h(1-h),\quad D=\tfrac12\cot\theta,\quad
 r^0_\theta(h)=\int_h^H\frac{ds}{\sqrt{g(s)+D^2}}=\arcsin((1-2h)\sin\theta).
```

Przy $`u_+=\max(u,0)`$ przyjmijmy

```math
 a_\theta(h)=1+\frac{0{,}001-\tfrac12 b(h)(1-r^0_\theta(h))_+}{A},
 \qquad
 r_\theta(h)=A^{-6}+\int_h^H\frac{a_\theta(s)\,ds}{\sqrt{g(s)+D^2}}.
```

Promienie są niemalejące po $`\theta`$ i mieszczą się wewnątrz dysków z (8). Definiujemy

```math
 K(\theta)=\tfrac12\int_0^1 b\left(\frac{1-\sin(u\theta)/\sin\theta}{2}\right)
                 (1-u\theta)_+\,du,
```

```math
 a(\theta)=\theta(K(\theta)-0{,}003),\quad R_\theta=\theta-a(\theta)/A .
```

Podstawienie $`u=r_\theta^0(s)/\theta`$ daje dokładnie

```math
 r_\theta(0)=A^{-6}+\theta[1+(0{,}001-K(\theta))/A],
 \qquad R_\theta-r_\theta(0)\ge0{,}001\theta/A .
```

W ostatnim kroku użyliśmy $`\theta\ge A^{-3}`$ i dużego $`A`$. Funkcja $`K`$ jest nierosnąca, gdyż $`\sin(u\theta)/\sin\theta`$ rośnie dla $`0\le u\le1`$, co wynika z monotoniczności $`s\cot s`$. Także $`R_\theta`$ rośnie z kątem.

### 7. Koszt przeniesienia zmiany przez wszystkie rzędy

*Strona 36 w PDF*

Niech

```math
 f(h)=2\int_0^h\left[\operatorname{arsinh}\frac D{\sqrt{g(s)}}-
                 \frac D{\sqrt{g(s)+D^2}}\right]ds .
```

Przy $`D=0`$ kładziemy $`f=0`$. Funkcja jest rosnąca w sensie słabym i wklęsła, bo $`g`$ rośnie, a $`\operatorname{arsinh} u-u/\sqrt{1+u^2}`$ rośnie dla $`u\ge0`$. Ponadto

```math
 f(H)=\tfrac12\log(1+4D^2)=-\log\sin\theta. \tag{9}
```

Po zróżniczkowaniu po $`D>0`$ całka daje $`2D^2\int_0^H(g+D^2)^{-3/2}ds=D/(1/4+D^2)`$. Stała wynika z ciągłości w zerze przez całkowalną majorantę logarytmiczną.

**Lemat o zmianie danych.** Załóżmy, że stare $`Z_i`$ spełniają (8) na bieżących dyskach $`r_i=r_\theta(h_i)`$. Jeżeli zmiana $`Z_1`$ ma tam i na całym dysku $`r_\theta(0)`$ moduł co najwyżej

```math
 \exp[-m(f(H)+\kappa/A^2)]
```

dla stałego $`\kappa>0`$, to dla dużych $`A`$ na każdym dysku zachodzi

```math
 \sup_{|x|\le r_i}|Z_i^{\rm nowy}-Z_i^{\rm stary}|\le\exp[-\kappa m/(2A^2)].
```

W szczególności (8) z błędem względem $`Z^a`$ pozostaje w mocy na mniejszych dyskach po wielomianowo wielu takich zmianach w $`A`$.

Dowód zaczynamy od normy

```math
 \|u\|^2=\sum_i e^{-2mf(h_i)-2M\sqrt{h_i}}
              \sum_{n\ge0}|[x^n]u_i|^2 r_i^{2n},\qquad M=A^{10}.
```

Dla $`|x|\le r\le P`$ mamy $`\Re e^{-x}\ge(1-r)_+`$. Dla $`r\le1`$ na okręgu minimum wypada w $`x=r`$. Istotnie pochodna po kącie $`q\in[0,\pi]`$ funkcji $`e^{-r\cos q}\cos(r\sin q)`$ ma znak $`\sin(q-r\sin q)`$. Dla większych $`r\le P`$ wystarcza nieujemność. Ponieważ $`r_i=r^0_\theta(h_i)+O(A^{-1})`$, przez (8) norma mnożenia przez $`1/Z_i`$ jest co najwyżej

```math
 \frac{1-b(h_i)(1-r_\theta^0(h_i))_+/A+O(A^{-2})}{1-h_i}. \tag{10}
```

To zastosowanie całki kwadratu modułu zachowuje ujemny znak poprawki.

### 8. Dowód lematu o zmianie danych

*Strona 37 w PDF*

Dzielimy indeksy na kolejne bloki z $`h_+/h_-\le1+A^{-2}`$ i $`r_{\max}/r_{\min}\le1+A^{-2}`$, gdzie kresy bierzemy na bloku. Przecinamy dwa podziały geometryczne, dla $`h`$ i dla $`r`$. Wystarcza $`O(A^2\log m)`$ bloków, bo $`h\ge1/m`$, $`r\ge A^{-6}`$. Niech $`\ell=\inf 2a_\theta(h)/\sqrt{1-h}`$ na danym bloku, z kresem po całym jego przedziale. Przy $`s=p-i>0`$, $`C=D/\sqrt{1-h_+}`$,

```math
 r_i-r_p\ge \frac{\ell s}{2m\sqrt{h_++C^2}},\qquad
 m(f(h_p)-f(h_i))\ge s f'(h_+) .
```

Pierwsza nierówność wynika z monotoniczności $`h+D^2/(1-h)`$. Styczna do wklęsłej funkcji $`2\operatorname{arsinh}(v/\sqrt{h_+})`$ w $`v=C`$, oceniona w $`\ell y/4`$, daje

```math
 \sum_{s\ge1}s\exp[-s(f'(h_+)+\ell y/(2\sqrt{h_++C^2}))]
 \le 4h_+/(\ell^2 y^2).
```

Użyliśmy $`\sum s e^{-s u}=1/(4\sinh^2(u/2))`$. Dla stopnia $`n\ge2`$ bierzemy $`y=n/(m r_{\max})`$, gdyż $`\log(r_i/r_p)\ge(r_i-r_p)/r_{\max}`$. Macierz dla $`\partial_x^2 T`$ po uwzględnieniu wag ma sumy modułów w każdym wierszu i kolumnie najwyżej

```math
 \frac{n(n-1)}{m^2 h_- r_{\min}^2}\cdot\frac{4h_+}{\ell^2 y^2}
 \le (4/\ell^2)(1+O(A^{-2})).
```

Tę samą granicę dla normy kwadratowej daje nierówność Cauchy’ego i Schwarza. Różne stopnie wyjściowe są ortogonalne. Dla pierwszej pochodnej przy $`n\ge A^2`$ dochodzi czynnik $`O(1/n)`$, zaś przy $`1\le n<A^2`$ korzystamy z wagi $`M`$, jak w §5, z $`h_+`$ w wykładniku i $`h_-`$ w mianowniku. Wynik dla małych stopni wynosi

```math
 4n h_+/(M^2 h_-r_{\min})=O(A^{-12}).
```

Mnożnik $`w_{xx}/w_x`$ jest ograniczony. Na bloku $`h`$ zmienia się o $`O(A^{-2})`$, a $`r^0_\theta`$ o $`O(A^{-1})`$ lub mniej. Z (10) i definicji $`a_\theta`$ iloczyn normy $`{\cal P}T`$ oraz normy mnożenia przez $`1/Z_i`$ jest więc najwyżej

```math
 1-0{,}002/A+O(A^{-2}).
```

Wniosek dotyczy także każdego prefiksu tego bloku.

### 9. Domknięcie indukcji i dwa oszacowania kątowe

*Strona 38 w PDF*

Dla przyrostów $`u_i`$ logarytm w (6) zmienia się o $`\log(1+u_i/Z_i)`$. Jeśli na wcześniejszych dyskach $`\sup|u_i|\le A^{-3}`$, nieliniowość zwiększa normę mnożnika z (10) o czynnik $`1+O(A^{-3})`$. Wkład ze wszystkich poprzednich bloków ma normę najwyżej $`m^C`$ razy ich normę. Istotnie $`r_i-r_p\ge c A^{-3}/m`$ dla $`i<p`$. Dwie pochodne z normy kwadratowej na dysku $`r_i`$ do supremum na $`r_p`$ kosztują najwyżej $`m^C`$, przez sumowanie kwadratów współczynników pochodnej z czynnikiem $`(r_p/r_i)^n`$. Iloraz wag dla $`p>i`$ nie przekracza 1.

Na każdym prefiksie możemy więc przenieść wyraz z tego samego bloku na lewą stronę, tracąc czynnik $`O(A)`$. Przez wszystkie bloki koszt wyniesie co najwyżej $`\exp(C A^2\log^2 m)`$, łącznie z normą stałej rodziny danych. Zdjęcie wag kosztuje $`\exp(m f(H)+M)`$. Przy obliczaniu następnego $`u_p`$ bierzemy wcześniejsze logarytmy i jeszcze raz stosujemy przejście do supremum za cenę $`m^C`$. Ponieważ

```math
 A^{10}+C A^2\log^2 m+C\log m=o(m/A^2),
```

odtwarzamy z zapasem warunek $`\sup|u_p|\le A^{-3}`$ i dostajemy dokładnie wniosek §7. Nowa wartość nie występuje po prawej stronie swojej rekurencji.

**Stałe wykorzystywane dalej.** Niech $`\rho=\cos\theta`$,

```math
 c_0(\theta)=0{,}124-0{,}020\rho,\qquad
 c=c_0(\theta)+\tfrac12-\alpha,\qquad C_\theta=c+\alpha .
```

Dla $`0<\theta\le P`$ zachodzą

```math
 \begin{aligned}
 K(P)&>0{,}222,\qquad K(\theta)-\frac{\sin\theta}{2\theta}
                                      +c_0(\theta)>0{,}006,\\
 (1+(c+0{,}003)\rho)\theta&\le P\sqrt{1-2\alpha\rho}.
 \end{aligned} \tag{11}
```

Pierwszą linię i drugą przy $`\alpha=1/2`$ sprawdza rachunek przedziałowy z §§16–17. Dla $`\alpha=0`$ używamy $`\rho\le P-\theta`$ i $`0{,}627P<1`$. Wklęsłość pierwiastka w $`\alpha`$ daje resztę. W szczególności

```math
 a(P)+\tfrac12-\alpha P>0{,}057,\qquad
 1-0{,}624P<0{,}057/2,\qquad
 a(\theta)+c\theta-\tfrac12\sin\theta>0{,}003\theta. \tag{12}
```

### 10. Przesuwanie końca całki w dziedzinie theta

*Strona 39 w PDF*

Wybieramy małą stałą $`\tau_0>0`$, niezależną od $`A,\alpha`$. Zmniejszamy kąt od $`\theta_0=\arccos(\tau_0/A)`$ do $`A^{-3}`$. Dla danego kąta i $`|x|\le R_\theta`$ przyjmujemy

```math
 \beta=A\rho,\qquad u=v-\beta(1+c x/A),\qquad
 Q_u=(L-U)^2-2L\beta(1+c x/A).
```

Pokażemy, że $`Q_u`$ leży w (4) oraz $`|\Im\sqrt{Q_u}|\le P-\kappa/A`$ dla pewnego $`\kappa>0`$. Stałe typu $`\kappa`$ można zmniejszać w kolejnych oszacowaniach. Piszemy $`x=s+\mathrm{i} y`$. Z (3)

```math
 \Re Q_u/L^2=1-2\alpha\rho+O(\theta/L),\qquad
 \Im Q_u/(2L)=-(1+c\rho)y+O(\theta/A).
```

**Kąty wewnętrzne.** Na każdym zwartym podprzedziale $`(0,P)`$ wniosek wynika z (11) i wzoru $`|\Im\sqrt Q|=|\Im Q|/(2\Re\sqrt Q)`$, gdy $`\Re\sqrt Q>0`$.

**Gdy $`\theta\to P`$.** Jeśli $`\beta\to\infty`$, błędy są $`o(\rho)`$, a (11) daje zapas co najmniej stałej razy $`\rho`$. Dla ograniczonego $`\beta`$ jedynym możliwym przypadkiem granicznym jest $`x\to\pm\mathrm{i}P`$. Wtedy

```math
 \sqrt{Q_u}=L-U-\beta-
 \frac{\beta(c+\alpha)x+\alpha\beta^2/2}{A}+O(A^{-2}).
```

Ponieważ $`|y|\le P-(\beta+a(P)+o(1))/A`$, mamy

```math
 A(P-|\Im\sqrt{Q_u}|)\ \ge\
 a(P)+\tfrac12-\alpha P+\beta(1-0{,}624P)+o(1)>0{,}05 .
```

**Gdy $`\theta\to0`$.** Dla $`A\theta\to\infty`$ mamy $`1-2\alpha\rho\ge1-\rho\asymp\theta^2`$. Błąd $`O(\theta/L)`$ jest $`o(\theta^2)`$. Jeśli $`\sqrt{1-2\alpha\rho}/\theta`$ jest ograniczone, (11) daje stały zapas po podzieleniu przez pierwiastek. Jeśli rośnie bez ograniczenia, część urojona pierwiastka dąży do zera. Pozostaje ograniczone $`A\theta`$. Gdy $`L/A`$ jest nieograniczone, przechodzimy do podciągu z $`L/A\to\infty`$ i wtedy $`\Re Q_u\sim L^2`$, $`\Im Q_u=O(L\theta)`$. Dla ograniczonego $`L/A`$ i $`t\to\infty`$ także mamy $`|\Im\sqrt{Q_u}|\to0`$, bo $`Q_u=16t+O(1)`$.

### 11. Najmniejsza skala i spadek fazy

*Strona 40 w PDF*

Jeśli $`A\theta\to\lambda<\infty`$, $`t\to t_0<\infty`$, to $`\alpha\to1/2`$. Po wybraniu $`x/\theta\to X`$, $`|X|\le1`$, otrzymujemy

```math
 Q_u\to16t_0+2\lambda^2-4c_*\lambda X,\qquad c_*=1{,}104 .
```

Cały dysk graniczny leży ściśle wewnątrz (4). Istotnie po położeniu $`v_*=\Re X`$ lewa strona (4) po odjęciu prawej ma dolną granicę

```math
 16t_0+\left(P-2c_*\lambda v_*/P\right)^2+
              (2-4c_*^2/P^2)\lambda^2>0,
```

gdyż $`c_*\sqrt 2<P`$. Przy $`\lambda=0`$ zostaje $`16t_0+P^2`$. To kończy dowód osłony pasa przez wyczerpanie wszystkich podciągów.

**Sprawdzenie dokładnych wzorów.** Dodatkowy test w pliku endpoint.py obejmuje po 18 285 podstawień dla $`A=10^3,10^4,10^6`$, w tym $`\alpha=1/2`$. Sprawdza jednocześnie (4) i poniższą (13) bez obcinania szeregu rozwinięcia fazy w $`1/A`$. Szczegóły są w §15.

**Druga potrzebna nierówność.** Przy $`p_u=\sqrt{Q_u}-L`$, z pierwiastkiem o nieujemnej części rzeczywistej, pokażemy

```math
 {\cal L}:=\log|1-\beta(1+c x/A)/v|
        +\Re[(e^{-U}-e^{p_u})/A]
       \le\log\sin\theta-\kappa/A^2. \tag{13}
```

W punkcie cięcia pierwiastka obie wartości mają tę samą część rzeczywistą po potęgowaniu wykładniczym. W §10 uzyskaliśmy $`\Re e^{p_u}>0`$. Dla $`|x|\le\theta`$ mamy

```math
 \sin^2\theta-|1-\rho e^{-x}|^2
       =2\rho e^{-s}(\cos y-\rho\cosh s)\ge0. \tag{14}
```

Dla $`\theta<P`$ wynika to z $`\log\cos\sqrt{\theta^2-s^2}-\log\cos\theta\ge s^2/2`$ i $`\log\cosh s\le s^2/2`$, przez $`\tan v\ge v`$ i $`\tanh v\le v`$. Równość wymaga $`x=\pm\mathrm{i}\theta`$.

Dla kątów dążących do wnętrza $`(0,P)`$ potencjalny brak zapasu wymusza więc zbieżność do tych punktów. Po opuszczeniu ujemnego składnika $`-\Re e^{p_u}/A`$ poprawka rzędu $`1/A`$ do logarytmu w (14) ma współczynnik

```math
 \Re\left(\frac{(1-e^x)/2-c\rho x}{e^x-\rho}
             -\frac{1-e^x}{2e^x}+e^{-x}\right).
```

Dla $`x=\pm\mathrm{i}\theta`$ jest to $`\rho(1/2-c\theta/\sin\theta)`$. Zmniejszenie promienia do $`R_\theta`$ wnosi jeszcze $`-a(\theta)\cot\theta`$. Ściślej, w (14) podstawiamy najpierw $`X=x\theta/R_\theta`$, a następnie rozwijamy w przesunięciu $`x-X`$. Suma jest ujemna przez (12).

### 12. Granice kątów w oszacowaniu fazy

*Strona 41 w PDF*

**Gdy $`\theta\to0`$.** Przy $`X=x/\theta`$ mamy

```math
 \frac{1-\beta(1+c x/A)/v}{\sin\theta}=X+O(\theta+A^{-1}).
```

Potencjalny brak zapasu wymusza $`|X|\to1`$, skąd $`|e^x-\rho|\asymp\theta`$. Z powodu reszty $`O(|x|/A)`$ w (3) rozwinięcie logarytmu z §11 pozostaje jednostajne. Dokładniej, po podzieleniu licznika przez $`\theta`$ błąd po pierwszej poprawce jest $`O(A^{-2})`$. Współczynnik tej poprawki w fazie wynosi $`1/2-c+o(1)`$. Zmiana promienia wnosi $`-a(\theta)/\theta+o(1)`$, bo pochodna po skali promienia logarytmu $`|1-\rho e^{-x}|`$ dąży do 1. Suma jest ujemna z jednostajnym zapasem przez (12).

**Gdy $`\theta\to P`$ i $`\beta\to\infty`$.** Piszemy $`b_0=e^{-s}`$ i rozwijamy

```math
 {\cal L}\le\log|1-\rho e^{-x}|+\frac{\rho}{A}
 \Re\frac{(1-e^x)/(2e^x)-cx}{e^x-\rho}
       +\frac{b_0\cos y}{A}+O(A^{-2}).
```

Po podzieleniu przez $`\rho`$ tylko $`x\to\pm\mathrm{i}P`$ może sprawiać trudność. Niech $`J=\cos y-\rho\cosh s`$. Wtedy $`J\ge(a(P)+o(1))/A`$. Żeby to zobaczyć, stosujemy (14) z kątem $`R_\theta`$, co daje $`\cos y\ge\cos(R_\theta)\cosh s`$. Z (14) na kącie $`\theta`$

```math
 \log|1-\rho e^{-x}|-\log\sin\theta\le-\rho b_0 J/\sin^2\theta .
```

Łączymy ten składnik z $`b_0 J/A`$. Po podzieleniu przez $`\rho/A`$ ich łączna granica górna wynosi najwyżej $`-a(P)`$. Z pozostałej części $`b_0\cos y/A`$ pozostaje 1, zaś poprawka logarytmiczna ma granicę $`-1/2-cP`$ wzdłuż zbieżnego podciągu parametrów. Suma jest ściśle ujemna przez (12).

**Rozwinięcie dla ograniczonych przesunięć.** Dla rzeczywistego ograniczonego $`q`$ i $`\xi=v+q(1+cx/A)`$ mamy

```math
 p_*=-U+q+\frac{q(c+\alpha)x-\alpha q^2/2}{A}
              +O(|q|/A^2).
```

W tej formule używamy gałęzi w pobliżu $`L-U`$. Potrzebny będzie również przypadek małego $`q`$. W różnicy faz reszta jest wtedy podzielna przez $`q^2`$, bo $`v`$ jest dokładnym siodłem dla każdego $`A`$.

### 13. Ograniczone przesunięcia i pierwszy kontur

*Strona 42 w PDF*

Niech $`J_q=e^q-1-q`$. Rozwinięcie z §12 oraz $`e^{-U}/A=(1-U/L)/v`$ dają

```math
 \begin{aligned}
 \phi(\xi,w)-\phi(v,w)
 &=-J_q/v-q^2/(2v^2)\\
 &\quad+\frac{\alpha xJ_q-(c+\alpha)xq(e^q-1)+\alpha e^q q^2/2}{Av}
       +O(q^2/A^3).
 \end{aligned} \tag{15}
```

Jednostajność reszty także dla $`q=0`$ wynika z rozwinięcia analitycznego w $`1/A`$ na większym zwartym otoczeniu przedziału $`q`$ i dwukrotnego zerowania w zerze. Ponadto $`1/v=e^{-x}/A+(e^{-x}-e^{-2x})/(2A^2)+O(A^{-3})`$.

**Zakończenie (13).** Gdy $`\beta`$ pozostaje ograniczone, w (15) bierzemy $`q=-\beta`$, $`\beta\ge \tau_0`$. Wyraz rzędu $`1/A`$ wymusza $`x\to\pm\mathrm{i} P`$ w każdym potencjalnym kontrprzykładzie. Mamy wtedy $`A^2\Re(1/v)\ge\beta+a(P)+1/2+o(1)`$. Po odjęciu $`\log\sin\theta=-\beta^2/(2A^2)+O(A^{-4})`$ i pomnożeniu przez $`A^2`$ uzyskujemy osłonę z góry

```math
 \beta(1-e^{-\beta})(1-0{,}624P)
            -J_{-\beta}(a(P)+1/2-\alpha P)+o(1).
```

Jest ona ściśle ujemna z zapasem przez (12) i $`2J_{-\beta}\ge\beta(1-e^{-\beta})`$. Ostatnia nierówność wynika z wklęsłości $`1-e^{-x}`$ na dodatniej półosi przez całkowanie. Wszystkie przypadki (13) są już pokryte.

**Pierwszy kontur.** Na dysku $`|x|\le R_P`$ zamrażamy $`c`$ z $`\theta_0`$. Zaczynamy w $`q=-\tau_0`$ i idziemy do dużej stałej $`q=M_0`$ po odcinku z (15). Zachodzą

```math
 |\Im\sqrt Q|\le P-\kappa/A,\qquad
 \Re(\phi(\xi,w)-\phi(v,w))\le-\kappa q^2/A^2. \tag{16}
```

Dla pierwszej osłony w przypadku $`x\to\pm\mathrm{i}P`$ zapas po pomnożeniu przez $`A`$ jest co najmniej $`a(P)+1/2-\alpha P+0{,}624P q+o(1)`$. Dla drugiej, po podzieleniu przez $`q^2/A^2`$, granica górna wynosi najwyżej

```math
 \tfrac12-\frac{J_q}{q^2}(a(P)+1/2-\alpha P)
             -0{,}624P\,\frac{e^q-1}{q}.
```

Oba ilorazy są rosnące z ciągłym przedłużeniem w zerze. Wystarczy $`0<\tau_0\le0{,}01`$. Z dala od tych dwóch punktów wystarcza dominujący składnik $`-J_q\Re(1/v)`$.

### 14. Porównanie całek i osłona ogona

*Strona 43 w PDF*

Z prawego końca odcinka w (16) idziemy poziomo w $`\xi`$, dodając $`r\ge0`$. Moduł części urojonej pierwiastka maleje. Podajemy szczegóły kontroli nieograniczonej części drogi. Dla $`s=\Re x,\ y=\Im x`$ mamy $`\Re v=A e^s\cos y+O(1)`$, $`|\xi|\ge c_1(A+r)`$ z pewnym $`c_1>0`$. Stąd

```math
 \Re(1/\xi)\le C(A\cos y+1+M_0+r)/A^2 .
```

Na początku półprostej $`\Re p_*\ge M_0-P-1`$ i $`\cos(\Im p_*)\ge c_2(\cos y+1/A)`$. Druga nierówność wynika z rozwinięcia z §12. Blisko $`\pm\mathrm{i}P`$ przesunięcie o dodatnie $`M_0`$ zwiększa zapas, a poza tym otoczeniem działa ciągłość. Stałe można wybrać niezależnie od dużej ustalonej $`M_0`$, biorąc potem $`A`$ dostatecznie duże. Na półprostej $`d p_*/dr=L/\sqrt Q`$ ma część rzeczywistą co najmniej $`c_3/\sqrt{1+r/L}`$, a część urojoną przeciwnego znaku do $`\Im p_*`$. Zatem

```math
 \Re\frac{e^{p_*}}{A}\frac{dp_*}{dr}
 \ \ge\ \frac{c_4(A\cos y+1)}{A^2}
       \frac{\exp(M_0+c_5\min(r,\sqrt{Lr}))}{\sqrt{1+r/L}}.
```

Dla dostatecznie dużego stałego $`M_0`$ dominuje to pierwszą osłonę co najmniej dwukrotnie na całej półprostej, gdyż $`L\ge1`$. Spadek fazy jest co najmniej liniowy z szybkością $`c_6/A^2`$. Amplituda jest ograniczona przez $`C e^{Cr}`$, więc ogon jest wykładniczo mały względem (5).

Dla ścisłości, przy przejściu od tych nierówności do osłony całki mamy

```math
 \int_0^\infty \exp(-c_6 m r/A^2+Cr)\,dr\le 2A^2/(c_6m)
```

dla dużego $`A`$. Czynnik $`1/|\xi|`$ jest ograniczony przez $`C/A`$, natomiast moduł wyrażenia w (5) po wyłączeniu wykładnika jest porównywalny z $`1/\sqrt{mA}`$. Wystarcza zatem spadek fazy w samym punkcie połączenia, co najmniej $`\kappa M_0^2/A^2`$ przez (16). Na półprostej iloczyn $`e^{\Re p_*}\cos(\Im p_*)`$ nie maleje, więc również osłona pozostałych składników theta jest jednostajna.

**Porównanie z (5).** Na ograniczonym odcinku (16) suma po $`l\ge2`$ po wyłączeniu wykładnika pierwszego składnika jest $`O(e^{-c_7m/A^2})`$, bo $`\pi\Re e^{L+p_*}\ge c_8 m/A^2`$. Dla $`l=1`$ skracamy odcinek do $`[-\tau_0,\tau_0]`$ za koszt tego samego rzędu w błędzie względnym. Możemy przyjąć $`\tau_0=d`$ w §3, zmniejszając obie stałe. Chcemy obrócić krótki odcinek do kierunku $`e^{x/2}`$. Obracamy tylko całkę pierwszego składnika, analitycznego w stałym otoczeniu $`v`$.

### 15. Łączniki i korekty całki

*Strona 44 w PDF*

Na końcach krótkiego odcinka przechodzimy po łuku ze stałym modułem przesunięcia $`\eta=\xi-v`$ od kierunku $`1+cx/A`$ do $`e^{x/2}`$, a następnie zmieniamy długość w nowym kierunku. W kierunku ujemnym obracamy $`-\eta`$. Mamy

```math
 A(\phi(v+\eta,w)-\phi(v,w))=
 -\tfrac12 e^{-x}\eta^2+O(|\eta|^3+|\eta|^2/A),
```

także dla pochodnej po kącie reszty. Gdy $`|y|\le P-0{,}1`$, główny spadek jest jednostajny na całym łuku dla małego $`d`$. Przy $`P-0{,}1\le|y|\le P`$, na początku obrotu aż do kąta bezwzględnego $`0{,}1`$, część rzeczywista maleje z szybkością co najmniej stałej razy $`|\eta|^2`$, bo $`\sin(|y|-2|\arg(\pm\eta)|)`$ jest oddzielony od zera. Dalej cosinus jest oddzielony od zera z dodatniej strony. Z (16) wynika więc względny błąd $`O(e^{-\kappa m/A^2})`$ także na łącznikach. W szczególności pierwsza pełna całka z ruchomym końcem różni się względnie od (5) o tyle na $`|x|\le R_P`$.

**Kolejne zmiany.** Dzielimy zakres kątów na odcinki długości najwyżej $`A^{-7}`$, stosując na każdym dysk i koszt z mniejszego kąta. Zmiana (9) na odcinku to $`O(A^{-4})`$. Różnica całek jest całką po drodze końca $`u`$. Na każdym takim dysku (4) pozwala na tę operację, również dla złożenia z wcześniejszymi drogami. Przez (13) zmiana podzielona przez $`{\cal A}_0`$ ma moduł co najwyżej

```math
 \exp[-m(f(H)+\kappa'/A^2)] .
```

Do porównania bierzemy $`m-1`$ kopii różnicy faz. Pozostały wykładnik przy końcu ma moduł najwyżej 1. Na całej drodze $`\Re e^{\sqrt Q}\ge c/A`$, $`\Re\sqrt Q\ge0`$, $`\Re\sqrt Q\le L+C`$. Ostatnia osłona wynika z odejmowania $`2L\beta(1+cx/A)`$ w $`Q_u`$ i ograniczonej części urojonej pierwiastka. Stąd suma po $`l`$ w amplitudzie kosztuje najwyżej potęgę $`A`$, przez porównanie z $`\sum l^4 e^{-c(l^2-1)/A}`$. Pozostałe czynniki z (5), długość drogi $`O(A)`$ i $`1/\sin\theta`$ kosztują najwyżej $`m^C`$. Ich logarytm jest $`o(m/A^2)`$.

**Test punktowy.** W 54 855 podstawieniach użyto promienia wyznaczonego z dolnej granicy
$`\max(0{,}219\theta,\sin\theta/2-(c_0-0{,}003)\theta)\le a(\theta)`$.
Sprawdzano więc punkty na dysku co najmniej tak dużym jak wymagany. Najmniejsze zaobserwowane wartości $`A(P-|\Im\sqrt{Q_u}|)`$ i $`A^2(\log\sin\theta-{\cal L})`$ przekraczały odpowiednio $`0{,}0588`$ i $`8{,}79\cdot10^{-7}`$. To test wybranych punktów. Nie wyznacza progu $`A_0`$.

### 16. Od całki do znaków

*Strona 45 w PDF*

Przy $`\theta=A^{-3}`$ mamy $`|w|+|u|=O(A^{-2})`$. Przechodzimy od $`u`$ do zera po $`\tau u`$, $`1\ge\tau\ge0`$. Tu $`Q=16t+O(L/A^2)`$. Dla $`L\le3A`$ punkt jest o $`o(1)`$ od nieujemnej półosi, dla $`L>3A`$ mamy $`16t>L^2/3`$. W obu przypadkach pozostajemy w (4), a $`\Re\sqrt Q\le L-A+O(1)`$, bo $`4\sqrt t\le L-A`$. W (13) zastąpienie $`u`$ przez $`\tau u`$ zmniejsza składnik logarytmiczny i zwiększa drugi o co najwyżej $`O(e^{-A}/A)`$. Poprzednia osłona wystarcza więc także tutaj.

Wszystkie zmiany są względem $`{\cal A}_0`$ wykładniczo małe na kolejnych zagnieżdżonych dyskach. Ten sam wniosek obowiązuje dla zmian logarytmów z nieco mniejszą stałą w wykładniku. Przez odstęp $`R_\theta-r_\theta(0)\ge0{,}001 A^{-4}`$, różniczkowanie w (6) kosztuje najwyżej potęgę $`A`$. Stosujemy lemat z §§7–9 najpierw z $`\theta=P`$ do porównania z (5), a potem do $`O(A^7)`$ kolejnych zmian i ostatniego ruchu. Dla rzeczywistego $`x`$ blisko zera uzyskana całka jest wyjściową całką z §2, przez złożenie odcinków na osi. Zatem zgodne są też ich pochodne w zerze.

Oszacowanie (8) obowiązuje dla $`Z_i`$ w zerze i po każdej ustalonej liczbie pochodnych w $`x`$. Dla pochodnych stosujemy (8) na dysku o promieniu $`0{,}05`$ do $`{\cal A}_0`$, a do sumy małych zmian stosujemy osłonę Cauchy’ego z promieniem $`A^{-6}`$. Tak unikamy mnożenia błędu $`O(A^{-2})`$ przez odwrotność małego promienia. Ponieważ $`Z^a(h_i,0)\ge1/2`$, mamy $`Z_i(0)>0`$. Dla rzeczywistych danych $`F_1>0`$, a (6) daje indukcyjnie $`F_{i+1}>0`$. To daje (1) w ramach przedstawionego argumentu. Dopuszczalny $`Z_0`$ ma postać $`A_0 e^{2A_0}`$ z dostatecznie dużym $`A_0`$.

**Certyfikat (11).** Plik constants.py używa 100 bitów precyzji Arb. Dla każdego z 256 przedziałów $`[a,b]`$ w $`[0,P]`$ zastępuje $`K`$ przez dolną sumę prawostronną dla $`K(b)`$ z 1024 części, bo funkcja podcałkowa jest nierosnąca po $`u`$. Dla dwóch pozostałych składników bierze $`-\sin a/(2a)+c_0(a)`$, z ciągłym przedłużeniem. Najmniejsza uzyskana dolna granica po zaokrągleniu wynosi $`0{,}010134`$. Dla $`K(P)`$ uzyskano ponad $`0{,}22525`$.

### 17. Pozostałe stałe i zakres certyfikatu

*Strona 46 w PDF*

Dla drugiej linii (11) wystarcza przy $`\alpha=1/2`$ nieujemność

```math
 D_*(\theta)=P\sqrt2\sin(\theta/2)-\theta[1+(c_0(\theta)+0{,}003)\cos\theta].
```

Na pierwszych 4000 z 4096 równych odcinków $`[a,b]`$ program sprawdza dolną granicę $`D_*/\theta`$ przy użyciu malejącej funkcji $`\sin v/v`$ oraz $`c_0(b),\cos a`$. Na końcowych odcinkach sprawdza

```math
 D_*'\le P\cos(a/2)/\sqrt2-1+b(c_0(b)+0{,}003)\sin b<0.
```

Pominięte składniki pochodnej są niedodatnie. Ponieważ $`D_*(P)=0`$, kończy to certyfikat. Plik CSV tworzony przez program podaje przybliżenia do odczytu. Nierówności rozstrzyga kod z przedziałami.

**Rola obliczeń.** Przedziały w tym paragrafie oraz w §16 pokrywają wszystkie kąty. Skrypt constants.py wykonuje oba testy. Osobno skrypt algebra.py sprawdza rachunek symboliczny używany w rozwinięciach i dodatkowe tożsamości. Wzory określające $`K`$ i jego monotoniczność wykorzystujemy analitycznie.

Próby endpoint.py z §11 dotyczą skończenie wielu punktów. Służą wykrywaniu błędów w dokładnych wzorach na $`Q_u`$ i fazę. Żadna ekstrapolacja z tych prób nie jest przesłanką (1). Własności na wszystkich dyskach, także gdy $`t`$ dąży do zera wraz ze wzrostem $`m`$, wynikają z oszacowań i argumentów podciągowych w §§10–13.

**Wniosek do dalszego użycia.** Dla dostatecznie dużego $`A`$ zysk w oszacowaniu zmiany danych w §§7–9 ma rząd $`1/A`$ w normie operatora, a rezerwa w wykładniku fazy jest co najmniej rzędu $`1/A^2`$. Aby uzyskać oszczędność rosnącą z $`r`$, w części IV powracamy do poszczególnych zakresów kątowych. Najwięcej kosztuje zdjęcie wagi przy kątach bliskich zeru. Tam zachowamy silniejszy zapas rzędu $`1/A`$.

## IV. Wniosek

### 1. Rozszerzenie zakresu rzędów dla dużego z

*Strona 47 w PDF*

Korzystamy z wyniku III (1) i z oszacowań III §§2–17. Zachowujemy oznaczenia części III. Niech

```math
 L>4\sqrt t,\qquad A=\frac{L^2-16t}{2L},\qquad
 \pi e^L A=m,\qquad \alpha=A/L\in(0,1/2].
```

Mamy $`Ae^A\le z\le Ae^{2A}`$. W szczególności $`A\to\infty`$ dla $`z\to\infty`$. Rozszerzenie dla dostatecznie dużego $`A`$ to

```math
 \tau=1+\frac1{50 A\log A},\qquad
 F_j>0\quad(1\le j\le 1+\lfloor\tau m/2\rfloor). \tag{14}
```

**Zmiana siatki.** Tak jak w I (11) używamy $`N=\tau m`$, $`h_i=i/N`$ oraz $`\tau T_N`$. Dokładny czynnik przy logarytmie początkowym pozostaje $`1/m`$. W rozwiązaniu pomocniczym części III wstawiamy

```math
 Z^a(\tau h,x)=(1-\tau h)
  [1+b_*(\tau h)e^{-x}/A],\qquad
 b_*(h)=h/(1-h)-2\log(1-h).
```

To ten sam model co wcześniej, oceniony w $`i/m`$. Tożsamość $`[h(1-h)b_*(h)]''=6-2b_*(h)`$ zachodzi w otoczeniu $`[0,H]`$. Zmiana zmiennej w całce wprowadza dokładnie czynnik $`\tau`$, więc błąd podstawienia z §4 części III dalej wynosi $`O(A^{-2}+1/m)`$. Pomocnicza kontrakcja na 100 blokach z III §§5–6 ma stały zapas, który pozostaje dodatni przez ciągłość. Dostajemy na większych dyskach $`Z_i^0=Z^a(\tau h_i,x)+O(A^{-2})`$.

Promienie i funkcję $`f_\theta`$ z §§6–8 części III zostawiamy w zmiennej $`h=i/N`$. W III (10) zmieniamy $`b(h_i)`$ na $`b(\tau h_i)`$ i $`1-h_i`$ na $`1-\tau h_i`$. Argument $`r_\theta^0(h_i)`$ pozostaje bez zmian. W osłonie operatora dochodzi czynnik $`\tau`$. Obie zmiany kosztują względnie $`1+O(1/(A\log A))`$, jednostajnie także przy $`h=H`$, bo $`1-\tau h`$ jest oddzielone od zera. Zatem iloczyn norm

```math
 1-0{,}002/A+O(A^{-2})+O(1/(A\log A))
```

jest mniejszy od $`1-0{,}001/A`$ dla dostatecznie dużych $`A`$. Osłony liczby bloków oraz przejścia do supremum pozostają te same. Pozostaje dodatkowy koszt $`m(\tau-1)f_\theta(H)`$ przy zdejmowaniu wagi.

### 2. Kontrola dodatkowego kosztu w wykładniku

*Strona 48 w PDF*

Niech $`{\cal L}_{\rm III}`$ oznacza lewą stronę (13) części III dla tamtego końca całki, a $`D_{\rm III}=\log\sin\theta-{\cal L}_{\rm III}`$. Potrzebna jest nierówność

```math
 D_{\rm III}\ge\frac{-\log\sin\theta}{50 A\log A}+\frac{\kappa}{A^2}
                   \quad(A^{-3}\le\theta\le\theta_0). \tag{15}
```

Sama dolna granica $`\kappa/A^2`$ z podsumowania części III nie wystarcza do (15). Korzystamy z dokładniejszych rachunków w jego dowodzie. Oznaczamy $`\rho=\cos\theta`$, $`\beta=A\rho`$. Rozpatrujemy dowolny ciąg $`A\to\infty`$, wybierając podciągi z granicami kąta i $`\alpha`$.

**Kąty dążące do zera.** Z §§11–12 części III po normalizacji $`X=x/\theta`$ tylko $`|X|\to1`$ może dawać ograniczone $`A D_{\rm III}`$. W tym przypadku

```math
 \liminf A D_{\rm III}\ge\liminf(c-1/2+a(\theta)/\theta)
 \ge 0{,}104-0{,}5+0{,}497=0{,}101.
```

Rzeczywiście $`c=0{,}124-0{,}020\rho+1/2-\alpha`$ i $`a(\theta)/\theta=K(\theta)-0{,}003`$, gdzie $`K(0)=\int_0^{1/2}b_*(s)\,ds=1/2`$ przez ciągłość. Dolna granica wynika z rozwinięcia logarytmu po podzieleniu licznika przez $`\theta`$ oraz ze zmiany promienia. Nierówność (14) części III pozwala pominąć nieujemny spadek zerowego rzędu. Przy $`\theta\ge A^{-3}`$ mamy $`-\log\sin\theta\le3\log A+O(1)`$. Dodatkowy koszt w skali $`A`$ jest więc najwyżej $`0{,}06+o(1)`$.

**Kąty wewnętrzne.** Dla granicy w $`(0,P)`$ z III §§11–12 dostajemy $`\liminf A D_{\rm III}>0`$. W krytycznych punktach dolną granicę daje $`\rho(a(\theta)+c\theta-\sin\theta/2)/\sin\theta`$, dodatnia przez (12) części III. Koszt w skali $`A`$ dąży do zera.

**Kąty dążące do $`P`$.** Gdy $`\beta\to\infty`$, dowód w III §12 daje $`\liminf A D_{\rm III}/\rho>0`$, bo $`a(P)+cP-1/2>0`$. Natomiast $`-\log\sin\theta=O(\rho^2)`$. Gdy $`\beta`$ pozostaje ograniczone, używamy $`\beta\ge\tau_0>0`$ i osłony $`\kappa/A^2`$ z §13 części III. Koszt jest tu $`O(A^{-3}/\log A)`$. To wyczerpuje podciągi i daje (15) ze wspólnym $`\kappa>0`$.

### 3. Złożenie i przejście do wszystkich minorów

*Strona 49 w PDF*

Na ostatnim ruchu z III §16 spadek może zmniejszyć się co najwyżej o $`O(e^{-A}/A)`$. Podział kątów na części długości $`A^{-7}`$ zmienia koszt o $`O(A^{-4})`$, gdyż $`\cot\theta\le A^3`$. Zachowujemy zatem dodatni ułamek zapasu w (15). Przy pierwszym porównaniu całek z III §§13–15 mamy $`f_P=0`$. We wszystkich późniejszych krokach (15) pokrywa koszt $`Nf_\theta(H)`$ z pozostającym zapasem w wykładniku rzędu $`m/A^2`$. Koszt $`A^{10}+O(A^2\log^2m)`$ w logarytmie jest nadal $`o(m/A^2)`$. Indukcja z III §§7–9 daje (14).

**Najpierw ograniczenie $`2r-2`$.** Ustalamy dostatecznie duże $`A_0`$. Kładziemy

```math
 B=\max(96,A_0 e^{2A_0}).
```

Dla $`z\ge B`$ mamy $`A\ge A_0`$. Wystarcza pierwotna wersja części III z $`H=1/2`$. Dla $`z\le96`$ część II daje zakres do $`1+\lfloor0{,}5001m\rfloor`$. Dla $`96\le z\le B`$ stosujemy I (1). Bierzemy maksimum trzech progów liczby całkowań. Dostajemy na całej półosi wszystkie ścisłe znaki do $`1+\lfloor m/2\rfloor`$. Podstawienie $`m=2r-2`$ wystarcza dla rzędu $`r`$. Ten wniosek nie korzysta z §§1–2 części IV.

**Mocniejsza wersja.** Teraz wybieramy $`A_0`$ tak, by działało (14). Ponieważ $`A\le L/2\le(\log m)/2`$ dla dużych $`A`$, mamy

```math
 \frac{\tau}2\ge\frac12+\frac1{50\log m\,\log\log m}.
```

Dla dużych $`m`$ poprawka po prawej jest mniejsza niż $`\min(0{,}0001,\delta_B)`$, więc ten sam wniosek działa w pozostałych zakresach. Przy $`m=2r-\lfloor r/(16\log r\,\log\log r)\rfloor`$ mamy

```math
 m\left(\frac12+\frac1{50\log m\,\log\log m}\right)-r
 =\left(\frac1{25}-\frac1{32}+o(1)\right)
                \frac r{\log r\,\log\log r}>0 .
```

Część całkowita i dodatkowa jedynka zachowują wymagany zakres.

Dla $`f=I^mS`$ niezerowe wrońskiany $`f,f',\ldots,f^{(j-1)}`$ ustalają znaki wyznaczników na rosnących węzłach. Po zastosowaniu tego samego argumentu do przesunięć $`f(\cdot+y_i)`$ otrzymujemy ścisłe znaki wszystkich wymaganych minorów jądra sumy. Szczegóły podajemy na końcu. Wynika stąd I (2).

### 4. Od wrońskianów do minorów i zakres weryfikacji

*Strona 50 w PDF*

**Kryterium wrońskianowe.** Niech wszystkie początkowe wrońskiany $`g_1,\ldots,g_j`$ będą niezerowe. Wtedy $`g_1`$ nigdzie nie znika. Po podzieleniu przez $`g_1`$ i zróżniczkowaniu pozostałych ilorazów wrońskian długości $`l`$ nowej rodziny to stary wrońskian długości $`l+1`$ podzielony przez $`g_1^{l+1}`$. Wynika to z trójkątnej reguły Leibniza i rozwinięcia względem kolumny stałej. Gdyby nietrywialna kombinacja liniowa znikała w $`j`$ różnych punktach, po dzieleniu i użyciu twierdzenia Rolle’a otrzymalibyśmy co najmniej $`j-1`$ zer w krótszej rodzinie. Indukcja wyklucza tę możliwość. Znak wyznacznika ustala zlanie węzłów z dodatnim czynnikiem Vandermonde’a. Najpierw stosujemy to do kolejnych pochodnych $`f`$ w punktach $`x+y_i`$. Wynik po transpozycji jest wrońskianem rodziny przesunięć w punkcie $`x`$. Drugie zastosowanie daje żądany znak $`\epsilon_j`$ na obu ciągach węzłów.

W szczególności dla ściśle rosnących ciągów $`x_a,y_b\ge0`$, $`1\le a,b\le j\le r`$, dostajemy

```math
 (-1)^{j(j-1)/2}\det[f(x_a+y_b)]_{a,b=1}^{j}>0 .
```

Przy powtórzeniu węzłów wyznacznik znika. Po podstawieniu $`m`$ z §3 jest to dokładnie warunek z definicji, więc zachodzi I (2). Nie używamy monotoniczności warunku po $`m`$.

**Co sprawdzono.** W części I obliczenia Arb przy 96 i 180 bitach zamknęły te same podziały dla (5), (6) i (8) poprzez (9)–(10). Ponownie uruchomiono programy C++ i skrypty symboliczne z części II, testy stałych i tożsamości części III oraz testy punktowe z III §11. Pakiet zawiera kod, wersje zależności, dziennik i instrukcję odtworzenia.

**Granice weryfikacji.** Do niezależnego audytu pozostają w szczególności przejście od normy po indeksach do pojedynczego wiersza w I §14, jednolitość przy $`z\to0`$ w II §§1–2, przejścia konturowe i podciągi w III §§10–15 oraz zapas w (15). Programy nie formalizują tych kroków. Argument nie był sprawdzany w Lean.

**Znaczenie.** Proponowany wynik daje $`\limsup m_{\rm Sra}(r)/r\le2`$. Nie rozstrzyga dolnej granicy tego ilorazu, istnienia granicy ani hipotezy Riemanna. Współczynnik $`1/16`$ jest wyborem z zapasem. Nie wyznaczamy optymalnej stałej ani progu stosowalności.
