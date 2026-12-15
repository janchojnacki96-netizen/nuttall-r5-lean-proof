# Pełne rozwinięcie deficytu Sry

[Wersja ze składem matematycznym (PDF)](Sra_etap72.pdf) · [Źródło (TeX)](Sra_etap72.tex) · [Kod i instrukcja](README.md)

**Etap 72**  ·  15 grudnia 2026  ·  Projekt dowodu do niezależnego audytu

**Czy wystarczy przesunięcie w mianowniku?** Z etapu 71 dla $`\Delta(r)=2r-m(r)`$ wynikało przesunięcie $`L_r\mapsto L_r-\log y_0`$, gdzie $`L_r=\log\log r`$, $`y_0=\pi/(2\sqrt2)`$ oraz $`d=y_0-1`$. Dwa pierwsze wyrazy zgadzają się z tym przybliżeniem. Przy trzecim pojawia się dodatkowa ujemna poprawka.

**Twierdzenie warunkowe.** Niech $`X_r=L_r-\log y_0`$. Przy założeniach opisanych w §1, dla $`r\to\infty`$ przez liczby całkowite, zachodzi

```math
 \boxed{\displaystyle
 \frac{\Delta(r)\log r}{4r}
 =z(X_r)+O\left(\frac{(\log r)^{-1/40}}{L_r}\right),} \tag{1}
```

gdzie $`z(X)`$ jest dla $`X>0`$ jedynym dodatnim rozwiązaniem

```math
 Xz=\sqrt{y_0^2+z^2}-1-z\operatorname{arsinh}(z/y_0).
```

Funkcja $`z`$ ma zbieżny szereg w nieparzystych potęgach $`1/X`$. Z (19) otrzymujemy

```math
 z(X)=\frac{d}{X}-\frac{d^2}{2y_0 X^3}
       +\left(\frac{d^3}{2y_0^2}+\frac{d^4}{24y_0^3}\right)\frac{1}{X^5}
       +O(X^{-7}).
```

Błąd w (1) jest mniejszego rzędu niż dowolna ustalona potęga $`1/L_r`$. Otrzymujemy zatem wszystkie współczynniki w tej skali. Zbieżność dotyczy funkcji $`z`$. Wzór (1) zachowuje osobną resztę dla rzeczywistego minimum $`m(r)`$.

**Skąd pochodzi poprawka.** W dolnej granicy przesuwa się punkt najmniejszego zapasu na konturze. W górnej ten sam wyraz powstaje po uśrednieniu w zmiennej kwadratowej. Zgodność obu obliczeń daje (1). Argument nie zakłada RH. Wymaga niezależnej recenzji i nie został sformalizowany w Lean.

## Etap 72. Założenia

### 1. Jądro, znaki i zależności

*Strona 2 w PDF*

Dla $`t\ge0`$ oraz $`x_j=\pi j^2e^{4u}`$ oznaczmy

```math
 \Phi(u)=e^u\sum_{j\ge1}x_j(2x_j-3)e^{-x_j},\qquad
 S(t)=\Phi(\sqrt t),\quad If(t)=\int_t^\infty f(v)\,dv .
```

Niech $`a_m=I^m S`$ dla $`m\ge0`$ oraz $`a_{-k}=(-1)^k S^{(k)}`$ dla $`k>0`$. Liczba $`m(r)`$ jest najmniejszym całkowitym $`m\ge0`$ takim, że

```math
 \epsilon_j\det[a_m(u_i+v_k)]_{i,k=1}^j\ge0,\qquad
 \epsilon_j=(-1)^{j(j-1)/2},
```

dla $`1\le j\le r`$ i dwóch ściśle rosnących ciągów nieujemnych węzłów. Piszemy

```math
 F_j(m;t)=\epsilon_j\det[a_{m-i-k}(t)]_{0\le i,k<j},\quad F_0=1 .
```

Dla $`m\ge m(r)`$ te wyznaczniki są nieujemne do $`j=r`$ przez całkowanie i zlanie węzłów. Odwrotnie, ścisłe znaki na całej półosi do $`j=r`$ na poziomie $`m`$ dają $`m(r)\le m`$.

**Zależności w wersji 0f55e47.** Przyjmujemy z etapu 65 kryterium IV §4, wyniki I (1) i II (1) dla ograniczonego parametru $`m/(\pi e^{4\sqrt t})`$, rozwiązanie pomocnicze, osłony operatora oraz pierwszego konturu z III. Korzystamy z ich rozwinięć w etapach 66 i 70 §§2–13. W §§4–9 sprawdzamy zmiany wymagane przez nowy wybór parametrów, w tym kontrolę pochodnych.

Z etapów 69–71 wykorzystujemy tożsamości wielomianowe i całkowe, parzystość $`\Phi`$ w pasie i transformację theta wraz z osłonami. W §§9–20 ponownie wyprowadzamy oszacowania zależne od długości przedziału, szerokości pasma i przesunięcia poziomu. Sam wynik końcowy etapu 71 nie jest przesłanką (1).

## Etap 72. Równanie

### 2. Skale i dokładność potrzebna w wykładniku

*Strona 3 w PDF*

Ustalamy stałe

```math
 b=\pi/8,\quad\sigma=2\sqrt2,\quad P=\pi/2,\qquad
 y_0=\sigma b=P/\sqrt2,\quad d=y_0-1 .
```

Niech dla $`X>0`$ oraz $`v\ge0`$

```math
 \mathcal F(v)=\sqrt{y_0^2+v^2}-1-v\operatorname{arsinh}(v/y_0),
 \qquad \mathcal R_X(v)=\mathcal F(v)-Xv .
```

Mamy $`\mathcal F(0)=d>0,\ \mathcal F'(v)=-\operatorname{arsinh}(v/y_0)`$. Zatem $`\mathcal R_X`$ jest ściśle malejąca z pochodną co najwyżej $`-X`$. Jej jedyne dodatnie zero $`z(X)`$ spełnia

```math
 0<z(X)<d/X,\qquad z(X)\sim d/X,\quad
 z'(X)=-\frac{z(X)}{X+\operatorname{arsinh}(z(X)/y_0)}
```

gdzie równoważność dotyczy $`X\to\infty`$. Dla dużego $`a`$ oznaczamy

```math
 \ell_a=\log a,\quad \delta_a=a^{-1/40},\quad
 X(a)=\log(2a/y_0),\quad z_a=z(X(a)).
```

**Rząd.** Niech $`\pi A_m e^{2A_m}=m`$ dla $`m>0`$ oraz

```math
 \begin{gathered}
 n=r-1,\qquad M=2n,\qquad A=A_M,\\
 \ell=\ell_A,\quad\delta=\delta_A,\quad\nu=M/A,\quad w=4M/A^2 .
 \end{gathered}
```

Ponieważ $`\nu=\pi e^{2A}`$, każda ustalona potęga $`A`$ jest mniejszego rzędu od każdej dodatniej potęgi $`\nu`$. Celem jest

```math
 \left|\Delta(r)/\nu-z_A\right|\le 41\delta/\ell \tag{2}
```

dla dostatecznie dużego $`n`$. Wystarczy więc w kluczowym porównaniu zachować błąd $`o(\nu\delta)`$ w wykładniku. Przesunięcie argumentu o $`10\delta/\ell`$ zmienia $`\mathcal R_{X(A)}`$ co najmniej o $`10\delta`$. Wykładnik $`1/40`$ wybrano z zapasem.

### 3. Miejsce najmniejszego zapasu

*Strona 4 w PDF*

Przy $`y>0`$ rozważmy

```math
 c_*(y)=\frac{y_0^2+y^2}{2y}-1
       =d+\frac{(y-y_0)^2}{2y}.
```

W §6 pokażemy, dlaczego na odcinku $`y\le y_0`$ taką wartość można osiągnąć z dowolnie małą stratą zależną od $`a`$. Dla $`v\ge0`$ zachodzi dokładnie

```math
 \min_{y>0}\{c_*(y)+v\log(y/y_0)\}=\mathcal F(v). \tag{3}
```

Istotnie pochodna po $`y`$ to $`(y^2+2vy-y_0^2)/(2y^2)`$. Zmienia znak z ujemnego na dodatni w

```math
 y_-(v)=\sqrt{y_0^2+v^2}-v
       =y_0 e^{-\operatorname{arsinh}(v/y_0)} .
```

Podstawienie daje (3). Dla małych $`v>0`$ minimum leży między $`1/10`$ a $`y_0`$. Po prawej od $`y_0`$ wolno nawet zastąpić $`c_*(y)`$ stałą $`d`$, gdyż wtedy wartość pozostaje co najmniej $`d`$.

**Znaczenie dla granicy dolnej.** Przy koszcie $`v\log 2`$ na promieniu i koszcie $`v(\ell_a-\log y)`$ na kącie pozostaje

```math
 c_*(y)-v\log2-v(\ell_a-\log y)
 \ge \mathcal R_{X(a)}(v).
```

Dla $`v=z_a-10\delta_a/\ell_a`$ prawa strona jest co najmniej $`10\delta_a`$.

**Druga strona.** W §15 wystąpi liczba $`y_+(v)=\sqrt{y_0^2+v^2}+v`$, zatem $`y_+y_-=y_0^2`$. Wzrost logarytmu normalizacji okna da w oszacowaniu transformaty dokładnie $`\mathcal F(v)-d`$. Ponieważ

```math
 \mathcal F(v)-d=-\int_0^v\operatorname{arsinh}(q/y_0)\,dq
                 =-\frac{v^2}{2y_0}+O(v^4),
```

utrzymanie punktu $`y=y_0`$ traci wyraz niezbędny w trzecim współczynniku.

## Etap 72. Dolna granica

### 4. Promienie i krok kontrakcji

*Strona 5 w PDF*

Dla $`m>0,\ t\ge0`$ używamy siodła z III §2

```math
 m=\pi a e^L,\qquad 16t=L^2-2La,\quad \alpha=a/L\in(0,1/2].
```

W §§4–8 zakładamy $`a`$ dostatecznie duże. Kładziemy

```math
 p=z_a-10\delta_a/\ell_a,\quad \tau=1+p/a,\quad N=\tau m,\qquad
 \varepsilon=p\log2+2\delta_a.
```

Mamy $`p>0,\ p\ell_a\to d`$. Dla $`s\in[0,1/2]`$ i $`a^{-3}\le\theta\le P`$ przyjmujemy jak w etapie 71 §3

```math
 \begin{aligned}
 B(s)&=s/(1-s)-2\log(1-s),\quad D=\tfrac12\cot\theta,\\
 r^0(s)&=\arcsin((1-2s)\sin\theta),\qquad 0\le s\le1/2,\\
 a_s&=1-\frac{B(s)(1-r^0(s))_+}{2a}
                  +\frac{p/(2(1-s))+\delta_a}{a},\\
 r(h)&=a^{-6}+\int_h^{1/2}\frac{a_s\,ds}{\sqrt{s(1-s)+D^2}} .
 \end{aligned}
```

Jak w etapie 70 §3 przyjmujemy

```math
 K(\theta)=\frac12\int_0^1 B\left(\frac{1-\sin(u\theta)/\sin\theta}{2}\right)
                 (1-u\theta)_+\,du,\quad R_\theta=\theta[1-(K(\theta)-\varepsilon)/a].
```
 Podstawienie $`u=r^0(s)/\theta`$ daje $`s\le(1-u)/2`$. Z całki $`1/(1+u)`$ na $`[0,1]`$ wynika

```math
 R_\theta-r(0)\ge \theta\delta_a/a-a^{-6}
                    \ge\theta\delta_a/(2a).
```

Promienie są niemalejące po $`\theta`$ i pozostają na dyskach z III §§5–6. W rachunku etapu 70 §§5–7 otrzymujemy na każdym bloku z $`s=i/N`$

```math
 \frac{\tau(1-s)}{1-\tau s}
 \frac{1-B(\tau s)(1-r^0(s))_+/a}{a_s^2}+O(a^{-2})
 =1-2\delta_a/a+O(a^{-2})\le1-\delta_a/a .
```

Wyrazy z $`p/(1-s)`$ kasują się dokładnie w pierwszym rzędzie. Reszta jest jednostajna, bo $`p`$ jest ograniczone, a wahania $`r^0`$ na bloku są $`O(1/a)`$.

### 5. Kontur z ruchomym miejscem kontaktu

*Strona 6 w PDF*

Koszt absorpcji w §4 wynosi $`O(a/\delta_a)`$ na blok. Przy $`O(a^2\log m)`$ blokach i przejściach kosztujących $`m^{O(1)}`$ logarytm kosztu po zdjęciu wag jest ograniczony przez

```math
 N f_\theta(1/2)+a^{10}+O(a^2\log^2 m)
 =N f_\theta(1/2)+o(m/a^2),\quad f_\theta(1/2)=-\log\sin\theta .
```

Tu $`m\ge\pi a e^{2a}`$. Odstęp dysków z §4 kosztuje $`O(a^4/\delta_a)`$ na pochodną. Pozostaje zapewnić odpowiedni spadek fazy.

Ustalmy $`\rho=\cos\theta,\ y=a\theta,\ \theta_1=a^{-1/8},\ y_b=1/10`$. Zachowujemy $`\theta_0=\arccos(\tau_0/a)`$ oraz $`c_0(\theta)=0{,}124-0{,}020\rho`$ z etapu 70. Dla $`|x|\le R_\theta`$ kładziemy

```math
 \begin{aligned}
 U&=x+[(e^{-x}-1)/2+\alpha x]/a,\quad v=a(1-U/L)e^U,\\
 u&=v-a\rho(1+cx/a),\qquad Q=(L-U)^2-2La\rho(1+cx/a).
 \end{aligned}
```

Przy zmniejszaniu kąta od $`\theta_0`$ do $`a^{-3}`$ wybieramy

```math
 c=\begin{cases}
 c_0(\theta)+1/2-\alpha &\theta_1\le\theta\le\theta_0,\\
 d-\delta_a+1/2-\alpha & y_0/a\le\theta\le\theta_1,\\
 \min\{1,c_*(y)-\delta_a+1/2-\alpha\}& y_b/a\le\theta\le y_0/a,\\
 1 &a^{-3}\le\theta\le y_b/a .
 \end{cases} \tag{4}
```

Przy $`\theta_1`$ wykonujemy liniowe przejście przy stałym kącie. Pozostałe granice są ciągłe, bo $`c_*(y_0)=d`$, zaś $`c_*(y_b)>1`$. Na nowym odcinku pochodna po $`\theta`$, gdzie istnieje, jest $`O(a)`$, a długość przedziału wynosi $`O(1/a)`$. Cała droga końca $`u`$ nadal ma długość $`O(a)`$.

### 6. Jednostajny zapas w dziedzinie theta

*Strona 7 w PDF*

Chcemy $`|\Im\sqrt Q|\le P-\kappa/a`$ z pewnym $`\kappa>0`$. Powyżej $`\theta_1`$ i poniżej $`y_b/a`$ działają odpowiednio III §§10–13 i etap 70 §9, bo $`\varepsilon<0{,}003`$ dla dużych $`a`$. Dla $`y_0/a\le\theta\le\theta_1`$, także na łączniku, etap 70 §8 daje

```math
 |\Im\sqrt Q|\le
 \frac{(1+c\rho+O(1/a))\theta}{\sqrt{1-2\alpha\rho}} .
```

Przy $`\alpha=1/2`$ osłona wynosi najwyżej $`P-\sqrt2\,\delta_a+O(\theta_1^2+1/a)`$, przy $`\alpha=0`$ jest $`O(\theta_1)`$. Wklęsłość pierwiastka w mianowniku i afiniczna osłona licznika dają wynik pomiędzy końcami.

**Odcinek $`y_b\le y\le y_0`$.** Gdy $`t\to\infty`$, mamy $`|\Im\sqrt Q|\to0`$, gdyż dla $`L\le3a`$ zachodzi $`Q=16t+O(1)`$, a dla $`L>3a`$ mamy $`16t>L^2/3,\ Q=16t+O(L/a)`$. Dla ograniczonego $`t`$ piszemy $`H=x/\theta,\ |H|\le1,\ C=1+c`$. Mamy $`L=2a+O(1/a)`$ i

```math
 Q=16t+2y^2-4CyH+O(1/a),\qquad
 C\le\frac{y_0^2+y^2}{2y}-\delta_a+O(a^{-2}).
```

Ponieważ $`Cy\le y_0^2=P^2/2`$, przy $`q=\Re H`$ dostajemy

```math
 \begin{aligned}
 \Re Q+P^2-\frac{(\Im Q)^2}{4P^2}
 &\ge P^2+2y^2-4Cyq-\frac{4C^2y^2}{P^2}(1-q^2)-O(1/a)\\
 &\ge 4y\delta_a-O(1/a).
 \end{aligned}
```

Minimum wypada w $`q=1`$. Dla $`\sqrt Q=u_1+\mathrm{i} u_2`$ lewa strona jest równa $`(P^2-u_2^2)(1+u_1^2/P^2)`$. Przy ograniczonym $`t`$ także $`u_1`$ jest ograniczone. Rozdzielenie podciągów dowodzi żądanego zapasu.

### 7. Spadek fazy na całej drodze

*Strona 8 w PDF*

Piszemy jak w etapie 70 §9, z $`\Re\sqrt Q\ge0`$,

```math
 G=\log\sin\theta-\log|u/v|-
       \Re(e^{-U}-e^{\sqrt Q-L})/a .
```

Dla $`u=0`$ przyjmujemy $`G=+\infty`$. Z etapu 70 (6) mamy dla małych kątów $`aG\ge c-\varepsilon-O(\theta+1/a)`$, jednostajnie przy ograniczonym $`c`$. Chcemy

```math
 G\ge(\tau-1)f_\theta(1/2)+\kappa/a^2. \tag{5}
```

**Zakres decydujący.** Dla $`y_b/a\le\theta\le\theta_1`$ na drodze poniżej łącznika mamy $`\theta_1=o(\delta_a)`$ oraz

```math
 a(\tau-1)f_\theta(1/2)=p(\ell_a-\log y)+O(p\theta_1^2).
```

Gdy $`y\le y_0`$ i w minimum z (4) wybieramy drugi argument, z §3 otrzymujemy

```math
 aG-p f_\theta(1/2)
 \ge \mathcal R_{X(a)}(p)-3\delta_a-o(\delta_a)
 \ge 6\delta_a .
```

Dla $`y\ge y_0`$ używamy w tym rachunku $`d`$ zamiast $`c_*(y)`$, co jest dozwolone przez §3. Dla $`c=1`$ przy $`y_b\le y\le y_0`$ mamy stały zapas, bo koszt dąży do $`d`$. Niżej aż do $`a^{-3}`$ wystarcza $`3d<1`$.

**Łącznik i wyższe kąty.** Dla $`\theta\ge\theta_1`$ przy $`\theta\to0`$ koszt w skali $`a`$ wynosi co najwyżej $`d/8+o(1)`$, a $`c\ge0{,}104`$, także na łączniku. Gdy kąt ma dodatnią granicę, stosujemy etap 70 §10 na dyskach z $`\varepsilon<0{,}003`$. Dla $`\theta\to P`$ koszt bez skalowania to $`O(\rho^2/(a\ell_a))`$. Przy $`a\rho\to\infty`$ wystarcza zapas rzędu $`\rho/a`$. Przy ograniczonym $`a\rho\ge\tau_0`$ wystarcza zapas rzędu $`a^{-2}`$. Daje to (5).

### 8. Znaki, pochodne i powrót do rzędu

*Strona 9 w PDF*

W etapie 70 §11 pierwszy kontur wymaga jedynie dysku nie większego od tego z III i zachowanego $`c`$ przy $`\theta_0`$. Dalej dzielimy ruch w kącie na części długości do $`a^{-7}`$, przy łączniku i zmianach wzoru robimy osobne cięcia. Zmiana $`f_\theta(1/2)`$ na kroku jest $`O(a^{-4})`$. Z §§5–7 oraz III §§15–16 zmiana całki względem rozwiązania pomocniczego jest ograniczona przez

```math
 \exp[-Nf_\theta(1/2)-\kappa' m/a^2].
```

Osłona używa $`m-1`$ kopii różnicy faz. Zapas w pasie i $`\Re\sqrt Q\le L+C`$ wystarczają na sumę po składnikach theta. Przy końcowym ruchu do $`u=0`$ tracimy w fazie $`O(e^{-a}/a)`$. Koszty z §§4–5 i $`O(a^7)`$ ruchów pozostawiają błąd wykładniczo mały, również po każdej ustalonej liczbie pochodnych w zerze, gdzie promień jest co najmniej $`a^{-6}`$.

Dostajemy zatem (3) etapu 70 wraz z pierwszą pochodną do $`i=\lfloor m(1+p/a)/2\rfloor`$ włącznie. Błąd modelu $`O(a^{-2})`$ różniczkujemy osobno na stałym dysku. W tym zakresie mamy $`F_{i+1}>0`$. Dokładniej, przy $`W=a-U+U^2/(2L)-v`$ i $`k=8/L`$, definiujemy $`Z_i`$ przez

```math
 \left(\frac{F_{i+1}F_{i-1}}{F_i^2}\right)(m;t+W/k)
     =i m k^2 W_x^{-2}Z_i(x),\qquad i\ge1 .
```

W zerze $`Z_i(x)=(1-i/m)(1+B(i/m)e^{-x}/a)+O(a^{-2})`$ w sensie wartości i pierwszej pochodnej po $`x`$.

**Globalnie.** Niech $`J(a)=(z_a-10\delta_a/\ell_a)/a`$. Jest ostatecznie dodatnia i malejąca przez §2, bo $`a\,d(z_a-10\delta_a/\ell_a)/da=O(\ell_a^{-2})`$. Mamy $`a\le A_m`$ i $`m/(\pi e^{4\sqrt t})\le a e^{2a}`$. Jak w etapie 70 §12 dla ograniczonego ilorazu działa stały zapas I–II. Zatem na całej półosi dostajemy znaki do $`1+\lfloor m(1+J(A_m))/2\rfloor`$.

Dla $`m=2r-\lfloor\nu(z_A-20\delta/\ell)\rfloor`$ mamy $`m\le M,\ m/M=1+O(1/(A\ell))`$. Stąd $`mJ(A_m)\ge mJ(A)\ge2r-m`$. Przez §1

```math
 \Delta(r)\ge \nu(z_A-20\delta/\ell)-1 . \tag{6}
```

## Etap 72. Górna granica

### 9. Dwa bliskie poziomy całkowania

*Strona 10 w PDF*

Wybieramy

```math
 \begin{aligned}
 h_0&=2\lfloor\nu(z_A-20\delta/\ell)/2\rfloor,\quad
 h=\lceil\nu(z_A+10\delta/\ell)\rceil,\quad m_0=M-h_0,\\
 s&=h-h_0,\qquad S_*=s+1,\qquad T=\delta^{-8}.
 \end{aligned}
```

Zatem $`s=30\nu\delta/\ell+O(1)=o(\nu\delta)`$. Dla $`j,m`$ całkowitych piszemy

```math
 {\cal D}_a=\{0\le j\le n,\quad m_0-2a\le m\le m_0,\quad
 m-j\ge n-h_0-a\}.
```

W tym zapisie indeks $`a`$ to szerokość obszaru. Załóżmy dla sprzeczności na podciągu rzędów

```math
 F_j(m;t),F_{j+1}(m;t)\ge0\qquad
 ((j,m)\in{\cal D}_{S_*},\ 0\le t\le T). \tag{7}
```

**Zakres znany z §8.** Dla $`m_0-2S_*\le m\le m_0`$ i $`0\le t\le T`$ siodło z §4 spełnia

```math
 a=A_m+O(T/A),\quad A_m=A+O(1/(A\ell)),\quad
 m J(a)/\nu=z_A-10\delta/\ell+o(\delta/\ell).
```

Pierwsze dwa oszacowania wynikają z $`a=L/2-8t/L`$, $`L+\log a=\log(m/\pi)`$ i $`T=o(A^2)`$. Ostatnie wynika z §2 i $`m/M=1+O(1/(A\ell))`$. W szczególności $`mJ(a)>h_0`$. Do $`i=q_m=\lfloor(m+h_0)/2\rfloor`$ mamy ścisłe znaki $`F_{i+1}>0`$ i osłony pochodnych.

Niech $`E_T=(1+T)/A^2,\ w_m=4m/A_m^2,\ u=i/m`$. Dla $`P_i=w^{m-2i}F_{i+1}/F_i,\ B_i=P_i/P_{i-1},\ D_i=-w^{-1}\partial_t\log P_i`$ z rachunku etapu 71 §7 przy tych osłonach

```math
 \begin{aligned}
 B_i&=(w_m/w)^2 u(1-u)[1+(B(u)-1)/A_m+O(E_T)],\\
 D_i&=(w_m/w)[1-2u+(2u-(1-2u)\log(1-u))/A_m+O(E_T)] .
 \end{aligned} \tag{8}
```

W $`B_i`$ bierzemy $`i\ge1`$. Zmiana skali $`8m/(La)=w_m(1+O(E_T))`$ i sumowanie przyrostów $`D_i`$ z błędem $`O(E_T/m)`$ dają wskazaną zależność od $`T`$.

### 10. Straty w porównaniu wielomianów

*Strona 11 w PDF*

Stosujemy funkcjonał $`{\cal L}_m^t(X^i)=w^{m-i}a_{m-i}(t)`$. Wielomian moniczny ortogonalny $`Q_j^{m,t}`$ ma podpisaną normę $`(-1)^j P_j(m;t)`$. Pracujemy na gęstym zbiorze ścisłych znaków w (7) jak w etapie 69 §2.

**Normy.** Dla $`q=\lfloor m/2\rfloor`$ rachunek etapu 69 §5 daje

```math
 \log P_q\le-\nu+O(\log M+M E_T+|M-m|/A)
             =-\nu+o(\nu\delta).
```

Używamy $`a_m(t)\le a_m(0)`$, osłony $`\log(w_m^m a_m(0))=m-m/A_m+O(\log m)`$ z etapu 70 §13 oraz $`\int_0^{1/2}(B(u)-1)\,du=0`$. Błąd $`M E_T=O(\nu\delta^{32})`$. Dla kolejnych $`h_0/2`$ indeksów mamy $`B_i=(1/4)(1+O(1/A))`$ przez (8). Stąd

```math
 P_{q_m}\le\exp[-\nu-h_0\log2+o(\nu\delta)] . \tag{9}
```

Cofanie do $`j\le q_m`$ dodaje najwyżej $`C(n-j)`$ w wykładniku. Dla $`j<m/4`$ wystarcza osłona $`e^{CM}`$ z (8) i normy początkowej.

**Porównanie.** Niech $`R_j(m;t)=(-1)^jQ_j^{m,t}(-1),\ R_j^*=R_j(m_0;0)`$. Dla $`j\le q_m`$ mamy rekurencję

```math
 R_{i+1}=(1+D_i)R_i+B_iR_{i-1},\qquad R_0=1,\ B_0=0 .
```

Niezerowe współczynniki są dodatnie i zmieniają się względem $`m_0,0`$ względnie o $`O(S_*/M+E_T)`$ przez (8), również dla małych $`i`$, gdyż w $`B_i`$ porównujemy $`i/m`$ z $`i/m_0`$. Po $`n`$ krokach koszt w logarytmie wynosi $`O(S_*+ME_T)=o(\nu\delta)`$. Stąd $`R_j=e^{o(\nu\delta)}R_j^*`$. Stosunki sąsiednich $`R_j^*`$ są ograniczone z góry i oddzielone od zera przez $`1+D_i\ge1/2`$ i ograniczoność $`B_i,D_i`$.

### 11. Reszta dla ustalonego wielomianu

*Strona 12 w PDF*

Dla $`2j>m+h_0`$ używamy etapu 71 (6) i §9. Przy pominiętym $`t`$ są to wzory

```math
 \begin{aligned}
 R_j(m)&=R_{j-1}(m-1)+
           \frac{P_{j-1}(m-1)}{P_{j-1}(m)}R_{j-1}(m),\\
 R_j(m)&=R_j(m-1)+
           \frac{P_j(m)}{P_{j-1}(m-1)}R_{j-1}(m-1).
 \end{aligned}
```

Pierwsza tożsamość daje $`R_j>0`$ na większym obszarze (7), druga daje $`R_j(m;t)\le R_j(m_0;t)`$. Na $`{\cal D}_s`$ punkt $`(j,m-1)`$ jest w $`{\cal D}_{S_*}`$, więc

```math
 P_j(m;t)/R_j(m;t)\le P_{j-1}(m-1;t)/R_{j-1}(m-1;t).
```

Koniec porównania ma stopień $`p=m-j+h_0\ge n-s`$ i poziom $`2p-h_0`$. Przez (9) i $`j-p\le s`$ otrzymujemy na całym $`{\cal D}_s`$

```math
 R_j\ge e^{-o(\nu\delta)}R_j^*,\qquad
 P_j\le e^{-\nu-h_0\log2+o(\nu\delta)+C(n-j)} .
```

Niech $`Q=Q_n^{m_0,0}`$ i $`g(t)={\cal L}_{m_0}^t(Q^2)`$. Twierdzimy, że jednostajnie

```math
 |g^{(j)}(t)|\le w^j e^{-\nu-h_0\log2+o(\nu\delta)}
       \quad(0\le j\le s,\ 0\le t\le T). \tag{10}
```

W rozkładzie $`Q=\sum_i c_i Q_i^{m_0,t}`$ różniczkowanie ortogonalności daje $`|c_i|\le(CwT)^{n-i}/(n-i)!`$ jak w etapie 71 §10. W zmianie $`Q_i^{m_0,t}=\sum_k U_{ik}Q_k^{m_0-j,t}`$ mamy $`0\le i-k\le j`$ i

```math
 \sum_k|U_{ik}|R_k(m_0-j;t)=R_i(m_0;t).
```

Wszystkie punkty są w $`{\cal D}_s`$. Stąd $`|U_{ik}|\le e^{o(\nu\delta)}`$, bo $`s=o(\nu\delta)`$. Dla dowolnego stałego $`C'>C`$

```math
 \sum_k e^{C'(n-k)}\left|\sum_i c_iU_{ik}\right|
 \le(s+1)e^{o(\nu\delta)+C's+CwT e^{C'}}=e^{o(\nu\delta)} .
```

Tu $`wT=4\nu\delta^{32}`$. Stosując osłonę $`P_k`$ do podpisanej sumy kwadratów na poziomie $`m_0-j`$, otrzymujemy (10), także przez ciągłość w uprzednio pominiętych punktach.

## Etap 72. Aproksymacja

### 12. Wszystkie całkowania w reszcie

*Strona 13 w PDF*

Ustalmy $`q_0=m_0/2`$. Dla $`q_0\le q\le n`$ niech $`J_q`$ oznacza mnożenie przez $`X`$ modulo $`w^q Q_q^{m_0,0}(X/w)`$ w bazie monicznych wielomianów ortogonalnych w tej naturalnej skali. Piszemy

```math
 \begin{aligned}
 \chi_q(z)&=\det(1-zJ_q),\quad {\cal T}_q(f)=a_{m_0}(0)[f(J_q)]_{00},\\
 S_q^*(t)&=\sum_{i\ge0}{\cal T}_q(X^{m_0+i})(-t)^i/i!,\\
 V f(t)&=-\int_0^t f(x)\,dx,\quad p(z)=\chi_n(z)^2,\quad
 {\cal B}=p(V)^{-1}.
 \end{aligned}
```

Odwrotność jest dana szeregiem $`1/p`$ podstawionym w $`V`$, zbieżnym na każdym skończonym odcinku lub dysku o środku zero dzięki $`\|V^i\|\le R^i/i!`$. Dla wielomianu Taylora $`P_g`$ stopnia do $`s-1`$ w zerze kładziemy

```math
 E(u)=S_n^*(u^2)+w^{h_0}({\cal B}V^{h_0}P_g)(u^2).
```

Etap 71 §§11–12 daje dokładnie na osi

```math
 \Phi(u)-E(u)=(-1)^s w^{h_0}({\cal B}V^h g^{(s)})(u^2) . \tag{11}
```

Istotna jest tu równość $`h=h_0+s`$. Przy $`q=n`$ funkcjonał $`{\cal T}_n`$ odtwarza momenty do stopnia $`2n-1`$. Dlatego pierwsze $`h_0`$ pochodnych od rzędu zero różnicy $`S-S_n^*`$ znikają w zerze. Pełne porównanie współczynników daje $`p(V)(S-S_n^*)=w^{h_0} V^{h_0}g`$, skąd (11).

Ponadto $`S_{q+1}^*(u^2)-S_q^*(u^2)`$ jest dla $`q_0\le q<n`$ wyrazem stałym w $`z`$ wyrażenia

```math
 \frac{(-1)^q P_q(m_0;0)(wz)^{2q-m_0}e^{-u^2/z}}
      {\chi_q(z)\chi_{q+1}(z)} .
```

To etap 71 (9). W powyższych tożsamościach nie ma ograniczenia na rozmiar $`T`$.

### 13. Wzrost na powiększonym prostokącie

*Strona 14 w PDF*

Pokażemy dla funkcji całkowitej $`E`$

```math
 |E(u)|\le e^{\sigma\nu|\Im u|+o(\nu)}
                     \qquad(|u|\le2\sqrt T). \tag{12}
```

Z (8), sumując przekątną i sprzęgając przez $`\operatorname{diag}(w^{-i})`$ jak w etapie 69 §9, mamy dla $`q_0\le q\le n`$

```math
 \operatorname{tr}J_q=\nu^2(1+O(1/A)),\qquad
 \max_{\lambda\in{\rm spec}(J_q)}|\lambda|=O(\nu/A).
```

Stosujemy okrąg $`|z|=\max(|u|,\delta)/(\sqrt2\,\nu)`$. Dla iloczynu $`\chi_q\chi_{q+1}`$ i dla $`\chi_n^2`$ logarytm odwrotności jest równy

```math
 2\nu^2z+O(\nu T/A).
```

Rzeczywiście $`|z\lambda|=O(\sqrt T/A)`$, a suma błędów kwadratowych jest $`O(nT/A^2)`$. Maksimum części rzeczywistej $`2\nu^2z-u^2/z`$ wynosi co najwyżej $`\sigma\nu|\Im u|+O(\nu\delta)`$ przez etap 70 §15. W §12 mamy $`|wz|<1`$ i $`P_q(m_0;0)\le e^{-\nu+o(\nu)}`$ od środkowego stopnia przez (8)–(9).

**Początek sumy.** Dla $`S_{q_0}^*`$ stosujemy etap 69 §§9–10 na poziomach $`2q,\ \lceil\sqrt n\rceil\le q\le q_0`$. W tym rachunku $`\nu_q=2q/A_{2q}\le\nu`$, $`A_{2q}\asymp A`$. Na poprzednich okręgach z $`\nu_q`$ zamiast $`\nu`$ błąd to $`O(\nu_q T/A)`$, a liczniki różnic są ograniczone. Przy $`q=\lceil\sqrt n\rceil`$ wzór macierzowy z etapu 70 §16 kosztuje w logarytmie $`O(q(\log n+T))=o(\nu)`$. Sumowanie kosztuje $`O(\log n)`$.

Dla jądra splotu w $`{\cal B}`$ ten sam okrąg kosztuje dodatkowo co najwyżej $`O(\nu/\delta)`$ jako czynnik. Na $`|t|\le4T`$ z (10) mamy $`|P_g(t)|\le e^{-\nu+o(\nu)}`$ oraz $`\|(wV)^{h_0}\|\le e^{4wT}`$. Całkujemy po promieniu jak w etapie 69 §12. Ponieważ $`wT=o(\nu)`$, dostajemy (12).

## Etap 72. Nowe okno

### 14. Uśrednianie po kwadracie częstotliwości

*Strona 15 w PDF*

Oznaczmy

```math
 \xi_0=\sigma\nu,\qquad k=h-2,\qquad R=\nu/\delta,\qquad
 Y(x)=x+\frac{x^2}{2\xi_0}\quad (x\ge0).
```

Zmienna $`Y`$ jest dobrana tak, by $`(\xi_0+x)^2=\xi_0^2+2\xi_0Y`$. Odwrotność i jej pochodna są równe

```math
 x(Y)=\xi_0\big(\sqrt{1+2Y/\xi_0}-1\big),\qquad
 x'(Y)=(1+2Y/\xi_0)^{-1/2}.
```

Przyjmujemy główny pierwiastek. Dla $`\Re Y\ge0`$ zachodzi $`\Re x'(Y)>0`$. Używamy wag

```math
 \begin{aligned}
 P_k(Y)&=Y^k(1-Y/R)^k\quad (0\le Y\le R),\\
 W(x)&=P_k(Y(x))Y'(x)\quad (0\le x\le x(R)),\\
 Z_\beta&=\int_0^{x(R)} W(x)e^{-\beta x}\,dx,\qquad Z=Z_b,\\
 \Omega(u)&=Z^{-1}\int_0^{x(R)} W(x)e^{\mathrm{i} xu}\,dx .
 \end{aligned}
```

Okno jest całkowite i $`\Omega(\mathrm{i} b)=1`$. Dla $`\Im u\ge0`$ mamy $`|\Omega(u)|\le e^{bR}`$, bo $`x(R)\le R`$. W §18 uwzględnimy ten koszt, a w §19 otrzymamy mocniejszą osłonę w pobliżu brzegu pasa.

**Dlaczego zmieniamy zmienną całkowania.** W etapie 71 §14 oszacowanie funkcji pierwotnej wykorzystywało jedynie $`\xi+x\ge\xi`$. Tutaj część kwadratowa wchodzi do definicji $`Y`$. Przy $`\xi=\xi_0`$ czynnik Gaussa staje się zwykłą funkcją wykładniczą zmiennej $`Y`$. Pozwala to zachować koszt przesunięcia $`x`$ w całej normalizacji okna. W §16 sprawdzimy osłonę dla jednego wspólnego okna i wszystkich $`\xi\ge\xi_0`$.

### 15. Koszt normalizacji bez utraty trzeciego wyrazu

*Strona 16 w PDF*

Niech $`v=k/\nu`$. W całce dla $`Z`$ najpierw pomijamy odcięcie $`(1-Y/R)^k`$ przy szukaniu maksimum $`k\log Y(x)-bx`$. Jego pochodna znika raz, bo

```math
 bY(x_*)=k Y'(x_*),\qquad
 x_*=\frac{k}{b}+\sqrt{\xi_0^2+(k/b)^2}-\xi_0 .
```

Dla $`Y_*=Y(x_*)`$ dostajemy trzy dokładne równości

```math
 \begin{aligned}
 1+x_*/\xi_0&=\exp(\operatorname{arsinh}(v/y_0)),\\
 Y_*&=(k/b)\exp(\operatorname{arsinh}(v/y_0)),\\
 bx_*&=k+\nu(\sqrt{y_0^2+v^2}-y_0).
 \end{aligned} \tag{13}
```

W szczególności $`Y_*=O(k)`$ i $`Y_*+1<R/2`$ dla dużych $`n`$. Na jednostkowym przedziale $`[Y_*,Y_*+1]`$ mamy $`x(Y)\le x_*+1`$ i $`\log(1-Y/R)\ge-2Y/R`$. Całkując wyłącznie tam, otrzymujemy

```math
 \log Z\ge k\log Y_*-bx_*-b-2k(Y_*+1)/R .
```

Koszt odcięcia jest $`O(k^2/R)=O(\nu\delta/\ell^2)=o(\nu\delta)`$. Ze wzoru Stirlinga i (13) wynika

```math
 \boxed{\displaystyle
 \log(k!/Z)\le k\log b+\nu[\mathcal F(v)-d]+o(\nu\delta).} \tag{14}
```

To ten sam składnik co w (3). Wyraz $`k\log k-k`$ znosi się po użyciu obu ostatnich równości z (13).

Dla kontroli kierunku można również użyć maksimum bez odcięcia na całej długości $`R`$. Mamy $`\log Z\le k\log Y_*-bx_*+\log R`$ i $`\log R=o(\nu\delta)`$. W (14) zachodzi zatem równość z dokładnością $`o(\nu\delta)`$.

### 16. Jedno okno dla całego pasma

*Strona 17 w PDF*

Dla $`\Re q>0,\ \xi\ge\xi_0`$ definiujemy

```math
 H(Y)=\exp\left(-\frac{(\xi+x(Y))^2}{4q}\right),\qquad
 U_k(Y)=\frac{q^k}{(k-1)!}\int_0^\infty t^{k-1}H(Y+qt)\,dt .
```

Twierdzimy, że dla $`Y,t\ge0`$

```math
 |H(Y+qt)|\le e^{-\xi_0t/2}.
```

Rzeczywiście dla $`Z'=Y+qt`$ mamy

```math
 (\xi+x(Z'))^2=\xi^2+2\xi_0 Z'+2(\xi-\xi_0)x(Z').
```

Część rzeczywista $`x(Z')/q`$ jest nieujemna, gdyż

```math
 \Re\frac{x(Y+qt)}q=x(Y)\Re(1/q)+\int_0^t\Re x'(Y+qu)\,du\ge0 .
```

To wyjaśnia wymóg $`\xi\ge\xi_0`$. Zatem $`|U_k(Y)|\le(2|q|/\xi_0)^k`$. Różniczkując po $`Y`$ i całkując przez części po $`t`$, otrzymujemy $`U_k^{(k)}=(-1)^k H`$. Dla ustalonych parametrów pochodne pod całką są ograniczone przez wielomian w $`t`$ razy poprzednią funkcję wykładniczą, bo $`\Re(1+2Z'/\xi_0)\ge1`$.

Wszystkie pochodne $`P_k`$ do rzędu $`k-1`$ znikają na końcach. Przez wzór Rodriguesa z etapu 71 §15 mamy $`|P_k^{(k)}|\le k!`$. Po podstawieniu $`Y=Y(x)`$ i $`k`$ całkowaniach przez części

```math
 \left|Z^{-1}\int_0^{x(R)} W(x)e^{-(\xi+x)^2/(4q)}\,dx\right|
 \le R\,\frac{k!}{Z}\left(\frac{2|q|}{\xi_0}\right)^k . \tag{15}
```

Wybór $`Y`$ oraz funkcja $`\Omega`$ są niezależne od $`q`$ i od badanego punktu pasma. To pozwala zastosować do tej samej funkcji dolne oszacowanie widmowe.

## Etap 72. Transformata

### 17. Złożenie wykładnika reszty

*Strona 18 w PDF*

Przyjmijmy $`\eta=\delta^6,\ c=\eta\nu/2,\ p=c+\mathrm{i} v,\ q=\eta\nu-p=\overline p`$. W tym paragrafie $`p`$ jest zmienną Laplace’a. Niech $`F=g^{(s)}{\bf1}_{[0,T]}`$, a $`D_h`$ oznacza jądro splotowe $`{\cal B}V^h`$. Z etapu 71 §15

```math
 {\cal L}D_h(p)=(-1)^h p^{-h}/\chi_n(-1/p)^2 .
```

Mamy $`c/(\nu/A)\to\infty`$, więc wolno całkować szereg jądra bezwzględnie z wagą $`e^{-ct}`$. Przez §13

```math
 \log|\chi_n(-1/p)^{-2}|=-2\operatorname{tr}J_n\Re(1/p)
             +O(\nu/(A\eta^2))\le o(\nu\delta),
```

gdyż $`1/(A\eta^2)=\delta^{28}`$, a ślad jest dodatni.

Niech $`D(u)=(-1)^s w^{h_0}(D_h*F)(u^2)`$. Na $`|u|\le\sqrt T`$ jest to $`\Phi(u)-E(u)`$. Stosujemy unitarną transformatę Fouriera ze znakiem dodatnim. Odwrócenie Laplace’a i całka po $`u`$ jak w etapie 71 §16 dają czynnik $`\sqrt{\pi/q}\,e^{-(\xi+x)^2/(4q)}`$. Zamiana całek jest dozwolona przez $`e^{-cu^2}|p|^{-h}`$ ze stałą dla ustalonego $`n`$. Z (15) pozostaje $`|p|^{-h+k}=|p|^{-2}`$, którego całka po $`v`$ wynosi $`\pi/c`$.

W istocie dla transformaty reszty z wagami otrzymujemy po wzięciu modułu osłonę

```math
 C w^{h_0} e^{o(\nu\delta)} T\|F\|_\infty
 \frac{R k!}{Z}\left(\frac{2}{\xi_0}\right)^k
 \int_{\mathbb R}|p|^{-2}|q|^{-1/2}\,dv,
```

gdzie $`|q|^{-1/2}\le c^{-1/2}`$. Dla $`\xi\ge\xi_0`$ z (10), (14) i $`|{\cal L}F|\le T\|F\|_\infty`$ mamy

```math
 \begin{aligned}
 \log|\widehat{D\,\Omega e^{-\eta\nu(\cdot)^2}}(\xi)|
 &\le -\nu-h_0\log2+h\log w+k\log(2b/\xi_0)\\
 &\quad+\nu[\mathcal F(k/\nu)-d]+o(\nu\delta)\\
 &=-y_0\nu+\nu\mathcal R_{X(A)}(h/\nu)+o(\nu\delta)\\
 &\le -y_0\nu-(10+o(1))\nu\delta .
 \end{aligned} \tag{16}
```

Użyliśmy $`h-h_0=o(\nu\delta),\ h-k=2,\ \log\nu=o(\nu\delta)`$ i $`w b/\xi_0=y_0/(2A)`$. Ostatnia linia wynika z §2 i wyboru $`h`$.

### 18. Kontur dla szerokiego okna

*Strona 19 w PDF*

Kładziemy

```math
 f(u)=e^{-\eta\nu u^2}\Omega(u)\Phi(u),\qquad
 J=[\sigma+\delta,\sigma+2\delta].
```

Chcemy ograniczyć $`\widehat f(\xi)`$ dla $`\xi/\nu\in J`$. Osłona $`|\Omega|\le e^{b\nu/\delta}`$ z §14 byłaby za droga w (16), gdzie użyliśmy bezpośrednio całki. W pozostałych miejscach wystarcza dzięki wyborowi $`T`$ i $`\eta`$.

**Ogony.** Z odwrócenia Laplace’a przed całką po $`u`$, jak w etapie 71 §17, dostajemy

```math
 |D(u)|\le e^{cu^2-\nu-h_0\log2+o(\nu\delta)}
                 T w^h c^{1-h}.
```

Tu $`\int |c+\mathrm{i} v|^{-h}dv\le\pi c^{1-h}`$ i $`w/c=8\delta^{34}<1`$. Dla $`|u|>\sqrt T`$ po dodaniu obu wag ogony z $`D`$ i z ograniczoną $`\Phi`$ są razem co najwyżej $`e^{-\nu\delta^{-2}/3}`$ dla dużych $`n`$, gdyż $`cT=\nu\delta^{-2}/2`$.

**Środek.** Na odcinku $`[-\sqrt T,\sqrt T]`$ stosujemy (11). Część z $`D`$ rozszerzamy do całej osi. Część z $`E`$ przesuwamy na wysokość $`\sqrt T`$. Przez (12) na górze wykładnik podzielony przez $`\nu`$ jest co najwyżej

```math
 -\delta\sqrt T+\eta T+b/\delta+o(1)
 =-\delta^{-3}+\delta^{-2}+b/\delta+o(1).
```

Na bokach jest najwyżej $`-\delta^{-2}+b/\delta+o(1)`$, bo $`\eta v^2-\delta v\le0`$ do tej wysokości. Z (16) wynika $`|\widehat f(\xi)|\le e^{-y_0\nu-9\nu\delta}`$.

Dla $`y=b-1/\nu,\ G(x)=e^{-\eta\nu y^2} f(x+\mathrm{i} y)`$ wykorzystujemy etap 69 (14), przesuwając samą funkcję z wagami wewnątrz pasa. Ponieważ $`y\xi\le y_0\nu+2b\nu\delta`$,

```math
 |\widehat G(\xi)|=e^{y\xi-\eta\nu y^2}|\widehat f(\xi)|
                 \le e^{-8\nu\delta}\qquad(\xi/\nu\in J). \tag{17}
```

## Etap 72. Sygnał theta

### 19. Średnia i wariancja po przesunięciu

*Strona 20 w PDF*

Przy $`y\le\beta\le b`$ niech $`X`$ ma na $`(0,x(R))`$ gęstość $`W(x)e^{-\beta x}/Z_\beta`$. Oznaczamy jej średnią przez $`\mu_\beta`$. W etapie 71 wystarczała osłona przez długość nośnika. Tutaj potrzebny jest inny argument, bo $`R/\nu\to\infty`$.

Niech $`V_\beta(x)=\beta x-\log W(x)`$ oraz $`H_\beta(x)=xV_\beta'(x)`$. Z definicji $`Y`$

```math
 H_\beta(x)=\beta x-k-\frac{kx}{2\xi_0+x}
            +\frac{kxY'(x)}{R-Y(x)}-\frac{x}{\xi_0+x}.
```

Czwarty składnik jest rosnący. Dlatego

```math
 H_\beta(0+)=-k,\qquad
 H_\beta'(x)\ge\beta-k/(2\xi_0)-1/\xi_0\ge b/2
```

dla dużych $`n`$, jednostajnie po $`\beta`$. Gęstość znika na obu końcach, więc przez całkowanie przez części

```math
 \mathbb E H_\beta(X)=1,\qquad
 \mathbb E[XH_\beta(X)]=2\mu_\beta .
```

Pierwsza równość daje $`\mu_\beta\le2(k+1)/b`$. Odejmując iloczyn średnich, otrzymujemy

```math
 \mu_\beta=\mathbb E[(X-\mu_\beta)(H_\beta(X)-H_\beta(\mu_\beta))]
                 \ge(b/2)\operatorname{Var}_\beta X .
```

W szczególności $`\operatorname{Var}_\beta X=O(k)`$. Z $`(\log Z_\beta)'=-\mu_\beta`$ mamy $`1\le Z_y/Z\le\exp(O(k/\nu))`$.

Niech $`N_*=\sqrt\nu,\ \mu=\mu_y`$. Na całej osi $`v\in\mathbb R`$ mamy $`|\Omega(v/N_*+\mathrm{i} y)|\le Z_y/Z=O(1)`$. Na zwartych przedziałach rozwinięcie względem średniej daje

```math
 \Omega(v/N_*+\mathrm{i} y)=e^{\mathrm{i}\mu v/N_*}
        \left(1+O((1+v^2)k/\nu)\right) . \tag{18}
```

Wystarcza $`|e^{\mathrm{i} t}-1-\mathrm{i} t|\le t^2/2`$ dla rzeczywistych $`t`$.

### 20. Dolna granica w tym samym paśmie

*Strona 21 w PDF*

Piszemy $`U(v)=\nu^{-9/4}G(v/N_*)`$. Przez §19 i etap 69 §15 mamy

```math
 \|U\|_2=O(\eta^{-3/4})=O(\delta^{-9/2}).
```

Istotnie w $`|v|\le x_0 N_*`$ wystarcza $`C(1+|v|)e^{-\eta v^2}`$, a dalej $`C\nu^{1/4}e^{-\eta v^2}`$ z $`\eta\nu\to\infty`$ szybciej niż $`\log\nu`$. Dla $`v`$ na zwartym podprzedziale dodatniej półosi z etapu 70 §17 i (18)

```math
 \begin{aligned}
 U(v)&=\sum_{j\ge0} A_j(v)e^{\mathrm{i}N_*\phi_j(v)}+O(1/\ell),\\
 \phi_j(v)&=a_j/(4v)-2\eta bv+\mu v/\nu,\quad a_j=\pi(j+1/2)^2.
 \end{aligned}
```

Amplitudy

```math
 A_j(v)=-2e^{\mathrm{i} b}a_j^2(4\mathrm{i} v)^{-9/2}
        \exp(-\eta v^2-a_j/(4v^2)-\mathrm{i} a_j/2)
```

i ich pierwsze pochodne są ograniczone przez $`C(1+a_j)^3e^{-c_1 a_j}`$, jednostajnie dla $`0<\eta\le1`$.

Niech $`\alpha_*=\sigma+3\delta/2,\ w_*=N_*^{-2/3}`$. Dla $`v_0=\sqrt{a_0/[4(\alpha_*-2\eta b+\mu/\nu)]}`$ mamy $`\phi_0'(v_0)=-\alpha_*`$. Punkt zbiega do dodatniej liczby. Z gładką nieujemną $`\chi`$ o całce 1 i nośniku w $`(-1,1)`$ bierzemy $`V(v)=\chi((v-v_0)/w_*)e^{-\mathrm{i}N_*\alpha_* v}`$. Jak w etapie 70 §18 pierwszy wyraz daje w $`\langle U,V\rangle`$ moduł co najmniej $`c_2w_*`$, bo $`N_*w_*^2\to0`$ i $`|A_0(v_0)|`$ ma dodatnią granicę. Pozostałe dają razem $`O(1/N_*)`$ przez całkowanie przez części, gdyż $`|\phi_j'+\alpha_*|\ge c_3 a_j`$ dla $`j\ge1`$ na nośniku. Błąd daje $`O(w_*/\ell)`$.

Poza $`\zeta/N_*\in J`$ norma transformaty $`V`$ jest $`O(\sqrt{w_*}(N_*w_*\delta)^{-2})`$ z drugiej pochodnej $`\chi`$. Iloczyn z $`\|U\|_2`$ jest $`O(\delta^{-13/2}/N_*)=o(w_*)`$. Przez Plancherela, skalowanie i $`\|V\|_2=O(\sqrt{w_*})`$

```math
 \nu^{-4}\int_{\xi/\nu\in J}|\widehat G(\xi)|^2\,d\xi\ge c_4 w_* .
```

Stałe $`c_i`$ są dodatnie. Otrzymaliśmy sprzeczność z (17).

## Etap 72. Złożenie

### 21. Przejście do minimalnej liczby całkowań

*Strona 22 w PDF*

Dla wszystkich dostatecznie dużych $`n`$ istnieje więc punkt naruszenia znaków (7). Przy $`k'=n-j`$ z §9 zachodzi $`2j>m+h_0`$, czyli $`0\le k'<S_*=s+1`$. Z konieczności znaków w §1 i dolnego brzegu obszaru

```math
 m(r-k')>m\ge M-h_0-S_*-k'=M-h-1-k'.
```

Wynika stąd $`\Delta(r-k')<h+3-k'`$. Ponieważ $`m(r)\ge m(r-k')`$,

```math
 \Delta(r)\le\Delta(r-k')+2k'<h+3+k'\le h+3+s .
```

To wystarcza bez ponownego użycia dolnej granicy dla przesuniętego rzędu. Podstawiamy $`h,s`$ z §9 i otrzymujemy

```math
 \Delta(r)/\nu\le z_A+40\delta/\ell+O(1/\nu).
```

Razem z (6) daje to (2).

**Zmiana zmiennej.** Z $`2A+\log A=\log(2(r-1)/\pi)`$ mamy

```math
 \begin{aligned}
 2A&=\log r-L_r+O(1),\qquad \delta\asymp(\log r)^{-1/40},\\
 X(A)&=L_r-\log y_0+O(L_r/\log r),\\
 \frac{\nu\log r}{4r}&=1+O(L_r/\log r).
 \end{aligned}
```

Przez §2 zmiana $`z_A`$ na $`z(X_r)`$ kosztuje $`O(1/(L_r\log r))`$, a zmiana mnożnika przy $`z_A`$ kosztuje $`O(1/\log r)`$. Oba błędy są $`o(\delta/\ell)`$, więc (2) dowodzi (1).

W szczególności przy każdym ustalonym $`j\ge1`$ reszta w (1) jest $`o(L_r^{-j})`$. Nie twierdzimy, że zastąpienie $`m(r)`$ funkcją ciągłą określa dokładne zaokrąglenie całkowite ani że znamy próg liczbowy dla (2).

## Etap 72. Współczynniki

### 22. Wyprowadzenie wszystkich współczynników

*Strona 23 w PDF*

Przy $`t=1/X`$ niech $`Z(t)=z(1/t)`$, $`Z(0)=0`$. W otoczeniu zera równanie $`Z=t\mathcal F(Z)`$ ma jedno rozwiązanie analityczne z tą wartością, bo pochodna $`Z-t\mathcal F(Z)`$ po $`Z`$ w zerze wynosi 1. Funkcja $`\mathcal F`$ jest parzysta, więc $`Z`$ jest nieparzysta. Dla całkowitego $`m\ge1`$ całka Cauchy’ego dla $`Z'`$ na małym okręgu, po zamianie $`u=Z(t)`$, daje

```math
 m[t^m]Z=\frac{1}{2\pi\mathrm{i}}\oint\frac{Z'(t)}{t^m}\,dt
       =[u^{m-1}]\mathcal F(u)^m .
```

Zamiana jest lokalnie odwracalna przez $`Z'(0)=d>0`$. Otrzymaliśmy

```math
 Z(t)=\sum_{j\ge0} c_j t^{2j+1},\qquad
 c_j=\frac{[u^{2j}]\mathcal F(u)^{2j+1}}{2j+1}. \tag{19}
```

Rozwinięcie $`\mathcal F(u)=d-u^2/(2y_0)+u^4/(24y_0^3)+O(u^6)`$ daje wartości na pierwszej stronie.

**Skala etapu 71.** Dla $`D_r=\Delta(r)\log r\,L_r/r`$ i $`\lambda=\log y_0`$ z (1) dla każdego ustalonego $`N\ge0`$

```math
 D_r=\sum_{m=0}^N\frac{C_m}{L_r^m}+O_N(L_r^{-N-1}),
 \qquad C_m=4\sum_{2j\le m}\binom m{2j} c_j\lambda^{m-2j}.
```

Wystarczy rozwinąć $`L_r/(L_r-\lambda)^{2j+1}`$ i pomnożyć przez $`4c_j`$. W szczególności $`C_0=4d,\ C_1=4d\lambda`$ oraz

```math
 \boxed{\displaystyle C_2=4d\lambda^2-\frac{2d^2}{y_0}
               =-0{,}017190469218145\ldots} \tag{20}
```

Samo przesunięcie dałoby $`4d\lambda^2=0{,}004883632175\ldots>0`$. Różnica ma przeciwny znak i większy moduł niż ten dodatni składnik.

### 23. Zbieżność modelu i ścisłe ograniczenie ogona

*Strona 24 w PDF*

Niech

```math
 \begin{gathered}
 B(u)=\mathcal F(\mathrm{i} u)=\sqrt{y_0^2-u^2}-1+u\arcsin(u/y_0),\\
 u_c=\sqrt{y_0^2-1},\qquad \theta_c=\arccos(1/y_0).
 \end{gathered}
```

Przy $`|u|<y_0`$ mamy $`B'(u)=\arcsin(u/y_0)`$, zatem $`B`$ ma dodatni wyraz stały i dodatnie współczynniki przy każdej dodatniej parzystej potędze. Z (19) i $`B(u_c)=u_c\theta_c`$

```math
 0<(-1)^j c_j=\frac{[u^{2j}]B(u)^{2j+1}}{2j+1}
 \le\frac{u_c\theta_c^{2j+1}}{2j+1}.
```

Dla $`X>\theta_c`$ oraz $`q=\theta_c/X`$ otrzymujemy

```math
 \left|z(X)-\sum_{j=0}^J\frac{c_j}{X^{2j+1}}\right|
 \le\frac{u_c q^{2J+3}}{(2J+3)(1-q^2)} . \tag{21}
```

Równość szeregu z dodatnim rozwiązaniem w tym zakresie wynika z jednoznaczności i analityczności rzeczywistej wzdłuż $`t>0`$, bo $`1-t\mathcal F'(z)>0`$.

**Dokładny promień.** Szereg $`Z(\mathrm{i} t)/\mathrm{i}`$ ma przy zerze równanie $`u=tB(u)`$. Na $`[0,u_c)`$ pochodna funkcji odwrotnej $`t=u/B(u)`$ wynosi

```math
 \frac{B(u)-uB'(u)}{B(u)^2}
 =\frac{\sqrt{y_0^2-u^2}-1}{B(u)^2}>0 .
```

Przy $`u\uparrow u_c`$ pochodna ta dąży do zera i $`t\uparrow1/\theta_c`$. Do tego miejsca odwrotność zgadza się z szeregiem przez kontynuację rzeczywistą. Jej pochodna rośnie bez ograniczenia przy końcu. Większy promień byłby więc niemożliwy. Promień w zmiennej $`1/X`$ wynosi $`1/\theta_c=2{,}220738826789\ldots`$.

Oszacowanie (21) dotyczy wyłącznie szeregu modelu. Żeby zastosować je do $`\Delta(r)`$, trzeba jeszcze uwzględnić resztę w (1).

## Etap 72. Kontrole

### 24. Kontrole i granice wyniku

*Strona 25 w PDF*

Skrypt check72.py rozdziela rachunek symboliczny od testów przedziałowych. Dziennik checks72.log i tabela coefficients72.csv należą do tego samego pakietu.

**Tożsamości.** Sprawdzono minimum z (3), miejsce kontaktu z parabolą z §6, pierwszy wyraz kontrakcji oraz rozkład kwadratu w §16. Oddzielnie sprawdzono pochodną odwrotności $`Y`$, warunek stacjonarności z (13), zamianę pochodnych wzdłuż promienia i tożsamość dla $`H_\beta`$ z §19.

**Szereg.** Dla $`u=z/y_0,\ x=d/y_0`$ prawa strona równania po podzieleniu przez $`y_0`$ ma rozwinięcie

```math
 \frac{\mathcal F(y_0 u)}{y_0}
 =x+\sum_{j\ge1}
 \frac{(-1)^j\binom{2j-2}{j-1}}{4^{j-1}(2j-1)2j}u^{2j}.
```

Wynika to z drugiej pochodnej $`-(1+u^2)^{-1/2}`$. Program liczy z (19) wielomiany $`c_j/y_0`$ w $`x`$ dla $`0\le j\le16`$ na ułamkach i sprawdza ich znaki. Następnie podstawia obliczony szereg do równania i porównuje współczynniki do potęgi 33, pozostawiając $`x`$ jako zmienną.

**Arytmetyka przedziałowa.** W Arb przy 256 bitach dla $`v=2^{-j},\ A=2^{j+4},\ 1\le j\le30`$ sprawdzono niezależnie oba uproszczenia wykładnika z §§3 i 15–17 z dokładnością $`10^{-60}`$. Osobno otrzymano

```math
 -0{,}017190469218146<C_2<-0{,}017190469218145 .
```

Dla $`X=1,2,4,8,16`$ sprawdzono przeciwne znaki $`\mathcal R_X`$ na końcach przedziałów z (21) dla $`J=16`$. Tabela zawiera 17 współczynników w przesuniętej skali oraz 33 w skali etapu 71.

**Status.** Odtworzono kontrole etapu 71 oraz pełny przebieg z etapu 70 obejmujący także etapy 65, 66 i 69. Dzienniki były zgodne. Testy nie zastępują dowodu jednostajności w §§4–13 ani niezależnego audytu wcześniejszych prac. Nie ustalono progu liczbowego dla $`r`$, optymalnego wykładnika w (1) ani wyrazów na skali potęg $`1/\log r`$.
