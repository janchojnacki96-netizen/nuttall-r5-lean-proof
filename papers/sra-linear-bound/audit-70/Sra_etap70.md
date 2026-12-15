# Jak szybko deficyt Sry zbliża się do granicy?

[Wersja ze składem matematycznym (PDF)](Sra_etap70.pdf) · [Źródło (TeX)](Sra_etap70.tex) · [Kod i instrukcja](README.md)

**Etap 70**  ·  15 grudnia 2026  ·  Audyt wewnętrzny i projekt dowodu

Niech $`m(r)`$ oznacza minimalną liczbę całkowań jądra Sry z §1. Piszemy

```math
 d=\frac{\pi}{2\sqrt2}-1,\qquad
 L_r=\log\log r,\quad
 D_r=\frac{(2r-m(r))\log r\,L_r}{r}.
```

Etap 69 dał warunkowy dowód zbieżności $`D_r\to4d`$. Sprawdzamy dwie przesłanki tego dowodu i proponujemy oszacowanie błędu.

**Twierdzenie warunkowe.** Przy wynikach wymienionych w §1 istnieje stała $`C>0`$ taka, że dla wszystkich dostatecznie dużych całkowitych $`r`$

```math
 \boxed{\begin{aligned}
 D_r &\ge 4d-\frac{4-4d\log 2}{L_r}-\frac C{L_r^2},\\
 D_r &\le 4d+\frac{24d\log L_r+C}{L_r}.
 \end{aligned}} \tag{1}
```

W szczególności

```math
 D_r=\sqrt2\,\pi-4+
 O\left(\frac{\log\log\log r}{\log\log r}\right).
```

Jest to górne oszacowanie wielkości błędu. Nie ustalamy jego znaku, optymalnego rzędu ani progu stosowalności dla konkretnych $`r`$.

**Co się zmieniło.** W §§2–12 używamy ruchomej stałej w dolnej granicy, podajemy certyfikat 91 ułamków dla nierówności kątowych i prostą tożsamość dla pasa. W §§13–19 kontrolujemy pochodną w zerze i koszt aproksymacji na rosnącym odcinku. Następnie wykrywamy energię w coraz węższym paśmie częstotliwości. Graniczna formuła o energii z etapu 69 nie jest potrzebna do (1).

**Status.** Wynik zależy od argumentów wymienionych w §1. Nie używamy hipotezy Riemanna. Ten tekst nie stanowi niezależnej recenzji ani formalizacji w Lean.

## Etap 70. Zakres audytu

### 1. Które wyniki są potrzebne

*Strona 2 w PDF*

Dla $`x_k=\pi k^2e^{4u}`$ mamy

```math
 \Phi(u)=e^u\sum_{k\ge1}x_k(2x_k-3)e^{-x_k},\quad
 S(t)=\Phi(\sqrt t),\quad If(t)=\int_t^\infty f(y)\,dy .
```

Niech $`a_m=I^m S`$ dla $`m\ge0`$, $`a_{-l}=(-1)^l S^{(l)}`$ dla $`l>0`$ oraz $`\epsilon_j=(-1)^{j(j-1)/2}`$. Liczba $`m(r)`$ jest najmniejszym całkowitym $`m\ge0`$, dla którego przy $`j\le r`$ i dwóch rosnących ciągach nieujemnych węzłów mamy $`\epsilon_j\det[a_m(x_i+y_k)]\ge0`$. Piszemy

```math
 F_j(m;t)=\epsilon_j\det[a_{m-i-k}(t)]_{0\le i,k<j},\quad F_0=1 .
```

Numery I–IV odsyłają do pracy bazowej z etapu 65. Wersją odniesienia dla wszystkich trzech prac jest commit 6c4883c.

**Dla dolnej granicy** korzystamy z I (1) i II (1) na ograniczonych zakresach $`z=m/(\pi e^{4\sqrt t})`$. Łącznie mówią, że dla każdego ustalonego $`B\ge96`$ istnieje $`\delta_B>0`$ dające ścisłe znaki $`F_j>0`$ do $`1+\lfloor(1/2+\delta_B)m\rfloor`$ dla $`z\le B`$ i dużych $`m`$. Używamy też kryterium IV §4. Dla dużego $`z`$ kontrolujemy modyfikację III i etapu 66 w §§2–11.

**Dla H+ i górnej granicy** wystarcza duże $`z`$. Korzystamy z lokalnego siodła i rozwiązania pomocniczego III §§2–6 oraz porównania pierwszego konturu w III §§13–15. Sprawdzamy czułe na parametry kroki tego argumentu. Z etapu 69 korzystamy z tożsamości algebraicznych §§1–12, parzystości i wzoru Poissona z §14. W §§11–19 podajemy potrzebne wzmocnienia oszacowań.

Paragrafy 20–21 opisują kontrole obliczeniowe. Nadal potrzebna jest niezależna weryfikacja wcześniejszych argumentów i ich przekładu na kod.

## Etap 70. Duże z

### 2. Jeden wybór parametrów dla obu zastosowań

*Strona 3 w PDF*

Niech $`A,L`$ będą parametrami III §2, zatem

```math
 m=\pi A e^L,\qquad 16t=L^2-2LA,\qquad
 \alpha=A/L\in(0,1/2],\qquad k=8/L .
```

Przyjmujemy $`P=\pi/2,\ H=1/2`$ i dla dużego $`A`$

```math
 \begin{aligned}
 v_0&=\log A,\quad \lambda=d-1/v_0,\quad
 \gamma=d-1/(8v_0),\quad \varepsilon=2/(5v_0),\\
 \tau&=1+\lambda/(Av_0),\qquad N=\tau m,\qquad h_i=i/N .
 \end{aligned} \tag{2}
```

Litera $`v_0`$ oznacza tu logarytm, a $`v`$ bez indeksu oznacza siodło. Używamy tylko $`1\le i\le\lfloor NH\rfloor`$. Dla dostatecznie dużego $`A`$ mamy $`0<\varepsilon<0{,}003`$. Wybór (2) wymaga własnego dowodu jednostajności. Wstawienie zmiennej $`\lambda`$ do twierdzenia dla każdej ustalonej $`\lambda<d`$ nie wystarcza.

Współrzędna $`x`$ z III (3) i model z III (8) to

```math
 \begin{aligned}
 U&=x+[(e^{-x}-1)/2+\alpha x]/A,\qquad
 v=A(1-U/L)e^U,\\
 w&=A-U+U^2/(2L)-v,\qquad G_0=w_x^{-2},\\
 B(s)&=s/(1-s)-2\log(1-s),\\
 Z^a(s,x)&=(1-s)(1+B(s)e^{-x}/A).
 \end{aligned}
```

Badamy $`I^mS(t+w/k)`$ z parametrami zamrożonymi przy $`t`$. Celem jest wykazanie jednocześnie $`F_{i+1}>0`$ i

```math
 \frac{F_{i+1}F_{i-1}}{F_i^2}=i m k^2 G_0 Z_i,\qquad
 \partial_x^j(Z_i-Z^a(i/m,\cdot))(0)=O_j(A^{-2}) \tag{3}
```

dla każdego ustalonego $`j\ge0`$. Iloraz dotyczy funkcji w otoczeniu zera. Dla H+ wystarczą $`j=0,1`$.

## Etap 70. Certyfikat kątowy

### 3. Całka kątowa bez kwadratury

*Strona 4 w PDF*

Odtwarzamy III (11) alternatywną metodą. Dla $`0<\theta\le P`$ kładziemy $`\rho=\cos\theta,\ c_0=0{,}124-0{,}020\rho`$,

```math
 K(\theta)=\tfrac12\int_0^1 B\left(\frac{1-\sin(u\theta)/\sin\theta}{2}\right)
                 (1-u\theta)_+\,du .
```

Potrzebne są trzy nierówności

```math
 \begin{aligned}
 K(P)&>0{,}222,\qquad K(\theta)+c_0-\frac{\sin\theta}{2\theta}>0{,}006,\\
 [1+(c_0+1/2-\alpha+0{,}003)\rho]\theta
 &\le P\sqrt{1-2\alpha\rho}.
 \end{aligned} \tag{4}
```

Niech $`S_j(x),C_j(x)`$ oznaczają wielomiany Taylora funkcji odpowiednio $`\sin(x)/x`$ i $`\cos x`$ do stopnia $`2j`$ w zerze. Poniżej $`x`$ jest rzeczywistym argumentem wielomianu. Ustalmy $`a=4/5,\ T=11/7,\ D=S_3(x)`$. Na $`[0,T]`$ mamy $`D>0`$, a dla $`0\le u\le a`$

```math
 J_u=D-uS_2(ux)\ge J_a>0 .
```

Pierwsza nierówność wynika z $`C_2(ux)>0`$ na tym zakresie, druga z §4. Szeregi naprzemienne dają dla $`x=\theta`$

```math
 0\le\frac{J_u}{2D}\le\frac{1-\sin(u\theta)/\sin\theta}{2}.
```

Rozwijamy $`B(s)=\sum_{j\ge1}(1+2/j)s^j`$ i zachowujemy pięć składników. Dostajemy $`D^5 K(\theta)\ge R(\theta)`$, gdzie

```math
 R(x)=\sum_{j=1}^5\frac{j+2}{2j\,2^j}D^{5-j}
                \int_0^a J_u^j(1-ux)\,du .
```

Gdy $`1-u\theta<0`$, prawa strona pod całką jest niedodatnia i nadal daje dolną granicę. Całkujemy wielomian dokładnie.

### 4. Cztery dodatnie wielomiany

*Strona 5 w PDF*

Oznaczmy

```math
 \begin{aligned}
 F&=R+D^5(0{,}118-C_2/50-S_2/2),\qquad
 K_* = R-0{,}222D^5,\\
 G&=1{,}1106\, S_3(x/2)-1-(0{,}127-C_4/50)C_4 .
 \end{aligned}
```

Dla $`p(x)=\sum_{j=0}^m p_j x^j`$ na $`[0,b]`$ współczynniki w bazie Bernsteina są równe

```math
 \beta_k=\sum_{j=0}^k p_j b^j
          \binom{k}{j}\big/\binom{m}{j},\qquad 0\le k\le m .
```

Minimum tych liczb jest dolną granicą $`p`$, gdyż wagi $`\binom mk(x/b)^k(1-x/b)^{m-k}`$ są nieujemne i sumują się do 1. Oto ścisłe dolne granice sprawdzone w angles70.py na ułamkach.

```math
 \begin{array}{c|c|c|c|c}
 p& b&m&\arg\min\beta_k& \min\beta_k\ \text{większe od}\\ \hline
 J_a&11/7&6&6&3/100\\
 F&11/7&34&22&7/10000\\
 K_*&11/7&31&31&9/100000\\
 G&77/50&16&16&1/6250
 \end{array}
```

Pierwsze trzy wiersze z §3 i górne osłony $`C_2,S_2`$ dają pierwszą linię (4). Dla $`\alpha=1/2`$ różnica prawej i lewej strony drugiej linii to

```math
 E(x)=P\sqrt2\sin(x/2)-x[1+(0{,}127-\cos(x)/50)\cos x].
```

Do $`77/50`$ mamy $`E(x)/x\ge G(x)`$, bo $`0\le\cos x\le C_4(x)\le 1`$ i $`P/\sqrt2>1{,}1106`$. Dalej
$`E'\le1{,}112\, C_2(0{,}77)-1+0{,}127T<-0{,}001`$ i $`E(P)=0`$. Przy $`\alpha=0`$ używamy $`\rho\le P-\theta,\ 0{,}627P<1`$. Wklęsłość po $`\alpha`$ kończy dowód. Granice dla $`P`$ skrypt sprawdza wzorem Machina.

## Etap 70. Stabilność

### 5. Pierwsze rozwiązanie i zmiana liczby rzędów

*Strona 6 w PDF*

Niech $`{\cal A}_0`$ będzie całką z jednego składnika theta na krótkim odcinku III §3. Współrzędne $`\xi`$ i $`w`$ dają fazę

```math
 \phi(\xi,w)=\log\xi-\frac{e^{\sqrt{16t+2L(w+\xi)}-L}}A .
```

Przy $`\xi=v`$ mamy $`\phi_\xi=0,\ \phi_w=-1/v`$. Krótki odcinek ma kierunek $`e^{x/2}`$. Na dysku z zapasem ponad $`1{,}9`$ w zmiennej $`x`$ rozwinięcie III (5) daje po wyłączeniu $`e^{m\phi(v,w)}`$ czynnik o module porównywalnym z $`1/\sqrt{mA}`$. Logarytm pozostałej amplitudy ma ograniczone pochodne na mniejszym dysku. Można je szacować przez ilorazy pochodnych amplitudy i jej wartości.

Niech $`{\cal P}=G_0^{-1}\partial_w^2=\partial_x^2-(w_{xx}/w_x)\partial_x`$. Dla danej $`{\cal A}`$ rekurencja jest postaci

```math
 Z_p=Z_1-\tau{\cal P}\sum_{i<p}\frac{p-i}{Np}\log(G_0Z_i),
 \qquad Z_1=-{\cal P}\log{\cal A}/m . \tag{5}
```

To kondensacja wyznaczników z III (6) przy $`\tau/N=1/m`$. Dla $`{\cal A}_0`$ mamy $`Z_1=-w_xv_x/v^2+O(1/m)=1+O(A^{-2})`$. Wstawiając $`Z^a(i/m,x)`$, używamy

```math
 {\cal P}\log(G_0 Z^a)=2+(2B(s)-6)e^{-x}/A+O(A^{-2}),
 \quad [s(1-s)B(s)]''=6-2B(s).
```

Przez sumę Riemanna w $`s=i/m`$ błąd podstawienia jest $`O(A^{-2}+1/m)`$ również na końcu. Działa to na stałym otoczeniu $`[0,1/2]`$ w zmiennej $`s`$. W III §§5–6 granica współczynnika na 100 blokach to najwyżej $`40841/44100<0{,}95`$. Zmiana przez $`\tau\to1`$ zachowuje zapas. Otrzymujemy (3) dla rozwiązania pomocniczego na dyskach z III (8) w zmiennej $`h_i`$, w szczególności na promieniu $`0{,}05`$.

### 6. Nowy zapas w oszacowaniu rekurencji

*Strona 7 w PDF*

Dla $`A^{-3}\le\theta\le P`$ kładziemy $`g(h)=h(1-h),\ D_\theta=\tfrac12\cot\theta,\ r^0(h)=\arcsin((1-2h)\sin\theta)`$. Piszemy

```math
 \begin{aligned}
 a_s&=1+\frac{\varepsilon/3-B(s)(1-r^0(s))_+/2}{A},\\
 r(h)&=A^{-6}+\int_h^{1/2}\frac{a_s\,ds}{\sqrt{g(s)+D_\theta^2}},
 &R_\theta&=\theta[1-(K(\theta)-\varepsilon)/A].
 \end{aligned}
```

Z podstawienia $`u=r^0(s)/\theta`$ dostajemy

```math
 R_\theta-r(0)=2\varepsilon\theta/(3A)-A^{-6}
                   \ge \varepsilon\theta/(3A).
```

Korzystamy z $`\varepsilon=2/(5v_0)`$, więc odwrotność odstępu jest $`O(A^4 v_0)`$. Promienie są niemalejące po $`\theta`$ jak w III §6 i mniejsze od pomocniczych. Ponadto $`R_\theta\le P`$ przez (4).

Używamy normy kwadratowej z III §7 z $`m`$ w wadze zastąpionym przez $`N`$. Na wierszu $`i`$ normę współczynników na promieniu $`r_i=r(h_i)`$ mnożymy przez $`\exp[-Nf(h_i)-A^{10}\sqrt{h_i}]`$, gdzie

```math
 f'(h)=2\left(\operatorname{arsinh}\frac{D_\theta}{\sqrt{g(h)}}
                -\frac{D_\theta}{\sqrt{g(h)+D_\theta^2}}\right),
 \quad f(0)=0,\quad f(1/2)=-\log\sin\theta .
```

Ostatnia równość wynika przez różniczkowanie całki po $`D_\theta`$ jak w III (9). Dla starego rozwiązania na bieżących dyskach mamy z III (10)

```math
 \|1/Z_i\|_\infty\le
 \frac{1-B(\tau h_i)(1-r^0(h_i))_+/A+O(A^{-2})}{1-\tau h_i}.
```

Wystarcza $`\Re e^{-x}\ge(1-|x|)_+`$ dla $`|x|\le P`$, gdyż $`r_i=r^0(h_i)+O(A^{-1})`$. Przyrost logarytmu na jednostkę zmiany zachowuje tę osłonę z czynnikiem $`1+O(A^{-3})`$ przy zmianach o module do $`A^{-3}`$.

### 7. Kontrola wszystkich bloków i pochodnych

*Strona 8 w PDF*

Na bloku III §8 o ilorazach końców dla $`h,r`$ do $`1+A^{-2}`$ niech $`\ell=\inf 2a_s/\sqrt{1-s}`$. Dla stopnia $`n\ge2,\ y=n/(Nr_{\max})`$ czynnik sumowania wierszy i kolumn po obu pochodnych jest ograniczony dzięki

```math
 \sum_{j\ge1}j\exp\left[-j\left(f'(h_+)+
      \frac{\ell y}{2\sqrt{h_++C_*^2}}\right)\right]
 \le\frac{4h_+}{\ell^2 y^2},\qquad C_*=\frac{D_\theta}{\sqrt{1-h_+}}.
```

To styczna do $`2\operatorname{arsinh}(v/\sqrt{h_+})`$ w $`C_*`$ oceniona w $`\ell y/4`$. Po pomnożeniu przez $`n(n-1)/(N^2h_-r_{\min}^2)`$ dostajemy $`(4/\ell^2)(1+O(A^{-2}))`$. Pierwsza pochodna kosztuje $`O(A^{-2})`$ przez podział przy $`n=A^2`$ jak w III §8. Wahania $`r^0`$ są $`O(A^{-1})`$. Łącznie z §6, dla dowolnego $`s`$ z bloku, osłona kontrakcji to

```math
 \begin{aligned}
 &\frac{\tau(1-s)}{1-\tau s}
 \frac{1-B(\tau s)(1-r^0(s))_+/A}{a_s^2}+O(A^{-2})\\
 &=1+\frac{\lambda/(1-s)-4/15}{Av_0}+O(A^{-2})
 \le 1-\frac{1}{25Av_0}
 \end{aligned}
```

dla dużego $`A`$, bo $`4/15-2d>1/25`$. Koszt absorpcji rośnie do $`O(Av_0)`$ na blok. Przy $`O(A^2\log m)`$ blokach i przejściach między nimi za $`m^{O(1)}`$ daje to nadal $`\exp[O(A^2\log^2m)]`$.

Jak w III §9 na każdym prefiksie nieliniowość używa tylko wcześniejszych wierszy. Dla ostatniego wiersza wracamy do supremum z wcześniejszych dysków dzięki $`r_i-r_p\ge cA^{-3}/N`$ przy $`i<p`$. Dwie pochodne kosztują tam najwyżej $`m^{O(1)}`$ przez szereg geometryczny. Po zdjęciu wag łączny logarytm kosztu wynosi co najwyżej

```math
 Nf(1/2)+A^{10}+O(A^2\log^2m)=Nf(1/2)+o(m/A^2).
```

## Etap 70. Kontur

### 8. Droga zależna od A i prostszy dowód osłony pasa

*Strona 9 w PDF*

Weźmy małą ustaloną $`\tau_0\le0{,}01`$ jak w III §13. Od kąta $`\theta_0=\arccos(\tau_0/A)`$ do $`A^{-3}`$ przesuwamy koniec całki

```math
 u=v-A\rho(1+cx/A),\qquad Q=16t+2L(w+u).
```

Kładziemy $`\theta_1=v_0^{-2},\ \delta=1/10`$. Zmieniamy wybór z etapu 66 na

```math
 c=\begin{cases}
 c_0(\theta)+1/2-\alpha &\theta_1\le\theta\le\theta_0,\\
 \gamma+1/2-\alpha &\delta/A\le\theta\le\theta_1,\\
 1&A^{-3}\le\theta\le\delta/A .
 \end{cases}
```

Na granicach przechodzimy liniowo między wartościami $`c`$ przy tym samym kącie. Dla dużego $`A`$ oba przejścia zwiększają $`c`$.

**Środkowy zakres z pierwszym łącznikiem.** Niech $`q=1-2\alpha\rho`$. Dla $`|x|\le R_\theta\le\theta`$ mamy

```math
 \frac{|Q-L^2q|}{2L}=\left|-U-c\rho x+\frac{U^2}{2L}\right|
 \le(1+c\rho+O(1/A))\theta .
```

Dla $`\alpha=1/2`$ iloraz prawej strony przez $`\sqrt q`$ jest najwyżej

```math
 \sqrt2(1+\gamma)+O(\theta_1^2+A^{-1})\le P-1/v_0 .
```

Dla $`\alpha=0`$ iloraz jest $`O(\theta_1)`$. Stała przy $`O(1/A)`$ jest wspólna. Wklęsłość pierwiastka daje ten sam wniosek pomiędzy końcami. Wreszcie dla $`a=L\sqrt q>0`$ zachodzi dokładnie

```math
 |Q-a^2|^2=(|Q|-a^2)^2+4a^2(\Im\sqrt Q)^2 .
```

Stąd $`|\Im\sqrt Q|\le P-1/v_0`$, także gdy $`A\theta`$ jest ograniczone i $`t`$ bliskie zeru. Nie dzielimy przez $`\Re\sqrt Q`$.

### 9. Spadek fazy przy małych kątach

*Strona 10 w PDF*

Gdy $`\theta\le\delta/A`$, również na drugim łączniku, mamy $`|U|\le2\theta,\ c\le1`$. Dla $`L\le3A`$ stąd

```math
 |Q-16t|\le3\delta^2+18\delta+4\theta^2<1{,}84 .
```

Wtedy $`|\Im\sqrt Q|^2\le |Q-16t|`$, bo $`16t\ge0`$. Dla $`L>3A`$ mamy $`16t>L^2/3,\ |Q-16t|=O(L\theta)`$ i $`|\Im\sqrt Q|=O(\theta)`$. W obu przypadkach pozostaje stały zapas.

**Dokładność pierwszej poprawki.** Piszemy

```math
 G=\log\sin\theta-\log|u/v|-
             \Re(e^{-U}-e^{\sqrt Q-L})/A ,
```

z $`G=+\infty`$ dla $`u=0`$ i $`\Re\sqrt Q\ge0`$. Dla małych kątów w pasie i $`X=x\theta/R_\theta`$, $`|X|\le\theta`$, mamy jednostajnie

```math
 AG\ge c-\varepsilon-O(\theta+A^{-1}). \tag{6}
```

Istotnie $`K(\theta)=1/2+O(\theta)`$ przez definicję, $`\int_0^{1/2}B=1/2`$ i rozwinięcie sinusa. Z (2) i §2, przez rozwinięcie $`v/A`$, dostajemy

```math
 \frac uv=1-\rho e^{-X}-\frac{\rho Xe^{-X}}A
       \big[K(\theta)-\varepsilon+1/2+c+O(\theta+A^{-1})\big].
```

Reszta znika z $`X`$ przez analityczność i $`v(0)=A`$. Dla $`|X|\le\theta/2`$ iloraz $`|u/v|/\sin\theta`$ jest najwyżej $`3/4`$ przy małym kącie i dużym $`A`$. W pozostałym zakresie $`\rho Xe^{-X}/(1-\rho e^{-X})=1+O(\theta)`$. Z III (14) mamy $`|1-\rho e^{-X}|\le\sin\theta`$. Logarytm modułu, $`\Re e^{-U}=1+O(\theta)`$ oraz $`\Re e^{\sqrt Q-L}\ge0`$ dają (6).

### 10. Jednolity koszt zmiany końca

*Strona 11 w PDF*

Pokażemy dla całej drogi, z pewną stałą $`\kappa>0`$,

```math
 G\ge(\tau-1)f(1/2)+\kappa/A^2 . \tag{7}
```

Dla $`\delta/A\le\theta\le\theta_1`$ z $`c\ge\gamma`$ mamy z (6)

```math
 \begin{aligned}
 AG&\ge d-(1/8+2/5)/v_0-O(v_0^{-2}),\\
 A(\tau-1)f(1/2)&\le d-(1-d\log 10)/v_0+O(v_0^{-2}).
 \end{aligned}
```

Zapas jest dodatni, bo $`1/8+2/5+d\log 10<1`$. Poniżej $`\delta/A`$ granica dolna pierwszej wielkości to co najmniej 1, a górna drugiej to najwyżej $`3d`$. Na pierwszym łączniku i powyżej $`\theta_1`$ przy $`\theta\to0`$ wystarcza $`c\ge0{,}104`$, gdyż koszt w skali $`A`$ to $`O(\log v_0/v_0)`$. Drugi łącznik ma $`c\ge\gamma`$.

**Pozostałe kąty.** Stosujemy III §§10–13 na dyskach co najwyżej tak dużych jak tam, bo $`\varepsilon<0{,}003`$. Mamy $`|\Im\sqrt Q|\le P-\kappa/A`$. Dla granicy kąta wewnątrz $`(0,P)`$ w krytycznych punktach $`x\to\pm\mathrm{i}\theta`$ granica dolna $`AG`$ wynosi co najmniej
$`\rho[\theta(K-0{,}003+c)-\sin\theta/2]/\sin\theta>0`$ przez (4), a koszt dąży do zera. Poza nimi wystarcza ścisła nierówność III (14).

Gdy $`\theta\to P,\ A\rho\to\infty`$, mamy z III §12 zapas rzędu $`\rho/A`$ wobec kosztu $`O(\rho^2/(Av_0))`$. Dla ograniczonego $`\beta=A\rho\ge\tau_0`$ wzór III (15) daje

```math
 A^2G\ge 0{,}057J_{-\beta}-
     (1-0{,}624P)\beta(1-e^{-\beta})+o(1)
```

w przypadku granicznym, gdzie $`J_q=e^q-1-q`$. Mamy $`2J_{-\beta}\ge\beta(1-e^{-\beta})`$ i $`0{,}057/2>1-0{,}624P`$. Koszt to $`O(A^{-3}/v_0)`$. Przez wyczerpanie podciągów otrzymujemy (7).

## Etap 70. Audyt dwóch wejść

### 11. Od pierwszego konturu do pochodnej w zerze

*Strona 12 w PDF*

Pierwszy kontur z III §§13–15 pozostaje ten sam. Dla $`|x|\le R_P`$ i $`\xi=v+q(1+cx/A)`$ z $`c`$ zamrożonym przy $`\theta_0`$ spadek fazy jest co najmniej $`\kappa q^2/A^2`$ na $`[-\tau_0,M_0]`$ ze stałym dużym $`M_0`$. W granicznych punktach $`\pm\mathrm{i}P`$ kontrolę zapewnia górna granica z III §13

```math
 1/2-0{,}057\,J_q/q^2-0{,}624P(e^q-1)/q<0 .
```

Oba ilorazy są rosnące przez całkowanie $`e^{sq}`$ z wagą $`1-s`$ lub 1 na $`[0,1]`$. Wystarcza $`q=-0{,}01`$. Z osłony ogona, wyższych wyrazów theta i obrotu krótkiego odcinka pierwszego składnika w III §§14–15 wynika błąd względny $`O(e^{-\kappa m/A^2})`$ wobec $`{\cal A}_0`$. Tu $`f(1/2)=0`$ dla $`\theta=P`$.

Dalej dzielimy ruch w kącie na odcinki długości do $`A^{-7}`$, zachowując oba łączniki. Używamy dysku z mniejszego kąta. Zmiana $`f(1/2)`$ na kroku jest $`O(A^{-4})`$. W różnicy całek bierzemy $`m-1`$ kopii różnicy faz, jak w III §15. Z (7), długości drogi $`O(A)`$, osłony pasa i $`\Re\sqrt Q\le L+C`$ otrzymujemy błąd względny co najwyżej $`\exp[-Nf(1/2)-\kappa' m/A^2]`$. Ostatni ruch przy $`\theta=A^{-3}`$ do $`u=0`$ zmienia część wykładniczą fazy o $`O(e^{-A}/A)`$ jak w III §16.

Logarytmowanie jest dopuszczalne przez sumowalną małość błędów na zagnieżdżonych dyskach. Dwie pochodne w (5) kosztują $`O(A^8v_0^2)`$ przez §6. Z §7 każda zmiana $`Z_i`$ jest $`O(e^{-\kappa''m/A^2})`$, co odtwarza warunek $`A^{-3}`$. Po $`O(A^7)`$ ruchach pochodna rzędu $`j`$ sumy zmian w zerze kosztuje jeszcze $`j!A^{6j}`$. Błąd modelu z §5 różniczkujemy osobno na promieniu $`0{,}05`$. Dla rzeczywistego $`x`$ blisko zera końcowa droga składa się w pierwotną całkę, więc zgadzają się też pochodne. Mamy $`Z_i(0)>0`$ przez (3) dla modelu z błędem. Zaczynając od $`F_1>0`$, stosujemy (5) jako tożsamość w otoczeniu zera na każdym skończonym kroku i dostajemy indukcyjnie $`F_{i+1}>0`$ oraz (3).

### 12. Dolna granica dla każdego dużego rzędu

*Strona 13 w PDF*

Ustalmy $`A_0`$ wystarczająco duże dla §§2–11. Gdy $`z\ge B_0=\max(96,A_0 e^{2A_0})`$, mamy $`A\ge A_0`$ z $`z\le Ae^{2A}`$. Niech $`\pi A_m e^{2A_m}=m`$. Ponieważ $`L\ge2A`$, mamy $`A\le A_m`$. Funkcja

```math
 J(a)=\frac{d-1/\log a}{a\log a}
```

jest dodatnia i malejąca dla dużego $`a`$, przez różniczkowanie. Zatem $`\tau\ge1+J(A_m)`$. Dla $`z\le B_0`$ stosujemy I (1) i II (1) jak w §1. Wystarcza jeden próg, bo $`J(A_m)\to0`$ i $`B_0`$ jest ustalone. Na całej półosi mamy $`F_j>0`$ do

```math
 1+\left\lfloor m(1+J(A_m))/2\right\rfloor .
```

Z IV §4 po dwukrotnym użyciu kryterium wrońskianowego dostajemy właściwe znaki wszystkich minorów do tego samego rzędu.

**Skala wspólna dla obu granic.** Od teraz oznaczamy

```math
 \begin{gathered}
 n=r-1,\quad M=2n,\quad A=A_M,\quad \ell=\log A,\\
 \nu=M/A,\quad H_n=\nu/\ell,\quad w=4M/A^2 .
 \end{gathered}
```

Niech $`m=2r-\lfloor(d-1/\ell-1/\ell^2)H_n\rfloor`$. Dla dużego $`r`$ mamy $`m\le M,\ m/M=1+O(1/(A\ell))`$, zatem

```math
 mJ(A_m)\ge mJ(A)
   =(d-1/\ell+O(1/(A\ell)))H_n\ge 2r-m .
```

Podłoga zachowuje wymagany zakres. Stąd dla $`\Delta(r)=2r-m(r)`$

```math
 \Delta(r)/H_n\ge d-1/\ell-O(1/\ell^2). \tag{8}
```

Otrzymaliśmy pełną dolną granicę etapu 66 z oszacowaniem reszty. Nie jest wymagany wybór podciągu rzędów.

### 13. H+ na rosnącym odcinku

*Strona 14 w PDF*

W §12 ustaliliśmy $`M,A,\ell,w`$. Rozpatrujemy $`M-O(H_n)\le m\le M`$ i $`0\le t\le T=64\ell^2`$. Parametry siodła z §2 przy tym $`m,t`$ oznaczmy przez $`a,L`$, zatem $`a=L/2-8t/L`$. Z równania $`L+\log a=\log(m/\pi)`$ i jego monotoniczności mamy

```math
 L=2A_m+O(T/A_m^2),\quad a=A_m+O(T/A_m),
 \quad A_m=A+O(1/(A\ell)).
```

Zatem $`mk/a=w_m(1+O(T/A^2))`$, gdzie $`w_m=4m/A_m^2`$. W szczególności $`a\to\infty`$ jednostajnie. Piszemy

```math
 P_i=w^{m-2i}F_{i+1}/F_i,\quad
 B_i=P_i/P_{i-1},\quad D_i=-w^{-1}\partial_t\log P_i .
```

Przesunięcie z §2 oznaczmy teraz przez $`W`$. Z (3) i $`W_x(0)=-a-1/2+O(a^{-1})`$ otrzymujemy dla $`s=i/m`$

```math
 \begin{aligned}
 B_i&=(w_m/w)^2 s(1-s)
     [1+(B(s)-1)/A_m+O((1+T)/A^2)],\\
 D_i&=(w_m/w)[1-2s+\Gamma(s)/A_m+O((1+T)/A^2)],\\
 \Gamma(s)&=2s-(1-2s)\log(1-s).
 \end{aligned} \tag{9}
```

Pierwszy wzór dotyczy $`1\le i\le\lfloor m/2\rfloor`$, drugi także zera. Rzeczywiście $`a\partial_W\log B_i=2+(B(s)-3)/a+O(a^{-2})`$ przez (3) dla pochodnej, jak w etapie 69 §4. Używamy $`\partial_t=k\partial_W`$ przy zamrożonych parametrach, $`D_0=mk/(wa)(1+O(1/m))`$ z §§5 i 11 oraz $`\Gamma'=3-B`$. W zerze, z III (5) i przywrócenia $`k^{-m}/(m-1)!`$, mamy również

```math
 \log(w_m^m a_m(0))=m-m/A_m+O(\log m).
```

To daje oszacowania H+ z zapasem. W dalszych wzorach $`w`$ oznacza wyłącznie skalę z §12.

## Etap 70. Granica górna

### 14. Koszt przeniesienia znaków

*Strona 15 w PDF*

Niech $`d\le\Lambda\le2d,\ h=\lceil\Lambda H_n\rceil,\ H'=h+1`$. Załóżmy na $`[0,T]`$ nieujemność $`F_j(m;t),F_{j+1}(m;t)`$ w zakresie

```math
 0\le j\le n,\qquad M-2H'\le m\le M,\qquad m-j\ge n-H'. \tag{10}
```

W oszacowaniach z etapu 69 §§5–8 można teraz zastąpić straty $`o(\nu)`$ przez $`O(\nu/\ell)`$, ze stałą niezależną od $`\Lambda`$. Podajemy rachunek.

**Normy i wartości wielomianów.** W iloczynie $`P_q=P_0\prod_{i=1}^q B_i`$, $`q=\lfloor m/2\rfloor`$, znika pierwsza poprawka, bo $`\int_0^{1/2}(B(s)-1)\,ds=0`$. Używamy $`a_m(t)\le a_m(0)`$. Reszta w logarytmie kosztuje $`O(\log M+M(1+T)/A^2+H_n/A)=O(\nu/\ell)`$ przez (9). Zatem $`P_q\le\exp(-\nu+O(\nu/\ell))`$, z dwustronnym oszacowaniem w zerze. Cofanie do $`j\le q`$ dodaje najwyżej $`C(n-j)`$ jak w etapie 69 §5.

Niech $`{\cal L}_m^t(X^i)=w^{m-i}a_{m-i}(t)`$, zaś $`Q_j^{m,t}`$ będą monicznymi wielomianami ortogonalnymi dla tego funkcjonału. W rekurencji dla $`R_j=(-1)^jQ_j^{m,t}(-1)`$ dodatnie współczynniki $`1+D_i,B_i`$ zmieniają się względem $`M,0`$ względnie o $`O(1/(A\ell)+(1+T)/A^2)=O(1/(A\ell))`$ do $`j=q`$. Dla $`B_i`$ przy $`i=0`$ pomijamy zerowy składnik. Po $`n`$ krokach daje to czynnik $`e^{O(\nu/\ell)}`$.

Dla $`2j>m`$ przejście do $`(m-j,2(m-j))`$ z etapu 69 §7 kosztuje dodatkowo $`e^{O(h)}`$. Znak $`R_j(m-1)`$ wykorzystujemy wyłącznie w mniejszym zakresie z $`h`$ zamiast $`H'`$. W ten sposób zachowujemy dodatkowy poziom wymagany na brzegu. Pracujemy na gęstym zbiorze ścisłych znaków jak w etapie 69 §2.

### 15. Aproksymacja na rosnącym prostokącie

*Strona 16 w PDF*

Niech $`Q=Q_n^{M,0}`$ i $`g(t)={\cal L}_M^t(Q^2)`$. W zmianie bazy o $`j\le h`$ poziomów z etapu 69 §8 mamy koszt $`e^{O(\nu/\ell)}`$ przez §14. Zmiana punktu $`0\to t`$ dodaje czynnik co najwyżej $`e^{CwT}`$ również z wagą geometryczną stopnia, bo współczynniki są ograniczone przez $`(CwT)^i/i!`$ przy spadku stopnia o $`i`$. Mamy $`wT=O(\nu \ell^2/A)=o(\nu/\ell)`$. Po przejściu przez ciągłość dostajemy

```math
 |g^{(j)}(t)|\le w^j e^{-\nu+O(\nu/\ell)}
        \qquad(0\le j\le h,\ 0\le t\le T).
```

**Okręgi z etapu 69 §§9–12.** Używamy tamtych $`J_q,\chi_q,S_q,\nu_q=2q/A_{2q}`$. Dla $`\lceil\sqrt n\rceil\le q\le n`$ mamy $`A_{2q}\asymp A`$. Z (9) zastosowanego w zerze na poziomie $`2q`$

```math
 \operatorname{tr}J_q=\nu_q^2(1+O(1/A)),\qquad
 \max_{\zeta\in{\rm spec}(J_q)}|\zeta|=O(\nu_q/A).
```

Druga osłona używa sprzężenia diagonalnego z etapu 69 §9. Przy $`|u|\le12\ell`$ bierzemy $`a=\max(|u|,1/\ell)/\sqrt2,\ |z|=a/\nu_q`$. Iloczyn modułu wartości własnej i promienia jest $`O(\ell/A)`$. Rozwinięcie logarytmu daje

```math
 \log\frac1{\chi_q(z)\chi_{q+1}(z)}
     =2\nu_q^2 z+O(\nu_q \ell^2/A)
```

dla $`q<n`$, również dla $`\chi_q^2`$ do $`n`$. Wynika to z sumy wyrazów od drugiego, $`O(q\ell^2/A^2)`$, i błędu śladu. Maksimum części rzeczywistej $`2\nu_q^2z-u^2/z`$ wynosi $`\nu_q|2a-\overline u^2/a|\le\nu_q(2\sqrt2|\Im u|+O(1/\ell))`$. Mały promień w pobliżu $`u=0`$ jest tu istotny.

### 16. Ile kosztuje odrzucenie reszty Taylora

*Strona 17 w PDF*

Niech $`\sigma=2\sqrt2,\ b=\pi/8`$, więc $`\sigma b=1+d`$. Z tożsamości różnicowej dla $`S_{q+1}-S_q`$ z etapu 69 §10, poprzedniego okręgu i osłony normy w zerze mamy

```math
 |S_{q+1}(u^2)-S_q(u^2)|\le
 \exp\{(\sigma|\Im u|-1)\nu_q+O(\nu_q/\ell)\}.
```

Dla $`q_*=\lceil\sqrt n\rceil`$ można bezpośrednio użyć
$`S_{q_*}(u^2)=a_{2q_*}(0)[J_{q_*}^{2q_*}e^{-u^2J_{q_*}}]_{00}`$.
Po sprzężeniu z §15 norma macierzy jest $`O(q_*)`$, a element $`00`$ pozostaje ten sam. Z §13 logarytm modułu jest od góry $`O(q_*(\log n+\ell^2))=o(\nu/\ell)`$. Sumowanie daje

```math
 |S_n(u^2)|\le e^{\sigma\nu|\Im u|+O(\nu/\ell)} .
```

Tę samą granicę spełnia $`K'(u^2)`$ dla jądra odwrotnego operatora $`{\cal B}`$ z etapu 69 §12. W całce po okręgu dochodzi tylko czynnik $`\nu/a`$. W szczególności na $`[0,T]`$ mamy $`\|{\cal B}\|\le e^{O(\nu/\ell)}`$.

Dla wielomianu Taylora $`P_g`$ stopnia $`h-1`$ z §15 mamy na $`|t|\le144\ell^2`$ osłonę $`e^{-\nu+O(\nu/\ell)}`$. Na $`[0,T]`$ reszta ma dodatkowy czynnik $`(wT)^h/h!`$. Ponieważ $`T=64\ell^2`$ i $`h=\Lambda\nu/\ell+O(1)`$,

```math
 h\log(ewT/h)=-\Lambda\nu+3\Lambda\nu\,\frac{\log \ell}\ell+O(\nu/\ell).
```

Z tożsamości (11) etapu 69 i splotu z $`K'`$ funkcja całkowita $`E(u)=S_n(u^2)+({\cal B}P_g)(u^2)`$ spełnia

```math
 \begin{aligned}
 \log |E(u)|&\le\sigma\nu|\Im u|+O(\nu/\ell) &&(|u|\le12\ell),\\
 \log |\Phi(u)-E(u)|&\le-\nu(1+\Lambda-3\Lambda\log \ell/\ell)+O(\nu/\ell)
 &&(u\in[-8\ell,8\ell]).
 \end{aligned} \tag{11}
```

## Etap 70. Wąski przedział

### 17. Jeden składnik wystarcza do wykrycia sygnału

*Strona 18 w PDF*

Ustalmy $`\eta=1/(16\ell^2),\ y=b-1/\nu,\ N_*=\sqrt\nu`$. Używamy unitarnej transformaty ze znakiem dodatnim. Definiujemy

```math
 \begin{aligned}
 f(u)&=e^{-\eta\nu u^2}\Phi(u),\qquad
 G(x)=e^{-\eta\nu y^2} f(x+\mathrm{i} y),\\
 U(s)&=\nu^{-9/4} G(s/N_*),\quad
 \alpha_*=\sigma+2/\ell,\quad
 J_\ell=[\alpha_*-1/\ell,\alpha_*+1/\ell].
 \end{aligned}
```

Pokażemy, że dla pewnego $`c>0`$

```math
 \nu^{-4}\int_{\xi/\nu\in J_\ell}|\widehat G(\xi)|^2\,d\xi
 =\int_{\zeta/N_*\in J_\ell}|\widehat U(\zeta)|^2\,d\zeta
 \ge c N_*^{-2/3}. \tag{12}
```

Przy zmiennych $`\eta,J_\ell`$ nie wystarczy powołanie się na granicę dla stałej funkcji testowej z etapu 69.

Piszemy $`a_j=\pi(j+1/2)^2`$ w części widmowej (§§17–21). Na stałym zwartym odcinku w $`s>0`$ transformacja theta z etapu 69 §14 daje

```math
 \begin{aligned}
 U(s)&=\sum_{j\ge0} A_j(s)e^{\mathrm{i} N_*\phi_j(s)}+O(1/N_*),\\
 \phi_j(s)&=a_j/(4s)-2\eta b s,\\
 A_j(s)&=-2e^{\mathrm{i} b}a_j^2(4\mathrm{i} s)^{-9/2}
        \exp(-\eta s^2-a_j/(4s^2)-\mathrm{i} a_j/2).
 \end{aligned}
```

Istotnie dla $`\delta=\mathrm{i}(\exp(4s/N_*-4\mathrm{i}/N_*^2)-1)`$ mamy $`1/\delta=-\mathrm{i}N_* /(4s)+1/(4s^2)+\mathrm{i}/2+O(1/N_*)`$. Między tym wyrażeniem dokładnym i głównym część rzeczywista jest co najmniej stałą dodatnią. Błąd w wykładniku po potęgowaniu kosztuje więc $`O(a_j e^{-c a_j}/N_*)`$. Pozostałe czynniki z dokładnego wzoru dają dodatkowo co najwyżej wielomian w $`a_j`$. Osłony są jednostajne przy $`0<\eta\le1`$.

### 18. Lokalizacja w dwóch zmiennych

*Strona 19 w PDF*

Wybieramy $`s_0=\sqrt{a_0/[4(\alpha_*-2\eta b)]}`$, więc $`\phi_0'(s_0)=-\alpha_*`$. Punkt ten zbiega do dodatniej liczby. Niech $`w_*=N_*^{-2/3}`$, a $`\chi`$ będzie gładka o nośniku w $`(-1,1)`$, nieujemna, o całce 1. Kładziemy

```math
 V(s)=\chi((s-s_0)/w_*)\,e^{-\mathrm{i}N_*\alpha_*s}.
```

W $`\langle U,V\rangle=\int U\overline V`$ wyraz $`j=0`$ wynosi

```math
 w_* e^{\mathrm{i} N_*(\phi_0(s_0)+\alpha_*s_0)}
 \big[A_0(s_0)+O(w_*+N_*w_*^2)\big] .
```

Jego moduł jest co najmniej stałą razy $`w_*`$. Dla $`j\ge1`$ pochodna $`\phi_j'+\alpha_*`$ jest na nośniku oddzielona od zera co najmniej przez $`c a_j`$. Pochodna obwiedni $`\chi((s-s_0)/w_*)`$ ma ograniczoną normę całkową. Całkowanie przez części kosztuje $`O(1/N_*)`$ po zsumowaniu, bo amplitudy i ich pierwsze pochodne są ograniczone przez $`C(1+a_j)^3e^{-c a_j}`$. Stąd $`|\langle U,V\rangle|\ge c w_*`$.

**Usunięcie częstotliwości spoza przedziału.** Mamy $`\|U\|_2=O(\ell^{3/2})`$. Istotnie (18) etapu 69 daje dla $`|s|\le x_0N_*`$ osłonę $`C(1+|s|)e^{-\eta s^2}`$ ze stałą niezależną od $`\eta`$. Poza tym zakresem używamy $`C\nu^{1/4}e^{-\eta s^2}`$, którego norma na ogonie dąży do zera. Przez przesunięcie i skalowanie Fouriera

```math
 \|\widehat V\,{\bf1}_{\zeta/N_*\notin J_\ell}\|_2
 \le C\sqrt{w_*}\,(N_*w_*/\ell)^{-2}.
```

Wystarcza druga pochodna $`\chi`$ w normie kwadratowej. Iloczyn tej granicy z $`\|U\|_2`$ jest $`O(\ell^{7/2}/N_*)=o(w_*)`$. Plancherel i $`\|V\|_2=O(\sqrt{w_*})`$ dają (12).

## Etap 70. Złożenie

### 19. Sprzeczność i przejście do wszystkich rzędów

*Strona 20 w PDF*

Wybieramy $`\Lambda=d+(3d\log \ell+B_*)/\ell`$ ze stałą $`B_*>0`$ dostatecznie dużą. Stałe w (11) są wspólne dla $`d\le\Lambda\le2d`$. Ponieważ $`(\log \ell)^2/\ell\to0`$, błąd na osi można więc ograniczyć przez $`e^{-\nu(1+d+4/\ell)}`$. Dla $`\xi/\nu\in J_\ell`$ obliczamy $`\widehat f`$. Poza $`[-8\ell,8\ell]`$ wkład jest $`O(e^{-4\nu})`$. W środku zastępujemy $`\Phi`$ przez $`E`$ i przesuwamy kontur do wysokości $`8\ell`$. Wierzchołki prostokąta mają moduł poniżej $`12\ell`$. Na górze w skali $`\nu`$ wykładnik jest najwyżej

```math
 -8\ell/\ell+\eta(8\ell)^2+O(1/\ell)=-4+O(1/\ell).
```

Na bokach $`-y'/\ell+\eta(y')^2\le0`$ dla $`0\le y'\le8\ell`$, a z części rzeczywistej argumentu dochodzi $`-4`$. Czynniki długości są $`O(\ell)`$. Jak w etapie 69 (14), przesuwając samą $`\Phi`$ z wagą jedynie wewnątrz pasa, mamy

```math
 \widehat G(\xi)=e^{y\xi-\eta\nu y^2}\widehat f(\xi),\qquad
 y\xi\le \nu(1+d+3b/\ell).
```

Zatem $`|\widehat G|\le e^{-\nu/\ell}`$ dla dużych $`n`$, sprzecznie z (12).

Jak w etapie 69 §18 naruszenie (10) daje $`k=n-j<H'`$, bo dla $`k\ge H'`$ działa (3). Z konieczności znaków dla poziomów powyżej minimum i monotoniczności $`m(r)`$ mamy

```math
 \Delta(r)+\Delta(r-k)<2H'+4.
```

Istotnie $`m(r-k)>m\ge M-H^\prime-k`$, zatem $`\Delta(r-k)<H^\prime+2-k`$ oraz $`\Delta(r)\le\Delta(r-k)+2k`$. Jednostajnie $`H_{n-k}/H_n=1+O(1/(A\ell))`$, więc (8) w rzędzie $`r-k`$ daje

```math
 \Delta(r)/H_n\le d+(6d\log \ell+O(1))/\ell .
```

Wreszcie $`2A=\log r-\log\log r+O(1)`$, $`\ell=L_r-\log 2+O(L_r/\log r)`$ i $`H_n\log r\,L_r/r=4(1+\log2/L_r+O(L_r^{-2}))`$. Łącząc to z (8), otrzymujemy obie strony (1).

## Etap 70. Kontrole

### 20. Kontrola przedziałowa argumentu z §18

*Strona 21 w PDF*

Niezależnie od asymptotyki w §17 można skontrolować moduł $`\langle U,V\rangle`$ dla ciągłego zakresu $`N_*\ge 2^{24}`$. Z $`\nu=\pi e^{2A}`$ mamy $`1/\ell\le2/5`$. Wprowadzamy $`\rho=N_*^{-1/3}`$, $`t_*=\rho^3,\ s=s_0+\rho^2u,\ |u|\le1`$ i $`k_*=\alpha_*-2\eta b`$. Połóżmy

```math
 \begin{gathered}
 z=4t_*(s-\mathrm{i} t_*),\qquad W=(e^z-1)/z,\\
 H=(e^z-1-z)/z^2,\quad D=N_*\delta=4\mathrm{i}(s-\mathrm{i} t_*)W .
 \end{gathered}
```

Dla $`z=0`$ używamy wartości granicznych $`W,H`$. Aby uniknąć utraty dokładności przez odejmowanie dużych liczb, przy $`t_*>0`$ stosujemy

```math
 F=\frac1\delta+\frac{\mathrm{i} N_*}{4s}
   =\mathrm{i} H/W+\frac1{4s(s-\mathrm{i} t_*)}.
```

W wyrażeniu $`U(s)e^{\mathrm{i}N_*[\alpha_*s-\phi_0(s_0)-\alpha_*s_0]}`$ oznaczmy $`a=\pi/4,\ Y=\mathrm{i}+\delta,\ U_*=t_*s+\mathrm{i}(b-t_*^2)`$. Pierwszy wyraz z etapu 69 §14 jest dokładnie równy

```math
 \begin{aligned}
 &2D^{-9/2}\exp\left(U_*-\eta s^2-aF+
     \mathrm{i}(\rho k_*u^2/s+2\eta s t_*)\right)\\
 &\quad\cdot\left[Y^2(a^2-3a\delta+3\delta^2/4)
        +(3Y/2)(a\delta^2-\delta^3/2)\right].
 \end{aligned}
```

Pozostałość fazy wynika z $`a/(4s)+k_*s-2k_*s_0=k_*(s-s_0)^2/s`$. Potęgę $`D^{-9/2}`$ liczymy z głównego logarytmu, zgodnie z dojściem z prawej półpłaszczyzny.

Program packet70.py dzieli $`[0,2/5]`$ dla $`1/\ell`$ na 32 części i jednocześnie obejmuje $`0\le\rho\le1/256`$ oraz całe $`[-1,1]`$ dla $`u`$. Mamy $`|z|<10^{-6}`$, więc w $`W,H`$ błąd po wyrazie liniowym nie przekracza $`10^{-12}`$ przez szereg wykładniczy. Sprawdzamy $`\Re F>3,\ |D|>0{,}8,\ |Y|<2,\ |\delta|<1,\ e^{\Re U_*}<2`$. Dla $`j\ge1`$ moduły są co najwyżej $`200 a_j^2 e^{-3a_j}`$. Suma tych osłon jest mniejsza od $`10^{-5}`$, bo $`7<a_1<8,\ a_{j+1}-a_j>12`$ i $`a_{j+1}/a_j\le25/9`$.

### 21. Wyniki i zakres weryfikacji

*Strona 22 w PDF*

Po pomnożeniu wyrażenia z §20 przez $`-e^{9\pi\mathrm{i}/4}`$ część rzeczywista pierwszego wyrazu pomniejszona o osłonę ogona przekracza $`0{,}04`$ w każdej komórce. Całkowanie z nieujemną wagą $`\chi`$ z §18 daje

```math
 |\langle U,V\rangle|\ge0{,}04\,N_*^{-2/3}\qquad(N_*\ge 2^{24}).
```

Obliczenie w Arb z precyzją 96 i 180 bitów dało w obu przypadkach dolną granicę około $`0{,}04173197`$ dla współczynnika. Sprawdzamy ścisłą nierówność z $`0{,}04`$. Próg dotyczy tylko tego iloczynu skalarnego. Przejście do (12) pozostaje asymptotyczne.

**Dwa nowe testy.** Plik angles70.py odtwarza 91 współczynników wymiernych z §4 i odwraca zamianę bazy. Plik bernstein70.csv zawiera każdy licznik i mianownik. Program packet70.py ogranicza pełną sumę na nośniku funkcji testowej z uwzględnieniem ogona. Obie kontrole są oddzielone od identyfikacji minimum liczby całkowań.

**Wcześniejsze prace.** Sprawdzono sumy SHA-256 pakietów 65, 66 i 69. Pełny przebieg `check_all.sh` w katalogu pracy bazowej z oboma strumieniami wyjścia dał dziennik identyczny bajt po bajcie z checks/replay.log. Odtworzono też dzienniki check66.py i check69.py. Numeryczne przybliżenie widma spectrum69.py nie wchodzi do nowego argumentu.

**Co pozostaje do recenzji.** Zależności z §1 obejmują w szczególności certyfikaty części I i II, przejście od rekurencji do osłon na dyskach, porównanie całek na pierwszym konturze i tożsamości aproksymacyjne etapu 69. Audyt potwierdza zgodność skal w badanych przejściach. Powtórzenie programu nie sprawdza samo z siebie, czy każda jego nierówność odpowiada dokładnie wymaganej nierówności analitycznej. Nie wyznaczono wartości stałej $`C`$ w (1) ani rzędu, od którego (1) można zastosować liczbowo.
