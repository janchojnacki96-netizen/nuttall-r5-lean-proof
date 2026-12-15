# Dokładny wzór poza zbiorem o mniejszym wykładniku

[Wersja ze składem matematycznym (PDF)](Sra_etap98.pdf) · [Źródło (TeX)](Sra_etap98.tex) · [Kod i instrukcja](README.md)

**Etap 98**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Niech $`n=r-1,\ 2n=\pi A e^{2A},\ \ell=\log A`$. Używamy modelu z etapu 81, $`D_A=D(A)`$ z etapu 90 i fazy $`T_\star`$ z etapu 94 C1. Zakładamy wejścia i rozwinięcie macierzy z etapów 93–95 oraz §§1–9 etapu 97. Nie potrzebujemy redukcji z jego dalszych paragrafów.

**Twierdzenie do audytu.** Dla dużego $`R`$ rozpatrujemy $`R\le r\le2R`$. Kiedy

```math
 x_\star=\operatorname{dist}(T_\star,\pi/2+\pi\mathbb Z)\ge R^{-1/16},
```

korzystamy z progów A1 $`g_0(r),g_1(r)`$. Niech $`j_0=0`$ dla $`(-1)^n\cos T_\star>0`$, a $`j_0=1`$ w pozostałych przypadkach. Jeśli

```math
 \operatorname{dist}(g_{j_0}(r),\mathbb Z)>R^{-1/16},
```

to dla dostatecznie dużych $`R`$ zachodzi

```math
 \boxed{\displaystyle m(r)=2(r-1)-\lfloor g_{j_0}(r)\rfloor .}
```

Oba warunki łącznie wyłączają najwyżej $`O(R^{15/16})`$ rzędów. Po sumowaniu po przedziałach dwukrotnych dostajemy taki sam rząd osłony liczby wyjątków do $`R`$. Wyłączenie oznacza brak gwarancji tego wzoru.

W A6 i B5–B6 zmniejszamy liczbę wyłączeń do $`O(R^{3/4+o(1)})`$, stosując dwa różne progi odcięcia. Brakuje efektywnych stałych dla konkretnego zakresu liczb i niezależnej kontroli całego argumentu.

## Etap 98. A  ·  Model

### A1. Dwie gałęzie rzeczywistego progu

*Strona 2 w PDF*

Piszemy $`{\cal P}`$ dla osłony przez ustaloną potęgę $`A`$ razy stałą. Do definicji używamy wyłącznie funkcji modelowych z §§1–4 etapu 97 w $`s=0`$, również dla rzeczywistych $`r,h`$. Mamy wtedy

```math
 q=n,\quad m=2n-h=\pi a e^{2a},\quad p=h/\nu,\quad
 \nu=m/a,\quad f=q/m .
```

Niech $`d_c,C_c,g_c`$ oznaczają odpowiednio $`d_\circ,C_0,g`$ z §4 tamtej pracy obliczone przy $`h=h_\star`$. Wtedy $`a=a_\star,\ p=p_0(a_\star)`$, a $`T(0)=T_\star`$ przez etap 94 C1. Mamy

```math
 d_c\asymp1/\ell,\quad C_c\asymp1,\quad
 g_c\sim y_0/(2A),\qquad W_c=W(T_\star,d_c).
```

Przy $`x_\star\ge R^{-1/16}`$ zachodzi $`A^{-C}x_\star\le|W_c|\le A^C x_\star`$, przez A1–A3 etapu 94.

Dla $`j=0,1`$ definiujemy $`g_j(r)`$ jako rozwiązanie w $`h`$ następującego równania

```math
 \begin{aligned}
 \mathcal L_j(r,h)
 &=\log\left(\frac{C_c\,\nu^2 |W_c|\,g_c^{2j}}{1+g_c^2}\right)
                 -m\sigma(0)=0,\\
 |h-h_\star|&\le 3A/\ell.
 \end{aligned}
```

W $`\sigma(0)`$ z etapu 97 §2 podstawiamy bieżące $`m,q`$. Nie zamrażamy wyrazu $`m\sigma(0)`$. Zera są wyznaczone przez funkcje analityczne i minimum jednej funkcji ściśle wypukłej. Nie ma tu nieznanego znaku żadnego wyznacznika całkowitego rzędu.

### A2. Wydzielenie dużego wyrazu

*Strona 3 w PDF*

Niech $`b=h-h_\star,\ m=m_\star-b,\ m_\star=2n-h_\star`$. Przy $`s=0`$ mamy dokładną tożsamość modelową

```math
 \begin{aligned}
 m\sigma(0)&=11a/2-1+\nu[{\cal Q}_0(1/a,p)-p\log a]
                +E(1/a,p,1/m),\\
 p-p_0(a)&=\frac{B}{\nu},\qquad
 B=h-H_0(m)=b+\int_0^b H_0'(m_\star-u)\,du .
 \end{aligned}
```

Funkcja $`E`$ jest gładka z ograniczonymi pochodnymi blisko zera. Istotnie po pomnożeniu funkcji celu przez $`a`$ i odjęciu stałych niezależnych od argumentu $`\rho`$ poprawka wynosi $`-2a{\cal C}_1(f,\rho/a)/m`$. Współczynnik $`a{\cal C}_1`$ jest analityczny w $`1/a,p,\rho`$, bo $`{\cal C}_1(f,0)=0`$. Korzystamy z niezerowej krzywizny i funkcji uwikłanej. Różnica minimów przeskalowanych jest podzielna przez $`1/m`$. Po pomnożeniu przez $`\nu`$ daje składnik z czynnikiem $`1/a`$. Do $`E`$ wchodzi też $`{\cal N}_1(f)`$ z etapu 93 A3. Wyraz główny to definicja $`{\cal Q}_0`$ z etapu 81 §12.

Rozwinięcie Taylora w $`p`$ ma postać

```math
 \nu[{\cal Q}_0(1/a,p)-p\log a]
 =-D(a)B+(B^2/\nu)E_2(1/a,p,p_0(a)),
```

z gładkim $`E_2`$. Reprezentacja usuwa odejmowanie dwóch wyrazów rzędu $`\nu`$ przy szacowaniu pochodnych. Na całym przedziale A1 mamy $`B=b+O(\ell^{-2})`$.

### A3. Jednoznaczność i ruch progu

*Strona 4 w PDF*

Z A2 i $`\log \nu=2a+\log\pi`$ dostajemy

```math
 \begin{aligned}
 \mathcal L_j(r,h_\star+b)
 &=D_A b-3A/2+\log x_\star+O(\ell),\\
 \partial_b\mathcal L_j(r,h_\star+b)&=D_A+o(1).
 \end{aligned}
```

W drugim wzorze używamy $`B_b=1+H_0'(m)=1+O(1/(A\ell))`$, $`a_b=O(1/r)`$ i $`D'(a)=O(1/a)`$. W pierwszym $`a=A+O(1/(A\ell))`$. Ponieważ $`-\log x_\star\le (\log R)/16=A/8+O(\ell)`$, oba końce przedziału w A1 dają przeciwne znaki. Jest dokładnie jedno rozwiązanie i

```math
 g_j=h_\star+b_j,\qquad
 b_j=(3A/2-\log x_\star)/D_A+O(1).
```

Przy stałym $`b`$ wszystkie składniki A2 mają pochodne po $`r`$ co najwyżej $`{\cal P}/r`$. Istotnie $`a_r=O(1/r)`$, $`(1/\nu)_r=O(1/(r\nu))`$, $`H_0''(m)=O({\cal P}/r)`$ przez dwukrotne różniczkowanie definicji etapu 81 §12. Te same osłony dotyczą logarytmów $`C_c,g_c`$ i pochodnej $`d_c`$ przez gładkość w $`1/a_\star,p_0(a_\star),1/m_\star`$ oraz $`g_c\asymp1/A`$. Dla $`\log|W_c|`$ z A1 i $`T_\star'=O(R^{-1/2})`$ otrzymujemy $`O({\cal P}R^{-7/16})`$. Dzieląc przez $`\partial_b\mathcal L_j`$ dostajemy

```math
 |b_j'(r)|\le R^{-7/16+o(1)}
```

na każdej składowej dopuszczalnego zbioru. Pochodna nie przechodzi przez wybór parzystości.

## Etap 98. A  ·  Przeniesienie znaku

### A4. Dokładność przy poziomach całkowitych

*Strona 5 w PDF*

Dla $`h`$ odległego o co najwyżej 1 od $`g_{j_0}`$ stosujemy etap 97 §§1–8. Warunek na $`h`$ ze strony tytułowej tamtej pracy zachodzi przez A3, bo $`x_\star\ge R^{-1/16}>1/N_\star`$. Mamy

```math
 M\le {\cal P}/x_\star,\qquad
 N_0=R^{1/2+o(1)},\qquad M|W|\le {\cal P}.
```

W §4 tamtej pracy $`g,d_\circ,C_0`$ różnią się od $`g_c,d_c,C_c`$ o $`O({\cal P}/R)`$, bo $`|h-h_\star|\le3A/\ell`$ i te funkcje są gładkie w $`1/a,p,1/m`$. Dla $`T`$ tracimy czynnik $`N_0`$ jak w C3 etapu 94. Dlatego

```math
 |W-W_c|\le R^{-1/2+o(1)} .
```

We wzorze etapu 97 §8 dla bloków $`j=0,1`$ elementy $`L_1,V,L_0+MW`$ mają rozmiar $`O({\cal P}M/N_0)`$, najwyżej $`R^{-7/16+o(1)}`$. Funkcje $`e^{-t},te^{-t}`$ są ograniczone na $`t\ge0`$. W szczególności równomiernie przy $`0\le \nu s\le a^2`$ iloraz pełnego i zatrzymanego wyznacznika do stopnia $`n-j`$ wynosi

```math
 1-(-1)^{n-j}\operatorname{sgn}(W_c)
             \exp[\mathcal L_j(r,h)-t]+O(R^{-7/16+o(1)}).
```

Wykorzystaliśmy $`M=C_0\nu^2 e^{-m\sigma(0)}`$ oraz $`t=\gamma N_0^2s`$. Dla $`j\ge2`$ wystarczy porównać współczynniki z blokiem $`j_0`$. Przy tym samym $`h`$ moduł jego wyrazu głównego należy przemnożyć przez $`g_c^{2(j-j_0)}`$. Błąd pozostaje jednostajny, bo $`\sup_{j\ge0}(1+j)g^{2j}=O(1)`$, także po zastąpieniu $`g`$ przez $`g_c`$ w potęgach.

### A5. Dwa sąsiednie poziomy rozstrzygają minimum

*Strona 6 w PDF*

Z A2 etapu 94 znak $`W_c`$ pokrywa się ze znakiem $`\cos T_\star`$. Indeks $`j_0`$ jest pierwszym, przy którym składnik wykładniczy w A4 występuje ze znakiem minus. Dla

```math
 h_-=\lfloor g_{j_0}(r)\rfloor,\qquad h_+=h_-+1
```

warunek odległości od liczb całkowitych i A3 dają

```math
 \mathcal L_{j_0}(r,h_-)\le-\tfrac12\ell R^{-1/16},
 \qquad
 \mathcal L_{j_0}(r,h_+)\ge \tfrac12\ell R^{-1/16}.
```

Przy $`h_-`$ i $`t\ge0`$ wyraz główny całego ilorazu dla $`j_0`$ jest co najmniej $`\ell R^{-1/16}/4`$. Przy $`j<j_0`$ jest co najmniej 1 przez znak. Dla $`j>j_0`$ jest co najmniej $`1-g_c^2`$. Błąd A4 jest mniejszy od każdej z tych granic. Otrzymujemy zatem ścisłe znaki wszystkich wymaganych bloków. Przy większym $`s`$ wystarcza etap 95 §§8–9 jak w etapie 97 §1. Wynika stąd $`m(r)\le2n-h_-`$.

Przy $`h_+`$ w $`s=0`$ wyraz główny ilorazu dla $`j_0`$ jest najwyżej $`-\ell R^{-1/16}/2`$, więc znak konieczny zawodzi. Otrzymujemy $`m(r)>2n-h_+`$, co dowodzi równości ze strony tytułowej.

**Zakres.** Wzór ten wymaga ciągłych współczynników z etapu 93 A i wysokiej dokładności fazy. Prostszy wzór etapu 96 nadal wystarcza do rozkładu granicznego. W następnym rachunku liczymy osobno wyjątki dla obu gładkich gałęzi, więc ich wybór według parzystości nie wprowadza dodatkowego założenia o losowości.

## Etap 98. A  ·  Mocniejszy zakres

### A6. Dwa różne progi odcięcia

*Strona 7 w PDF*

Przy dostatecznie dużym ustalonym $`J`$ możemy zastąpić warunki ze strony tytułowej parą

```math
 x_\star\ge R^{-1/4}(\log R)^J,\qquad
 \operatorname{dist}(g_{j_0},\mathbb Z)>R^{-1/4}.
```

Wzór na $`m(r)`$ pozostaje ten sam. Są to osobne warunki, których nie trzeba łączyć z wcześniejszymi. Dla tej wersji liczba wyjątków wynosi

```math
 \boxed{\displaystyle O(R^{3/4}(\log R)^{C_1})=O(R^{3/4+o(1)})}
```

dla pewnego ustalonego $`C_1`$ przez B5–B6. Uzasadniamy mocniejsze przesłanki tego rachunku.

Na całym zakresie $`x_\star\ge R^{-1/4}`$ mamy $`-\log x_\star\le A/2+O(\ell)`$, więc A1–A3 dają istnienie i jednoznaczność obu gałęzi w tym samym oknie. Przed wstawieniem dolnej granicy na $`x_\star`$ osłona pochodnej w A3 brzmi

```math
 |b_j'|\le C(\log R)^C R^{-1/2}/x_\star.
```

To wynika z $`|W_c|\ge A^{-C}x_\star`$ i wielomianowych osłon pochodnych. W A4 dokładnie tak samo, bez podstawienia za $`x_\star`$, błąd bezwzględny każdego ilorazu jest najwyżej

```math
 C(\log R)^C/(x_\star\sqrt R).
```

Istotnie $`M\le{\cal P}/x_\star`$ i $`N_0\asymp\sqrt{R/\log R}`$. Wyraz kwadratowy z §8 etapu 97 mieści się w tej osłonie. Wykładnik $`C`$ można ustalić na całym zakresie przed wyborem $`J`$. Dla $`J>C+2`$ dostajemy błąd $`o(R^{-1/4})`$. Zastępując w A5 odległość od liczb całkowitych przez nowy próg, otrzymujemy wymagane ścisłe znaki.

## Etap 98. B  ·  Liczenie rzędów

### B1. Krzywizna progu i wycięte fazy

*Strona 8 w PDF*

Piszemy $`\epsilon=R^{-1/16},\ T=T_\star(r),\ x_\star=\operatorname{dist}(T,\pi/2+\pi\mathbb Z)`$. Na $`[R,2R]`$ niech $`{\cal S}`$ oznacza zbiór rzeczywistych $`r`$ z $`x_\star\ge\epsilon`$. Przyjmujemy z części A na każdej jego składowej

```math
 g_j=h_\star+b_j,\qquad
 |b_j'|\le R^{-7/16+o(1)},\qquad j=0,1 .
```

Nie trzeba kontrolować różnic wartości $`b_j`$ między składowymi. Przez $`\|u\|`$ oznaczamy odległość od $`\mathbb Z`$.

Dla $`P=p_0(a_\star),\ d=y_0-1,\ \ell=\log A`$ mamy z etapu 96 B1

```math
 h_\star'=\frac{2(2P+p_0'(a_\star))}{2(a_\star+P)+1+p_0'(a_\star)},\qquad
 a_\star'\sim1/(2r).
```

Z równania $`D(a)p_0'(a)=-p_0(a)/a-\partial_1{\cal Q}_0(1/a,p_0(a))/a^2`$ i analityczności w etapie 81 otrzymujemy $`p_0''(a)=O(1/(a^2\log^2 a))`$. W pochodnej ilorazu po $`a_\star`$ dominuje różniczkowanie mianownika, bo $`P\sim d/\ell,\ p_0'(a_\star)=O(1/(A\ell^2))`$. Zatem

```math
 h_\star''\sim-\frac{d}{rA^2\ell}.
```

W szczególności $`h_\star'`$ jest malejąca.

Kładziemy $`T_R=T(R)\asymp\sqrt{R/\log R}`$. Mamy $`a_\star''=O(1/r^2)`$ przez wzór z etapu 96 B1. Z gładkości funkcji w etapie 94 C1 wynika $`T''=O(T/r^2)`$, zaś $`T'\sim T/(2r)`$. Na każdym pełnym okresie długości $`\pi`$ w zmiennej $`T`$ pochodna zmienia się więc względnie o $`O(1/T_R)`$. Dwa niepełne końce kosztują $`O(R/T_R)`$, a przejście od długości do liczb całkowitych $`O(T_R)`$, bo mamy $`O(T_R)`$ przedziałów. Stąd

```math
 \#\{r\in[R,2R]\cap\mathbb Z:x_\star<\epsilon\}
   =2R\epsilon/\pi+O(R^{1/2+o(1)}).
```

### B2. Sumy geometryczne po wszystkich blokach

*Strona 9 w PDF*

Dzielimy liczby całkowite w $`[R,2R]`$ na bloki długości $`L=\lfloor R^{7/32}\rfloor`$. Zachowujemy pełne bloki, których otoczka przedziałowa leży w $`{\cal S}`$. Poza nimi pozostaje w $`{\cal S}`$ najwyżej $`O(L(1+T_R))=O(R^{23/32+o(1)})`$ liczb całkowitych.

Na zachowanym bloku o początku $`m`$ kładziemy $`\alpha_m=h_\star'(m),\ u_{m,l}=h_\star(m)+l\alpha_m`$. Jednostajnie dla $`0\le l<L`$

```math
 \begin{aligned}
 |g_j(m+l)-u_{m,l}-b_j(m)|
 &\ll L^2/R+L R^{-7/16+o(1)}
 =R^{-7/32+o(1)}.
 \end{aligned}
```

Prawą osłonę oznaczamy przez $`\eta`$.

Niech $`e(t)=\exp(2\pi\mathrm{i} t)`$. Dla dodatniego całkowitego $`k`$

```math
 S_k=\sum_m\left|\sum_{l=0}^{L-1}e(k u_{m,l})\right|
 \le\sum_m\min(L,1/(2\|k\alpha_m\|)).
```

To suma geometryczna i $`|\sin\pi t|\ge2\|t\|`$. Przy zerze bierzemy $`L`$. Dla $`0<z\le1/2`$ z B1

```math
 \#\{m:\|k\alpha_m\|\le z\}
 \ll k+\frac{R(\log R)^3 z}{L}.
```

Istotnie monotoniczna funkcja $`k h_\star'`$ przechodzi przez otoczenia co najwyżej $`O(k)`$ liczb całkowitych. Każdy przeciwobraz ma długość $`O(R(\log R)^3z/k)`$ przez dolną osłonę modułu pochodnej. Początki bloków mają odstęp co najmniej $`L`$.

Do $`z=1/L`$ stosujemy koszt $`L`$, dalej na zakresach $`z<\|k\alpha_m\|\le2z`$ koszt $`1/(2z)`$, podwajając $`z`$ i kończąc na $`1/2`$. W ten sposób

```math
 \boxed{S_k\ll kL+(R/L)(\log R)^4 .}
```

Uwzględniliśmy również bloki, na których nachylenie jest bliskie liczbie wymiernej o małym mianowniku.

### B3. Dowolne przesunięcie przedziału w każdym bloku

*Strona 10 w PDF*

Na okręgu $`\mathbb R/\mathbb Z`$ z miarą długości 1 niech $`I_m`$ będzie sumą co najwyżej dwóch łuków, z dowolnym włączeniem końców. Rozważamy nieujemne jądro Fejéra przy $`Q=\lfloor R^{1/2}\rfloor`$

```math
 F_Q(t)=\frac1Q\left|\sum_{l=0}^{Q-1}e(lt)\right|^2
       =\sum_{|k|<Q}(1-|k|/Q)e(kt).
```

Jego całka wynosi 1. Dla $`\rho=R^{-1/4}`$ z sumy geometrycznej

```math
 \int_{\|t\|\ge\rho}F_Q(t)\,dt
 \le 2\int_{\rho}^{1/2}\frac{dt}{4Qt^2}\le\frac1{2Q\rho}.
```

Powiększamy $`I_m`$ o $`\rho`$ z każdej strony, otrzymując $`I_m^+`$. Wtedy

```math
 {\bf 1}_{I_m}\le {\bf 1}_{I_m^+}*F_Q+1/(2Q\rho).
```

Rzeczywiście w $`I_m`$ splot obejmuje środkową część jądra. Wyraz stały splotu to $`|I_m^+|\le |I_m|+4\rho`$. Pozostałe współczynniki mają moduł najwyżej $`2/(\pi|k|)`$ przez całkowanie wykładnika na łukach.

Sumujemy po blokach, stosując do dolnej granicy ten sam argument dla dopełnienia. Przez B2 dostajemy

```math
 \begin{aligned}
 &\left|\sum_m\sum_{l=0}^{L-1}{\bf 1}_{I_m}(u_{m,l})-L\sum_m|I_m|\right|\\
 &\quad\ll R(\rho+1/(Q\rho))+\sum_{1\le k<Q} S_k/k\\
 &\quad\ll R^{3/4}+QL+(R/L)(\log R)^5
 =O(R^{25/32+o(1)}).
 \end{aligned}
```

Przy dalszym powiększeniu lub zmniejszeniu łuków o $`\eta`$ z B2 zmiana wyrazu głównego jest $`O(R\eta)`$ i mieści się w tym samym błędzie. Dotyczy to też łuków, które nachodzą na siebie albo znikają przy pomniejszeniu.

### B4. Liczność zbioru wyjątkowego

*Strona 11 w PDF*

Z B2–B3 dla dowolnego łuku $`I`$ mamy

```math
 \#\{r\in{\cal S}\cap\mathbb Z:g_j(r)\bmod1\in I\}
 =|I|\#({\cal S}\cap\mathbb Z)+O(R^{25/32+o(1)}).
```

Istotnie w bloku bierzemy $`I_m=I-b_j(m)`$ i obie zmiany końców o $`\eta`$. Utracone w B2 punkty kosztują mniej niż wskazany błąd. Zatem dla ustalonego $`j`$ liczba rzędów $`r\in[R,2R]`$ z $`x_\star<\epsilon`$ lub z $`x_\star\ge\epsilon,\ \|g_j\|\le\epsilon`$ wynosi według B1

```math
 (2+2/\pi)R^{15/16}-(4/\pi)R^{7/8}+O(R^{25/32+o(1)}).
```

Dla obu $`j`$ jednocześnie wycinamy sumę dwóch łuków o promieniu $`\epsilon`$ i środkach $`-b_0(m),-b_1(m)`$. Jej długość to

```math
 2\epsilon+\min(2\epsilon,\|b_1(m)-b_0(m)\|).
```

Z B1–B2 zmiana tej długości w bloku wynosi $`O(\eta)`$. Dla zbioru wyjątkowego $`{\cal E}_R`$, w którym zachodzi choć jeden z warunków wycięcia, otrzymujemy więc

```math
 \begin{aligned}
 \#{\cal E}_R&=\frac{2R\epsilon}\pi
  +\sum_{r\in{\cal S}\cap\mathbb Z}
       [2\epsilon+\min(2\epsilon,\|b_1(r)-b_0(r)\|)]\\
 &\qquad+O(R^{25/32+o(1)})\\
 &\le(4+2/\pi)R^{15/16}-(8/\pi)R^{7/8}+O(R^{25/32+o(1)}).
 \end{aligned}
```

W szczególności $`\#{\cal E}_R=O(R^{15/16})`$. Sumowanie po blokach dwójkowych daje $`O(X^{15/16})`$ wyjątków do $`X`$. Ten ostatni wniosek zachodzi również przy progach $`r^{-1/16}`$, bo na $`[R,2R]`$ są one co najwyżej $`\epsilon`$.

Skrypt count98.py sprawdza jądro, osłonę sumy geometrycznej i rachunek długości dwóch łuków na skończonych przykładach.

### B5. Zmienny błąd na krótkich odcinkach

*Strona 12 w PDF*

Przechodzimy do dwóch różnych progów. Na $`[R,2R]`$ piszemy

```math
 \epsilon=R^{-1/4},\qquad \tau=R^{-1/4}(\log R)^J,\qquad
 {\cal S}=\{r\in[R,2R]:x_\star(r)\ge\tau\}.
```

Zakładamy na składowych tego zbioru $`g_j=h_\star+b_j`$ oraz

```math
 |b_j'(r)|\le (\log R)^C R^{-1/2}/x_\star(r),\qquad j=0,1 ,
```

z ustalonymi $`C\ge0,\ J>0`$. Przez rachunek okresów z B1 dla $`0<t\le\pi/2`$ mamy jednostajnie

```math
 \#\{r\in[R,2R]\cap\mathbb Z:x_\star<t\}
 =2Rt/\pi+O(\sqrt{R\log R}).
```

Zmiana warunku na słaby kosztuje $`O(1+T_R)`$. Dla $`t\ge\tau`$ dostajemy więc osłonę $`O(Rt)`$, również dla $`t>\pi/2`$. Dzieląc zakres $`x_\star\ge\tau`$ w punktach $`2^i\tau`$, uzyskujemy

```math
 \sum_{r\in{\cal S}\cap\mathbb Z}\frac{1}{x_\star(r)}
 \ll R\log R ,
```

gdyż każdy przedział wnosi $`O(R)`$.

W B2 bierzemy teraz $`L=\lfloor R^{1/4}\rfloor`$. Należących do $`{\cal S}`$ punktów poza zachowanymi blokami jest $`O(L(1+T_R))=O(R^{3/4})`$. Na bloku o początku $`m`$ oznaczmy minimum odległości $`x_\star`$ na jego otoczce przedziałowej przez $`x_m`$. Z $`T'=O(1/\sqrt{R\log R})`$ i nierówności Lipschitza dla odległości mamy

```math
 x_m\le x_\star(r)\le x_m+O(L/\sqrt{R\log R})\le2x_m,
 \qquad \sum_m L/x_m\ll R\log R .
```

Użyliśmy $`L/\sqrt{R\log R}=o(\tau)`$. To ostatnie sumowanie umożliwia poszerzanie łuków w każdym bloku zgodnie z miejscowym błędem.

### B6. Łączna liczba wyciętych rzędów

*Strona 13 w PDF*

Dla postępu $`u_{m,l}`$ z B2 i stałej $`C_1`$ z osłony drugiej pochodnej mamy

```math
 \begin{aligned}
 |g_j(m+l)-u_{m,l}-b_j(m)|&\le\eta_m,\\
 \eta_m&= C_1L^2/R+L(\log R)^C/(x_m\sqrt R),\\
 \sum_m L\eta_m&\ll L^2+L\sqrt R(\log R)^{C+1}
 \ll R^{3/4}(\log R)^{C+1}.
 \end{aligned}
```

Zachowujemy $`Q=\lfloor R^{1/2}\rfloor,\ \rho=R^{-1/4}`$ z B3. Osłona $`S_k`$ w B2 zależy od $`L`$ wyłącznie przez odstępy początków bloków i długość sumy. W szczególności błąd z B3 wynosi teraz

```math
 O(R^{3/4}+QL+(R/L)(\log R)^5)=O(R^{3/4}(\log R)^5).
```

Jeżeli $`\|g_j(m+l)\|\le\epsilon`$ dla któregoś $`j`$, to $`u_{m,l}`$ należy modulo 1 do sumy łuków o środkach $`-b_0(m),-b_1(m)`$ i promieniu $`\epsilon+\eta_m`$. Dopuszczamy cały okrąg. Łączny wyraz główny ma osłonę $`4R\epsilon+4\sum_m L\eta_m+O(1)`$.

Niech $`{\cal E}_R`$ będzie sumą zbioru $`x_\star<\tau`$ i tych rzędów w $`{\cal S}`$, dla których $`\min_j\|g_j\|\le\epsilon`$. Przy $`C_2=\max(5,C+1)`$ z B5 dostajemy

```math
 \boxed{\#{\cal E}_R=\frac{2}{\pi}R^{3/4}(\log R)^J
                  +O(R^{3/4}(\log R)^{C_2}).}
```

Gdy $`J>C_2`$, pierwszy wyraz dominuje. Dla dowolnych ustalonych $`J,C`$ dostajemy $`O(R^{3/4+o(1)})`$. Sumując po blokach dwójkowych do $`X`$, otrzymujemy $`O(X^{3/4}(\log X)^{\max(J,C_2)})`$. Wniosek górny obejmuje także progi $`r^{-1/4}(\log r)^J,\ r^{-1/4}`$, gdyż dla dużego $`R`$ oba maleją i na tym bloku są co najwyżej równe progom z B5.
