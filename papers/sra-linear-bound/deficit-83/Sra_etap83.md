# Czy istnieje wzór do dowolnego rzędu?

[Wersja ze składem matematycznym (PDF)](Sra_etap83.pdf) · [Źródło (TeX)](Sra_etap83.tex) · [Kod i instrukcja](README.md)

**Etap 83**  ·  15 grudnia 2026  ·  Projekt dowodu warunkowego

Niech $`m(r)`$ oznacza najmniejszą liczbę całkowań jądra Sry wystarczającą do uzyskania znaków wszystkich minorów do rzędu $`r`$, w sensie §1 etapu 81. Piszemy

```math
 R=\log r,\quad L=\log R,\quad u=1/L,\quad v=L/R,
 \qquad D_r=(2r-m(r))RL/r .
```

**Twierdzenie przy przesłankach etapów 81–82.** Istnieje jedna funkcja $`{\cal A}(u,v)`$, analityczna w otoczeniu $`(0,0)`$, taka że dla każdego ustalonego całkowitego $`N\ge0`$, gdy $`r\to\infty`$ po liczbach całkowitych,

```math
 \boxed{\begin{aligned}
 D_r&=\sum_{n=0}^N \frac{L^n f_n(1/L)}{R^n}
              +O_N\big((L/R)^{N+1}\big),\\
 f_n(u)&=[v^n]{\cal A}(u,v).
 \end{aligned}}
```

Błąd po $`N`$-tej grupie pomnożony przez $`R^N`$ dąży do zera. Każda grupa jest jednoznaczna. Jej pełna funkcja może obejmować nieskończenie wiele potęg $`1/L`$. Równania w §1 wyznaczają także grupy, których jeszcze nie obliczyliśmy.

W §§6–9 podajemy dodatkowy argument dający osłonę różnicy między $`D_r`$ a całą funkcją $`{\cal A}`$. Pierwsza część pracy jest od niego niezależna. W §10 pokazujemy, dlaczego nawet ta silniejsza osłona nie rozstrzyga kwestii zaokrąglania.

Cały związek z rzeczywistym minimum wymaga kontroli wejść z §1 obu poprzednich prac oraz ich dowodów. Nie zakładamy ani nie wyprowadzamy RH. Brakuje niezależnej recenzji i formalizacji w Lean.

## Etap 83. Istnienie

### 1. Dwa równania analityczne

*Strona 2 w PDF*

Przyjmijmy z etapu 81 §§6 i 12 funkcję $`{\cal Q}_0(\epsilon,p)`$. Niech $`y_0=\pi/\sqrt8,\ d=y_0-1,\ \beta=\log(4/\pi)`$. Definiujemy $`S,f`$ w pobliżu $`u=v=0`$ przez

```math
 \begin{aligned}
 S&=1-v+uv[\beta-\log(S+2u^2vf)],\\
 f(1+u\log(S/2))&={\cal Q}_0(2uv/S,uf).
 \end{aligned}
```

W zerze mamy $`S=1,\ f=d`$, a po przeniesieniu prawych stron na lewo macierz pochodnych po $`S,f`$ jest jednostkowa. Istnieje zatem jedno lokalne rozwiązanie analityczne przy tych wartościach. Bierzemy

```math
 \boxed{\displaystyle {\cal A}(u,v)=\frac{4f}{S+2u^2vf}.}
```

**Skąd ten układ.** W etapie 82 mamy

```math
 2(r-1)=\pi(a_\star+p_0)e^{2a_\star},\qquad
 p_0\log a_\star={\cal Q}_0(1/a_\star,p_0).
```

Przy $`S=2a_\star/R,\ p_0=uf`$ zachodzi $`1/R=uv,\ \log a_\star=L+\log(S/2)`$. Logarytm pierwszego równania daje dokładnie pierwszą linię układu po dodaniu $`\log(1-1/r)`$ wewnątrz nawiasu kwadratowego. Druga linia pozostaje bez zmian. Rozwiązanie z tym dodatkiem zbliża się do $`(1,d)`$ i różni od poprzedniego o $`O(1/r)`$ przez analityczną zależność od dodatkowego parametru.

Ponieważ $`h_\star=2(r-1)p_0/(a_\star+p_0)`$, mamy $`h_\star RL/r={\cal A}(u,v)+O(1/r)`$. W definicji $`D_r`$ liczymy $`2r-m(r)`$. Stała różnica między $`2r`$ a $`2(r-1)`$ mieści się w błędzie porównawczym etapu 82.

### 2. Błąd i jednoznaczność grup

*Strona 3 w PDF*

W etapie 82 mamy $`2(r-1)=\pi A e^{2A},\ \ell=\log A,\ \nu=2(r-1)/A`$. Stąd $`A\sim R/2,\ \ell\sim L,\ \nu RL/(r\ell)\to4`$. Z §1 oraz obu stron oszacowania w etapie 82 dla dowolnego ustalonego $`J\ge4`$

```math
 D_r={\cal A}(1/L,L/R)+O_J(R^{-J}).
```

Wystarcza dla danej liczby grup przyjąć $`J\ge N+1`$. W małym domkniętym dwudysku wzór Cauchy’ego dla $`{\cal A}`$ daje po obcięciu szeregu w $`v`$ resztę $`O_N(|v|^{N+1})`$, jednostajną w $`u`$. Ponieważ $`L^{N+1}/R\to0`$, otrzymujemy twierdzenie.

**Dlaczego współczynniki są wymuszone.** Niech dwa takie rozwinięcia różnią się po raz pierwszy przy $`n`$. Jeśli różnica funkcji analitycznych przy tej grupie ma w zerze pierwszy wyraz $`c u^j,\ c\ne0`$, to po odjęciu i podzieleniu przez $`v^n`$ dostajemy

```math
 c L^{-j}(1+o(1))=O_n(L/R).
```

To niemożliwe, bo $`R=e^L`$. Także przy samej reszcie $`o(R^{-N})`$ wystarcza odjąć rozwinięcia do $`N=n+1`$ i wykorzystać ograniczoność następnych funkcji. Tym samym jednoznaczne są wszystkie $`f_n`$ i cały szereg Taylora $`{\cal A}`$.

**Kolejność ma znaczenie.** Żadna stała liczba dodatkowych potęg $`1/L`$ nie zastąpi pełnej wcześniejszej grupy podczas pomiaru następnej. W szczególności nie wolno w twierdzeniu wstawić tabeli z §5 za pełne funkcje i zachować tej samej osłony błędu.

## Etap 83. Współczynniki

### 3. Dwa współczynniki w każdej grupie

*Strona 4 w PDF*

Niech $`\lambda=\log y_0,\ b_2=\log2,\ g=1/2+b_2,\ H_*=(1-3b_2)/2+g y_0/2`$. Z etapu 81 i rachunku w §4

```math
 {\cal Q}_0(0,0)=d,\quad
 \partial_p{\cal Q}_0(0,0)=\lambda-b_2,\quad
 \partial_\epsilon{\cal Q}_0(0,0)=H_* .
```

Dla $`s=1-v`$ przy $`u=0`$ mamy $`S=s,\ f=d`$. Różniczkując §1 po $`u`$ przy ustalonym $`v`$, otrzymujemy w tym punkcie

```math
 S_u=v(\beta-\log s),\qquad f_u=2H_*v/s+d(\lambda-\log s).
```

Zatem

```math
 {\cal A}(0,v)=4d/s,\qquad
 {\cal A}_u(0,v)=\frac{8H_*v}{s^2}
       +4d\left[\frac{\lambda-\log s}{s}
                    -\frac{v(\beta-\log s)}{s^2}\right].
```

Niech $`\mathsf H_n=\sum_{i=1}^n1/i,\ \mathsf H_0=0`$. Mnożenie szeregów daje $`[v^n](-\log s)/s=\mathsf H_n`$ i $`[v^n]v\log s/s^2=n(1-\mathsf H_n)`$. Dla każdego $`n\ge0`$ dostajemy

```math
 \boxed{\begin{aligned}
 f_n(0)&=4d=\pi\sqrt2-4,\\
 f_n'(0)&=4d[\lambda+(1-n)\mathsf H_n+n-n\beta]+8nH_*.
 \end{aligned}}
```

Wyraz wiodący jest wspólny dla wszystkich grup. Ponieważ $`d>0`$, żadna z nich nie znika identycznie. Wynika to z postaci układu, bez dopasowania do skończonej listy liczb.

### 4. Dane potrzebne do czwartego wyrazu

*Strona 5 w PDF*

Przy $`b_2=\log2`$ z poprzedniego paragrafu kładziemy

```math
 \begin{aligned}
 g_2&=-7/8+b_2/4+3b_2^2/4+\pi^2/24,\quad
 B_0=-3-b_2+b_2^2/2+\pi^2/12,\\
 N_3&=11/12+b_2/4-5b_2^2/4-\pi^2/24 .
 \end{aligned}
```

Niech $`Y=\sqrt{y_0^2+p^2}-p,\ S_p=Y+p`$. W zerowym rzędzie minimum etapu 81 §6 daje $`S_p-1+p\log(Y/2)`$ po dodaniu $`p\log a`$. Przy $`\epsilon`$ mamy $`(1-3b_2)/2+p b_2+gY/2`$ przez normę i pierwszy ślad etapów 78–79. Z §2 etapu 79 po wstawieniu do fazy etapu 81 przy $`\alpha=1/2`$ otrzymujemy przy $`\epsilon^2`$

```math
 \begin{aligned}
 T(p)={}&N_3+B_0p/2+p^2-p^3/6+(g_2/2+p-p^2/2)Y\\
        &+(1/6-p/4)Y^2-Y^3/24-g^2Y^2/(8S_p).
 \end{aligned}
```

Ostatni wyraz pochodzi z przesunięcia minimum. Pochodna pierwszej poprawki po $`\rho`$ to $`g/2`$, a krzywizna głównej fazy to $`S_p/Y^2`$. Jest to po uproszczeniu ten sam $`T(p)`$ co w §3 etapu 79.

Z $`H_2=T(0),\ q_{21}=T'(0)=B_0/2+2y_0/3-g_2/2-y_0^2/8+g^2/4`$ i $`H_3`$ z §§15–16 etapu 81 mamy do łącznego stopnia trzeciego

```math
 \begin{aligned}
 {\cal Q}_0(\epsilon,p)={}&d+(\lambda-b_2)p-p^2/(2y_0)\\
 &+\epsilon[H_*+(b_2-g/2)p+gp^2/(4y_0)]\\
 &+\epsilon^2[H_2+q_{21}p]+H_3\epsilon^3+O((|\epsilon|+|p|)^4).
 \end{aligned}
```

W zerowym rzędzie wyraz sześcienny znika, bo pochodna po $`p`$ wynosi $`\log(Y/2)=\log(y_0/2)-\operatorname{arsinh}(p/y_0)`$.

### 5. Pierwsze siedem grup

*Strona 6 w PDF*

Oznaczmy $`c_{n,j}=[u^j]f_n(u)`$. Skrypt physical83.py wykonuje podstawienia §1 w arytmetyce przedziałowej Arb, zachowując $`n\le6,\ j\le3`$. Zaczyna od $`S=1-v,\ f=d`$. Przez czynnik $`u`$ przy każdej zależności prawej strony od $`S,f`$ jedno podstawienie zwiększa o jeden znany rząd w $`u`$. Oba argumenty funkcji $`{\cal Q}_0`$ są podzielne przez $`u`$, więc wystarcza §4. Do obliczeń używamy przedziału na $`H_3`$ z etapu 81. Poniżej podajemy wartości zaokrąglone.

```math
 \begin{array}{c|rrrr}
 n&c_{n,0}&c_{n,1}&c_{n,2}&c_{n,3}\\\hline
 0&0.44288294&0.04650675&-0.01719047&-0.00644112\\
 1&0.44288294&1.36565198&0.04832271&-0.13979428\\
 2&0.44288294&2.02047281&1.63998960&-1.11661103\\
 3&0.44288294&2.38003835&2.39997085&-2.43597619\\
 4&0.44288294&2.55506933&2.02269402&-6.22788638\\
 5&0.44288294&2.59723543&0.52226280&-12.84190918\\
 6&0.44288294&2.53606218&-1.99872277&-21.45405353
 \end{array}
```

Dla przykładu czwarta grupa zaczyna się od

```math
 \frac{1}{R^3}\left(c_{3,0}L^3+c_{3,1}L^2+c_{3,2}L+c_{3,3}+O(1/L)\right).
```

W szczególności $`c_{3,3}=-2{,}43597618623437246389\ldots`$. Współczynniki poprzednich grup zgadzają się z etapami 75–80. To kontrola rachunku w modelu. Zgodność liczb sama nie dowodzi oszacowania dla $`m(r)`$.

Druga część pracy dotyczy osłony błędu bez obcinania szeregu. Nie zastępujemy w niej stałego $`J`$ zmiennym bez ponownego zbadania stałych w dowodzie.

## Etap 83. Przybliżenie wielomianowe

### 6. Rzeczywisty wyraz sześcienny

*Strona 7 w PDF*

W §§4–6a etapu 82 bierzemy

```math
 \begin{aligned}
 K&=A,\quad V=\nu/A^2,\quad c=KV=U,\quad B=\sqrt A/\ell,\\
 j_0&=B/1000,\quad j=\lfloor j_0\rfloor,\quad J=j_0/\ell,\quad e=\nu\exp(-j_0),\\
 \tau&=A^{-J-4},\qquad M'=\lfloor8cB^2\rfloor .
 \end{aligned}
```

Niech $`L`$ będzie holomorficzna na otoczeniu $`|t|\le10B`$, rzeczywista na osi rzeczywistej i niech tam

```math
 L(t)=-4ct^2+a_2t^2+a_3t^3+O(V|t|^4/A),\qquad |a_2|+|a_3|=O(V),
```

z jednostajnymi stałymi. Kładziemy

```math
 W_* = cB^2/(100j^2),\quad F(t)=L(t)-W_*(t/B)^{4j},
 \quad P(t)=\sum_{l=0}^{M'}t^l[z^l]\exp F(z).
```

Dla $`x=\Re t`$ korzystamy z rzeczywistości $`a_3`$, więc $`|\Re t^3|\le3|x||t|^2`$. Zatem

```math
 \Re L(t)=4c|t|^2-8cx^2+O(c(1+|x|)/\ell^2+c/\ell^4).
```

Przez $`C|x|/\ell^2\le x^2+C^2/(4\ell^4)`$ prawa strona jest najwyżej $`4c|t|^2-7cx^2+o(c)`$.

Na $`|t|=B`$ dla $`|x|\ge B/(10j)`$ ubytek $`7cx^2`$ wynosi co najmniej $`7W_*`$. W pozostałej części okręgu argument różni się od $`\pm\pi/2`$ o najwyżej $`\arcsin(1/(10j))\le1/(5j)`$, więc $`\Re(t/B)^{4j}\ge\cos(4/5)>2/3`$. Ponieważ $`W_*\sim10^4c`$, na całym okręgu mamy

```math
 \Re F(t)\le H_B=4cB^2-W_*/2 .
```

### 6a. Dokładność w pasie i na dysku

*Strona 8 w PDF*

Z §4 etapu 82 przy nowym $`H_B`$ mamy na całej płaszczyźnie

```math
 \log|P(t)|\le D(t)=4cB^2+8cB^2\log^+(|t|/B).
```

Niech $`E=P-\exp F`$ na domkniętym dysku $`B`$, a $`E=P`$ poza nim. Przez §5 tamtej pracy

```math
 \begin{aligned}
 |E(t)|&\le(M'+2)\exp(H_B)(|t|/B)^{M'+1}
                                   &&(|t|\le B),\\
 \log|E(t)|&\le4c|t|^2-W_*/3 &&(t\in\mathbb C).
 \end{aligned}
```

Druga linia używa $`1+2\log u\le u^2`$ i $`\log(M'+2)=o(c)`$. Na $`|t|\le B/4`$ pierwsza linia daje błąd bezwzględny najwyżej $`\exp(-6cB^2)`$ przez $`4-8\log4<-6`$. Ponadto $`\Re F\ge-cB^2`$ na tym dysku, gdyż $`VB^3=o(cB^2)`$ oraz $`W_*=o(cB^2)`$.

Niech $`{\cal S}=\{|\Re t|\le2,\ |t|\le10B\}`$. W $`{\cal S}`$ mamy

```math
 \Re L(t)\ge4c|t|^2-33c,\qquad \Re F(t)\le\Re L(t)+o(e).
```

Pierwsza osłona wynika z §6. Przy $`|t|\ge32j`$ mamy $`4j\arcsin(2/|t|)\le1/2`$, a więc $`\Re t^{4j}\ge0`$. Na pozostałym dysku $`W_*(32j/B)^{4j}\le W_*\exp(-13j)=o(e)`$. Ponieważ $`W_*/3>33c`$, otrzymujemy

```math
 \log|P(t)|\le D_*(t)+o(e),\quad
 D_*(t)=\begin{cases}\Re L(t)&t\in{\cal S},\\ D(t)&t\notin{\cal S}.\end{cases}
```

## Etap 83. Pochodne

### 7. Jednostajność sumy pochodnych

*Strona 9 w PDF*

Przy $`h_l=\max(B,|t|)l/M',\ 0\le l\le M',\ |\zeta|\le C\tau`$ oraz $`|w-t-\zeta|\le h_l`$ zachodzi

```math
 \log|P(w)|\le D_*(t)+C'l+o(e)
```

z $`C'`$ niezależnym od $`j`$. Dla $`t\notin{\cal S}`$ wystarcza §6 etapu 82 przez $`M'\tau/B=O(cB\tau)=o(e)`$. Dla $`t\in{\cal S}`$ mamy $`4c|w|^2\le4c|t|^2+O(cB(h_l+\tau))`$, gdzie koszt wynosi $`O(l)+o(e)`$. Wobec $`W_*/3>33c`$ daje to żądaną osłonę dla $`E(w)`$.

Pozostaje wyraz $`\exp F(w)`$ przy $`t\in{\cal S},\ |w|\le B`$. Jeśli $`l\ge M'/2`$, bezpośrednio $`\Re F(w)\le4cB^2=O(l)`$, a $`D_*(t)\ge-33c`$. Jeśli $`l<M'/2`$, to $`|t|\le2(B+C\tau)\le3B`$. Niech $`t_0`$ będzie rzutem $`t`$ na domknięty dysk $`B`$. Mamy $`t_0\in{\cal S}`$ i $`|t-t_0|\le|t-w|`$. Z §6 i wzoru Cauchy’ego

```math
 \sup_{|z|\le3B}|L'(z)|=O(cB),\qquad
 \sup_{|z|\le B}|F'(z)|\le O(cB)+4jW_*/B=O(cB).
```

Porównujemy $`F(w)`$ z $`F(t_0)`$ na mniejszym dysku. Przez §6a

```math
 \Re F(w)\le\Re L(t_0)+O(cB|t-w|)+o(e)
            \le\Re L(t)+O(l)+o(e).
```

## Etap 83. Obrót

### 7a. Koszt całkowania przez części

*Strona 10 w PDF*

Przy $`k\sim d\nu/\ell`$ zachodzi

```math
 \frac{M'}k\sim\frac8{d\ell}\longrightarrow0.
```

Z §7 i wzoru Cauchy’ego jak w §6 etapu 82 dla każdej stałej $`C>0`$ dostajemy

```math
 \sum_{l=0}^{M'}|P^{(l)}(t+\zeta)|[C(|t|+\tau)]^l
                    \frac{(k-l)!}{k!}
 \le\exp[D_*(t)+o(e)] .
```

Istotnie po wyłączeniu wspólnej osłony wyraz rzędu $`l\ge1`$ ma koszt najwyżej $`l!(C'' M'/l)^l(k-M')^{-l}`$. Stąd wystarcza szereg geometryczny z ilorazem $`O(1/\ell)`$, gdyż stała z §7 pozostaje ograniczona.

W §6a etapu 82 przy $`\xi_0\asymp\nu,\ 0\le\xi-\xi_0=O(e),\ \Re q>0`$ podstawiamy $`t=\nu/q,\ R(z)=P(2\nu z/\xi_0)`$. Przesunięcie $`\zeta=2\nu\tau/\xi_0`$ jest $`O(\tau)`$. Koszty $`O(ke/\nu)`$ oraz $`\log(1/\tau)=j_0+4\ell`$ są $`o(e)`$, bo $`\log e=2A-j_0+O(1)`$. Dla $`Y=x+x^2/(2\xi_0)`$, $`{\cal P}(Y)=R(\partial_Y)Y^k`$ zachowujemy więc osłonę

```math
 \begin{aligned}
 &\left|\int_0^\infty e^{-\tau Y}{\cal P}(Y)Y'(x)e^{-(\xi+x)^2/(4q)}\,dx\right|\\
 &\quad\le k!(2|q|/\xi_0)^k\exp[-\xi^2\Re(1/q)/4+D_*(t)+o(e)] .
 \end{aligned}
```

Ponieważ $`M'<k`$, wszystkie wyrazy brzegowe przy całkowaniu przez części znikają.

## Etap 83. Porównanie

### 8. Powrót do rzeczywistych poziomów

*Strona 11 w PDF*

W §§6–7a litera $`L(t)`$ oznacza funkcję z §3 etapu 82, a $`e`$ skalę błędu. Pokażemy dla tych parametrów

```math
 |2r-m(r)-h_\star|=O(e/\ell).
```

W §§1–2 etapu 82 używamy ostatniego wariantu etapu 81 §12 z $`\sigma_a=C_0 e^{-2a}`$. Przy $`a=A_m`$ mamy $`mp(a)/a=H_0(m)-O(A/\ell)`$ w całym trójkącie. Tu $`A=o(e)`$, a zmiana $`H_0(m)`$ od $`h_\star`$ jest $`O((1+s_1)/(A\ell))=o(e/\ell)`$. Znane znaki wystarczają także przy innych stopniach z drogi statycznej. Istotnie $`v_0=h_\star/\nu-\exp(-j_0)/\ell`$ nadal maleje, bo $`j_0`$ jest gładkie, a pochodna poprawki zanika szybciej niż każda odwrotna potęga $`A`$. Mamy też $`T=100(J+10)\nu/c=o(A^2)`$.

W §3 etapu 82 mamy teraz $`\alpha=2/A`$. Dla $`|t|\le10B`$ pozostaje do sprawdzenia dokładniejsza postać $`L`$ z §6. W szeregu $`{\cal G}`$ wyrazy stopni 2 i 3 mają rzeczywiste współczynniki $`O(V)`$. Ogon od stopnia 4 jest $`O(n|z/A|^4)=O(V|z|^4/A)`$ przez normę macierzy. Po podstawieniu $`z=t/(1-2t/A)`$ od stopnia 4 zachowujemy tę osłonę z $`t`$ zamiast $`z`$, również dla wyrazu liniowego $`O(\nu)z`$ i logarytmu pomnożonego przez $`k`$. Stąd §6. Na każdym stałym dysku $`F-L=o(e)`$ i $`F=O(c)=o(k)`$, także po ustalonej liczbie pochodnych przez wzór Cauchy’ego. Działają zatem §§7–10 etapu 82, w tym dodatniość w środkowej części całki i dokładna tożsamość z minimum.

### 9. Osłona mniejsza niż każda potęga

*Strona 12 w PDF*

W §§11–13 etapu 82 przy $`|t|\le10B`$ mamy $`cB^2/\nu=B^2/A=1/\ell^2\to0`$. Zatem oba kontury leżą tam w pasie §6a, pochodne reszt w porównaniu wyznaczników dają $`o(1)`$, a koszty zaokrągleń są $`o(e)`$. Dostajemy te same ścisłe nierówności w paśmie częstotliwości.

Przy $`|t|>10B`$ z §6a mamy $`D_*(t)\le c|t|^2/2`$. W §14 etapu 82 wystarczają osłony z błędem $`O(U)`$, gdyż $`cB^2/U\to\infty`$. Dla $`D_j>\nu/2`$ i $`|t|\le10B`$ koszt $`O(cB^2)=o(\nu)`$ również wystarcza. Przy małych $`|p|`$ w oznaczeniach tamtej pracy korzystamy z $`|t|\le\nu/c`$ i osłony $`O(cB^2\ell)=o(\nu)`$, wobec spadku rzędu $`K\nu`$.

W całej górnej półpłaszczyźnie przez §9 etapu 82 otrzymujemy

```math
 \log|\Omega|\le(k+1)(j_0+4\ell)+O(k+c)\le(J+6)\nu .
```

Zatem $`cT=100(J+10)\nu`$ wystarcza na ogony. Przy $`\eta=2/A`$ w teście energii koszt $`\eta^{-3/4}(\nu/e)^2/\sqrt\nu=\exp(-A+o(A))`$ jest $`o(\nu^{-1/3})`$. W §§15–16 tamtej pracy zachowujemy sprzeczność i $`h_0+2\le\Delta<h_\star+3e/\ell+O(1)`$. Z §1 wynika

```math
 \boxed{\displaystyle D_r={\cal A}(1/L,L/R)
                +O\!\left(\exp[-\sqrt R/(2000 L)]\right).}
```

Istotnie $`j_0=\sqrt A/(1000\ell)\sim\sqrt R/(1000\sqrt2 L)`$. Ta osłona dotyczy całej funkcji, bez obcięcia do ustalonej liczby grup.

## Etap 83. Interpretacja

### 10. Czego taki wzór nie wyznacza

*Strona 13 w PDF*

Przy przesłankach powyższego dowodu przybliżeniem rzeczywistego minimum jest liczba

```math
 m_{\rm mod}(r)=2r-\frac{r}{RL}\,{\cal A}(1/L,L/R).
```

Wyraz wiodący deficytu $`2r-m(r)`$ to $`(\pi\sqrt2-4)r/(RL)`$. Każdą dalszą grupę możemy otrzymać z tego samego układu. Funkcja $`{\cal A}`$ ma zbieżny szereg w otoczeniu zera. Twierdzenie nie podaje liczbowego progu, od którego błąd jest wystarczająco mały dla zadanego zastosowania.

**Próba rozróżnienia sąsiadów.** Zastąpienie $`m(r)`$ przez $`m(r)+1`$ zmieniłoby $`D_r`$ o dokładnie $`RL/r`$ co do modułu. Tymczasem

```math
 \frac{RL/r}{\exp[-\sqrt R/(2000 L)]}
   = RL\exp[-R+\sqrt R/(2000 L)]\longrightarrow0.
```

Te dwie liczby mają więc takie samo rozwinięcie do wszystkich rzędów i spełniają tę samą osłonę §9. Tylko jedna może być najmniejszą dopuszczalną liczbą całkowań. To pokazuje, jakie informacje tracimy przy przejściu od znaków do szeregu.

Bezpośrednie uzasadnienie zaokrąglania wymagałoby na przykład wykazania $`|m(r)-m_{\rm mod}(r)|<1/2`$ albo znalezienia dalszej poprawki pozwalającej na taką nierówność. Żaden wynik tej pracy jej nie daje. Nie wynika stąd również niemożliwość istnienia innego, dokładnego wzoru.

Wyniki odnoszą się do jądra $`S(s)=\Phi(\sqrt s)`$. Nie przenosimy ich na liczbę całkowań samej funkcji $`\Phi`$ w jej pierwotnej zmiennej.
