# Deficyt Sry i granica metody konturowej

[Wersja ze składem matematycznym (PDF)](Sra_etap66.pdf) · [Źródło (TeX)](Sra_etap66.tex) · [Kod i instrukcja](README.md)

**Etap 66**  ·  15 grudnia 2026  ·  Audyt wewnętrzny i uzupełnienie do etapu 65

Punktem odniesienia jest 50-stronicowa praca „Ile całkowań wystarcza dla jądra Sry?” w wersji Git 5bf5d90. Numery z przedrostkami I–IV odsyłają do jej części. Pracujemy z pełnym jądrem $`S(t)=\Phi(\sqrt t)`$, bez założenia RH. Niech $`m_{\rm Sra}(r)`$ oznacza minimalną liczbę całkowań zapewniającą znaki wszystkich minorów do rzędu $`r`$ w sensie I §1. Definiujemy

```math
 \Delta(r)=2r-m_{\rm Sra}(r),\qquad
 P=\pi/2,\qquad d=P/\sqrt2-1 .
```

**A. Proponowane wzmocnienie.** Przy poprawności wskazanych dalej lematów pracy bazowej uzyskujemy

```math
 \boxed{\displaystyle
 \liminf_{r\to\infty}
 \frac{\Delta(r)\log r\,\log\log r}{r}
 \ \ge\ 4d=\sqrt2\,\pi-4=0{,}442882938\ldots .} \tag{1}
```

Dla przykładu, dla wszystkich dostatecznie dużych całkowitych $`r`$ można wówczas przyjąć

```math
 m_{\rm Sra}(r)\le 2r-
   \left\lfloor\frac{0{,}44\,r}{\log r\,\log\log r}\right\rfloor .
```

W porównaniu z $`1/16`$ w IV §3 współczynnik przed zaokrągleniem rośnie $`7{,}04`$ razy. Nie znamy progu. W §10 pokazujemy, dlaczego byłoby ryzykowne użycie tej nierówności w skończonym przykładzie bez dodatkowego dowodu.

**B. Ograniczenie metody.** W §§8–9 dowodzimy osobnego twierdzenia o dysku zespolonym w $`t=0`$. Przy promieniu i koszcie z §§3–4 samo zastąpienie końca całki dowolną funkcją holomorficzną spełniającą tamte warunki nie da większej stałej granicznej. Przy $`t=0`$ zachodzi $`2A\sim\log m`$, więc parametr $`\lambda`$ w (4) odpowiada współczynnikowi $`4\lambda`$ w §8. Nie wynika z niego górna granica dla $`\Delta(r)`$.

**Status audytu.** Paragrafy 1–3 sprawdzają newralgiczne przejścia i precyzują zależności. Paragrafy 4–7 zawierają nowy argument dla A. Całość pozostaje projektem do recenzji. Kontrole wykonane komputerowo opisano w §10.

## Etap 66. Audyt

### 1. Od średniej kwadratowej do jednego rzędu

*Strona 2 w PDF*

Sprawdzamy I §§12–14. Dla $`h_i=i/N`$, $`N=\tau m`$, $`h_i\ge h_0>0`$, niech $`r_i`$ będą promieniami pierwszego rozwiązania. Mamy $`r_i\ge r_*>0`$ i $`r_i-r_p\ge c(p-i)/N`$ dla $`i<p`$. Oznaczamy $`u_{i,n}=r_i^n[x^n]u_i`$. W normie z I (N) pomijamy w tym kroku czynnik $`e^{-M\sqrt{h_i}}`$, płacąc stałą $`e^{M\sqrt H}`$. Tu $`M`$ jest ustalone, inaczej niż w III §7.

Wkład stopnia $`n\ge2`$ do sumy modułów współczynników wiersza $`p`$ po zastosowaniu $`\partial_x^2T_N`$ jest najwyżej

```math
 C\,\frac{n^2}{N^2}\sum_{s\ge1}s e^{-c'ns/N}|u_{p-s,n}|.
```

Użyliśmy $`p=Nh_p`$, czynnika $`r_p^{-2}`$ po dwóch pochodnych i nierówności $`\log(r_i/r_p)\ge(r_i-r_p)/r_i`$. Pierwsza pochodna spełnia tę samą osłonę od $`n=1`$. Współczynniki spoza prefiksu przed $`p`$ przyjmujemy równe zeru. Z tożsamości

```math
 \sum_{s\ge1}s^2e^{-as}=\frac{e^{-a}(1+e^{-a})}{(1-e^{-a})^3}\le C_0a^{-3}
```

i nierówności Cauchy’ego i Schwarza dostajemy

```math
 C\sqrt n\left(\frac1N\sum_{i<p}|u_{i,n}|^2\right)^{1/2}.
```

Po drugim zastosowaniu tej nierówności, tym razem po $`n`$, stała zawiera tylko $`(\sum_{n\ge1}n/(1+\omega n)^4)^{1/2}<\infty`$ dla ustalonego $`\omega>0`$. Mnożnik $`w_{xx}/w_x`$ ma ograniczoną normę szeregu przez zapas analityczności. Nie tracimy czynnika $`\sqrt N`$.

**Porządek indukcji.** W oszacowaniu nowego prefiksu normą kwadratową nieliniowość wymaga małości tylko na indeksach ściśle wcześniejszych. Po absorpcji wyrazu $`qE_J,\ q<1`$, powyższa osłona stosuje się do wcześniejszych logarytmów. Dostajemy małość także w nowym wierszu. Wkład z $`h_i\le h_0`$ korzysta ze stałej różnicy promieni z I §11. Rozumowanie dotyczy pierwszego rozwiązania. Dla późniejszych poprawek wolno ponieść koszt wielomianowy.

### 2. Ogon, dzielniki i punkty podziału

*Strona 3 w PDF*

**Ogon $`z\to0`$.** Tu $`z=m/Y,\ Y=\pi e^{4\sqrt t}`$. Istotne w II §§1–2 jest wyłączenie $`e^{-YP_b(w)}`$ przed całkowaniem metodą siodła. Różnica w fazie po zmianie $`\xi=zu`$ ma postać

```math
 \frac{P_b(w+zu)-P_b(w)}z
 =u\int_0^1P_b'(w+szu)\,ds .
```

Na dysku $`|w|\le 2R`$ z małym $`R`$ i na rzeczywistej półosi $`u\ge0`$, I §6 daje $`\Re P_b'\ge c>0`$ dla dużego $`b`$. W tym zastosowaniu wystarcza $`\Re(w+zu)\ge-2R`$. Osłona wyrazów od drugiego w amplitudzie ma postać $`O(e^{-c'Y})`$. Na ogonie przy $`m`$ dostatecznie dużym czynnik $`e^{Czu}`$ mieści się w $`e^{mcu/2}`$ dla każdego $`z\le z_*`$. Reszta jest kontrolowana przez całkę z $`u^{m-1}e^{-mcu/2}`$ od dostatecznie dużej stałej. W pobliżu zera całka z $`u^{m-1}`$ do małego stałego końca jest wykładniczo mała.

Po wyłączeniu wykładnika w siodle pozostały czynnik i jego odwrotność są ograniczone na stałym dysku. Dwie pochodne logarytmiczne na mniejszym dysku kosztują stałą, więc wpływ siodła w normalizacji $`Y^{-1}`$ jest rzędu $`m/Y=z`$, a wpływ amplitudy rzędu $`Y^{-1}`$. W II §2 wybór $`z_*`$ następuje po ustaleniu $`R`$ i normy operatora na malejących dyskach. Dzięki temu próg na $`m`$ jest wspólny dla $`0<z\le z_*`$. Dalej wolno używać zwartości przedziału $`[z_*,96]`$.

**Dzielniki.** Indukcja jest lokalna. Jeżeli $`F_1,\ldots,F_i`$ są dodatnie w punkcie, to są dodatnie w pewnym otoczeniu dla ustalonego skończonego $`i`$. To pozwala utożsamić rozwiązanie rekurencji z $`B_i`$ i wywnioskować $`F_{i+1}>0`$ w punkcie. Wielkość tego otoczenia nie musi być jednolita w $`i`$. Dyski potrzebne w oszacowaniach uzyskano wcześniej dla rekurencji.

**Zależność od pracy bazowej.** Przyjmujemy I (1) i II (1) z ich certyfikatami. Powtórzenie programów nie zastępuje kontroli przekładu nierówności na kod. W §7 stosujemy te wyniki dopiero po ustaleniu progu dużego $`A`$.

### 3. Zmiana liczby rzędów i promieni

*Strona 4 w PDF*

W III §§2–8 przyjmujemy $`H=1/2,\ m=\pi A e^L,\ 16t=L^2-2LA,\ \alpha=A/L`$. Ustalamy $`0<\lambda<d,\ 0<\varepsilon<0{,}003`$. Kładziemy

```math
 \tau=1+\frac{\lambda}{A\log A},\qquad N=\tau m,\qquad h_i=i/N .
```

Liczby $`i`$ są całkowite. Liczba $`N`$ jest rzeczywista. W III (6) pozostaje $`1/m`$ oraz $`T_m=\tau T_N`$. Po zmianie $`s=\tau u`$ w całce odniesienia otrzymujemy $`Z^a(\tau h_i,x)`$ z błędem $`O(A^{-2}+1/m)`$. Pomocnicza kontrakcja w III §§5–6 ma zapas. Maksimum granicznych osłon po 100 blokach wynosi

```math
 \max_{0\le j<100}
 \frac{4(1-j/200)/2{,}10^2+0{,}005}{1-(j+1)/200}
 =\frac{40841}{44100}<0{,}95 .
```

**Poprawki.** Piszemy $`b(s)=s/(1-s)-2\log(1-s)`$, $`D=\tfrac12\cot\theta`$, $`g(s)=s(1-s)`$, $`r^0(s)=\arcsin((1-2s)\sin\theta)`$. Wprowadzamy

```math
 a_s=1+\frac{\varepsilon/3-b(s)(1-r^0(s))_+/2}{A},\quad
 r(h)=A^{-6}+\int_h^H\frac{a_s\,ds}{\sqrt{g(s)+D^2}} .
```

W III (10) zmieniają się $`b(h_i)`$ i $`1-h_i`$ przez wstawienie $`\tau h_i`$, natomiast $`r^0(h_i)`$ pozostaje bez zmian. Na bloku III §8 iloczyn norm operatora i mnożnika, z czynnikiem $`\tau`$, ma więc górną granicę

```math
 1-\frac{2\varepsilon}{3A}+O(A^{-2})+O\big(1/(A\log A)\big).
```

Istotnie rozwijamy $`a_s^{-2}`$ i mnożymy przez $`1-b(s)(1-r^0(s))_+/A`$. Wyrazy zależne od $`b`$ kasują się. Wahania $`r^0`$ są $`O(A^{-1})`$ dzięki nierówności Höldera dla $`\arcsin`$ z wykładnikiem $`1/2`$. Zmiana skali $`\tau-1`$ jest mniejszego rzędu niż zapas przy ustalonym $`\varepsilon`$. To daje kontrakcję poniżej $`1-\varepsilon/(3A)`$ dla dostatecznie dużego $`A`$.

**Uzasadnienie współczynnika.** Dla $`\ell=\inf 2a_s/\sqrt{1-s}`$ na bloku ograniczamy sumy wierszy i kolumn jak w III §8. Styczna do $`2\operatorname{arsinh}(v/\sqrt{h_+})`$ w $`D/\sqrt{1-h_+}`$ daje po zsumowaniu $`\sum_{j\ge1}je^{-jt}=1/(4\sinh^2(t/2))`$ czynnik $`4/\ell^2`$ z błędem względnym $`O(A^{-2})`$. Wiodący iloczyn w dowolnym punkcie bloku wynosi więc

```math
 \frac{\tau(1-s)}{1-\tau s}\,
 \frac{1-b(\tau s)(1-r^0(s))_+/A}{a_s^2}.
```

Nierówność $`1-\tau s\ge1/3`$ dla dużych $`A`$ uzasadnia rozwinięcie aż do ostatniego wiersza. Pierwsza pochodna i nieliniowa reszta kosztują odpowiednio $`O(A^{-2})`$ i $`O(A^{-3})`$ jak w III §§8–9.

## Etap 66. Wzmocnienie

### 4. Gdzie pojawia się dodatkowy logarytm

*Strona 5 w PDF*

Niech

```math
 K(\theta)=\tfrac12\int_0^1
 b\left(\frac{1-\sin(y\theta)/\sin\theta}{2}\right)(1-y\theta)_+\,dy,
 \qquad R_\theta=\theta\left(1-\frac{K(\theta)-\varepsilon}{A}\right).
```

Mamy $`K(0)=\int_0^{1/2}b(s)\,ds=1/2`$. Funkcja $`K`$ jest nierosnąca przez monotoniczność $`s\cot s`$. Promienie $`R_\theta,r(h)`$ rosną w sensie słabym wraz z kątem. Podstawienie $`y=r^0(s)/\theta`$ w §3 daje

```math
 R_\theta-r(0)=\frac{2\varepsilon\theta}{3A}-A^{-6}
 \ge \frac{\varepsilon\theta}{3A},\qquad A^{-3}\le\theta\le P .
```

Promienie są co najwyżej takie jak w III §6. W szczególności zachowujemy pierwszy kontur, obrót odcinka i szacunki dla całki pomocniczej w III §§3–6 i 13–15.

Używamy dokładnych zmiennych z III (3)

```math
 U=x+\frac{(e^{-x}-1)/2+\alpha x}{A},\quad
 v=A(1-U/L)e^U,\quad w=A-U+U^2/(2L)-v .
```

Dla $`\rho=\cos\theta,\ \beta=A\rho`$ i rzeczywistego $`c`$ określamy

```math
 u=v-\beta(1+c x/A),\quad Q=16t+2L(w+u),
```

```math
 G=\log\sin\theta-\log|u/v|-\frac{\Re(e^{-U}-e^{\sqrt Q-L})}{A}.
```

Wybieramy $`\Re\sqrt Q\ge0`$. Przy $`u=0`$ kładziemy $`G=+\infty`$.

Koszt zdjęcia wagi w III (9) wynosi $`N f(H)`$, gdzie $`f(H)=-\log\sin\theta`$. Spadek fazy daje $`m(f(H)+G)`$. Musimy zachować

```math
 G\ge\frac{\lambda(-\log\sin\theta)}{A\log A}+\frac{\kappa}{A^2}. \tag{2}
```

Na starej drodze koszt po pomnożeniu przez $`A`$ mógł dochodzić do $`3\lambda`$ przy $`\theta=A^{-3}`$. Zmienimy współczynnik $`c`$ tam, gdzie wolno już oddalić się od starego kierunku bez opuszczania dziedziny theta.

### 5. Nowa droga i dziedzina theta

*Strona 6 w PDF*

Wybieramy

```math
 \max(0{,}104,\lambda)<\gamma<d,\qquad
 0<\varepsilon<\min(0{,}003,\gamma-\lambda),\qquad \delta=0{,}01 .
```

Niech $`c_0(\theta)=0{,}124-0{,}020\rho`$. Przy małej stałej $`\theta_1>0`$, niezależnej od $`A,\alpha`$, zmniejszamy kąt od $`\theta_0=\arccos(\tau_0/A)`$ z III §13 do $`A^{-3}`$. Używamy kolejno

```math
 c=\begin{cases}
 c_0(\theta)+1/2-\alpha & \theta_1\le\theta\le\theta_0,\\
 \gamma+1/2-\alpha & \delta/A\le\theta\le\theta_1,\\
 1 & A^{-3}\le\theta\le\delta/A .
 \end{cases}
```

Na obu granicach przy ustalonym kącie zwiększamy $`c`$ liniowo między podanymi wartościami. Wybieramy $`\theta_1`$ tak, by $`c_0(\theta_1)<\gamma`$.

**Środkowy zakres.** Istnieje $`\mu>0`$, dla którego po zmniejszeniu $`\theta_1`$ mamy

```math
 [1+(\gamma+1/2-\alpha+\mu)\rho]\theta
 \le P\sqrt{1-2\alpha\rho}\qquad(0<\theta\le\theta_1).
```

Przy $`\alpha=1/2`$ dzielimy przez $`\theta`$ i korzystamy z $`1+\gamma+\mu<P/\sqrt2`$. Przy $`\alpha=0`$ wystarcza małość $`\theta_1`$. Reszta wynika z wklęsłości po $`\alpha`$. Przy pierwszym łączniku mniejsze $`c`$ też spełnia nierówność. Dla $`\theta\ge\theta_1`$ korzystamy z III §10 na mniejszym dysku.

**Najmniejsze kąty.** Gdy $`A\theta\le\delta`$, także na drugim łączniku $`c\le1`$ i $`|U|\le2\theta`$. Mamy

```math
 Q-16t=2LA(1-\rho)-2L(U+c\rho x)+U^2 .
```

Dla $`L\le3A`$ moduł jest mniejszy niż $`3\delta^2+18\delta+4\theta^2<1/4`$ dla dużych $`A`$. Stąd $`|\Im\sqrt Q|\le1/2`$. Dla $`L>3A`$ mamy $`16t>L^2/3`$, a zmiana wynosi $`O(L\theta)`$, więc $`|\Im\sqrt Q|=O(\theta)`$.

### 6. Dwie granice przy małym kącie

*Strona 7 w PDF*

**Domknięcie kontroli pasa w §5.** Dla $`\theta\le\theta_1`$ i $`A\theta\to\infty`$ kładziemy $`q=1-2\alpha\rho\ge1-\rho`$. Mamy

```math
 \Re Q/L^2=q+O(\theta/L),\qquad
 |\Im Q|/(2L)\le(1+c\rho)\theta+O(\theta/A).
```

Po podzieleniu przez $`\sqrt q`$ błąd względny dolnej osłony $`\Re\sqrt Q/L`$ wynosi $`O(\theta/(Lq))=o(1)`$. Jeżeli $`\theta/\sqrt q\to0`$, to $`|\Im\sqrt Q|\to0`$. Przy dodatniej granicy ilorazu działa zapas $`\mu\rho\theta/\sqrt q`$ z §5. Dla ograniczonego $`A\theta`$ i $`t\to\infty`$ mamy $`|\Im\sqrt Q|\to0`$, oddzielając $`L\le3A`$ od $`L>3A`$ jak wyżej.

Pozostaje $`A\theta\to y<\infty,\ t\to t_0<\infty`$ w środkowym zakresie. Wtedy $`\alpha\to1/2`$, a przy $`x/\theta\to X`$, $`|X|\le1`$,

```math
 Q\to16t_0+2y^2-4(1+\gamma)y X.
```

Dla $`a=1+\gamma,\ p=\Re X`$ dolna granica $`\Re Q+P^2-(\Im Q)^2/(4P^2)`$ w tym limicie to

```math
 16t_0+(P-2ayp/P)^2+(2-4a^2/P^2)y^2>0.
```

To miejsce wymaga $`1+\gamma<P/\sqrt2`$. Tak uzyskujemy wspólny zapas od brzegu dla nowych odcinków przez wybór podciągów.

**Faza dla $`\theta\to0`$.** Pokażemy dla dowolnych ciągów z $`|x|\le R_\theta`$

```math
 \liminf (AG-c+\varepsilon)\ge0. \tag{3}
```

Z $`v=Ae^x+(1-e^x)/2+O(|x|/A)`$ dostajemy

```math
 \frac uv=1-\rho e^{-x}+
 \frac{\rho e^{-x}}A\left(\frac{e^{-x}-1}{2}-cx\right)+O(|x|/A^2).
```

Czynnik $`|x|`$ w reszcie jest konieczny przy $`\theta=A^{-3}`$. Wynika on z analityczności rozwinięcia w $`1/A`$ i dokładnego $`v(0)=A`$.

### 7. Od fazy do deficytu

*Strona 8 w PDF*

Jeśli w granicy $`|x|/\theta<1`$, to $`|u/v|/\sin\theta`$ ma granicę mniejszą od 1 i $`AG\to+\infty`$, gdyż w pasie $`\Re e^{\sqrt Q-L}>0`$. Gdy $`|x|/\theta\to1`$, piszemy $`X=x\theta/R_\theta`$. Wtedy $`|1-\rho e^{-X}|\sim\theta`$. Rozwijając wzór z §6 w $`x-X=-(K-\varepsilon)X/A`$, otrzymujemy

```math
 \log|u/v|=\log|1-\rho e^{-X}|
  -\frac{K(\theta)-\varepsilon+1/2+c+o(1)}{A}.
```

Istotnie $`X\rho e^{-X}/(1-\rho e^{-X})\to1`$, a składnik w nawiasie w §6 po podzieleniu przez $`x`$ dąży do $`-1/2-c`$ wzdłuż podciągu o zbieżnym $`c`$. Korzystamy z III (14), $`\Re e^{-U}\to1`$ i $`K(0)=1/2`$. To daje (3).

W zakresie $`\theta\ge\delta/A,\ \theta\to0`$ prawa strona (2) w skali $`A`$ jest co najwyżej $`\lambda+o(1)`$. Mamy $`\gamma-\varepsilon>\lambda`$, również na drugim łączniku. Poniżej $`\delta/A`$ wystarcza $`1-\varepsilon>3\lambda`$. Przy stałym kącie pierwszego łącznika wzór III §11 daje zapas w skali $`A`$ co najmniej

```math
 \frac{\rho}{\sin\theta}\big[\theta(K-\varepsilon+c)-\sin\theta/2\big]>0
```

w punktach krytycznych, przez III (11) i $`c\ge c_0`$. Na pozostałych kątach wewnętrznych stosujemy tę samą granicę. Przy $`\theta\to P`$ z $`\beta\to\infty`$ pozostaje zapas rzędu $`\rho/A`$ z III §12, a cena wynosi $`O(\rho^2/(A\log A))`$. Przy ograniczonym $`\beta\ge\tau_0`$ mamy zapas rzędu $`A^{-2}`$ z III §13 i cenę $`O(A^{-3}/\log A)`$. Tak otrzymujemy (2) ze wspólnym $`\kappa>0`$.

**Złożenie.** Dzielimy drogę w kącie co najwyżej co $`A^{-7}`$, zachowując oba łączniki jako osobne kroki. Na łącznikach promień i koszt są stałe, drogi mają długość $`O(\theta)`$. Na pozostałych odcinkach strata w koszcie wynosi $`O(A^{-4})`$. Ostatni ruch $`u\to0`$ przy $`A^{-3}`$ zachowuje osłony III §16, bo nadal $`|w|+|u|=O(A^{-2})`$.

Na obu łącznikach $`u`$ zależy afinicznie od $`c`$ i $`|\partial_c u|=\rho|x|\le\theta`$. Wszystkie osłony dotyczą pełnego przedziału wartości $`c`$. Nie pojawia się koszt deformacji przez punkty spoza pasa. Dla ostatniego odcinka $`\xi=s u,\ 0\le s\le1`$, mamy $`Q_\xi=16t+O(L/A^2)`$. Część logarytmiczna spadku poprawia się o $`-\log s`$, a koszt z drugiej części fazy zmienia się o najwyżej $`O(e^{-A}/A)`$.

## Etap 66. Ograniczenie metody

### 8. Wspólny próg i twierdzenie o dowolnym końcu

*Strona 9 w PDF*

Na nowych fragmentach $`\Re\sqrt Q\le L+C`$ z postaci $`Q=(L-U)^2-2L\beta(1+cx/A)`$ oraz osłony pasa. Stąd amplituda kosztuje najwyżej potęgę $`A`$, jak w III §15. Porównujemy z główną całką, używając $`m-1`$ kopii różnicy faz. Pozostawienie jednej kopii poza ilorazem eliminuje dzielenie przez $`u`$ przy zerze. Straty wielomianowe są dopuszczalne, bo $`\log m=o(m/A^2)`$. Z (2) i zapasu promieni po wzorze Cauchy’ego otrzymujemy zmianę danych najwyżej $`\exp[-Nf(H)-\kappa' m/A^2]`$. Podział z III §§8–9 i §3 powyżej kosztuje po zdjęciu wag najwyżej

```math
 \exp[Nf(H)+A^{10}+O(A^2\log^2m)] .
```

Łączny błąd po $`O(A^7)`$ ruchach jest pomijalny względem $`A^{-2}`$, bo $`m=\pi A e^L,\ L\ge2A`$. Zatem zachowujemy dodatniość do $`1+\lfloor\tau m/2\rfloor`$ dla $`A\ge A_0(\lambda)`$.

Ustalamy $`B=\max(96,A_0 e^{2A_0})`$ i stosujemy I (1), II (1) w pozostałych zakresach. Z $`A\le(\log m)/2`$ dostajemy wszędzie dla dostatecznie dużego $`m`$ znaki do

```math
 1+\left\lfloor m\left(\tfrac12+\frac{\lambda}{\log m\log\log m}\right)\right\rfloor .
```

Przy $`0<C<4\lambda`$ wstawiamy $`m=2r-\lfloor Cr/(\log r\log\log r)\rfloor`$. Wyrażenie wewnątrz podłogi minus $`r`$ to $`(2\lambda-C/2+o(1))r/(\log r\log\log r)>0`$. Przez IV §4 dostajemy (1), przechodząc po stałych $`\lambda\uparrow d`$ już po granicy dolnej. Nie potrzebujemy wspólnego progu po $`\lambda`$.

**Twierdzenie B.** Przy $`t=0,\ L=2A,\ \alpha=1/2`$ weźmy $`\theta=(\log A)^2/A`$, $`R=R_\theta`$ z §4. Dopuszczamy tu również $`\varepsilon=0`$. Niech $`u(x)`$ będzie dowolną funkcją holomorficzną na $`|x|<R`$. Definiujemy $`Q=4A(w+u)`$ i $`G`$ jak w §4. Jeżeli przy pewnym stałym $`\eta>0`$

```math
 \Re\sqrt{Q(0)}\le(2-\eta)A,\quad
 |\Im\sqrt Q|<P,\quad G\ge(\tau-1)(-\log\sin\theta),\quad \tau\ge1
```

na tych dyskach dla ciągu $`A\to\infty`$, to

```math
 \limsup A\log A\,(\tau-1)\le d-\varepsilon . \tag{4}
```

### 9. Dowód ograniczenia przez dwa punkty dysku

*Strona 10 w PDF*

Funkcja $`F(x)=\cosh\sqrt{Q(x)}`$ jest holomorficzna z szeregu w $`Q`$. Przez warunek pasa $`\Re F>0`$. Dla $`s=(1-A^{-2})R`$ w punktach $`s,\mathrm{i} s`$ porównujemy $`F`$ z wartością w 0. Z lematu Schwarza zastosowanego do $`(F-F(0))/(F+\overline{F(0)})`$ mamy

```math
 |F(\zeta)-F(0)|\le (1-A^{-2})|F(\zeta)+\overline{F(0)}| .
```

Stąd w obie strony iloraz modułów jest najwyżej $`2A^2`$, używając odwrotnej nierówności trójkąta po lewej. Ponieważ dla $`a=\Re\sqrt Q`$ mamy $`\sinh a\le|F|\le\cosh a`$, wartości $`a`$ w trzech punktach różnią się o $`O(\log A)`$. Zatem $`\Re e^{\sqrt Q-2A}=o(1)`$ w obu punktach dzięki założeniu w środku. W tym kroku potrzebujemy wyłącznie warunku w środku i warunku pasa. Nie korzystamy jeszcze z oszacowania fazy.

Gdyby (4) zawodziło, dla pewnego stałego $`\lambda>d-\varepsilon`$ mielibyśmy na podciągu $`\tau-1\ge\lambda/(A\log A)`$. Ponieważ $`-\log\sin\theta\sim\log A`$, warunek na $`G`$ daje w obu punktach

```math
 |u|\le |v|\sin\theta\,[1-(1+\lambda+o(1))/A]. \tag{5}
```

W punkcie $`s`$ mamy $`w(s)=-As-As^2/2+O(As^3+s)`$ oraz $`|v(s)|=A(1+s+O(s^2))+O(s)`$. Zatem

```math
 \Re(w(s)+u(s))\le A\theta^2/2+o(A\theta^2).
```

Tu $`s=\theta+O(\theta/A)`$ i $`A\theta\to\infty`$. Z $`(\Re\sqrt Q)^2=\Re Q+(\Im\sqrt Q)^2`$ otrzymujemy $`\Re\sqrt{Q(s)}\le(\sqrt2+o(1))A\theta`$. To samo zachodzi w $`\mathrm{i} s`$, gdyż $`\log A=o(A\theta)`$. Stąd

```math
 |\Im Q(\mathrm{i} s)|\le (2\sqrt2 P+o(1))A\theta .
```

Tymczasem $`\Im w(\mathrm{i} s)=-(A+1/2)s+O(As^3+s/A)`$, $`|v(\mathrm{i} s)|=A+o(1)`$ i $`s=\theta[1-(1/2-\varepsilon+o(1))/A]`$. Mamy $`A\theta^2\to0`$. Z (5) otrzymujemy $`\Im(w+u)(\mathrm{i} s)\le-(1+\varepsilon+\lambda+o(1))\theta`$. Porównanie daje $`4(1+\varepsilon+\lambda)\le2\sqrt2 P`$, sprzeczność.

Założenie w środku zachodzi na drodze z §5, gdzie $`Q(0)=4A^2(1-\rho)`$. Osłona (4) obejmuje również nieliniowe końce spełniające ten sam warunek. Dowód używa pełnego dysku oraz kosztu $`f(H)=-\log\sin\theta`$. Zmiana normy albo dziedziny analityczności może zmienić ten wniosek.

## Etap 66. Kontrole

### 10. Co sprawdzono i czego to nie rozstrzyga

*Strona 11 w PDF*

**Podstawa.** Skrót obiektu Git źródła TeX wynosi 93d9d56aea1f. Powtórzono kontrolę SHA-256 i pełny przebieg `check_all.sh` w katalogu pracy bazowej. Dziennik okazał się identyczny bajt po bajcie z checks/replay.log. Obejmuje to cztery programy C++ i testy Arb, w tym obie precyzje w części I. Nie znalazłem błędu obalającego argument w przejściach badanych w §§1–3. Audyt jest wewnętrzny i ograniczony do wskazanych zależności.

**Przykład parametrów.** Dla $`C=0{,}44`$ bierzemy

```math
 \lambda=0{,}1101,\quad \gamma=0{,}1105,\quad
 \varepsilon=\mu=0{,}0001,\quad\theta_1=\delta=0{,}01 .
```

Program check66.py sprawdza rachunek symboliczny, osłony blokowe i nierówności liczbowe w §5. Przy $`\alpha=1/2`$ wystarcza $`1+\gamma+\mu<(1+d)(1-\theta_1^2/24)`$ przez dolną granicę sinusa. Rezerwa $`\gamma-\varepsilon-\lambda=0{,}0003`$ jest mała.

**Próby punktowe.** Przy $`t=0`$ wybieramy $`A_*=2^j`$ i $`m=\lceil \pi A_* e^{2A_*}\rceil`$. Wtedy $`A\in[A_*,A_*+A_*^{-4}]`$, gdyż pochodna funkcji zaokrąglanej razy $`A_*^{-4}`$ przekracza 1. Program obejmuje cały ten przedział. Badamy $`x=\mathrm{i}\theta[1-(1/2-\varepsilon)/A]`$, dopuszczalne przez $`K\le1/2`$. Wartości w tabeli są przybliżone. Znaki rozstrzygają przedziały.

```math
 \begin{array}{c|c|c|r|r}
 \theta & j & c & P-|\Im\sqrt Q| & AG+\lambda\log(\sin\theta)/\log A\\ \hline
 \delta/A &20 &0{,}1105 &1{,}4221 &-0{,}03627\\
 \delta/A &5000 &0{,}1105 &1{,}4221 &0{,}000154\\
 (\log A)^2/A &1024 &0{,}1105 &0{,}000312 &0{,}00234\\
 (\log A)^2/A &1024 &0{,}1110 &-0{,}000395 &0{,}00284
 \end{array}
```

W pierwszym wierszu warunek (2) zawodzi w punkcie łączenia przed zmianą $`c`$. W ostatnim opuszczamy pas. Żaden z tych przykładów nie obala tezy o znakach wyznaczników. Próby nie wyznaczają progu twierdzenia A.

**Co dalej.** Aby poprawić skalę tą drogą, trzeba zmienić co najmniej jedną przesłankę B. Szczególnie istotny jest koszt przenoszenia błędu przez rekurencję. Dokładne tempo deficytu pozostaje otwarte.
