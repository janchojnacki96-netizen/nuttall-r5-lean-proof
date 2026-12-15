# Granica dokładności bez zaokrąglania

[Wersja ze składem matematycznym (PDF)](Sra_etap86.pdf) · [Źródło (TeX)](Sra_etap86.tex) · [Kod i instrukcja](README.md)

**Etap 86**  ·  15 grudnia 2026  ·  Części ułamkowe i liczby całkowite

Jak dokładny może być wzór z etapu 83, gdy wracamy do liczby całkowań? Piszemy

```math
 R=\log x,\quad L=\log R,\quad
 g(x)=\frac{x}{RL}\,{\cal A}(1/L,L/R),\quad C={\cal A}(0,0)>0.
```

Dla jądra Sry $`C=\pi\sqrt2-4`$. Najpierw zakładamy tylko analityczność $`{\cal A}`$ przy zerze i rzeczywistość jej współczynników.

**Twierdzenie arytmetyczne.** Niech $`a_r`$ będzie dowolnym ciągiem całkowitym. Na przedziałach $`X\le r<X+H`$, gdzie $`X,H`$ są całkowite i $`H=\lceil 1/g'(X)\rceil+1`$, mamy dla $`X\to\infty`$

```math
 \begin{aligned}
 \max_r |a_r-g(r)|&\ge \tfrac12-\tfrac12g'(X),\\
 \liminf_{X\to\infty}\frac1H\sum_r|a_r-g(r)|&\ge\tfrac14 .
 \end{aligned}
```

Obie stałe są optymalne. Długość przedziału jest równoważna $`\log X\log\log X/C`$. Wynik stosuje się od razu do $`a_r=2r-m(r)`$, bez założenia znaków z etapów 81–82. Wyklucza to błąd dążący do zera dla tej klasy gładkich wzorów przed zaokrągleniem.

**Co nadal możliwe.** Zaokrąglenie może być częścią osobnego wzoru. W §4 dowodzimy, że w badanej klasie istnieje co najwyżej jeden kandydat na funkcję przed takim zaokrągleniem. Związek kandydata z rzeczywistym minimum wymaga przesłanek etapu 83.

## Etap 86. Skala

### 1. Odstęp jednego obrotu

*Strona 2 w PDF*

Piszmy $`u=1/L,\ v=L/R,\ F(R)={\cal A}(u,v)/(RL)`$, tak że $`g(x)=xF(\log x)`$. Mamy $`Ru'=-u^2,\ Rv'=v(u-1)`$ dla pochodnych po $`R`$. Wprowadźmy operator

```math
 {\cal D}=-u^2\partial_u+v(u-1)\partial_v,\qquad
 B={\cal D}{\cal A}-(1+u){\cal A}.
```

Wtedy

```math
 F'(R)=\frac{B}{R^2L},\qquad
 F''(R)=\frac{{\cal D}B-(2+u)B}{R^3L}.
```

Analityczność daje $`B(0,0)=-C`$. Stąd

```math
 g'(x)=F+F'\sim\frac{C}{RL},\qquad
 g''(x)=\frac{F'+F''}{x}\sim-\frac{C}{xR^2L}.
```

Dla dużych $`x`$ funkcja jest ściśle rosnąca i wklęsła. Nie różniczkujemy oszacowania błędu dla rzeczywistego minimum.

Przy $`q=1/g'(X)`$ i $`0\le h\le X`$ mamy

```math
 g(X+h)=g(X)+h/q+O(h^2/(XR^2L)),\qquad R=\log X.
```

Jeżeli $`H=\lceil q\rceil+1`$, to na okręgu jednostkowym części ułamkowe $`g(X),\ldots,g(X+H-1)`$ zostawiają luki długości co najwyżej $`1/q`$. Rzeczywiście kolejne przyrosty są najwyżej $`1/q`$ przez wklęsłość. Łączny przyrost jest co najmniej $`1-O(L/X)>1-1/q`$. Jeżeli przedział przekracza pełen obrót, wystarcza odcinek do pierwszego przekroczenia. Pewien punkt leży więc w odległości najwyżej $`1/(2q)`$ od połowy. To dowodzi pierwszej nierówności.

## Etap 86. Części ułamkowe

### 2. Ile punktów wpada do danego łuku

*Strona 3 w PDF*

Oznaczmy przez $`D(X,H)`$ największe odchylenie udziału punktów $`\{g(r)\}`$ od długości półotwartego łuku $`I`$ na okręgu długości 1. Dla dużego $`X`$ i $`1\le H\le X`$

```math
 D(X,H)\le\frac{g(X+H)-g(X)+2}{H}+
                    \frac1{4H g'(X+H)} .
```

Istotnie w zmiennej rzeczywistej $`x`$ przeciwobraz łuku w $`[X,X+H)`$ składa się z co najwyżej $`g(X+H)-g(X)+2`$ przedziałów. W każdym liczba liczb całkowitych różni się od długości o najwyżej 1.

Dla pozostałego błędu kładziemy $`t=g(x),\ w(t)=1/g'(g^{-1}(t))`$. Waga $`w`$ jest dodatnia i rosnąca. Funkcja okresowa $`{\bf1}_I(\{t\})-|I|`$ ma okresową funkcję pierwotną o rozstępie $`|I|(1-|I|)\le1/4`$. Po wyzerowaniu minimum tej pierwotnej całkowanie przez części ogranicza moduł całki z wagą $`w`$ przez $`w(g(X+H))/4`$. Podzielenie przez $`H`$ daje tezę. W szczególności $`D=O(1/q+q/H)`$.

**Krótkie przedziały.** Jeżeli $`H/q\to t_0>0`$ skończone, to

```math
 D(X,H)\longrightarrow \frac{\{t_0\}(1-\{t_0\})}{t_0}.
```

Przez §1 odchylenie od punktów $`g(X)+j/q`$ wynosi jednostajnie $`o(1)`$. Na odcinku długości $`H/q`$ ta siatka odtwarza miarę jednostajną z błędem $`O(1/H)`$ na łukach, bo liczba kawałków jest ograniczona. Powiększenie łuku na obu końcach o $`o(1)`$ zmienia tę miarę o $`o(1)`$. Pełne obroty nie wnoszą odchylenia. Dla reszty długości $`b`$ największe odchylenie przed normalizacją to $`b(1-b)`$, osiągane na tej reszcie.

## Etap 86. Dolna granica błędu

### 3. Błąd w przeciętnym punkcie

*Strona 4 w PDF*

Z §2 $`D(X,H)\to0`$ zarówno dla $`H/q\to\infty,\ H\le X`$, jak i dla $`H/q`$ dążącego do dodatniej liczby całkowitej. W szczególności działa to na przedziałach ze strony tytułowej. Niech $`0\le t\le1/2`$. Dla każdego całkowitego $`a_r`$

```math
 |a_r-g(r)|\ge\operatorname{dist}(g(r),\mathbb Z).
```

Części ułamkowe z otwartego łuku $`(t,1-t)`$ wymuszają zatem błąd większy niż $`t`$. Miara końców dąży do zera przez przybliżenie dowolnie krótkimi łukami. Otrzymujemy

```math
 \liminf_{X\to\infty}
 \frac{\#\{X\le r<X+H:\ |a_r-g(r)|>t\}}{H}\ \ge\ 1-2t.
```

Dla przykładu przy $`t=1/4`$ co najmniej połowa punktów w granicy dolnej pozostaje poza zadaną tolerancją.

Dla każdego $`s>0`$ całkujemy ciągłą funkcję $`\operatorname{dist}(t,\mathbb Z)^s`$ po okręgu. Przejście od łuków do funkcji wynika z jednostajnego przybliżenia funkcjami schodkowymi. Stąd

```math
 \liminf_{X\to\infty}\frac1H\sum_{r=X}^{X+H-1}|a_r-g(r)|^s
       \ge2\int_0^{1/2} t^s\,dt=\frac{1}{2^s(s+1)} .
```

Dla $`s=1`$ daje to $`1/4`$, a dla $`s=2`$ daje $`1/12`$. Przy $`a_r=\lfloor g(r)+1/2\rfloor`$ mamy równość w granicy we wszystkich tych wynikach, a największy błąd dąży do $`1/2`$ przez §1. To dowodzi optymalności. Nie przyjmujemy tej reguły jako wartości deficytu.

## Etap 86. Jednoznaczność

### 4. Jedyny możliwy kandydat w klasie analitycznej

*Strona 5 w PDF*

Załóżmy teraz wniosek etapu 83 dla $`D_r=(2r-m(r))RL/r`$. Jeżeli funkcja $`{\cal B}`$ analityczna w pobliżu zera spełnia

```math
 2r-m(r)=\frac r{RL}{\cal B}(1/L,L/R)+O(1),
```

to $`{\cal B}={\cal A}`$ w otoczeniu zera. Rzeczywiście po przeskalowaniu błąd $`O(RL/r)`$ jest mniejszy od każdej potęgi $`1/R`$. Stosujemy jednoznaczność z §2 etapu 83. Także dwie takie funkcje można porównać wprost, bez wiedzy o znakach.

Stąd wzór dokładny w tej klasie bez zaokrąglania jest niemożliwy. Gdyby zaś istniał wzór przez zaokrąglenie do najbliższej liczby całkowitej, funkcją przed zaokrągleniem musiałaby być właśnie $`{\cal A}`$. Wystarczyłoby wykazać dla wszystkich dostatecznie dużych rzędów

```math
 \left|2r-m(r)-g(r)\right|<\tfrac12 .
```

Przypadek równości wymagałby podania zasady dla remisów. Przez §1 nie da się zastąpić prawej strony mniejszą stałą. Nawet przy dowolnym wyborze liczb całkowitych błąd zbliża się z dołu do $`1/2`$ lub ją przekracza.

**Dwa przykłady pokazujące ograniczenie.** Ciągi $`2r-\lfloor g(r)\rfloor`$ i $`2r-\lceil g(r)\rceil`$ są dla dużych $`r`$ ściśle rosnące z przyrostami 1 lub 2 przez §1. Mają wszystkie te same grupy współczynników i spełniają osłonę z §10 etapu 85 po zmianie stałej. Na przedziałach z §3 różnią się na udziale punktów dążącym do 1. Te przykłady nie muszą spełniać kryterium znaków. Pokazują, czemu trzeba do niego wrócić.

## Etap 86. Dokładność rozkładu

### 5. Kiedy widać odchylenia mniejsze niż krok

*Strona 6 w PDF*

Dla $`1\le H\le X,\ R=\log X,\ L=\log R,\ \lambda=1/(XR^2L)`$, przy $`q=1/g'(X)`$, zachodzi mocniejsze oszacowanie

```math
 D(X,H)\ll\lambda^{1/3}+\frac1{H\sqrt\lambda\,q^{3/2}} .
```

W szczególności $`D=o(1/q)`$, gdy $`H/\sqrt{XR}\to\infty`$. Zapis $`\ll`$ oznacza nierówność z dodatnim stałym mnożnikiem zależnym tylko od funkcji.

Niech $`S_h=\sum_{X\le r<X+H}\exp(2\pi\mathrm{i} h g(r))`$ dla $`h\ge1`$. Z §1 na całym przedziale $`-g''\asymp\lambda`$ i $`g'\sim1/q`$. Używamy następującego oszacowania. Jeśli pochodna fazy $`f`$ jest monotoniczna i mieści się między $`j+\sigma`$ i $`j+1-\sigma`$ dla całkowitego $`j`$ i $`0<\sigma\le1/2`$, suma wykładnicza ma moduł $`O(1/\sigma)`$. Rzeczywiście przyrosty $`d_r=f(r+1)-f(r)`$ są monotoniczne i leżą w tym samym przedziale. Dla $`z_r=\exp(2\pi\mathrm{i} f(r))`$ podstawienie

```math
 z_r=(z_{r+1}-z_r)/(\exp(2\pi\mathrm{i} d_r)-1)
```

daje wynik przez sumowanie przez części, bo odwrotność mianownika ma stałą część rzeczywistą i monotoniczną urojoną o module $`O(1/\sigma)`$. Ostatni wyraz można wyłączyć.

Stąd dla $`h<q/2`$ mamy $`|S_h|\ll q/h`$. Dla każdego $`h`$

```math
 |S_h|\ll H\sqrt{h\lambda}+1/\sqrt{h\lambda}.
```

Jeżeli $`h\lambda\ge1/16`$, wystarcza $`H`$. Inaczej z zakresu $`hg'`$ usuwamy pasy o promieniu $`\sqrt{h\lambda}`$ wokół liczb całkowitych. Jest ich $`O(1+Hh\lambda)`$. Każdy zajmuje w zmiennej $`x`$ długość $`O(1/\sqrt{h\lambda})`$, a w przerwach stosujemy powyższe oszacowanie.

### 6. Zliczanie częstotliwości wyjątkowych

*Strona 7 w PDF*

Niech $`\eta=\lambda^{1/3}`$. Poszerzamy i zwężamy łuk o $`\eta`$ na obu końcach, a następnie uśredniamy wskaźniki po przesunięciach z $`[-\eta,\eta]`$. Dla krótkiego łuku dolne ograniczenie może być zerowe, a dla długiego górne równe 1. Szeregi Fouriera są bezwzględnie zbieżne, gdyż współczynniki są iloczynami współczynników wskaźnika i jądra uśredniającego. Mamy

```math
 D(X,H)\ll \eta+H^{-1}\sum_{h\ge1} w_h|S_h|,
 \quad w_h=\min(h^{-1},\eta^{-1}h^{-2}).
```

Część $`h<q/2`$ daje w sumie $`O(q)`$. Dla $`h\ge q/2`$ z odległością $`hg'([X,X+H])`$ od liczb całkowitych co najmniej $`1/q`$ mamy $`|S_h|\ll q`$, więc wkład wynosi $`O(q\log X)`$. Mieści się on w $`O(1/(\sqrt\lambda\,q^{3/2}))`$.

W bloku $`N\le h<2N,\ N\ge q/2`$ pozostałych częstotliwości jest $`O(N/q+N^2\lambda H)`$. Istotnie pewne całkowite $`j`$ spełnia $`|h/q-j|\le1/q+C_1N\lambda H`$ i $`|j|=O(N/q)`$. Na każde $`j`$ przypada $`O(1+qN\lambda H)`$ liczb $`h`$.

Wyraz $`H\sqrt{h\lambda}`$ z §5 nawet po wszystkich częstotliwościach kosztuje $`O(H\sqrt{\lambda/\eta})`$. Drugi wyraz po częstotliwościach wyjątkowych w bloku kosztuje

```math
 O\left(\min(1,1/(\eta N))\left[
 \frac{1}{q\sqrt{\lambda N}}+H\sqrt{\lambda N}\right]\right).
```

Sumując dla $`N=2^j q/2,\ j\ge0`$, dostajemy $`O(1/(\sqrt\lambda q^{3/2})+H\sqrt{\lambda/\eta})`$. To dowodzi oszacowania z §5.

## Etap 86. Wnioski

### 7. Ostrość skali i przyrosty minimum

*Strona 8 w PDF*

Dla każdego dużego całkowitego $`j`$ istnieje $`x_j`$ z $`g'(x_j)=1/j`$, przez §1. Bierzemy $`X=\lceil x_j\rceil`$. Wtedy $`q\sim j`$. Dla $`H\le c_0\sqrt{XR}`$ z małą stałą $`c_0>0`$ odległość wszystkich $`g(r)`$ od przesuniętej siatki $`g(X)+\mathbb Z/j`$ jest najwyżej

```math
 C_2\lambda (H^2+H)\le 1/(4j)
```

przez §1, gdyż $`j\sim RL/C`$. Na okręgu pozostaje pusty otwarty łuk długości $`1/(2j)`$. W szczególności $`D\ge1/(2j)`$. Skala $`\sqrt{XR}`$ z §5 nie daje zatem jednostajnie $`o(1/q)`$ przy dowolnym stałym mnożniku.

**Wniosek o rzeczywistym minimum na dłuższych odcinkach.** Załóżmy teraz §10 etapu 85 i §1 etapu 83. Dla pewnego $`c>0`$ mamy

```math
 \Delta(r)=g(r)+O\left(\frac{r}{RL}\exp[-c(R/L)^{2/3}]\right).
```

Zatem gdy $`X\exp[-(R/L)^{1/2}]\le H\le X`$, przez odjęcie wartości na końcach i §1

```math
 \sum_{r=X}^{X+H-1}\big[2-(m(r+1)-m(r))\big]
  \sim\frac{C H}{RL}.
```

Istotnie błędy na końcach są $`o(H/(RL))`$, a pochodna $`g'`$ ma na całym przedziale to samo przybliżenie względne. Ponieważ $`m`$ jest niemalejące z definicji, każdy dodatni składnik wynosi co najwyżej 2. Stąd co najmniej $`(C/2-o(1))H/(RL)`$ razy przyrost wynosi 0 lub 1. Nie zakładamy, że każdy przyrost jest najwyżej 2. Krótsze przedziały z §1 dotyczyły części ułamkowych modelu i samej całkowitości wyniku.

## Etap 86. Ostrość

### 8. Dowolna stała wielokrotność skali

*Strona 9 w PDF*

Możemy usunąć ograniczenie małości $`c_0`$ w twierdzeniu o istnieniu odchylenia rzędu $`1/q`$ z §7, z inną stałą w dolnej granicy. Bierzemy te same $`x_j,X`$ oraz

```math
 \omega=(-jg''(X))^{-1/2}\sim\sqrt{XR}.
```

Wtedy dla $`1\le H\le X`$ na tej sekwencji

```math
 D(X,H)\gg j^{-1}\min(1,\omega/H).
```

Przez całkowanie przez części miary empirycznej pomniejszonej o jednostajną mamy $`|S_j|\le 2\pi j H D(X,H)`$. Wystarczy więc oszacować jedną sumę.

Dla $`0\le h\le U\omega`$ przy dowolnym stałym $`U`$ z §1 mamy jednostajnie

```math
 j(g(X+h)-g(X))=h-h^2/(2\omega^2)+o(1).
```

Istotnie $`jg'(X)=1+O(\omega^{-2})`$, a $`g''(X+h)/g''(X)\to1`$. Na podciągu $`H/\omega\to t\in(0,\infty)`$ sumy Riemanna dają

```math
 e^{-2\pi\mathrm{i} jg(X)}S_j/\omega\ \longrightarrow\
             \int_0^t e^{-\pi\mathrm{i} s^2}\,ds .
```

Przy $`H/\omega\to0`$ po podzieleniu przez $`H`$ zamiast $`\omega`$ granica wynosi 1. Przy $`H/\omega\to\infty`$ działa całka do nieskończoności. Rzeczywiście od $`U\omega`$ do $`H`$ odległość $`jg'`$ od 1 wynosi co najmniej $`cU/\omega`$ i najwyżej $`O(1/R)`$ przez §1. Ogon sumy kosztuje $`O(\omega/U)`$ przez §5.

Dla dodatniego końca całka ma ściśle ujemną część urojoną. Po podstawieniu $`v=s^2`$ łączymy dodatnie i ujemne półokresy sinusa z malejącą wagą $`v^{-1/2}`$. Każda pełna para ma dodatnią całkę i żadna rozpoczęta para jej nie zmniejsza poniżej wartości sprzed pary. Zbieżność w nieskończoności wynika z całkowania przez części. Argument podciągowy kończy dowód.

## Etap 86. Kryterium dla kolejnych badań

### 9. Co wystarczyłoby do rozpoznania przyrostów

*Strona 10 w PDF*

Przyjmijmy $`H/q\to\infty,\ H\le X`$ i pewne $`p>0`$. Jeżeli dla ciągu całkowitego $`a_r`$ zachodzi

```math
 \frac1H\sum_{r=X}^{X+H-1}|a_r-g(r)|^p
      \longrightarrow \frac1{2^p(p+1)},
```

to $`a_r=\lfloor g(r)+1/2\rfloor`$ poza $`o(H)`$ punktów. Przez §3 nadwyżka nad najlepszym zaokrągleniem ma średnią dążącą do zera. Poza odległością $`\delta`$ od połówek każda pomyłka kosztuje przynajmniej $`(1/2+\delta)^p-(1/2-\delta)^p>0`$. Pozostałe punkty mają udział $`2\delta+o(1)`$. Przechodzimy z $`\delta`$ do zera.

Dla ustalonego $`s\ge0,\ k=\lfloor sq\rfloor`$ otrzymujemy na parach z $`r,r+k`$ wewnątrz przedziału

```math
 \begin{aligned}
 \Pr(a_{r+k}-a_r=\lfloor s\rfloor)&\to1-\{s\},\\
 \Pr(a_{r+k}-a_r=\lfloor s\rfloor+1)&\to\{s\}.
 \end{aligned}
```

Prawdopodobieństwa oznaczają udziały w zbiorze par. Przez §1 mamy jednostajnie $`g(r+k)-g(r)=s+o(1)`$, a $`k=o(H)`$. O wyniku decyduje więc położenie $`\{g(r)+1/2\}`$ względem $`1-\{s\}`$, z wyjątkiem zbioru o udziale dążącym do zera przez §2. Dla całkowitego $`s`$ pomijamy małe otoczenia obu końców przedziału jednostkowego.

Dla deficytu $`a_r=2r-m(r)`$ nie wykazaliśmy przesłanki o średniej. Daje ona konkretny cel słabszy od dokładnego zaokrąglania w każdym punkcie. Nawet przy jej spełnieniu powyższy argument pozostawiałby możliwość rzadkich wyjątków.
