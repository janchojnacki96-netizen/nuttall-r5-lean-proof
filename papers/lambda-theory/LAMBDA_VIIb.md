# Lambda VIIb. Różnica wykładników pary i mosty Browna

26 grudnia 2026 · Λ.F9, H4, H6 · dowód analityczny do recenzji

**Twierdzenie.** Dla $D(n,r)$ w normalizacji [VI §1](LAMBDA_VI.md), dla wszystkich całkowitych $r\ge1$,

$$
\boxed{0\le n\le12\,363\,153\,437\,037\quad\Longrightarrow\quad D(n,r)>0.}
$$

Wykorzystujemy skończoną weryfikację zer, bez założenia RH. Dokładniej dowodzimy dodatniości $s_\lambda(z)$ dla każdej partycji długości co najwyżej tej granicy w alfabecie [VII §1](LAMBDA_VII.md). W szczególności bierzemy prostokąt $\lambda=(r^n)$ i stosujemy $4^{nr}\beta_0^{-r}D(n,r)=s_{(r^n)}(z)$. Dla $n=0$ korzystamy z trójkątności.

| Wysokość $H$, do której wykorzystujemy weryfikację | Gwarantowany zakres $n$ przy każdym $r$ |
|---:|---:|
| 3 000 000 000 000 | do 12 362 403 019 561 |
| 3 000 175 332 800 | do 12 363 153 437 037 |

Drugi wiersz wykorzystuje dokładną wysokość z [Platt–Trudgian, twierdzenie 1, s. 2](https://arxiv.org/pdf/2004.09765#page=2). Autorzy podają 12 363 153 437 138 zer. Nasze ograniczenie liczby kolumn jest o 101 mniejsze od tej liczby. Nie badamy optymalności różnicy.

**Pomysł.** W VII kontrolowaliśmy wykładnik pojedynczej litery. Faza pary zależy tylko od różnicy wykładników. Przy równoczesnej zmianie wag w przeciwnych kierunkach wyrazy liniowe w oszacowaniu logarytmu znikają. Pozwala to zbliżyć wysokość wyboru dodatnich liter do $H$ na odległość 20.

## 1. Nierówność dla dwóch liter

Niech $X=(x_1,\ldots,x_n)$ będzie zbiorem dodatnich liter, $Z$ dowolnym dodatkowym skończonym alfabetem dodatnim, $0<y<\min X$ i $\ell(\lambda)\le n$. Losujemy jednomian w $s_\lambda(X,Z,y,y)$ proporcjonalnie do wartości, z krotnością współczynnika. Obie ostatnie litery są rozróżniane, a ich wykładniki to $M_1,M_2$. Dla $v\ge0$ i $ye^v<\min X$ mamy

$$
\mathbb E e^{v(M_1-M_2)}
=\frac{s_\lambda(X,Z,ye^v,ye^{-v})}{s_\lambda(X,Z,y,y)}
\le \prod_{i=1}^n\frac{(1-q_i)^2}{(1-q_i e^v)(1-q_i e^{-v})},
\qquad q_i=y/x_i.
\tag{1}
$$

Przez rozgałęzienie względem $Z$ wystarczy dowód dla $Z=\varnothing$ i dowolnej $\mu\subseteq\lambda$. Każdy współczynnik $s_{\lambda/\mu}(Z)$ jest nieujemny. Przez ciągłość wystarczy rozpatrzyć $x_1>\ldots>x_n>ye^v$.

### Dowód przez wyznacznik

Dopisujemy zera do $\mu$ do długości $n+2$. Połóżmy

$$
\alpha_i=\mu_i+n+2-i,\quad
b(v)=(\log x_1,\ldots,\log x_n,\log y+v,\log y-v).
$$

Dla $v>0$ oba wektory są ściśle malejące. Ostatnie dwie wartości $\alpha$ to $1,0$. W macierzy $A(v)=[\exp(\alpha_i b_j(v))]$ oznaczmy przez $A_X$ blok główny pierwszych $n$ indeksów i przez $A_Y(v)$ blok główny ostatnich dwóch. Zdefiniujmy

$$
P(v)=\frac{\det A(v)}{\det A_X\det A_Y(v)}.
$$

Z ilorazu alternant Weyla $\det A(v)$ jest iloczynem $s_\mu(X,ye^v,ye^{-v})$ i wyznacznika Vandermonde’a w literach. Ponieważ $\det A_Y(v)=ye^v-ye^{-v}$, dostajemy

$$
P(v)=C\, s_\mu(X,ye^v,ye^{-v})
\prod_{i=1}^n (x_i-ye^v)(x_i-ye^{-v}),
\tag{2}
$$

gdzie $C>0$ nie zależy od $v$. W istocie $\det A_X=(\prod_i x_i^2)s_\mu(X)\prod_{i<j}(x_i-x_j)$. Wystarczy wykazać, że $P(v)$ nie rośnie. Wtedy (2) przy $v$ i w granicy $v\downarrow0$ daje (1). Nie warunkujemy mostów na rozłączność w punkcie zbieżności końców.

### Znaczenie ilorazu i kierunek monotoniczności

Bierzemy niezależne standardowe mosty Browna czasu 1 z $\alpha_i$ do $b_i(v)$, wyprowadzone z ruchu o wariancji $t$ w czasie $t$. Jądro przejścia ruchu Browna to

$$
p_t(x,z)=(2\pi t)^{-1/2}\exp(-(x-z)^2/(2t)).
$$

Wzór Karlina–McGregora daje dla mostów o ściśle uporządkowanych końcach prawdopodobieństwo braku zderzeń równe $\det[p_1(\alpha_i,b_j)]/\prod_i p_1(\alpha_i,b_i)$. Można to też otrzymać przez odbicie po pierwszym zderzeniu. W sumie gęstości po permutacjach końców ze znakami ścieżki ze zderzeniem znoszą się przez zamianę dwóch zderzających się trajektorii po pierwszym spotkaniu. Pozostaje tylko permutacja identycznościowa bez zderzeń. Dzielenie przez gęstość dla niezależnych końców daje wzór dla mostów. Rozszerzenie z prawie wszystkich do wszystkich ściśle uporządkowanych końców wynika z ciągłości. Mosty z różnymi końcami można sprzęgać przez dodanie odpowiedniej funkcji liniowej, a minimum różnicy dwóch mostów ma zerowe prawdopodobieństwo wartości dokładnie 0 przez zasadę odbicia.

Przy $t=1$ czynniki gaussowskie z kwadratami $\alpha_i$ i $b_j$ wychodzą odpowiednio z wierszy i kolumn. Stosując wzór do całej grupy, górnej grupy $n$ mostów i dolnej pary, otrzymujemy dokładnie $P(v)$ jako prawdopodobieństwo, że grupy się nie spotkają, **pod warunkiem** braku zderzeń w każdej grupie z osobna. Warunki wewnętrzne zachowują niezależność grup. Prawo górnej grupy nie zależy od $v$.

Dla dolnej pary trajektorii $B_1,B_2$ ich środek $C_t=(B_1(t)+B_2(t))/2$ jest niezależny od odstępu $D_t=B_1(t)-B_2(t)$ przez gaussowskość i zerową kowariancję procesów. Środek biegnie od $1/2$ do $\log y$ niezależnie od $v$. Warunek wewnętrzny dotyczy tylko $D_t$, który jest mostem ruchu o wariancji $2t$ od 1 do $2v$, uwarunkowanym pozostaniem w $(0,\infty)$. Aby grupy się nie spotkały, **większy** element dolnej pary $C_t+D_t/2$ musi pozostawać **poniżej** najniższego mostu górnej grupy. Prawdopodobieństwo tego zdarzenia maleje w sensie słabym wraz ze wzrostem odstępu w porządku punktowym.

### Porównanie odstępów

Dla ruchu o wariancji $2t$ zatrzymywanego przy trafieniu w 0 i usuwanego z półosi, gęstość przejścia na $x,z>0$ wynosi z odbicia

$$
k_t(x,z)=\frac{e^{-(x-z)^2/(4t)}-e^{-(x+z)^2/(4t)}}{\sqrt{4\pi t}} .
$$

Jest dodatnia, a przy $w=xz/(2t)>0$

$$
\partial_x\partial_z\log k_t(x,z)
=\frac{\coth w-w/\sinh^2w}{2t}>0,
$$

bo $\sinh w\cosh w>w$. Dla $0<s<t\le1$ przejście mostu **wstecz** z $D_t=z$ do $D_s=x$ ma gęstość

$$
\frac{k_s(1,x)\,k_{t-s}(x,z)}{k_t(1,z)}.
$$

Wynika to z własności Markowa i rozkładu gęstości pod warunkiem przeżycia. Dla $z'>z$ iloraz gęstości przy $z'$ i $z$ jest rosnący w $x$ przez powyższą pochodną mieszaną. Zatem rozkład przy $z'$ jest stochastycznie większy, ponieważ różnica gęstości zmienia znak co najwyżej raz, z minusa na plus, i ma całkę zero. Na każdej skończonej siatce zaczynamy od uporządkowanych końców $2v'\ge2v>0$ i porównujemy wstecz kolejne kwantyle przy tych samych zmiennych jednostajnych. W ten sposób uzyskujemy uporządkowane odstępy na całej siatce.

Używamy wspólnego środka i wspólnej górnej grupy. Dla każdego dodatniego marginesu $1/m$ prawdopodobieństwo zachowania co najmniej tego marginesu między grupami na siatce nie rośnie z $v$. Przechodzimy po zagnieżdżonych siatkach dyadycznych do wszystkich chwil przez ciągłość trajektorii. Następnie bierzemy sumę rosnącą zdarzeń po $m\to\infty$. Na zwartym odcinku brak spotkania jest równoważny dodatniemu minimalnemu odstępowi. Dowodzi to monotoniczności $P(v)$ i kończy dowód (1).

## 2. Zastosowanie do zer

Wybieramy $H$ z tabeli, $U=H-20$. Z [Hasanalizade–Shen–Wong, wniosek 1.2](https://arxiv.org/pdf/2107.06506) (z [korektą stałej do 9.4925, Bellotti–Wong, s. 2, przypis 1](https://arxiv.org/pdf/2412.15470#page=2)) i oznaczeń VII §3 mamy

$$
|N(t)-G(t)|<14\quad (3\le t\le2H+1),\qquad
G(t)=\frac{t}{2\pi}\log\frac{t}{2\pi e}.
$$

Zachodzi $G'(H)<4.28$ i $G'(2H+1)<4.4$. W obu wierszach tabeli $G(U)-14$ przekracza podaną granicę liczby kolumn pomniejszoną o 1. Całkowitość $N(U)$ pozwala wybrać $n$ liter $x_i=\gamma_i^{-2}$ z $\gamma_i\le U$. Stałe sprawdza [skrypt wymierny](check_lambda_VIIb.py).

Jak w VII §2 ustalamy kształty wszystkich pozostałych par i badamy jedną parę $y e^{\pm i\theta}$, gdzie $T=|\rho-1/2|>H$, $y=T^{-2}$ i $\theta\le1.0001/T$. Przed uwzględnieniem modułu jej ilorazu sinusowego mamy mieszaninę rozkładów, do których stosuje się (1). Oznaczmy

$$
\Delta=T-U\ge20,\qquad v=\frac{\Delta}{2T},\qquad
q_i=\frac{\gamma_i^2}{T^2},\qquad w_i=\frac{q_i}{(1-q_i)^2}.
$$

Wtedy $0<v<1/2$ oraz $q_i\le(1-2v)^2$, zatem $q_ie^v<1$. Zachodzi

$$
w_i\le\frac{T^2}{4(T-\gamma_i)^2},\qquad
\sum_i w_i\le\frac{T^2}{4}\left(\frac{4.28}{\Delta}+\frac{40}{\Delta^2}\right).
\tag{3}
$$

Pierwsza nierówność wynika z $\gamma_i/(T+\gamma_i)\le1/2$. Aby uzyskać drugą, sumujemy po wszystkich zerach do $U$, całkując $(T-t)^{-2}$ względem $dN(t)$. Na $(3,U]$ wkład $G'$ jest co najwyżej $4.28/\Delta$, a błąd przez części wynosi co najwyżej $28/\Delta^2$ tak jak w VII (5). Do 3 wystarcza $N(3)<12$.

Prawa strona (1) jest dokładnie $\prod_i(1-c_v w_i)^{-1}$ dla $c_v=2(\cosh v-1)\le1.03v^2$. Ostatnia nierówność wynika z szeregu cosinusa hiperbolicznego dla $v\le1/2$. Stąd $c_v w_i\le1.03/16$ i z (3)

$$
\log\mathbb E e^{v(M_1-M_2)}
\le\frac{1.03}{16(1-1.03/16)}(4.28\Delta+40)
<0.433\Delta.
\tag{4}
$$

Przy kształcie $(b+d,b)$ różnica $M_1-M_2$ jest jednostajna na $-d,-d+2,\ldots,d$. Co najmniej $1/20$ prawdopodobieństwa przypada na wartości $\ge0.9d$, gdyż $\lfloor d/20\rfloor+1\ge(d+1)/20$. Dla $L=3.13T$ dostajemy więc w tym samym prawie warunkowym

$$
\Pr(d\ge L)\le20\exp(0.433\Delta-0.9vL)
\le20e^{-0.97\Delta}=:\epsilon_j.
\tag{5}
$$

To oszacowanie jest jednostajne w kształtach pozostałych par. Dla $d<L$ iloraz $C_j(d)$ z VII §2 jest większy niż $1/400$, ponieważ $(d+1)\theta<3.131$ i $\sin(3.131)/3.131>1/400$.

## 3. Sumowanie i zakończenie

Dla $T\in[H+k,H+k+1)$, $0\le k<H$ całkowitego, wysokość $\gamma$ należy do $(H+k-1,H+k+1]$ z $0\le T-\gamma<1$. Liczba par jest co najwyżej $2\cdot4.4+28<40$ z oszacowania na $N$. Dlatego suma $\epsilon_j$ w $[H,2H)$ jest co najwyżej $20\cdot40\cdot10^{-8}\cdot2$, gdyż $e^{-0.97\cdot20}<10^{-8}$ i $e^{-0.97}<1/2$.

Dla $T\ge2H$ grupujemy pary w przedziałach $[(k+1)H,(k+2)H)$, $k\ge1$. Liczba par nie przekracza $((k+2)H)^2$ przez to samo jawne oszacowanie $N(t)\le t^2$ dla dużych $t$. Tu $\Delta\ge kH$. Ponieważ $(k+2)^2\le 3\cdot4^k$ i $e^{-0.97H}<10^{-40}$, otrzymujemy

$$
\sum_{T\ge 2H}\epsilon_j\le20\cdot 3H^2\frac{4}{10^{40}-4}<20\cdot10^{-10}.
$$

Zatem $\sum_j\epsilon_j<1/50000$. W prawie po uwzględnieniu modułów wszystkich ilorazów sinusowych z VII §2 całkowite prawdopodobieństwo wystąpienia choć jednego ujemnego czynnika nie przekracza $400\sum_j\epsilon_j/(1-\sum_j\epsilon_j)$. Według VII (4) pozostaje co najmniej połowa sumy bezwzględnych wag, a więc co najmniej $s_\lambda(X)/2>0$. Granicę bierzemy po skończonych alfabetach zawierających $X$ i pełne pary sprzężone. To kończy dowód.

## Zakres i kontrola

Użyte oszacowanie (1) wymaga $ye^v<\min X$. Nie wykluczyliśmy pierwszej hipotetycznej nierzeczywistej pary. Zwiększenie liczby kolumn do nieskończoności wymaga dodatkowego argumentu. Nie zakładamy, że między otrzymaną granicą a liczbą zweryfikowanych zer musi występować jakiekolwiek ujemne $D$.

Wzór Karlina–McGregora dla ruchu Browna w komorze uporządkowanych współrzędnych omawiają [D. J. Grabiner (1999)](https://doi.org/10.1016/S0246-0203(99)80010-7) i [R. McCorvie, wzór (8)](https://mccorvie.org/files/karlinmcgregor.pdf#page=4). Dla rachunku funkcji Schura korzystamy z zależności wskazanych w VII.

Pliki [check_lambda_VIIb.py](check_lambda_VIIb.py) i [check_lambda_VII.py](check_lambda_VII.py) należy umieścić obok siebie. Polecenie `python check_lambda_VIIb.py` odtwarza ograniczenia liczbowe obu wierszy tabeli przy użyciu ułamków, szeregu logarytmu i wzoru Machina. Ponadto sprawdza (1) na 747 małych przykładach, w tym z powtórzonymi literami. Przykłady są kontrolą algebraiczną. Nie zastępują dowodu monotoniczności.
