# Alfa CLXXVI · koszt bloku z momentów w położeniu logarytmicznym

17 grudnia 2026 · A · [Przeszkoda](ALFA_CLIX.md) · [Przejście na kontur](ALFA_CLXXVII.md)

**Lemat interpolacyjny.** Przyjmijmy dane XXXV, $T=\log r$, $R=r/T$, $x_j=\log(a_j/a_1)/T$, $p_{jd}=[Y^d]P_j$. Pierwszą wagę odkładamy. Powtarzamy każdy pozostały węzeł $d_0+1$ razy, gdzie $d_0$ jest wspólną granicą stopni. Dla dowolnego zwartego przedziału $J\subset(0,1)$ zakładamy na badanych rzędach
$$
 \sup_{s\in J}\sum_{x_j\in J}^{\rm powt.}
 \log\frac{2}{\max(T^{-2},|s-x_j|)}=o(R).\tag{176.1}
$$
Wystarcza liczność $o(R/\log T)$ na każdym takim przedziale. W (176.1) bardzo małe odstępy **nie** zwiększają kosztu. Na stałym $J$ liczność wynosi $o(R)$, a liczność w każdym przedziale długości $O(T^{-2})$ wewnątrz $J$ wynosi $o(R/\log T)$, jednostajnie.

## 1. Cięcia

Dzielimy $(0,1)$ na $\lceil T^2\rceil$ równych odcinków. Każde wewnętrzne cięcie przesuwamy w granicach jednej szóstej kroku w obie strony. Niech $s$ będzie pierwotnym położeniem. Minimalizujemy sumę $\sum^{\rm powt.}\log(2/|s'-x_j|)$ po węzłach $|s-x_j|\le\min(s,1-s)/3$, gdzie $s'$ jest nowym położeniem. Można wziąć dowolne cięcie z sumą najwyżej o 1 większą od średniej i różne od wszystkich węzłów. Średnia każdego wyrazu jest co najwyżej
$$
 \log(2/\max(T^{-2},|s-x_j|))+O(1)
$$
przez całkowanie $-\log |y|$ na przedziale po zmianie skali. Na każdym stałym zwartym $J$ i dla cięć w nim mamy więc
$$
 \sum_{x_j\in J}^{\rm powt.}\log(2/|s'-x_j|)=o(R).\tag{176.2}
$$
Istotnie używamy (176.1) na nieco większym zwartym przedziale pokrywającym wszystkie uwzględnione otoczenia. Węzły z $J$ poza otoczeniem kosztują po $O_J(1)$. Na potrzeby dalszego argumentu można również unikać odległości $2/r$ w zmiennej $x$ od każdego uwzględnionego węzła, gdy wykluczony zbiór ma mniej niż ćwierć długości przedziału wyboru. Wtedy bierzemy sumę najwyżej dwukrotnie większą od średniej plus 1. Zawsze stosujemy tę wersję, gdy to możliwe.

## 2. Pomiar

Każdy niepusty przedział daje blok $B$ ze środkiem $\xi_B$ i liczbą $n_B$ węzłów z powtórzeniami. Dla $x(a)=\log(a/a_1)/T$ definiujemy jak w (131.3)
$$
 \Lambda_B(H)=\sum_{j\in B}\sum_{d=0}^{d_0}p_{jd}(-1)^d
 \left.\partial_a^d H(x(a))\right|_{a=a_j},\qquad
 L_B=\max_{0\le l<n_B}|\Lambda_B((x-\xi_B)^l)|,\quad
 D_B=(-\log L_B)_+ .\tag{176.3}
$$
Zasada interpolacji Hermite'a daje $L_B>0$, bo zmiana zmiennej ma niezerową pochodną i przynajmniej jeden współczynnik jest niezerowy. Na zwartych przedziałach $L_B\le\exp(O(T))$ przez XXXV, ograniczony rząd pochodnych, $n_B\le e^{O(T)}$ i $|x_j-\xi_B|<1$. Równość $\Lambda_B(e^{-a_1e^{Tx}Y})=\sum_{j\in B}P_j(Y)e^{-a_jY}$ jest dokładna.

Dla funkcji holomorficznej na dysku $|x-\xi_B|\le 4/T^2$ z normą $M$ mamy
$$
 |\Lambda_B(H)|\le M\exp(-D_B+o(R)).\tag{176.4}
$$
Interpolujemy $H$ we wszystkich powtórzonych węzłach bloku. Współczynnik Newtona stopnia $l$ ma moduł $\le M(CT^2)^l C$ przez całkę z $H$ podzielonej przez iloczyn $l+1$ różnic na obwodzie. Suma modułów współczynników odpowiedniego iloczynu Newtona w potęgach $x-\xi_B$ jest co najwyżej $2^l$. Płacimy $O(n_B\log T)=o(R)$ w logarytmie. Stosujemy (176.3) do interpolantu, który ma dokładnie te same dane pochodnych. To dowodzi osłony bez dzielenia przez odległość dwóch bliskich węzłów.

## 3. Odzyskanie jednego momentu na całej karcie

Na stałej karcie wewnątrz $J$ wybieramy całe bloki. W jednym z nich, $B_*$, zadajemy holomorficzne dane $H_*$ o normie $\le e^{o(R)}$ na dysku z §2, w pozostałych dane zerowe. Istnieje jeden wielomian $P$ o tych danych Hermite'a i normie $\le e^{o(R)}$ na dowolnym ustalonym ograniczonym dysku.

Istotnie dla każdego początkowego fragmentu listy węzłów $y_1,\ldots,y_m$ współczynnik Newtona to
$$
 \frac1{2\pi i}\int_{\partial Q_*}
 \frac{H_*(z)\,dz}{\prod_{i=1}^m(z-y_i)} ,
$$
gdzie $Q_*$ ma boki pionowe na obu cięciach bloku i poziome na wysokościach $\pm T^{-2}$. Wynika to ze wzoru na różnice dzielone przez reszty, także dla zlewających się argumentów wewnątrz bloku. Bieguny spoza prostokąta odpowiadają zerowym danym. Na pionach odwrotność iloczynu kosztuje $e^{o(R)}$ przez (176.2), na poziomych przez (176.1) z $s=\Re z$. Długość obwodu jest ograniczona. Każdy iloczyn Newtona na ustalonym dysku kosztuje $\exp(O(m))$, a cała lista ma długość $o(R)$. To daje tezę. Cięcia, momenty oraz (176.1) dotyczą rzędu $r$ i pozostają stałe podczas zmiany pomocniczych parametrów.
