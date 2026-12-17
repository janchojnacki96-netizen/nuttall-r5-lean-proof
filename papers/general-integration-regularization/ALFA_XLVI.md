# Alfa XLVI · usunięcie wyjątkowego odstępu wag w statystykach

17 grudnia 2026 · [Punkt 7](STATUS.md) · [Źródło wyjątku](ALFA_XXV.md) · [Częstości](ALFA_XLIII.md) · [Rachunek wymierny](check_alfa_xliv_xlvi.py)

**Twierdzenie XLVI.1 · projekt dowodu.** W [XLIII](ALFA_XLIII.md) można dopuścić każdy ustalony $B=\log(a_2/a_1)>0$ przy pozostałych założeniach XXV §1. W szczególności (43.1), (43.2) i rozkład wspólny z §4 obowiązują także dla

$$
P=\pi/2,\qquad L_2=\log 2,\qquad c=\frac{P-2L_2}{P-1},\qquad B=2(L_2-c).
\tag{46.1}
$$

To wniosek warunkowy względem tych samych argumentów o znaku H2, a dla błędu na szerokim oknie również H3. Poniższe uzupełnienie dotyczy rozbieżności faz w H1. Obejmuje wszystkie ustalone $k>1$ dopuszczone przez XXV. Nie jest jednostajne przy zmieniających się z rzędem wagach.

## 1. Który współczynnik wystarczy

Pracujemy w $\theta=0$ i notacji [XVIII §1](ALFA_XVIII.md) oraz [XXV §2](ALFA_XXV.md). Niech $e=1/(kL)$, $d=k-1$, $c_*=1+Pd$. Najpierw rozwiązujemy $U=0$ dla $\delta=\delta(e)$. Oznaczamy

$$
Z(e)=\delta(e)+c_* V_*(e)/(2B)=p_3(d)e^3+p_4(d)e^4+O(e^5).
\tag{46.2}
$$

Wyrazy rzędów 1 i 2 znikają przez (25.5) i (46.1). Pokażemy $p_4(d)<0$ dla $d>0$. Nie trzeba wyznaczać miejsc zerowych $p_3$.

Rzeczywisty próg $X=2q_0$ rozwiązuje $\mathcal H=0$. Różnica w $\delta$ względem $U=0$ jest płaska w $e$ z każdą ustaloną liczbą pochodnych. Rzeczywiście $q=a_1\exp(1/(ke))/e$, a po podzieleniu $\mathcal H$ przez $qe$ wszystkie dodatkowe wyrazy są wykładniczo małe z potęgami $1/e$ i $\log e$. Zachodzi $\partial_\delta(U/e)\to2B$. Również $\Im\log\mathcal Z/q$ jest płaskie, przez analityczną amplitudę po usunięciu potęg jak w XVIII i XXV.

Dla $x=X-2r$, $s=\Theta_0/(2\pi)$ dostajemy zatem, z dokładnością do płaskiej reszty,

$$
(x,s)/q_0=(-2\delta,V_* /(2\pi)),\qquad
(x-2\pi c_*s/B)/q_0=-2Z(e).
$$

Pierwszy wektor współczynników to $v_1=(-2c_*,-B/\pi)$. Jeśli $j=3$ przy $p_3\ne0$, a $j=4$ w przeciwnym razie, pierwszy wektor niezależny od $v_1$ pojawia się w rzędzie $j$. Przy przejściu do pochodnej po $r$ każdy współczynnik zmienia się o kombinację wcześniejszych, bo stosujemy wzór XVIII z $D_e=-ke^2/(1+ke)$ i mianownikiem $1+\delta+D_e\delta'=1+O(e)$. To zachowuje pierwszy niezależny wyraz.

## 2. Rachunek na końcu łuku

Poniżej podajemy przepis na $p_4$ pozwalający odtworzyć znaki bez dopasowania wielomianu do próbek. Wszystkie szeregi w tym rachunku są lokalnie analityczne po ustaleniu obwodu z XVIII. Przez $[e^j]$ oznaczamy współczynnik. Przy $x=\log w-v$ zdefiniujmy

$$
z=x-\frac d k\log(1+ke z),\quad
g(x)=H'(z)=(1+ke z)^{-d/k},\qquad
t(x)=H(z)=\frac{(1+ke z)^{1/k}-1}{e}.
$$

Wystarczą cztery iteracje dla $z$ od $x$, z zachowaniem wyrazów do $e^4$. Piszemy $g_j=[e^j]g$, $t_j=[e^j]t$. Indeksy przy $a,b,R$ również oznaczają współczynniki, **wyłącznie w §§2–4**. W szczególności lokalne $a_1,a_2$ poniżej różnią się od parametrów zaniku z (46.1).

$$
A=a+ib,\quad a=\sum_{j=1}^4 a_j e^j+O(e^5),\quad
R=2+R_2 e^2+R_3 e^3+O(e^4),\quad b=\sqrt{R^2-a^2}.
$$

Z (25.5) mamy $a_1=-2Pd$, $a_2=2P k d c$. Równania $J_0,J_1$ przyjmują dokładną postać

$$
2/R=1+e\langle t(\log w)\rangle,\qquad
2\delta=-a-e\langle w t(\log w)\rangle .
\tag{46.3}
$$

W pierwszym potrzebujemy prawej strony do trzeciej potęgi, w drugim do czwartej.

**Średnie.** Niech $M_j(Q)=\langle w^j Q(\log w)\rangle_{0,2}$. Używamy

$$
M_j(x^n)=\left(\frac{d}{du}\right)^n
\left.\left(\frac{\Gamma(1+u)\cos(Pu)}{\Gamma(1+u/2)^2}\right)\right|_{u=j}.
\tag{46.4}
$$

Przy $u=-1$ bierzemy wartość po usunięciu osobliwości. Formuła wynika dla $\Re u>0$ przez ściągnięcie do odcinka przy $a\downarrow0$, całkę beta z $|\cos t|^u$ i wzór podwojenia. Dalej stosujemy przedłużenie ze stałego obwodu. Zmiana $a$ przy ustalonym $b$ różniczkuje funkcję pod średnią po $w$, a przy $a=0$ zmiana $b$ skaluje $w$ przez $b/2$. W szczególności $M_{-1}(1)=1/2$, $M_{-1}(x)=L_2$, $M_0(x^2)=-2P^2/3$, $M_0(x^3)=-3\zeta(3)/2$. Dla $j=1$ można rozwinąć (46.4) przy zerze i użyć ilorazu funkcji gamma przy $1+u$ lub bezpośrednio różniczkować. W skrypcie użyto $h=2L_2-1$ oraz

$$
\begin{aligned}
M_1(1)&=0,\quad M_1(x)=-2,\quad M_1(x^2)=-4h,\\
M_1(x^3)&=-6(h^2+1-P^2/3)+2P^2,\\
M_1(x^4)&=-8(h^3+3h(1-P^2/3)+3\zeta(3)/2-2)+8P^2h.
\end{aligned}
$$

Połóżmy $l_2=(a_2+R_2)/2-a_1^2/8$, $Q=t_1+t_1'$ z pochodną po $x$. Z (46.3) i dokładnych średnich logarytmu w XVIII mamy

$$
\begin{aligned}
R_2&=-2(a_1/2+M_0(t_1)),\\
R_3&=-2(l_2+a_1 M_{-1}(t_1')+M_0(t_2)),\\
b_2&=R_2-a_1^2/4,\qquad b_3=R_3-a_1a_2/2,\\
T_3&=[e^3]\langle w t(\log w)\rangle\\
&=a_3-R_3+a_1 l_2+a_2 a_1/2+a_2 M_0(Q)
 +(a_1^2/2)M_{-1}(Q')\\
&\quad +(b_2/2)M_1(Q)+a_1 M_0(t_2+t_2')+M_1(t_3).
\end{aligned}
\tag{46.5}
$$

W ostatnim wzorze pierwsze cztery składniki pochodzą z $a\log((a+R)/2)+a-R$. Samo $a_3$ wyznaczymy z siodła.

## 3. Zmiana siodła

Kreska nad wyrażeniem oznacza średnią po $0\le v\le B$ przy $x=\log A-v$. Piszmy $F=\overline{g}$ i $W=\overline{g+\partial_x g}$. Mamy dokładnie $C(A)=Be A F$, $C'(A)=Be W$. Współczynniki liczymy z

$$
\log A=L_2+iP-i a_1 e/2+(R_2/2-i a_2/2)e^2
+\left(R_3/2-i(a_3/2-a_1 R_2/4+a_1^3/48)\right)e^3+O(e^4).
$$

Średnia potęgi $(L_2+iP-v)^n$ to suma po parzystych $l\le n$ składników $\binom nl(c+iP)^{n-l}(B/2)^l/(l+1)$.

Niech $D=D(0)$ z XVIII §1. Dla $u=-i a_1/2$, $A_2=a_2+i b_2$ mamy

$$
D=1+(1+i(1+a_1/2))e+
\left(u^2-\frac{A_2}{2i}-\frac{R_2}2+\frac{b_2}4+
2i\left(\frac{i a_1}4-d\left(\frac{1-i}2+L_2\right)\right)\right)e^2+O(e^3).
\tag{46.6}
$$

Aby sprawdzić znak, w $-J(A)$ z XVIII część wymierna to $2/(RA)$. Dla $e\log w$ odejmujemy wartość w $A$ przed dzieleniem przez $w-A$. Średnia stałej podzielonej przez $w-A$ znika na obwodzie obejmującym $A$. Średnia ilorazu różnicowego logarytmu w punkcie bazowym wynosi

$$
\int_0^\infty\frac{dt}{(t+2i)\sqrt{t^2+4}}=\frac{1-i}2 .
$$

Pochodna przy wspólnym przesunięciu $w,A$ w prawo to $-\langle 1/(wA)\rangle=i/4$. Dla $\log^2 w/2$ pojawia się ta sama całka z dodatkowym $\log t$ w liczniku i wynosi $L_2$. Wzory na ilorazy wynikają przez całkowanie $1/((t+w)(t+A))$ bez logarytmu oraz z $\log t$, np. przez ułamki proste i różniczkowanie całki beta. Wartości obu całek po uśrednieniu dostajemy z $t=2\sinh y$, a dalej $s=\tanh y$. Wstawiając $t_1=-d(x+x^2/2)$ i mnożąc przez $i\sqrt{2b}$ otrzymujemy (46.6).

Zapiszmy $\mathcal S=(U+iV_*)/(Be)$. W karcie $\xi$ z XVIII mamy

$$
\mathcal S=-AF-\frac{i B^2 e^2}3\frac{W^3}{D^2}
-\frac{3i B^4 e^4}{20}+O(e^5).
\tag{46.7}
$$

Istotnie $\xi_*=C'(A)/D+O(e^3)$. W $-i C'(A)\xi^2+2iD\xi^3/3$ podstawienie samego pierwszego przybliżenia zmienia wynik o $O(e^7)$ przez stacjonarność. Kolejny składnik to $2iD'(0)\xi^5/5$, gdzie w zerowych parametrach z $J(w)=-1/w$ dostajemy $D(t)=\sqrt{4+t}/(2+t)$, więc $D'(0)=-3/8$. Ponieważ $C''=O(e^2)$, koszt członu z $\xi^4 C''$ wynosi $O(e^6)$ przed dzieleniem. W szczególności w rzędzie drugim ilorazu $W^3/D^2$ występuje $3W_2-2D_2+3(W_1-D_1)^2$.

## 4. Znak czwartego współczynnika

Wyznaczamy kolejno $a_3,a_4$ z $\Re[e^j]\mathcal S=0$ dla $j=3,4$. Każde z tych równań ma współczynnik $-1$ przy nowej niewiadomej. Nie potrzeba $b_4$, bo występuje tylko z czynnikiem urojonym. Z (46.2) i (46.3)

$$
p_4(d)=\tfrac12\left(-a_4-T_3+c_*\,\Im[e^3]\mathcal S\right).
\tag{46.8}
$$

Poniżej są wymierne osłony. W każdym wierszu $10^6[d^j]p_4$ różni się od podanej liczby o mniej niż 1.

| $j$ | Środek osłony |
|---|---:|
| 0 | −182446 |
| 1 | −508574 |
| 2 | −361292 |
| 3 | −237322 |
| 4 | −284415 |

**Odtworzenie.** [Skrypt](check_alfa_xliv_xlvi.py) wykonuje wielomianowe operacje (46.3)–(46.8) nad liczbami wymiernymi z symbolami $P,L_2,c,B,\zeta(3)$ i sprawdza stopień 4. W funkcji `exact_signs` bierzemy po 20 wyrazów arctan we wzorze Machina dla $P$ z błędem następnego wyrazu, 20 wyrazów $2\operatorname{artanh}(1/3)$ z geometryczną osłoną reszty i 10 000 składników $\zeta(3)$ zaokrąglonych w dół do $10^{-17}$. Po uwzględnieniu zaokrągleń reszta szeregu leży między $1/(2\cdot10001^2)$ i $1/(2\cdot10000^2)$. Obliczamy przedziały z (46.1), następnie wszystkie pięć wejść rozszerzamy do siatki $10^{-11}$. Dla każdego jednomianu dodatnie zmienne podstawiamy na obu końcach, uwzględniając znak współczynnika. Suma przedziałów daje tabelę. Osobna kontrola numeryczna liczy całkę po zdeformowanym odcinku i siodło z pełnych równań, bez wykorzystania (46.6)–(46.7) do wyznaczania wartości fazy.

Każdy współczynnik jest ściśle ujemny. Stąd $p_4(d)<0$ nawet dla wszystkich rzeczywistych $d\ge0$. W zastosowaniu pozostajemy przy $k>1$.

## 5. Rozbieżność na prostokątach

W [XLIII §1](ALFA_XLIII.md) zastępujemy krok z drugą pochodną następującym argumentem. Dla $b\in\mathbb Z^2$ z $1\le H=\|b\|_\infty\le\log^D N$ niech $f(e)=b\cdot(x',s')$. Z §1, dla ustalonych danych, albo $|f'|\gtrsim H$, albo $|f^{(j)}|\gtrsim H$ na całym bloku, z $j\le4$. Wynika to ze stałej dolnej granicy maksimum dwóch iloczynów skalarnych dla jednostkowego kierunku $b/H$ w zerze i ciągłości pochodnych. Oznaczmy wybrany rząd przez $m\in\{1,3,4\}$.

Przy $\sigma=N^{-1/2}$ każdy zbiór $|f-l|<\sigma$ ma w zmiennej $e$ długość $O((\sigma/H)^{1/m})$. Istotnie w zbiorze długości $a>0$ można wybrać $m+1$ punktów odległych parami o co najmniej $a/(3m)$ przez kolejne usuwanie przedziałów. Iloraz różnicowy rzędu $m$ jest wówczas $O_m(\sigma/a^m)$, a przez twierdzenie o wartości średniej ma moduł $\gtrsim H$. Jest najwyżej $m$ gałęzi monotoniczności przez twierdzenie Rolle'a. Sumując po $O(H)$ liczbach całkowitych $l$ i używając $|de/dr|\asymp1/(N\log^2 N)$ tracimy najwyżej

$$
O(N\log^2 N\, H^{3/4}\sigma^{1/4}+H)
$$

indeksów. Na reszcie sumowanie przez części z XLIII kosztuje w sumie $O(H/\sigma)$. Po normalizacji otrzymujemy $O_D(N^{-1/8}\log^{C_D}N)$, co wystarcza do każdej ustalonej potęgi odwrotnej logarytmu w rozbieżności. Wygładzanie Fejéra, oszacowania obszarów brzegowych i dalsze kroki XLIII pozostają bez zmian. W szczególności rząd błędu $O(e_N^2)$ w (43.1)–(43.2) zostaje zachowany.

**Granica wniosku.** Wyjątek z końca XXV dotyczył tylko dowodu niezależności przez dwie pierwsze potęgi. Ich wyznacznik nadal jest zerowy przy (46.1). Potrzebną rozbieżność uzyskujemy przez wyższe pochodne. Otwarte pozostają efektywne stałe, niezależna weryfikacja analityczna oraz odpowiednik dla wag zmieniających się z rzędem.
