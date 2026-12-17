# Alfa XLVIII · sześć ujemnych wyznaczników dla jednej wagi przy k = 2

17 grudnia 2026 · [Punkty 1 i 8](STATUS.md) · [Weryfikator](verify_alfa_xlviii.py) · [Poprzedni świadek](ALFA_XXVII.md)

**Wynik skończony.** Dla $f(t)=\exp(-\exp(t^2))$ mamy następujące ścisłe znaki i dolne granice.

| Rozmiar $p$ | Poziom $m$ | $T_{p,m}(0)$ | $m_f(p)$ co najmniej |
|---:|---:|:---:|---:|
| 49 | 41 | $<0$ | 42 |
| 100 | 88 | $<0$ | 89 |
| 150 | 134 | $<0$ | 135 |
| 199 | 179 | $<0$ | 180 |
| 224 | 203 | $<0$ | 204 |
| 233 | 210 | $<0$ | 211 |

Granice przechodzą na każdy większy rząd. W szczególności $m_f(50)\ge42$, $m_f(200)\ge180$. W rzędzie 100 poprzednia niezależna konstrukcja w [XXVII §5](ALFA_XXVII.md) dawała 35. Tabela nie rozstrzyga wystarczalności następnego poziomu. Nie wykorzystujemy (45.1) w skończonych rzędach.

## 1. Co trzeba sprawdzić

Niech $Ih(t)=\int_t^\infty h(u)\,du$, $D=64$ i

$$
a_l=D^l I^l f(0)\quad(l\ge0),\qquad a_{-j}=D^{-j}(-1)^j f^{(j)}(0)\quad(j>0).
$$

W macierzy $H=[a_{m-i-j}]_{0\le i,j<p}$ wyłączamy $D^m$ z każdego wiersza oraz $(-1/D)^i,(-1/D)^j$ z wierszy i kolumn. Otrzymujemy

$$
\operatorname{sgn}T_{p,m}(0)=(-1)^{p(p-1)/2}\operatorname{sgn}\det H .
$$

Dla $i+j>m$ użyliśmy $(I^m f)^{(i+j)}=(-1)^m f^{(i+j-m)}$. Zlanie obu list węzłów i dziedziczenie znaku po całkowaniu z [XXI §1](ALFA_XXI.md) dają z ujemnego wyniku $m_f(p)\ge m+1$. Potrzebny jest tylko jeden punkt i jeden rozmiar.

## 2. Przedziały dla wszystkich wpisów

Końce przedziałów są liczbami całkowitymi w jednostkach $1/S$, $S=2^{1632}$. Każde dzielenie skierowane jest na zewnątrz. Do $\exp x$ dla $0\le x\le2048$ stosujemy szereg dla $x/2048$ do stopnia 300, dodając do górnej granicy jeszcze raz ostatni wyraz. Jest to osłona ogona przez iloraz co najwyżej $1/301$. Następnie 11 razy podnosimy do kwadratu. Dla $\exp(-\exp x)$ obliczamy obie eksponenty przed odwróceniem.

**Pochodne.** Z funkcji tworzącej $\exp(-(e^u-1))$ mamy $b_0=1$, $b_n=-\sum_{j<n}\binom{n-1}{j}b_j$. Po wstawieniu $u=t^2$ wszystkie pochodne nieparzyste znikają i

$$
a_{-2n}=\frac{(2n)!\,b_n}{D^{2n} n!\exp(1)} .
$$

Zera parzystych współczynników również zostają dokładne.

**Całki.** Dla $p'=0,\ldots,209$ obliczamy $\int_0^\infty(t/3)^{p'} f(t)\,dt$ i mnożymy przez $D(3D)^{p'}/p'!$. Odcinek $[0,11/4]$ rozbijamy przez $t=(i+u)/32$, $i=1,3,\ldots,87$, $-1\le u\le1$. Dla $A=\exp(t^2)$, $B=\exp(-A)$ współczynniki potęg $u$ spełniają

$$
512 j A_j=i A_{j-1}+A_{j-2},\qquad
j B_j=-\sum_{l=1}^j l A_l B_{j-l}
$$

z $A_{-1}=0$. Stosujemy drugą rekurencję z $A_l\ge0$ i obiema możliwościami znaku $B_{j-l}$. Wielomian z $N=458$ wyrazów całkujemy dokładnie co do wzoru, rozwijając $(i+u)^{p'}$ i używając całek z jednomianów.

Na $|u|=8$ mamy $|\Im t^2|\le2(95/32)(8/32)<\pi/2$, więc $|B|\le1$. Błąd Taylora na odcinku jest co najwyżej $8/(7\cdot8^N)$, łączny błąd całek co najwyżej $22/(7\cdot8^N)$, bo $t/3<1$. Na ogonie $t\ge11/4$ skrypt sprawdza $\exp(121/16)>1700$ i $\exp(1700)>S$. Pochodna logarytmu całkowanej funkcji $p'/t-2t\exp(t^2)$ jest tam mniejsza od $-1$. Wystarczy więc dodać $1/S$ do górnej granicy.

## 3. Ścisłe sprawdzenie kongruencji

Skrypt używa mpmath do zaproponowania dolnej macierzy trójkątnej $P$ o całkowitych współczynnikach. Wiersze pochodzą z próbnej rekurencji trójwyrazowej na środkach przedziałów. Od tego miejsca używane są tylko liczby całkowite. Sprawdzamy każdy element przekątnej $P$ na niezerowość. Dla $G=P H P^{\mathsf T}/S^2$ program weryfikuje

$$
(-1)^{i+\mathbf1_{i=p-1}}G_{ii}>1/2,\qquad
\sum_{j<i}|G_{ij}|<1/(4p).
\tag{48.1}
$$

Nie musimy obliczać wszystkich iloczynów z wierszami po prawej. Dla $L=P H$ używamy

$$
S^2\sum_{j<i}|G_{ij}|\le\sum_{k<i}|L_{ik}|\sum_{j<i}|P_{jk}|.
$$

Dodatkowy czynnik $S$ w porównaniach programu pochodzi z przechowywania $H$ w jednostkach $1/S$. Z symetrii $G$ każda suma poza przekątną jest mniejsza od $1/4$. Przy ciągłym zmniejszaniu wszystkich wpisów pozadiagonalnych do zera macierz pozostaje odwracalna przez ścisłą dominację przekątnej. Znak wyznacznika jest więc iloczynem znaków z (48.1). Tylko ostatni znak jest przeciwny do naprzemiennej sekwencji od $+1$. Po uwzględnieniu $(-1)^{p(p-1)/2}$ otrzymujemy sześć ujemnych wyników. Ta sama kongruencja potwierdza dodatnie podpisane wrońskiany w zerze wszystkich mniejszych rozmiarów na każdym z sześciu badanych poziomów.

**Granica wyniku.** Obliczenie nie używa argumentów asymptotycznych ani założenia RH. Wartości w zerze dla mniejszych rozmiarów nie przesądzają o całej półosi. Nadal brakuje granicy dolnej na $m_f(r)$ z poprawką rzędu $r/\log r$ dla wszystkich dużych $r$.
