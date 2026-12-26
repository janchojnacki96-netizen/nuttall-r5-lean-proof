# Lambda IIIb. Przeszkoda przy zerze dla wszystkich rzędów

26 grudnia 2026 · Λ.A7, D3, E4, E8, G5 · analityczny wynik do audytu

Łączymy rachunek z [Lambda III](LAMBDA_III.md) z jądrem $\Theta$, operatorem $G_m$ i wyznacznikiem $T_{r,m}$ z [Lambda I](LAMBDA_I.md). Poniższe twierdzenie dotyczy dodatnich rzeczywistych $\lambda=\alpha$ i pełnego szeregu theta. Przyjmujemy $t=x^{1/\alpha}$ oraz

$$
p=2\alpha\notin\mathbb Z,\qquad k=\lfloor p\rfloor,\qquad r_*=k+2.
$$

**Twierdzenie 1.** Dla każdego $0\le m\le k$ wyznacznik $T_{r_*,m}(t)$ jest ściśle ujemny dla wszystkich dostatecznie małych $t>0$. Na mocy Lambda I, tw. 1 jest on ściśle dodatni dla wszystkich dostatecznie dużych $t$. Posiada więc co najmniej jedno zero wewnątrz półosi. W konwencji G00 koszt dla minorów addytywnych spełnia

$$
m_{\Theta((\cdot)^\alpha)}(r)\ge k+1\qquad(r\ge k+2).
$$

W szczególności dla każdego $r\ge2$ i $(r-2)/2<\alpha<(r-1)/2$ potrzeba co najmniej $r-1$ całkowań dla rzędu $r$. Wynik opisuje zmienny parametr $\alpha$. Dla stałego $\alpha$ daje stałą dolną granicę. Nie rozstrzyga zachowania w punktach $2\alpha\in\mathbb Z$, w szczególności przy $\alpha=1/2$ i $1$.

## 1. Rozwinięcie na brzegu

Z parzystości, analityczności i znaku drugiej pochodnej logarytmu w Lambda I §5 mamy $a=\Theta''(0)/2<0$ oraz $A=\Theta(0)>0$. Dla $t>0$ blisko zera

$$
G_m(t)=P_m(t)+c_m t^s+O(t^{s+p}),\qquad
s=m+p,\quad c_m=\frac{(-1)^m a}{\prod_{j=1}^m(p+j)},\qquad
P_m(t)=\sum_{j=0}^m \frac{(-1)^j G_{m-j}(0)}{j!}t^j.
$$

Wynika to z $G_m^{(m)}=(-1)^m\Theta(t^\alpha)$ i kolejnego całkowania szeregu potęgowego w $t^p$. Reszta po dowolnej ustalonej liczbie $h$ różniczkowań jest $O(t^{s+p-h})$, bo wyrazy po zróżniczkowaniu mają co najwyżej dodatkowy czynnik wielomianowy w indeksie zbieżnego szeregu oraz $t^{-h}$. W szczególności $P_m^{(m)}=(-1)^m A$.

## 2. Rozdzielenie dwóch bloków

Przyjmujemy $0\le m\le k$ jak w twierdzeniu 1. Ustalmy $r=m+1+n$, $n\ge1$. Niech $(s)_{\underline h}$ oznacza silnię opadającą. W macierzy pochodnych $G_m^{(i+j)}$ pierwszy blok indeksujemy przez $0,\ldots,m$, drugi przez $m+1,\ldots,r-1$. Pomnóżmy każdy wiersz i kolumnę z drugiego bloku o indeksie $i$ przez $t^{i-s/2}$. To kongruencja dodatnią diagonalą. W granicy $t\downarrow0$ otrzymujemy

$$
\begin{pmatrix}
(P_m^{(i+j)}(0))_{0\le i,j\le m} & 0 \\
0 & c_m((s)_{\underline{2m+2+i+j}})_{0\le i,j<n}
\end{pmatrix}.
$$

Istotnie $s>2m$, więc w pierwszym bloku zanika część ułamkowa. W bloku mieszanym przy indeksie $j\le m$ wkład wielomianu jest zerowy, a pozostały wkład ma rząd $O(t^{s/2-j})=o(1)$. W drugim bloku czynniki potęgowe skracają się dokładnie.

Pierwszy blok ma wyznacznik $(-1)^{m(m+1)/2} A^{m+1}$ przez antyprzekątną. Dla $b=2m+2$ mamy

$$
\det[(s)_{\underline{b+i+j}}]_{0\le i,j<n}
=(-1)^{n(n-1)/2}\prod_{i=0}^{n-1} i!\,(s)_{\underline{b+i}}.
$$

Wyłączamy $(s)_{\underline{b+i}}$ z wierszy. Zostaje wyznacznik Vandermonde’a w punktach $s-b-i$. Po uwzględnieniu znaku w $T_{r,m}$ czynnik $(-1)^{n(m+1)}$ skraca się ze znakiem $c_m^n$. Otrzymaliśmy dokładną granicę

$$
\lim_{t\downarrow0} t^{n(2m+n+1-s)}T_{m+1+n,m}(t)
=A^{m+1}|c_m|^n\prod_{i=0}^{n-1} i!\,(s)_{\underline{2m+2+i}}.
\tag{1}
$$

Dla $n=k+1-m$ najdłuższa silnia kończy się czynnikiem $s-(m+k+1)<0$, a wszystkie wcześniejsze czynniki w niej i we wszystkich krótszych silniach są dodatnie. Stąd żądany znak. Dla $1\le n<k+1-m$ prawa strona jest dodatnia.

Aby przenieść znak na minory addytywne, weźmy węzły $t/2+ih$ oraz $t/2+jh$, $0\le i,j<r$, $h>0$. Wykonanie kolejnych różnic w przód na wierszach i kolumnach jest zmianą trójkątną z jedynkami na przekątnej. Po podzieleniu wyznacznika przez $h^{r(r-1)}$ granica przy $h\downarrow0$ to wyznacznik pochodnych. Ujemny znak po orientacji daje zatem naruszenie już dla różnych dodatnich węzłów. Koszt G00 wymaga właściwego znaku wszystkich rzędów do $r$ włącznie. To kończy dowód.

## 3. Następne całkowanie

Przy $m=k+1$ mamy $2m-1<s<2m$. W rzędzie $r_*=m+1$ skalujemy tylko ostatni wiersz i kolumnę przez $t^{m-s/2}$. Blok mieszany zanika, gdyż pochodne do rzędu $2m-1$ są ograniczone. Zatem

$$
\lim_{t\downarrow0} t^{2m-s}T_{m+1,m}(t)
=-|c_m|(s)_{\underline{2m}} T_{m,m}(0).
\tag{2}
$$

Jeżeli $T_{m,m}(0)>0$, również ten poziom odpada. Przy $T_{m,m}(0)<0$ sam rząd $m$ narusza wymagany znak. **Jedynym przypadkiem wymagającym dalszej analizy w tym kroku jest $T_{m,m}(0)=0$.** Przy $k=0$ mamy bezpośrednio $T_{1,1}(0)=G_1(0)>0$. Dla $k=1$ zob. również [Lambda I, §7](LAMBDA_I.md).

**Twierdzenie 2.** Dla każdego ustalonego $m\ge1$ i $r\ge m+1$ zachodzi

$$
m_{\Theta((\cdot)^\alpha)}(r)\ge m+1
\qquad\left(\frac{m-1}{2}<\alpha<\frac m2\right)
$$

z ewentualnym wyjątkiem **skończenie wielu** parametrów w tym przedziale. Dla $m=1$ wyjątków nie ma.

**Dowód.** Rozpatrzmy $m\ge2$. Poza badanym przedziałem używamy wyłącznie funkcji pomocniczej

$$
B_m(\alpha)=(-1)^{m(m-1)/2}
\det[b_{m-i-j}(\alpha)]_{0\le i,j<m},\qquad
b_l=\begin{cases}
G_l(0),&l\ge0,\\
0,&l<0.
\end{cases}
$$

W badanym przedziale $B_m=T_{m,m}(0)$, gdyż pochodne powyżej $m$ aż do $2m-2$ znikają w zerze, a znaki $(-1)^{i+j}$ nie zmieniają wyznacznika. Lambda I, wzór (1) w zerze, zapewnia holomorficzność $B_m$ dla $\Re\alpha>0$. Przy rzeczywistym $\alpha\to\infty$ mamy dla $l\ge1$

$$
G_l(0)=\frac1{(l-1)!}\int_0^\infty t^{l-1}\Theta(t^\alpha)\,dt
\longrightarrow \frac{A}{l!}.
$$

Granica wynika z twierdzenia o zbieżności zdominowanej, bo przy $\alpha\ge1$ i $t>1$ wystarcza majoranta z $\Theta(t)$ z monotoniczności wykazanej w Lambda I. Przy $0<t<1$ wystarcza $A$. Odwrócenie kolejności kolumn kasuje znak, zatem $B_m$ dąży do $A^m\det[1/(1+j-i)!]$, z zerami przy ujemnym argumencie silni. Po wymnożeniu kolumn przez $(j+1)!$ otrzymujemy silnie opadające $(j+1)_{\underline i}$, o wyznaczniku $\prod_{i=0}^{m-1} i!$ z wzoru Vandermonde’a. Granica to $A^m/m!>0$. Stąd $B_m$ nie znika tożsamościowo i ma tylko skończenie wiele zer na zwartym przedziale $[(m-1)/2,m/2]$. Poza nimi wystarczają twierdzenie 1 i (2). ∎

Wzory (1) i (2) stanowią lokalną informację o regularizacji. Nie korzystają z założenia RH i nie dają wniosku o znaku całego wykresu $D(n,r)$.

## 4. Rosnący rząd przy ustalonym przedziale parametru

**Twierdzenie 3.** Dla $k\ge0$, $r\ge k+2$ i $k<2\alpha<k+1$ zachodzi, poza ewentualnie skończonym zbiorem parametrów $\alpha$ zależnym od $(k,r)$,

$$
m_{\Theta((\cdot)^\alpha)}(r)\ \ge\begin{cases}
2r-2-k,& r-k\ \text{parzyste},\\
2r-4-k,& r-k\ \text{nieparzyste}.
\end{cases}
\tag{3}
$$

W szczególności poza co najwyżej przeliczalnym zbiorem $\alpha>0$ mamy $\liminf_{r\to\infty} m_{\Theta((\cdot)^\alpha)}(r)/r\ge 2$. Nie obejmujemy tym wnioskiem wskazanego z góry parametru bez kontroli wyjątków.

**Dowód.** Dla $0\le m\le k$ korzystamy z twierdzenia 1. Dla $m\ge k+1$ ustalmy

$$
s=m+2\alpha,\qquad l=\lceil s/2\rceil=\lfloor(m+k)/2\rfloor+1\le m.
$$

Zatem $2l-2<s<2l$. W rzędzie $l+n$ stosujemy skalowanie z §2, tym razem od indeksu $l$. W pierwszym bloku wszystkie pochodne mają skończone granice. W bloku mieszanym dla $i\ge l$, $j<l$ część wielomianowa znika w granicy dzięki $i-s/2>0$, a ułamkowa dzięki $s/2-j>0$. W dolnym bloku rząd każdej pochodnej przekracza $s>m$. Po obliczeniu jego wyznacznika tak jak w §2 dostajemy

$$
\lim_{t\downarrow0} t^{n(2l+n-1-s)}T_{l+n,m}(t)=
T_{l,m}(0)(-1)^{ln} c_m^n
\prod_{i=0}^{n-1} i!\,(s)_{\underline{2l+i}}.
\tag{4}
$$

Jeżeli $T_{l,m}(0)<0$, odpada już rząd $l$. Jeśli $T_{l,m}(0)>0$, to przy $n=2$ znak prawej strony jest ujemny, bo iloczyn dwóch silni wynosi $((s)_{\underline{2l}})^2(s-2l)<0$. Eliminuje to wszystkie $m\ge k+1$ spełniające $m\le2r-5-k$, gdyż wtedy $l+2\le r$.

Dla dwóch kolejnych wartości $m=2r-4-k$ oraz $m=2r-3-k$ rozważamy tylko te, które przekraczają $k$. Mamy $l=r-1$. Przy $n=1$ i $T_{l,m}(0)>0$ znak w (4) wynosi $(-1)^{l+m+1}$ pomnożone przez znak $(s)_{\underline{2l}}$. Ten ostatni znak jest dla pierwszego $m$ ujemny, dla drugiego dodatni. W obu przypadkach wynik to $(-1)^{r-k+1}$. Przy parzystym $r-k$ eliminuje to także te dwa poziomy i daje (3).

Pozostaje ograniczyć zbiór wyjątków $T_{l,m}(0)=0$. Zamiast $B_m$ z §3 bierzemy

$$
B_{l,m}(\alpha)=(-1)^{l(l-1)/2}\det[b_{m-i-j}(\alpha)]_{0\le i,j<l}.
$$

Znowu w rozważanym przedziale $B_{l,m}=T_{l,m}(0)$. Przy $\alpha\to\infty$ granica po odwróceniu kolumn wynosi

$$
A^l\det[1/(m-l+1+j-i)!]_{0\le i,j<l}
=A^l\prod_{j=0}^{l-1}\frac{j!}{(m-l+1+j)!}>0
$$

przez identyczny rachunek Vandermonde’a. Dla $k\ge1$ stosujemy argument zwartości z §3. Dla $k=0$ trzeba jeszcze sprawdzić, czy zera nie gromadzą się przy $\alpha=0$.

**Dolny koniec przy $k=0$.** Niech $v=1/\alpha$, $w(x)=-\Theta'(x)>0$ dla $x>0$. Całkowanie przez części daje
$$
j! b_j=\int_0^\infty x^{jv}w(x)\,dx \qquad(j\ge0).
$$
Dla $j=0$ korzystamy z $A=\Theta(0)$. Dla każdego ustalonego $j\ge1$ pokażemy
$$
\frac{b_{j-1}b_{j+1}}{b_j^2}\longrightarrow\infty\qquad(v\to\infty).
\tag{5}
$$
Na dostatecznie odległym ogonie $w(x)$ jest ograniczona z obu stron dodatnimi stałymi razy $\exp(13x-\pi e^{4x})$ z Lambda I §§3, 6. Dla $z= jv$ funkcja
$$
U_z(x)=z\log x+13x-\pi e^{4x}
$$
jest ściśle wklęsła i osiąga maksimum w $a_z$ spełniającym $4\pi e^{4a_z}=z/a_z+13$. Dla dużego $z$ mamy $(\log z)/8<a_z<(\log z)/2$, co wynika ze znaków pochodnej na tych końcach. Na odcinku $|x-a_z|\le h_z=\sqrt{a_z/z}$ zachodzi $|U_z''(x)|\le C z/a_z$ przez równanie maksimum. Zatem gęstość proporcjonalna do $x^z w(x)$ nadaje każdemu z odcinków $[a_z-h_z,a_z-h_z/2]$, $[a_z+h_z/2,a_z+h_z]$ masę ograniczoną od dołu przez stałą dodatnią. Istotnie na nich $U_z\ge U_z(a_z)-C$, zaś całka normalizująca jest co najwyżej $C' h_z e^{U_z(a_z)}$. To ostatnie wynika z $-U_z''\ge c z/a_z$ na $|x-a_z|\le h_z$, więc poza tym odcinkiem wklęsłość daje spadek co najmniej liniowy z nachyleniem co do modułu $c/h_z$. Oszacowanie górne $w(x)\le C\exp(13x-\pi e^{4x})$ rozszerza się na cały przedział $x\ge0$ przez ciągłość.

Dla niezależnych $X,Y$ o tej gęstości iloraz w (5) jest równy $j/(j+1)$ razy $\mathbb E[(X/Y)^v]$. Wybierając $X$ w prawym, $Y$ w lewym odcinku dostajemy dolną granicę $c'\exp(c''v h_z/a_z)$ rosnącą do nieskończoności. To dowodzi (5).

Rozwińmy wyznacznik $[b_{m-i-j}]$ po permutacjach. Dla $k=0$ mamy $2l-2\le m$, więc wszystkie indeksy są nieujemne. Iloczyn odpowiadający identyczności dominuje nad każdym innym. Istotnie usunięcie dowolnej inwersji permutacji zastępuje dwa indeksy przez bardziej odległe o tej samej sumie. Iloraz nowego iloczynu do starego dąży do nieskończoności przez kolejne zastosowania (5), czyli przez rozdzielanie dwóch indeksów po jednej jednostce. Permutacji jest skończenie wiele. W konsekwencji dla dostatecznie małego $\alpha>0$ wyznacznik nie znika. W połączeniu ze zwartością reszty przedziału dowodzi to skończoności zbioru wyjątków także dla $k=0$. ∎
