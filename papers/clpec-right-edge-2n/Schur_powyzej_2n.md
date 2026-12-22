# Powyżej prostej r = 2n. Jak daleko sięga metoda Schura?

**Zrozumienie · 22 grudnia 2026 · Projekt dowodu do niezależnego audytu**

Punktem wyjścia jest [nota o klinie w PR #248, rewizja 98217d0](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/98217d0281bfe8aa6186176f571f321dc2d62940/papers/clpec-right-edge-2n/Klin_Schura.md), dalej oznaczana przez K. Oznaczenie K(7) odnosi się do jej wzoru (7). Numeracja w tym tekście jest osobna.

## Wynik i jego znaczenie

Dla pełnej funkcji theta proponuję bez zakładania RH granicę dla liczb całkowitych $n,r\ge1$.

$$
\boxed{1\le r\le 4.30\,n\quad\Longrightarrow\quad D(n,r)>0.}
\tag{A}
$$

Nowy argument ma też wersję, w której nachylenie rośnie bez ograniczenia. Dla dowolnego ustalonego $c>0$ obejmuje $r\le cn$ od pewnego $n$ zależnego od $c$. Dokładna funkcja poniżej daje nawet współczynnik wiodący 1 przy $n\log n$. Duże progi w drugiej części wynikają z kosztu oszacowań.

Przyjmijmy logarytmy naturalne. Rozwiązujemy $G(U)=n$, gdzie

$$
 G(u)=\frac{u}{2\pi}\log\frac{u}{2\pi e},\qquad H=\log U,\qquad
 L=H-1-\log(2\pi),\qquad n=UL/(2\pi).
$$

Dla $H\ge27$ określamy

$$
 \begin{aligned}
 \beta(H)&=\max\{0.618,\ 1-(3\log H+0.30)/L\},\\
 c_1(H)&=2\sqrt{2.86\,\pi(0.97)^2\beta(H)-0.60},\\
 c_2(H)&=H-110\log H.
 \end{aligned}
\tag{B}
$$

Zakres projektu dowodu jest sumą następujących obszarów.

| Warunek | Otrzymany zakres |
|---|---|
| Każde $n$ | $r\le9\cdot10^{12}$ z samego sektora |
| $H\ge27$ | $r\le n c_1(H)$ |
| $H\ge700$ | $r\le n c_2(H)$ |

Wartość $c_1$ jest większa niż $4.30$ i mniejsza niż $5.61$. Przy $H<27$ mamy $4.30G(e^{27})<9\cdot10^{12}$. Stąd (A). Przy $H\to\infty$ mamy $H=\log n-\log\log n+\log(2\pi)+o(1)$, więc ostatnia granica ma postać

$$
 n c_2(H)=n\big(\log n-111\log\log n+\log(2\pi)+o(1)\big).
\tag{C}
$$

**Jak zmienia się poprzedni dowód.** Dla $r$ powyżej $2n$ w poprzednim oszacowaniu pojawiał się koszt rosnący z $r$. W §3 odejmuję wkład pierwszych $p$ zmiennych i ograniczam pozostałą część z dwóch stron. To wystarcza do wyniku (A). W §4 wykorzystuję tę samą tożsamość w coraz mniejszych przedziałach. Dzięki temu widać, jak długo może się utrzymywać różnica odpowiedzialna za zmianę znaku. W §5 kontroluję łączny wpływ wszystkich par. Wersję (A) można czytać z pominięciem §4 oraz części dotyczących $c_2$.

**Co pozostaje otwarte.** Osiągnięcie każdej ustalonej prostej od pewnego miejsca pozostawia nieograniczony zbiór punktów przy każdym ustalonym $n$. Na przykład dla $n=10^{13}$ drugi z rosnących progów jeszcze nie działa. Brak pokrycia danego punktu nie przesądza o jego znaku. Wynik nie dowodzi RH.

## Mapa i przykładowe granice

![Proponowany zakres dodatniości do r = 4,30n na tle poprzedniej mapy](Schur_mapa.png)

Na wykresie porównujemy prostą z PR #248 z jednolitą granicą (A). Uwzględniamy pas sektorowy z wcześniejszej mapy. Różnicy między $2n$ i $2n+2$ nie widać w tej skali. Dalszy zasięg pokazuje tabela. Każdy jej wiersz działa też dla większych $n$, bo $c_1$ nie maleje, a $c_2$ rośnie w swoim zakresie.

| $n$ | Wystarczający współczynnik przy $n$, w dół do dwóch miejsc |
|---:|---:|
| $10^{13}$ | 4,30 |
| $10^{15}$ | 4,39 |
| $10^{17}$ | 4,52 |
| $10^{20}$ | 4,67 |
| $10^{22}$ | 4,75 |
| $10^{33}$ | 5,01 |
| $10^{40}$ | 5,10 |
| $10^{100}$ | 5,37 |
| $10^{247}$ | 5,50 |
| $10^{300}$ | 5,51 |
| $10^{320}$ | 6,52 |
| $10^{322}$ | 10,43 |
| $10^{350}$ | 65,60 |
| $10^{1000}$ | 1445,37 |

Duży przyrost w końcowych wierszach powstaje przy przejściu między dwiema wystarczającymi granicami. Nie wykazuje zmiany zachowania samych wyznaczników. W §7 podaję model, który ogranicza możliwość poprawy współczynnika wiodącego przy samych użytych danych o zerach. Nie jest to ograniczenie znaku dla rzeczywistej funkcji $\xi$.

## 1. Dane i miejsce, w którym zmieniamy dowód

Dla nietrywialnych zer $\rho=\sigma+i\gamma$, $\gamma>0$, piszemy $T_\rho=|\rho-1/2|$, $x_\rho=-(\rho-1/2)^{-2}$. Zachowujemy krotności. Przyjmijmy $D(n,r)=\det[\beta_{n+j-i}]_{0\le i,j<r}$ oraz $\beta_k=0$ dla $k<0$. W normalizacji Nuttalla z K(1)

$$
 4^{nr}\beta_0^{-r}D(n,r)=s_{(r^n)}(x),\qquad
 |x_\rho|=T_\rho^{-2}.
$$

Wystarczają dane użyte w K. [Platt i Trudgian](https://arxiv.org/abs/2004.09765) dają dla zmiennych nierzeczywistych $T>3\cdot10^{12}$ i $|\theta|=|\arg x|\le1.0001/T$. Z [wniosku 1.2 w pracy Hasanalizade, Shena i Wonga](https://arxiv.org/abs/2107.06506) dla $N_*(t)=\#\{T_\rho\le t\}$ otrzymujemy

$$
 |N_*(t)-G(t)|\le 0.7\log t\quad(t\ge10^9),\qquad
 |N_*(t)-G(t)|\le 0.5\log t\quad(t\ge7\cdot10^{11}).
\tag{1}
$$

Jak w K(2), sumujemy błąd $0.1038\log t+0.2573\log\log t+9.3675$ i błąd zamiany wysokości na moduł, najwyżej $\log(t)/t$. Obie nierówności obowiązują również na jednostronnych granicach. Małe rzędy załatwia K §1, gdyż $(r+1)|\theta|<\pi$ przy $r\le9\cdot10^{12}$. Dalej zakładamy $r>9\cdot10^{12}$.

**Odcięcie.** Przy $27\le H<300$ przyjmujemy $Z=J=B=0$, $p=P=n$. Przy $H\ge300$ zachowujemy K(10),

$$
 Z=H^5,\quad J=\lceil H^4\rceil,\quad B=2J,\quad K_0=\lceil H^{18}\rceil,
 \quad p=n-N_*(Z),\quad P=p+J+BK_0 .
$$

Oznaczmy $R=r+B$, $T_0=\max(Z,3\cdot10^{12})$ i przez $Y$ listę zmiennych o $T>Z$. Używamy tylko kształtów

$$
 (r^p)\subseteq\lambda\subseteq (R^P),\qquad \lambda_{p+1}\le J+B.
$$

Warunek na długość pierwszego dodatkowego wiersza będzie istotny w (5). Spełniają go wszystkie kształty, dla których §6 K wymaga znaku. Wystarczy odtworzyć dla nich granicę z K(11),

$$
 s_\lambda(Y)\ge e^{-20H^3}s_\lambda(|Y|)>0.
\tag{2}
$$

Przy $H\ge300$ mamy $P-p\le4H^{22}$, $n-p\le H^6$. Przy $H\ge27$ mamy $L>24$ i $n>e^H$. W pierwszym zakresie z (B) $R\le5.61n$, $R/U\le0.90H$. W drugim $R\le nH$, $R/U\le0.16H^2$.

### Narzędzia algebraiczne

Niech $w_i$ oznaczają dodatnie wagi, a $M_i$ wykładniki w losowym jednomianie $s_\lambda(w)$ z wagami proporcjonalnymi do wartości jednomianów wraz z ich krotnościami. Piszemy $m_i=\mathbb E M_i$, $V_i=\operatorname{Var}M_i$. Poniżej będziemy czasem zmieniać dwie wagi. Po każdej zmianie porządkujemy je malejąco.

1. Z K(4) rozkład na parach sprzężonych daje
   $$
   \frac{s_\lambda(Y)}{s_\lambda(|Y|)}
   =\mathbb E\prod_a\frac{\sin((d_a+1)\theta_a)}{(d_a+1)\sin\theta_a}.
   $$
   Dla pary o kształcie $(b'+d,b')$ różnica $M_i-M_j$ przy równych wagach ma rozkład jednostajny na $-d,-d+2,\ldots,d$. Przy ilorazie wag $e^t\ge1$ prawdopodobieństwa są proporcjonalne do $e^{tz/2}$ na tym samym zbiorze. W szczególności $0\le d\le R$, średnie maleją z indeksem, a dla $t>0$ warunkowo na kształcie mamy $\mathbb E z^2\le(d+2/t)\mathbb E z$. Nie zakładamy niezależności kształtów par.
2. Z K §2.2 wynika $V_i\le\mathbb E(M_i-M_j)^2$ przy $i\ne j$ oraz monotoniczność stochastyczna pojedynczego wykładnika przy zwiększaniu partycji. To zastosowania FKG do wzorców Gelfanda–Cetlina.
3. Dla pierwszych $p$ liter z dopełnienia w prostokącie i RSK, jak w K(8)–(9),
   $$
   R-m_i\le B+\sum_{j>p}\frac{w_j}{w_i-w_j}\qquad(i\le p).
   \tag{3}
   $$
   Dla $j>P$ stosujemy ten sam argument do kolumn macierzy geometrycznej prostokąta $(R^P)$, dominującego nad $\lambda$. Otrzymujemy
   $$
   m_j\le\sum_{l\le P}\frac{w_j}{w_l-w_j}.
   \tag{4}
   $$
   W obu przypadkach zdarzenie ograniczające długość pierwszego wiersza w RSK jest malejące. Nierówność Harrisa daje górną granicę przez średnią nieuwarunkowanej sumy geometrycznej. Korzystamy z tych wzorów przy ścisłych odstępach dla badanej litery, a remisy na samym podziale rozdzielamy granicą.
4. Zachowujemy w K(7) resztę zależną od kształtu. Niech
   $$
   K_i=\sum_{j\ne i}g_{ij}(m_i-m_j),\qquad
   g_{ij}=\frac{w_j}{w_i-w_j}.
   $$
   Wszystkie składniki są nieujemne. Z rachunku alternant w K §2.3 dostajemy
   $$
   K_i+V_i+E_i=F(m_i),\quad
   F(m)=(R-m)(P+m),\quad
   0\le E_i\le (RP-rp)+(J+2B)R.
   \tag{5}
   $$
   Istotnie po usunięciu poziomego paska długości $k=M_i$ utrata względem $(R-k)(P+k)$ jest sumą liczby brakujących pól w niewybranych kolumnach i deficytu sumy numerów wybranych kolumn względem ostatnich $k$. Pierwsza część nie przekracza $RP-rp$. Dla wybranych numerów $j_1<\cdots<j_k$ przesunięcie $R-k+l-j_l$ zlicza niewybrane kolumny na prawo od $j_l$. Każda taka kolumna $q$ musi mieć wysokość ściśle mniejszą niż wysokość wybranej kolumny $j_l$, aby usunięcie było dopuszczalne.
   Kolumny od $J+B+1$ do $r$ mają identyczną wysokość $p$. Zatem w każdej zliczonej parze zachodzi $j_l\le J+B$ lub $q>r$. To daje najwyżej $(J+2B)R$ par. Uśrednienie daje (5), ponieważ różnica $F(\mathbb E M_i)-\mathbb E F(M_i)$ jest dokładnie wariancją. Dla $w_i=w_j$ bierzemy granicę. W nieskończonym alfabecie stosujemy skończone obcięcia, a ogon w $K_i$ jest zdominowany przez $2R\sum w_j/w_i$ dla dostatecznie dużych $j$. Porównania zachowują się w granicy.

## 2. Wspólny cel dla obu zakresów

Dwie wybrane litery o wysokościach $T_1,T_2$ zastępujemy parą o wagach $T^{-2} e^{v},T^{-2} e^{-v}$, gdzie $T=\sqrt{T_1T_2}$. Piszemy $\Delta(v)=m_+-m_-$. Dla par sprzężonych zaczynamy od $v=0$. Do kontroli wariancji będą potrzebne również pary sąsiednie w szerszym sensie z §5. Dla $T_0\le T\le R$ chcemy uzyskać

$$
 \Delta(v)\le 2.86T\quad (0\le v\le h),\qquad
 h=A H^3/T .
\tag{6}
$$

W zakresie $c_1$ przyjmujemy $A=12$, w zakresie $c_2$ przyjmujemy $A=200$. Z (B) i odcięcia zawsze $h\le0.001$. Wysokość po zmianie to $w_i^{-1/2}$, a jej wartość podzieloną przez $U$ oznaczamy $u_i$. Dalej $y=T/U$. Zmiana dwóch liter zmienia każdą funkcję zliczającą o najwyżej dwa.

### Zliczenia pomocnicze

Po uporządkowaniu wag mamy $u_{p+1}\ge c=0.99999$ oraz $u_P\le a=1.00001$. Obie nierówności wynikają przez porównanie $G(cU)$ i $G(aU)$ z $G(U)$ w (1), z zapasem na dwie zmiany oraz $P-p$. Na przykład na tym odcinku pochodna względem $u$ funkcji $G(Uu)$ przekracza $n$, więc zapas z każdej strony wynosi co najmniej $10^{-5}n$. Dla $0\le x\le a$

$$
 \#\{l\le P:u_l\ge x\}\le1.05 n(a-x).
\tag{7}
$$

Dla $x<0.01$ wystarczy $P$. Dla $0.01\le x\le1$ pochodna $G(Ux)$ nie przekracza $n(1+1/L)$, a błąd z (1), $P-p$ i dwie zmiany mieszczą się w $10^{-5}n$. W tym zakresie $xU>Z$. Dla $x>1$ liczba po lewej wynosi najwyżej błąd zliczenia powiększony o $P-p+2$ i zeruje się już od $x=1.000001$. To uzasadnia też końcowy krótki odcinek. Na przedziale $[c,1.0001]$ mamy najwyżej $0.0002n$ liter.

Dla $y\le0.8$ obie zmienione litery są w pierwszej grupie i (3) z całką K(12) daje

$$
 R-m_i\le B+1.10ny^2\,\frac{\operatorname{artanh} y}{y}.
\tag{8}
$$

W K(12) można zachować dolny koniec $0.9999U$. Dla $U<10^{12}$ w (1) wystarcza błąd $0.7\log t$, co w tamtym rachunku zastępuje $(H+4)f(0.9999U)$ przez $(2H+6)f(0.9999U)$. Współczynnik nadal jest mniejszy niż $1.10$, bo iloraz główny jest najwyżej $e^{0.001}(1+2/L)1.003/0.9999<1.089$ i $3(2H+6)/n<10^{-8}$. Dla niezmienionej litery używamy jej własnej wartości $y=u_i$.

Przy $y<5/L$ dostajemy zatem $\Delta/T\le B/T+7.5/(2\pi)<1.3$. W obu dowodach wystarczy odtąd rozpatrywać $y\ge5/L$.

## 3. Granica obowiązująca od małych n

W tym rozdziale $r\le c_1(H)n$. Kluczowe jest oddzielne potraktowanie liter do indeksu $p$ i dalszych. Wprowadźmy $M(t)=t\operatorname{artanh}(1/t)-1$ dla $t>1$. Dla $u_j>1.0001$ z (4), (7) oraz monotoniczności funkcji podcałkowej otrzymujemy

$$
 m_j\le1.05 n\int_0^a\frac{x^2}{u_j^2-x^2}\,dx
       =1.05na M(u_j/a).
\tag{9}
$$

Będziemy dwukrotnie korzystać z następującego oszacowania sumy. Dla dodatniej malejącej $f$ na $[v_0,\infty)$, $v_0=1.0001$, zanikającej co najmniej jak $v^{-2}$, mamy

$$
 \frac1n\sum_{u_j>v_0} f(u_j)
 \le\int_{v_0}^\infty f(v)\left(1+\frac{1+\log v}{L}\right)dv+
 \frac{(2H+6)f(v_0)+\int_{v_0}^\infty f(v)\,dv/v}{n}.
\tag{10}
$$

Jest to całkowanie przez części z (1). Odejmowana liczba $N_*(Z)$ jest stała na tym przedziale i znika. Po zmianie $v=at$ przedłużamy główną całkę do $t=1$. Dla szeregów w potęgach $t^{-j}$ z $j\ge2$ i nieujemnymi współczynnikami waga $\log t$ daje całkę co najwyżej równą całce bez tej wagi. Wynika to z porównania $1/(j-1)^2\le1/(j-1)$. Stosujemy ten fakt do $M(t)$ i do $t\operatorname{artanh}(1/t)/(t^2-q^2)$ przy $0\le q<1$. Potrzebne całki wynoszą

$$
 \int_1^\infty M(t)\,dt=\tfrac12,\qquad
 I(q)=\int_1^\infty\frac{t\operatorname{artanh}(1/t)}{t^2-q^2}\,dt
     =\frac{\pi^2}8+\frac12(\operatorname{artanh}q)^2.
$$

Pierwsza suma teleskopuje. W drugiej całce po podstawieniu $x=1/t$ składnik stały to suma odwrotności kwadratów liczb nieparzystych. Współczynnik przy $q^{2k}$ dla $k\ge1$ wynosi $\int_0^1 x^{2k-1}\operatorname{artanh}(x)\,dx=\sum_{j=0}^{k-1}1/(2k(2j+1))$, zgodnie z pochodną $\operatorname{artanh}(q)/(1-q^2)$.

### 3.1. Dwie górne granice

Niech $D_A=\sum_{j\le p}(R-m_j)$. Ponieważ $|\lambda|\ge rp$, mamy

$$
 D_A\le pB+\sum_{j>p}m_j<0.59 n^2.
\tag{11}
$$

Istotnie w krótkim przedziale do $v_0$ koszt to najwyżej $0.0002 nR$. Z (9)–(10) pozostała suma po podzieleniu przez $n^2$ nie przekracza $1.05a^2\cdot1.084/2+10^{-6}$. Tu i poniżej $1+(2+\log a)/L<1.084$. W obu zastosowaniach błąd z drugiego składnika (10) jest po normalizacji mniejszy niż $10^{-6}$, ponieważ używane funkcje w $v_0$ są mniejsze niż $200$, całki bez wagi mniejsze niż $10$ i $n=e^HL/(2\pi)$.

**Dla $y\ge0.97$.** Odejmijmy od $K_i$ sumę $\sum_{j\le p}(m_j-m_i)$. Na pierwszej grupie współczynnik $g_{ij}$ zostaje zastąpiony przez $g_{ij}+1$. Wszystkie iloczyny nadal są nieujemne. Z (5), (11) zmieniona suma spełnia

$$
 K_i^*\le (R-m_i)m_i+(P-p)(R-m_i)+D_A
 \le n^2\left(\frac{c_1(H)^2}{4}+0.60\right).
\tag{12}
$$

Użyliśmy $R=r+B$ i $(P-p+B)R<0.001n^2$.

**Dla $5/L\le y<0.97$.** Obie litery należą do pierwszych $p$. Niech $K_{i,A}$ oznacza część $K_i$ ograniczoną do tej grupy i $\mu_i=\sum_{j>p}g_{ij}$. Odejmując pozostałą część od (5) i stosując (3), dostajemy

$$
 K_{i,A}\le B(P+m_i)+\sum_{j>p}g_{ij}(P+m_j)
 \le 4.00 n^2 y^2 .
\tag{13}
$$

Dla ostatniej nierówności kładziemy $z=ye^{0.0005}$. Wtedy $g_{ij}\le z^2/(u_j^2-z^2)$. Na przedziale do $v_0$ koszt w jednostkach $n^2 y^2$ wynosi najwyżej $0.0002\cdot6.62 e^{0.001}/(c^2-z^2)$. Powyżej $v_0$ używamy $P+m_j\le1.05na(1+M(u_j/a))$ oraz (10). Wkład jest najwyżej $1.05\cdot1.084 e^{0.001} I(z/a)+10^{-6}$. Przy $5/L\le y\le0.97$ obie granice sumują się do mniej niż $3.96$, a $B(P+m_i)/(n^2 y^2)<10^{-6}$. To odejmowanie usuwa duży składnik zależny liniowo od $r$.

### 3.2. Dolne granice z różnicy średnich

Niech $g=\log T$, a $s$ oznacza niezmienioną wysokość zewnętrznej litery. Dodajemy nierówności dla obu badanych liter. Dla każdej zewnętrznej litery spełniającej poniższe warunki zatrzymujemy składnik z różnicą średnich co najmniej $\Delta$. Po stronie $s<T e^{-h/2}$ bierzemy literę o mniejszej wadze, a przy $s>T e^{h/2}$ tę o większej wadze.

Dla (12) otrzymujemy dolną granicę $\Delta S_*$, z wagami

$$
 \frac{(s/T)^2}{e^h-(s/T)^2}\quad(T/4\le s<T e^{-h/2}),\qquad
 \frac{1}{e^h(s/T)^2-1}\quad(T e^{h/2}<s\le4T).
$$

Są to mniejsze z dopuszczalnych modułów obu współczynników $g_{ij}$ i $g_{ij}+1$. Dla wag po zmianie parametr $v$ może być mniejszy niż $h$. Wstawienie $h$ tylko obniża oba oszacowania. Gdy używamy (13), pierwsza waga wynosi $1/(1-e^{-h}(s/T)^2)$, a drugą ograniczamy do $s\le1.03T$, co daje sumę $S_A$. Rzeczywiście $1.03\cdot0.97< c$, a $T/4>Z$ w obu rozważanych przypadkach.

Potrzebujemy następujących granic przy $h=12H^3/T$.

$$
 \begin{split}
 \frac{2\pi S_*}{T}&\ge
 (g-1.84)(g-\log(12H^3)-0.60)-2\ \ge\ \beta(H)L^2,\\
 \frac{2\pi S_A}{T}&\ge
 (g-3.23)(g-\log(12H^3)-1.75)\ \ge\ 0.46L^2 .
 \end{split}
\tag{14}
$$

Podajemy rachunek. Przy $x=s/T$ i górnym końcu $d$ całka z dwóch wag przed odjęciem jedynki po lewej wynosi

$$
 \begin{aligned}
 &\int_{1/4}^{e^{-h/2}}\frac{dx}{1-e^{-h}x^2}
 +\int_{e^{h/2}}^d\frac{dx}{e^h x^2-1}\\
 &\quad=2\cosh(h/2)\operatorname{artanh}(e^{-h})
 -e^{h/2}\operatorname{artanh}(e^{-h/2}/4)
 -e^{-h/2}\operatorname{artanh}(e^{-h/2}/d).
 \end{aligned}
$$

Pierwszy wyraz jest co najmniej $\log(2/h)$, gdyż $\coth(h/2)\ge 2/h$. Dla $d=4$ wynik jest większy niż $\log(1/h)+0.17$. Dla $S_*$ odejmujemy długość pierwszego odcinka, najwyżej $0.75$. W części z $\log x$ tracimy najwyżej $\int_0^1(-\log x)/(1-x^2)\,dx=\pi^2/8$. Dla $S_A$ kładziemy $d=1.03$. Dolna granica to

$$
 \log(2/h)-e^{h/2}\operatorname{artanh}(1/4)
              -\operatorname{artanh}(1/1.03)>\log(1/h)-1.70.
$$

Tu na obu odcinkach bierzemy $2\pi G'(s)\ge g-3.23$. W obu sumach błąd Stieltjesa po pomnożeniu przez $2\pi/T$ jest najwyżej $2\pi(g+\log4+4)\coth(h)/T$. Wynika to z monotoniczności wag i (1), z uwzględnieniem dwóch zmienionych liter. Przy $T\le R\le0.9UH$, $hT=12H^3$ i $H\ge27$ jest mniejszy niż $0.01$.

Dla pierwszego wiersza $g\ge\max(\log(3\cdot10^{12}),H+\log0.97)$. Zatem $g-1.84\ge L+0.96$ i $g-\log(12H^3)-0.60\ge L-3\log H-0.30$. Dodatkowe $0.96$ pochłania $2$. Dla $H\le30.5$ drugi czynnik przekracza też $0.600L$, co sprawdzamy w $H=28.77$ dla obu ograniczeń na $g$. Po lewej różnica względem $0.600L$ przy stałym dolnym ograniczeniu na $g$ maleje. Po prawej przy $g\ge H+\log0.97$ jej pochodna to $0.4-3/H>0$. Stąd $0.600+0.576/L-2/L^2>0.618$ przy $24<L\le27.663$. Dla $H\ge30.5$ funkcja $1-(3\log H+0.30)/L$ rośnie od wartości większej niż $0.618$.

W drugim wierszu $g\ge\max(\log(3\cdot10^{12}),H+\log(5/L))$. Czynniki są co najmniej $0.91L$ i $0.51L$ przez podział w $H=30.5$ jak w K(15). Po prawej od punktu podziału pochodne różnic po podstawieniu wynoszą $0.09-1/L$ oraz $0.49-1/L-3/H$.

Ponieważ $ny=TL/(2\pi)$, dla $y\ge0.97$ dostajemy $\Delta/T\le(c_1^2/4+0.60)/(\pi\cdot0.97^2\beta)=2.86$. Dla $y<0.97$ w (13) wystarcza $4/(0.46\pi)<2.86$. To dowodzi (6) w pierwszym zakresie.

## 4. Rosnący współczynnik. Porównanie w wielu skalach

Teraz $H\ge700$, $r/n\le H-110\log H$, $5/L\le y\le R/U$ i $h=200H^3/T$. Ograniczenie na $r$ może być puste na początku tego zakresu. Przyjmujemy wagi już po zmianie. Niech

$$
 b=\frac{T\log(T/(2\pi))}{2\pi},\quad
 t_j=\frac{Uu_j}{T}-1,\quad
 s_0=12\log H,\quad S=\log(T/H^{20}).
$$

Mamy $S-s_0\ge H-33\log H>0$, $H-\log H\le\log T\le H+2\log H$, $R/b\le H^2$. Dla każdego rzeczywistego $s$ rodzina $|t_j|\le e^{-s}$ ma oscylację średnich

$$
 W(s)=\frac{1}{b}\left(\max m_j-\min m_j\right)_{|t_j|\le e^{-s}},
 \qquad V(s)=\int_{-\infty}^s e^{u-s}W(u)\,du.
$$

Dla pustej rodziny przyjmujemy zero. Obie funkcje są nierosnące i $0\le W\le V\le H^2$. Funkcja $V$ opisuje średnią z większych przedziałów. Oznaczenie $V_i$ bez nawiasu nadal oznacza wariancję litery.

**Najważniejsza nierówność** dla $s_0\le s\le S$ ma postać

$$
 \frac12\int_s^S W(u)\,du
 \le \frac{W(s)^2}{4}+13V(s)+H^{-6}.
\tag{15}
$$

Współczynniki $1/2$ i $1/4$ decydują o jedynce w (C). Użyjemy pełnej tożsamości (5) również w dwóch punktach po bokach.

### 4.1. Lokalne zliczenie i wydzielenie części odległej

Ustalmy $a_s=e^{-s}$, dalej oznaczane w §4 przez $a$, i $a_*=H^{20}/T$. W przedziale $|t|\le1/2$ miara zliczająca ma na każdym podprzedziale błąd co najwyżej $2H$ względem miary o gęstości

$$
 b\left(1+\frac{\log(1+t)}{\log(T/(2\pi))}\right).
\tag{16}
$$

Wynika to z (1), łącznie z możliwą zmianą dwóch punktów. Odcięcie $Z$ nie sięga tego przedziału. Gęstość leży między $0.99b$ i $1.01b$, $ba\ge ba_*\ge H^{20}$. W szczególności błąd zastąpienia sumy całką dla funkcji o ograniczonej wariacji jest najwyżej $2H$ razy suma normy supremum i wariacji całkowitej, przez części. Przy skokach można użyć $4H$ zamiast $2H$, rozdzielając wartości jednostronne. W szczególności dozwolone są funkcje schodkowe zależne od konkretnej listy. Oszacowanie jest deterministyczne i obowiązuje dla każdej funkcji o podanej normie i wariacji.

Niech $K_i^{\mathrm{loc}}$ będzie sumą w (5) po $|t_j|\le a$, $j\ne i$. Dla $|t_i|\le a/2$ wprowadzamy **ten sam** wielomian dla wszystkich tych liter,

$$
 Q_s(m)=F(m)-\sum_{|t_j|>a}\frac{m-m_j}{(1+t_j)^2-1}.
$$

Współczynnik przy $m^2$ wynosi $-1$. Z (5) uzyskujemy

$$
 |Q_s(m_i)-K_i^{\mathrm{loc}}-V_i-E_i|
 \le b^2(3V(s)+H^{-8}).
\tag{17}
$$

Ze wzoru na pochodną $p^2/(q^2-p^2)$ względem $p$, równą $2pq^2/((p+q)^2(q-p)^2)$, przy $p$ między $1$ a $1+t_i$, $q=1+t_j$, różnica współczynników dla $a<|t_j|\le0.1$ jest najwyżej $1.2 a/t_j^2$. Ponadto $|m_i-m_j|\le b W(-\log|t_j|)$. W (16) stosujemy funkcję $W(-\log t)/t^2$ na $[a,0.1]$ z każdej strony. Jej supremum jest najwyżej $H^2/a^2$, wariacja najwyżej $2H^2/a^2$ jako iloczynu dwóch ograniczonych funkcji monotonicznych. Po podzieleniu przez $b^2$ błąd jest najwyżej $30H^3/(ba)$, a część całkowa co najwyżej

$$
 2\cdot1.01\cdot1.2\,a\int_a^{0.1}W(-\log t)\frac{dt}{t^2}
 \le 2.43 V(s).
$$

Dla $|t_j|>0.1$ suma supremów modułów pochodnych jest mniejsza niż $10^4 b$. Istotnie przy $q\le2$ wystarczy granica $300$ na literę i $N_*(2T)+2\le3b$. Dla $q>2$ wystarczy $5/q^2$, a na $2^k<q\le2^{k+1}$, $k\ge1$, jest co najwyżej $3\cdot 2^k(1+k)b$ liter z (1). Ta część po normalizacji kosztuje najwyżej $5000aR/b\le5000H^{-10}$. Przy $H\ge700$ obie reszty mieszczą się w $H^{-8}$. To daje (17).

### 4.2. Dwa punkty porównania

Na każdej stronie w przedziale $a/16\le |t_i|\le a/2$ istnieje litera spełniająca

$$
 K_i^{\mathrm{loc}}+V_i+E_i\le b^2(7W(s)+H^{-8}).
\tag{18}
$$

Każdy z tych przedziałów zawiera co najmniej $0.4ba$ liter, a cały przedział lokalny co najwyżej $2.1ba$. Średnią oszacujemy osobno dla dwóch typów odstępów.

* Przy $|i-j|=k\ge40H$ w lokalnym przedziale mamy $|t_i-t_j|\ge0.9k/b$ z (16). Zatem $|g_{ij}|\le0.51b/(0.9k)$. Dla ustalonego $k$ suma różnic $m_i-m_{i+k}$ z oboma końcami lokalnymi jest co najwyżej $kbW(s)$ przez teleskopowanie. Sumujemy oba kierunki do $2.1ba$, po czym dzielimy przez liczbę liter danego bocznego przedziału. Współczynnik przy $b^2W(s)$ jest co najwyżej $2(0.51/0.9)2.1/0.4<7$.
* Przy $0<|i-j|<40H$ nie korzystamy z dolnej granicy odstępu. Mamy
  $$
   0\le g_{ij}(m_i-m_j)\le\mathbb E(M_i-M_j)^2
    \le 2(V_i+V_j)+(m_i-m_j)^2 .
  $$
  Dla $t=|\log(w_i/w_j)|>0$ zestawiamy pary wartości $z,-z$ z §1. Z nierówności $\tanh(zt/2)\le z\tanh(t/2)$ dla całkowitych $z\ge1$ wynika $|m_i-m_j|\le\tanh(t/2)\mathbb E(M_i-M_j)^2$. Większy moduł współczynnika to $1/(1-e^{-t})$, zatem granica działa też w remisie przez ciągłość.

Aby ograniczyć sumę wariancji w ostatnim punkcie, porównujemy lokalne $i$ z $i+k_0$, $k_0=\lceil 4H\rceil$. Z (16) ten ostatni indeks mieści się w $|t|\le0.1$, a odstęp wysokości jest co najmniej 2, gdyż przyrost w odcinku długości 2 jest mniejszy niż $4H$. W (5)–(6) noty K mamy wówczas $2/\log(w_i/w_{i+k_0})\le2T$, zatem

$$
 \sum_{|t_i|\le a} V_i\le (R+2T)k_0 R\le 15HR^2 .
$$

Dla każdego przesunięcia $k$ suma kwadratów różnic średnich jest co najwyżej $kR^2$, ponieważ każda różnica jest ograniczona przez $R$, a suma różnic przez $kR$. Po zsumowaniu po obu kierunkach $k<40H$ dostajemy dla bliskich par wraz z samymi wariancjami granicę $10^4 H^2R^2$. Po podzieleniu przez $0.4ba$ i $b^2$ daje to najwyżej $25000 H^6/(ba)\le25000H^{-14}$. Ponadto z (5) i $H\ge700$ mamy $E_i/b^2\le H^{-10}$, gdyż $RP-rp\le R(P-p)+BP$, $P-p\le4H^{22}$ oraz $b\ge n/H$. Te błędy są mniejsze niż $H^{-8}$. Otrzymujemy (18) przez wybór punktu o wartości nie większej od średniej.

### 4.3. Punkt środkowy i interpolacja

Niech $k$ będzie jedną z dwóch zmienionych liter. Mamy $|t_k|\le h<a_*/16$. Dla $a_*\le |t_j|\le a$

$$
 |g_{kj}|\ge\frac{1-10(a+h/a_*)}{2|t_j|}.
$$

Zatrzymujemy te dodatnie wyrazy w $K_k^{\mathrm{loc}}$. Po obu stronach w (16) stosujemy funkcje $|m_j-m_k|/(b |t_j|)$, przedłużone między literami w sposób schodkowy. Dokładniej, bierzemy skrajne średnie w $[-|t|,|t|]$ po odpowiedniej stronie względem $m_k$, uwzględniając obie zmienione litery. Dla $|t|\ge a_*$ i po ustaleniu strony daje to właściwą wartość w każdym węźle, a suma obu różnic podzielona przez $b$ wynosi $W(-\log|t|)$. Wartości przy remisach są równe. Norma każdej funkcji jest najwyżej $H^2/a_*$, wariacja najwyżej $2H^2/a_*$. Otrzymujemy

$$
 K_k^{\mathrm{loc}}/b^2\ \ge\ \frac12\int_s^S W(u)\,du-H^{-8}.
\tag{19}
$$

Rzeczywiście błąd sumowania jest najwyżej $30H^3/(ba_*)$. Zmiana gęstości i współczynnika kosztuje najwyżej $20(a+h/a_*)H^3$ z $W\le H^2$, $S<2H$. Dla $a\le H^{-12}$, $h/a_*=200H^{-17}$ ich suma jest mniejsza niż $H^{-8}$.

Niech $i,j$ będą lewą i prawą literą z (18). Wtedy $m_i\ge m_k\ge m_j$. Dla dowolnego wielomianu kwadratowego z wyrazem wiodącym $-m^2$ wartość w $m_k$ jest większa od interpolacji liniowej o $(m_i-m_k)(m_k-m_j)$, najwyżej $b^2 W(s)^2/4$. Przy równych końcach wartości są po prostu równe. Stosujemy ten fakt do $Q_s$ z (17). Dla punktów bocznych (18) daje $Q_s/b^2\le 7W+3V+2H^{-8}$. Dla środkowego (17), (19) oraz $V_k,E_k\ge0$ dają dolną granicę $\frac12\int_s^S W-3V-2H^{-8}$. Łącząc i korzystając z $W\le V$ otrzymujemy (15).

### 4.4. Całkowanie nierówności

Załóżmy przeciwnie, że $\Delta(v)>2.86T$. Wtedy $W(S)\ge\Delta/b>1/H$. Prawie wszędzie $V'=W-V$, więc

$$
 \int_s^S V=\int_s^S W+V(s)-V(S).
$$

Z (15) otrzymujemy, absorbując małą resztę przez $V(s)\ge1/H$,

$$
 2\int_s^S V(u)\,du\le V(s)^2+60V(s).
\tag{20}
$$

Niech $I(x)=\int_{S-x}^S V(u)\,du$, $V_0=V(s_0)$. Wówczas $I'\ge\max(1/H,\sqrt{900+2I}-30)$. Dzieląc przez tę dolną granicę i całkując od $I=0$ do co najwyżej $(V_0^2+60V_0)/2$, z podstawieniem $2I=z^2+60z$ od $z=1/H$, uzyskujemy

$$
 H-33\log H\le S-s_0
 \le V_0+30\big(1+\log(HV_0)\big).
\tag{21}
$$

Dla $y\ge1-1/H$ mamy $b\ge n(1-1/H)$ i $V_0\le R/b\le r/n+2\le H-110\log H+2$. W szczególności $V_0\le2H$. Stąd prawa strona (21) jest co najwyżej $H-50\log H+2+30(1+\log2)<H-33\log H$.

Dla $5/L\le y<1-1/H$ wykorzystamy (3). Wszystkie litery z $|t_j|\le H^{-6}$ leżą w pierwszych $p$, a za nimi od pozycji $p+1$ wysokości są co najmniej $c_H U$, $c_H=1-1/(10H)$. Wynika to z $G(U)-G(c_H U)\ge n/(10H)$ i (1). Dla $z=y(1+H^{-6})$ mamy $z/c_H\le1-1/(2H)$. Całkowanie jak w K(12), teraz od $c_H U$, daje

$$
 R-m_j\le B+n z(1+2/L)\operatorname{artanh}(z/c_H)
        +(2H+6)\frac{z^2}{c_H^2-z^2}.
$$

Ponieważ $b\ge0.9ny$ w tym przedziale, a $\operatorname{artanh}(1-1/(2H))\le\frac12\log(4H)$, po podzieleniu przez $b$ dostajemy najwyżej $3\log H$. Zatem $W(u)\le3\log H$ od $u=6\log H$. Wcześniejsza część średniej wykładniczej w $s_0$ kosztuje najwyżej $H^{-6}H^2$. Mamy $V_0\le4\log H$, co również przeczy (21) dla $H\ge700$. W ten sposób dowiedliśmy (6) w drugim zakresie.

## 5. Od różnicy średnich do znaku. Nowe oszacowanie wariancji

Sama poprawa (6) nie wystarczy. Poprzedni szacunek wariancji tracił czynnik kwadratowy w $r/n$. Teraz (6) stosujemy także do par liter o różnych modułach.

### 5.1. Ogon dla dwóch pobliskich liter

Jeżeli $T_0\le T\le R$ i $0\le v_0=\log(T_2/T_1)\le101/T$, to z (6)

$$
 \log\mathbb E_{v_0}\exp((h-v_0)(M_+-M_-))
   =\int_{v_0}^h\Delta(v)\,dv\le2.86T(h-v_0).
$$

Przy ustalonym kształcie prawdopodobieństwo największej różnicy $d$ jest co najmniej $1/(R+1)$, również dla $v_0>0$. Stąd

$$
 \Pr_{v_0}(d>3.1T)\le (R+1)\exp[-0.24(AH^3-101)] .
\tag{22}
$$

Przy $T>R$ zdarzenie jest puste. Dla par sprzężonych z $v_0=0$ sumujemy po wszystkich wysokościach do $R$. Ponieważ $(R+1)(1+N_*(R))<e^{3H}$ z (1) i $R\le UH^2$, otrzymujemy

$$
 \Pr(\exists a:\ d_a>3.1T_a)\le
 \begin{cases}
 e^{-2.8H^3}&(A=12),\\
 e^{-47H^3}&(A=200).
 \end{cases}
\tag{23}
$$

### 5.2. Koszt dodatnich czynników

Wracamy do niezmienionego alfabetu $|Y|$. Dla każdej litery o $T_i\ge T_0$ wybieramy $j=i+s_i$, $s_i=\lceil 2\log T_i\rceil$. Z (1) dostajemy $T_i+2\le T_j\le T_i+100$, licząc także remisy. Istotnie przyrost $G$ na długości 2 nie przekracza $\log(T_i+2)/\pi$, a na długości 100 jest co najmniej $100\log(T_i/(2\pi))/(2\pi)$. W obu przyrostach tolerancja wynosi co najwyżej $\log(T_i+100)$. Zatem $T=\sqrt{T_iT_j}$ spełnia $v_0\le101/T$ oraz $2/\log(w_i/w_j)\le T_i$.

Z K(5)–(6) na kształtach o $d\le3.1T$ i z (22) na pozostałych mamy

$$
 V_i\le4.11T_i(m_i-m_{i+s_i})
       +\mathbf{1}_{T_i\le R}R^2(R+1)e^{-0.24(AH^3-101)} .
\tag{24}
$$

Współczynnik $4.11$ wynika z $3.1T+T_i\le4.11T_i$. Średnie warunkowe różnic są nieujemne. Suma ostatnich składników po pomnożeniu przez $6/T_i^2$ jest mniejsza niż jeden.

Dla par sprzężonych obie średnie przy wagach dodatnich są równe. Zatem $\mathbb E(M_i-M_j)^2\le2(V_i+V_j)$ i K(4) daje

$$
 \mathbb E Q\le 6\sum_{T_i\ge T_0}V_i/T_i^2,\qquad
 Q=\sum_a d_a(d_a+2)/T_a^2 .
$$

Oto teleskopowanie z zależnym od pozycji $s_i$. Rozpisujemy różnicę średnich na kolejne spadki $m_l-m_{l+1}$. Dla $T_i\ge U/2$ każdy spadek objęty przez $i\le l<i+s_i$ ma łączną wagę $1/T_i$ co najwyżej $(2\log T_l+1)/(T_l-100)\le4.2H/U$. Użyliśmy $s_i\le s_l$ i $T_l\le T_i+100$. Wkład do sumy różnic z wagami jest więc najwyżej $4.2HR/U$.

Poniżej $U/2$ używamy przedziałów $(aU/2,aU]$ z $a=2^{-j}$, $j\ge1$, $aU\ge T_0$. Każdy spadek występuje najwyżej $2.1H$ razy. Skrajny przesunięty indeks ma wysokość najwyżej $1.001aU$. Z (8) wszystkie rozważane średnie leżą pomiędzy $R-B-1.5na^2$ i $R$. Łączny wkład z tych przedziałów wynosi najwyżej

$$
 2.1H\sum_a\frac{2(B+1.5na^2)}{aU}
 \le 2.1H\left(\frac{4B}{T_0}+\frac{3n}U\right).
$$

Wstawiając do (24), dostajemy

$$
 \mathbb E Q\le1+6\cdot4.11
 \left[4.2HR/U+2.1H(4B/T_0+3n/U)\right]
 \le
 \begin{cases}
 4.5H^3 &(A=12),\\
 19H^3 &(A=200).
 \end{cases}
\tag{25}
$$

W pierwszym przypadku wystarcza $R/U\le0.90H$, $H\ge27$. W drugim $R/U\le0.16H^2$, $H\ge700$. W obu $B/T_0\le0.01$. Po podzieleniu przez $H^3$ prawe strony oszacowań pomocniczych maleją. Wystarczy więc wstawić $27$ i $700$.

Na dopełnieniu złego zdarzenia w (23) mamy $(d_a+1)|\theta_a|<3.101$. Iloraz $-\log(\sin x/x)/x^2$ jest rosnący na $0<x<\pi$ na mocy iloczynu Eulera. W $3.101$ jest mniejszy niż $0.46$, w $1$ mniejszy niż $0.18$. Dla $d\ge3$ stosujemy $(d+1)^2\le(16/15)d(d+2)$, przy $d=1,2$ wystarczy druga stała, przy $d=0$ czynnik wynosi jeden. Iloczyn w §1 jest więc co najmniej $e^{-Q/2}$ na dobrym zdarzeniu, a zawsze ma moduł co najwyżej jeden.

W pierwszym zakresie przez nierówność Markowa mamy $Q\le5H^3$ z prawdopodobieństwem co najmniej $0.1$. W drugim $Q\le38H^3$ z prawdopodobieństwem co najmniej $1/2$. Tym samym dolne granice na iloraz Schura to odpowiednio

$$
 (0.1-e^{-2.8H^3})e^{-2.5H^3}-e^{-2.8H^3},\qquad
 (0.5-e^{-47H^3})e^{-19H^3}-e^{-47H^3}.
$$

Obie są większe niż $e^{-20H^3}$. To zamyka (2).

## 6. Przywrócenie odciętych zer

Dla $H<300$ nic nie usuwaliśmy. Przy $H\ge300$ trzeba jeszcze sprawdzić, czy silniejsza teza nie naruszyła warunków K §6. Oznaczmy przez $X$ usunięte zmienne i niech $F_\nu=s_{(r^p,\nu)}(Y)$ dla $\nu\subseteq(r^{n-p})$. Z dopełnienia

$$
 s_{(r^n)}(X,Y)=(\prod X)^r\sum_\nu s_\nu(X^{-1})F_\nu .
$$

Iloczyn z przodu jest dodatni. Znak $F_0$ pochodzi z (2). Oszacowanie K(19) na modułach dotyczy dowolnego $r$ i korzysta tylko z sumy ogona $\sum_{j>p}|Y_j|\le4H/U$. Daje $F_\eta^+/F_0^+\le e^{-0.93H|\eta|}$, gdzie znak $+$ oznacza podstawienie modułów. Dla $r\le H^5$ wystarcza K §6.2 z (8) powyżej, zastosowanym do prostokąta bez dodatku $B$.

Dla $r>H^5$ w K §6.3 dla $d=|\nu|\le J$ dodajemy $B$ pionowych pasków rozmiaru $K_0$, a w porównaniu od pustego dołu zwiększamy $d$ pasków o jedno pole. W obu wypadkach przyrost wysokości nie przekracza $J+BK_0$, przyrost szerokości $B$, a dodatkowy wiersz ma co najwyżej $J+B$ pól. Dlatego wszystkie wymagane znaki są objęte właśnie ograniczoną wersją (2). W K(22) dla dużych końcowych partycji używa się już oszacowania na modułach. Dla początkowych $d>J$ również wystarczy K(19) i (2) tylko dla $F_0$.

W konsekwencji K(20)–(23) stosują się z identycznymi stałymi. Dwie części względnej reszty są ograniczone przez

$$
 \sum_{d\ge1}(8H^{16}/K_0)^d,\qquad
 e^{20H^3+B\log 2}\sum_{m>J}(m+1)e^{-0.08Hm}.
$$

Obie są mniejsze niż $1/10$. Dostajemy dodatniość w zakresach (A)–(C). Dla $n=0$ niezależnie zachodzi $D(0,r)=\beta_0^r$. Wniosek dotyczy samego $D$, bez twierdzenia o wszystkich minorach CLPEC.

## 7. Jak daleko pozwalają pójść same dane o zerach?

Poniższy przykład dla **sztucznych iloczynów** wyklucza jednostajny dowód mocniejszego współczynnika wiodącego oparty tylko na sektorze, symetrii, warunku, że do ustalonej wysokości wszystkie zera leżą na prostej krytycznej, oraz błędzie zliczania (1). Nie ogranicza metod używających dalszych własności arytmetycznych $\xi$.

### 7.1. Model i dokładna suma po narożniku

Dla każdego dostatecznie dużego $n$ weźmy $t_j=G^{-1}(j)$ po rosnącej gałęzi oraz $T=G^{-1}(n+1/2)$. Zmienne to $t_j^{-2}$ poza indeksami $n,n+1$. W tych dwóch miejscach wstawmy $T^{-2}e^{i\theta},T^{-2}e^{-i\theta}$, gdzie $0<\theta\le1/T$. Odpowiada to przesunięciu od prostej $T\sin(\theta/2)<1/2$ i wysokości $T\cos(\theta/2)$. Model spełnia (1), bo liczba modułów zmienia się względem $G$ o najwyżej dwa. Zmiana jest powyżej progu weryfikacji. Model ma własne rzędne i spełnia wymóg braku par nierzeczywistych poniżej progu. Nie odtwarza listy rzeczywistych rzędnych zety.

W K(8) w pierwszej grupie umieszczamy $n-1$ większych rzeczywistych liter i literę z fazą $+\theta$. W drugiej są litera z fazą $-\theta$ i pozostałe. W obu grupach umieśćmy specjalną literę na początku. Każda ścieżka w RSK przechodzi przez lewy górny narożnik. Parametr w narożniku wynosi $e^{-2i\theta}$. Poza nim mamy w pierwszej kolumnie parametry $a_i e^{-i\theta}$ z $a_i=(t_i/T)^2$, $1\le i<n$, a w pierwszym wierszu $b_j e^{-i\theta}$ z $b_j=(T/t_j)^2$, $j\ge n+2$. We wnętrzu parametry są rzeczywiste $a_i b_j$.

Zerujemy narożnik, a pozostałe wpisy losujemy niezależnie z rozkładów geometrycznych o parametrach równych modułom. Niech $A_0,B_0$ oznaczają sumy brzegowe w pierwszej kolumnie i w pierwszym wierszu, $L_0$ maksimum sumy po ścieżce z wyzerowanym narożnikiem. Dla ustalonej reszty narożnik przyjmuje wartości od 0 do $r-L_0$. Skończone sumowanie szeregu geometrycznego wraz z fazą wyciągniętego iloczynu daje, po wzięciu części rzeczywistej, znak taki jak znak liczby

$$
 \mathbb E\left[
 \mathbf{1}_{L_0\le r}
 \cos((L_0-A_0-B_0)\theta)
 \sin((r-L_0+1)\theta)\right].
\tag{26}
$$

Pominięto wyłącznie dodatnie czynniki, w tym $1/\sin\theta$. K(8) jest tożsamością algebraiczną nawet dla remisu modułów na granicy. Nie nadawaliśmy rozkładu geometrycznego narożnikowi o module jeden. Można najpierw obciąć liczbę kolumn, a potem przejść do granicy. Dla ustalonego $n$ sumy parametrów i średnich poza narożnikiem są skończone.

### 7.2. Dlaczego próg ma postać n log n

W każdej komórce o niezależnych wejściach geometrycznych $I,J,W$ z parametrami $a,b,ab$ podstawiamy

$$
 (I',J',W')=(W+(I-J)_+,\,W+(J-I)_+,\,\min(I,J)).
$$

To inwolucja zachowująca wagę $a^{I+W}b^{J+W}$, a więc także niezależność i parametry. Dwa pierwsze wyjścia to dokładnie przyrosty maksimum po ścieżkach w rekurencji $\max(\text{lewo},\text{góra})+W$. Przesuwając brzeg o jedną komórkę naraz, dostajemy na dolnym brzegu niezależne przyrosty o tych samych parametrach $b_j$ co na górnym. To dyskretna własność Burke’a. Podobny model omawia [E. Emrah, *Limit shapes for inhomogeneous corner growth models with exponential and geometric weights*](https://arxiv.org/abs/1502.06986). Stąd $L_0$ to suma $A_0$ i zmiennej o rozkładzie $B_0$. Do obliczenia średniej i oszacowania wariancji nie jest potrzebna niezależność tych dwóch sum.

Piszmy $m=\mathbb E(A_0+B_0)$. Mamy

$$
 \mathbb E L_0=m=n\log n+O(n),\qquad
 \operatorname{Var} L_0+\operatorname{Var}(A_0+B_0)=O(n^2).
\tag{27}
$$

Dla szczegółów weźmy $d=|j-(n+1/2)|$ i $b_T=TG'(T)=n+O(n/\log n)$. Dla $3/2\le d\le n/2$ wartość średnia odpowiedniego wpisu brzegowego wynosi $b_T/(2d)+O(1)$. Istotnie $|t_j/T-1|=d/b_T+O((d/n)^2)$ z twierdzenia Taylora, gdyż $G''(t)=1/(2\pi t)$, a na tym zakresie argumenty są porównywalne z $T$. Podstawienie do $q/(1-q)$ daje podane rozwinięcie po obu stronach. Dwa szeregi harmoniczne dają $b_T\log n+O(n)$. Dalsze wpisy po lewej mają ograniczone średnie. Po prawej są oddzielone od $q=1$ i suma parametrów jest $O(T\log T)=O(n)$ przez zliczanie. Wariancja wpisu o średniej $\mu$ wynosi $\mu+\mu^2$. Suma wariancji jest więc $O(n^2)$, a dla $L_0$ stosujemy $\operatorname{Var}(X+Y)\le2\operatorname{Var}X+2\operatorname{Var}Y$. To kończy (27).

Wybierzmy $r\ge n\log n+C n$ dla dostatecznie dużej stałej bezwzględnej $C$ i ustawmy

$$
 \theta=\frac{3\pi}{2(r+1-m)}.
$$

Dla dużych $n$ kąt jest dodatni i spełnia $\theta\le1/T$. Bez wskaźnika w (26) różnica średniej względem $-1$ jest najwyżej $\theta(\mathbb E|L_0-A_0-B_0|+\mathbb E|L_0-m|)$, bo sinus i kosinus są 1-lipschitzowskie. Jest to $O(1/C)$ z (27) po wyborze $C$ większego od dwukrotności stałej błędu średniej. Odrzucenie zdarzenia $L_0>r$ kosztuje najwyżej $O(1/C^2)$ przez nierówność Czebyszewa. Dla odpowiednio dużej stałej znak w (26) jest więc ujemny.

W szczególności dla każdego $\varepsilon>0$ i $r=\lceil(1+\varepsilon)n\log n\rceil$ można dla każdego dostatecznie dużego $n$ dobrać taki model. Alfabet zależy od $n,r$. Wynik (C) i ten przykład ustalają współczynnik wiodący dla jednostajnej metody opartej na wymienionych danych. Pozostaje różnica rzędu $n\log\log n$ w położeniu progu. Dla samej funkcji Riemanna droga dalej wymagałaby dodatkowej informacji wykluczającej zachowanie modelu.

## 8. Zakres kontroli

Dołączony skrypt `Schur_kontrola.py` wymaga wyłącznie Pythona 3. Weryfikuje wybrane stałe z §§2–5 oraz wszystkie 14 wierszy tabeli. Do wyznaczenia początkowych przybliżeń $H$ używa arytmetyki zmiennoprzecinkowej, po czym sprawdza końce przedziałów liczbami wymiernymi i szeregiem dla logarytmu z oszacowaniem reszty. Nie sprawdza automatycznie redukcji nierówności do tych końców.

Ponadto w arytmetyce dokładnej sprawdzono 87 350 poziomych pasków w (5), 430 tożsamości (5) z uśrednieniem, 4096 trójek w lokalnej regule Burke’a i 48 porównań wzoru (26) z wyznacznikiem Jacobiego–Trudiego na sztucznych alfabetach. W 18 z ostatnich testów oba wyrażenia były ujemne. Małe alfabety testują samą tożsamość bez ograniczeń na kąty z (1). Przeszły też testy algebraiczne i kontrole stałych z rewizji K.

### Zależności i miejsca do sprawdzenia

| Cel | Nowe kroki | Kroki przejęte z PR #248 |
|---|---|---|
| Prosta $4.30n$ | §§1–3, §5 dla $A=12$, §6 | K §§1–2, §6 |
| Rosnące $r/n$ | §§1–2, §4, §5 dla $A=200$, §6 | K §§1–2, §6 |
| Model ograniczający metodę | §7, wzory (26)–(27) | K(8) |

**Priorytet audytu.** Dla $4.30n$ należy niezależnie skontrolować zwłaszcza (12)–(14), (22)–(25) i przywrócenie odciętych zer z K §6. Wariant asymptotyczny dodatkowo wymaga (15)–(21), w szczególności uśrednienia (18) przy bardzo małych odstępach oraz zachowania stałej $1/2$ w (19). Przykład z §7 jest logicznie osobny. Testy nie stanowią formalizacji ani niezależnego audytu analizy.

### Jak odtworzyć próg dla konkretnej prostej

Dla $r\le cn$ wystarczy znaleźć $H_0\ge27$ spełniające $c_1(H_0)\ge c$ lub $H_0\ge700$ spełniające $c_2(H_0)\ge c$. Wówczas wystarczy $n\ge\lceil G(e^{H_0})\rceil$. Dla funkcji $c_1$ monotoniczność wynika z

$$
 \frac{d}{dH}\left(1-\frac{3\log H+0.30}{L}\right)
 =\frac{3\log H+0.30-3L/H}{L^2}>0 .
$$

Dla $c_2$ pochodna wynosi $1-110/H>0$ w używanym zakresie. Dla $c=5$ w tabeli można wybrać $n\ge10^{33}$, dla $c=10$ wystarczy $n\ge10^{322}$. Nie szukano najmniejszych możliwych progów. Dla ustalonego $n$ przy stosowaniu (B) zaokrąglamy w dół iloczyn $n$ i współczynnika. Użycie skróconej tabeli zamiast wzorów daje bezpieczną, czasem słabszą granicę.
