# Alfa CCXLVII · kontrola pełnej fazy i wielomianów

17 grudnia 2026 · [Plan B](PLAN_ABC_PO_CXCVIII.md) · [Wybór](ALFA_CCXIX.md) · [Dwie nierówności](ALFA_CCXX.md)

## 1. Pełne działanie przy podwójnym pierwiastku

Pracujemy przy wejściach analitycznych CCXII, w tym (36.3) ze stałym obwodem i (101.2). W (219.1) używamy dokładnego rozwiązania drugiego równania (166.1). Na dysku wokół 2 pochodna po $X$ równania podzielonego przez $D$ ma granicę $k\ell^{k-1}>0$. Na mniejszym wspólnym dysku $X=m+O(W/D)$, $X_v=O(1/D)$, $e^g=v/g'$. Po podstawieniu błąd w (219.1) jest holomorficzny i jednostajnie mały. Obejmuje on $O(T^{-2}/b+1/T+b+W/D)$ oraz błąd stałego i logarytmicznego współczynnika z (164.1). Przez całkę Cauchy'ego zbiega również sześć pochodnych. Nie różniczkujemy oszacowania samego modułu na osi.

Niech $d=\Re v_*$, $\phi(Y)=\Re H(d+i\sqrt Y)$. Szereg ma współczynniki $(-1)^jH^{(2j)}(d)/(2j)!$ przez symetrię. Na dysku o promieniu $R$ z jednostajną osłoną $K$ ogon po dwóch różniczkowaniach od $j=3$ ma moduł $\le K\sum_{j\ge3} j(j-1)Y^{j-2}R^{-2j}=O(Y)$. W środku $\phi''(0)\to-1/16$ gdy parametry dążą do połączenia. Można więc zapewnić $\phi''\le-1/32$ na jednej krótkiej karcie. Dla $t\le0$ mamy dokładnie $\phi'(0)=-\sqrt{-t}\,w_v(d)$ z $w_v(d)$ oddzielonym od zera. Dla $t>0$ mamy $\phi'(y_*^2)=0$ przez stacjonarność. Dwukrotne całkowanie daje (220.2) z wyrazem kwadratowym w $Y$ o współczynniku co najmniej $1/64$. Przy $t=0$ zostaje czwarta potęga odchylenia w pionie. Na drodze $X(v)+x'$ działa oddzielnie ujemna druga pochodna z CCXX §1, bo po skróceniu karty argument $v/g'$ jest mały. Dalsze fragmenty mają zapas opisany tamże.

## 2. Pochodna przy zachowaniu modułu

Ustawiamy $q=q_0+\xi,p=r+\xi$ jak w CCXX. Oznaczamy $B=-\Re\ell_{\rm RH}$, $w=v/b$, $Y_{\rm w}=\exp(L(\theta+(1-\theta)b^2X)^k)$ w normalizacji $a_1=1$. Kropka oznacza pochodną po $\xi$ przy stałym $z$. W siodle dokładnie
$$
 A_\xi=B+q\dot B+R(w)+q\dot R(w)+bvX
 -\frac{qb v}{g'}\,\dot L\,(\theta+(1-\theta)b^2X)^k .
$$
Istotne jest zniknięcie pochodnej $q-p$. Ze stałego obwodu (36.3) reszta w $B-2\varepsilon$ ma szereg od stopnia 2 w $s,1/L$ przy ustalonym $\theta$. Operator $q\partial_\xi=-s\partial_s-(1/L)^2 L/(1+L)\,\partial_{1/L}$ zachowuje ten rząd. Analogicznie $q\dot R=O(b/T)$, bo część niezależna od parametrów znika. Ostatni wyraz ma rząd $O(b/T)$ przez $g'\asymp D$ i $q\dot L=L/(1+L)$. Wszystkie wyrazy zależne od $v$ są rzeczywiste na osi i mają pochodną $O(b)$ na mniejszym dysku. Stąd $\Im A_\xi=O(b y_*)$ bez błędu niezależnego od $y_*$.

Podobnie dla $H_z$ po eliminacji $X$ mamy $\partial_v(H_z+v)=o(1)$ z (219.1) na zespolonym otoczeniu parametrów. Całka po pionowym odcinku od $d$ daje $\Im A_z/(rb)=-y_*+o(y_*)$. Ponadto $\Re A_z/(rb)=-d+o(1)$, $\Re A_\xi=2/(kT)+o(1/T)$. Dla $F=\log Z$ po zamrożeniu wartości sumy w (191.2) mamy
$$
 \frac{d\arg Z}{d\xi}=
 \Im F_\xi-\Im F_z\,\Re F_\xi/\Re F_z .
$$
Wkład gładkiego prefaktora w tę różnicę jest $r^{-1+o(1)}$ przez odległość od rozgałęzienia z (219.4) i odwrotności krzywizn z §1. Można też zamrozić cały prefaktor na przemieszczeniu $r^{-1+o(1)}$ parametrów znormalizowanych i przywrócić go z błędem względnym $o(1)$. Dostajemy (220.4), bo $bT\to0$, $y_*\ge r^{-o(1)}$. Na odcinku $[-CT/y_*(0),0]$ zmiana względna $y_*$ jest $r^{-1+o(1)}$. Wystarczy $C>4\pi k\sup d$. Przejście do parzystych przesunięć kosztuje $o(1)$ w fazie. Wybór zwycięzcy i sumowanie w (219.4), (191.2) poprzedzają ten krok. To sprawdza dwa brakujące rachunki (220.1), także dla ciągłego kontaktu z CCXI §4.

## 3. Wielomiany i zerowe momenty

Dopuszczamy dane XXXV, z $Y=e^{b_0 t^k}$, wspólnym czynnikiem $e^{c_0 t^k}$, $a_1>0$. Położenia to $u=\log(A/a_1)$. W (36.1) pozostawiamy $a_1 e^L=q\varepsilon$, $N_0=c_1 e^{\nu L}$, $\nu=c_0/b_0+\deg P_1$. Używamy modelu pierwszej wagi XXXVI z tymi danymi. Na stałym otoczeniu jej siodła stosunek $P_1(e^{L+z})/(c_1e^{(L+z)\deg P_1})=1+O(e^{-L})$ z pochodnymi. Zero przy skończonym argumentcie nie leży na tej karcie dla dużego $r$. Na pozostałych kartach zostaje wspólny niezerowy czynnik $e^{c_0 t_{\rm arg}^k}/N_0$ z (79.3), gdzie $t_{\rm arg}$ jest argumentem funkcji pod całką. Jego logarytm jest $O(T)$ na ograniczonej części, pochodne logarytmiczne na oknach co najwyżej potęgowe w $T$ lub $r^{o(1)}$ przy połączeniu. Na nieograniczonej osi wzrost wielomianowy w $Y$ pochłania połowa zaniku. Skok i $J$ liczymy od nowa z pełnego $F$ i pierwszego indeksu (35.2), który istnieje przez CXCIII.

Dla części o podstawie $A$ wstawiamy do (191.1)
$$
 B(y)=\sum_j P_j(y/A)e^{-h_jy},\qquad h_j=a_j/A-1 .
$$
Dla stopnia 1 wkład do $[y^l]B$ wynosi $p_0 e_l+p_1 e_{l-1}/A$, dla 2 dochodzi $p_2 e_{l-2}/A^2$, gdzie $e_j=(-h)^j/j!$ dla $j\ge0$, poza tym zero. Ogólnie jest to (78.2). Węzeł powtarzamy $1+d_0$ razy. Równanie $\prod_j(\partial_y+h_j)^{1+d_0}B=0$ i jednoznaczność rozwiązania z danymi początkowymi wykluczają zniknięcie wszystkich $N$ pierwszych danych po usunięciu zerowych wielomianów. Możliwe jest zniknięcie $N-1$ z nich, jak dla $y^{N-1}$ przy jednym węźle. Zmiana podstawy w CXCI jest dokładna także dla tych $P_j$.

Przykładowo $1-y/y_*$ znika w rzeczywistym siodle, a $1-2\Re(1/y_*)y+y^2/|y_*|^2$ w obu sprzężonych. Nie dzielimy przez żadną z tych wartości. (91.1) i (91.2) już obejmują powtórzenia. Przenoszą maksimum danych do siodła, następnie lokalna odwrotność i nierówność Markowa z CXCI §2 albo CCXX §2 wybierają punkt przed zamrożeniem $B_0$. Cena zamiany danych na współczynniki to najwyżej $\log N!$. Przy niezmienionym $d_0$ wszystkie koszty zachowują rząd. W szczególności (192.1) przechodzi na tę klasę przy (190.1) dla nowych kosztów i wejściach XXXV–XXXVIII, CCXVII oraz B1. Współczynniki pojedynczych jednomianów nie zastępują ceny grupy.
