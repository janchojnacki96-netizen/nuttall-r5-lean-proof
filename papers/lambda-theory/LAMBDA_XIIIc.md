# Lambda XIII c. Cztery kolejne oszacowania kąta i pełne wiersze DNR

26 grudnia 2026 · dowód do niezależnego audytu · [certyfikat na ułamkach](check_lambda_XIII.py) · [test Tody](LAMBDA_XIII.md)

**Wynik.** W normalizacji [VI §1](LAMBDA_VI.md), dla całkowitych indeksów,

$$
 \boxed{D(n,r)>0\quad(n\ge0,\quad 1\le r\le 9\,571\,776\,972\,686).}
$$

To o $16\,690\,108\,061$ pełnych wierszy więcej niż $9\,555\,086\,864\,625$ z noty projektu „DNR bez twierdzeń tensorowych” z 25 grudnia. Zakres kolumn z [VII c](LAMBDA_VIIc.md) pozostaje oddzielny. Nie zakładamy RH ani wyników tensorowych.

**Zależności.** Korzystamy z weryfikacji [Platta i Trudgiana, twierdzenie 1](https://arxiv.org/pdf/2004.09765#page=2) do $H=3\,000\,175\,332\,800$, z bezwarunkowego [wzoru Guinand–Weila w normalizacji Carneira i Chirre, lemat 4](https://arxiv.org/pdf/1702.04099#page=9) oraz standardowych własności $\xi$. Nie przeliczamy certyfikatu Platta i Trudgiana. Motyw ponownego użycia już znanego obszaru wolnego od zer jest też opisany przez [Bellotti, Trudgiana i Yanga, §2](https://arxiv.org/pdf/2603.21490#page=3). Nie korzystamy z ich stałych ani twierdzeń o obszarze wolnym od zer. Wielomian trygonometryczny i autokorelacja pochodzą z wymienionej noty projektu. Zmieniamy mianownik wagi na kolejnych etapach i jawnie kontrolujemy odległe zera, których znak przestaje być znany.

## 1. Waga z regulowanym mianownikiem

Niech $f(y)=(1-y^2)(1-y^2/3)$ dla $|y|\le1$ i $f=0$ poza tym odcinkiem. Bierzemy

$$
 G_L(u)=\frac{\int f(y+u/L)f(y-u/L)\,dy}{\int f(y)^2\,dy}.
$$

Funkcja jest parzysta, malejąca w słabym sensie dla $u\ge0$ (rozłożyć $f$ na poziomice będące symetrycznymi odcinkami), wsparta na $[-L,L]$ i ma nieujemną transformatę Fouriera. Dla $z=|u|/L\le1$ całkowanie daje

$$
 G_L(u)=1+\frac{-213z^2+105z^3+294z^4-273z^5+48z^7-4z^9}{43}.
 \tag{1}
$$

Ma dwie ciągłe pochodne, $G_L(0)=1$, $-G_L''(0)=426/(43L^2)<10/L^2$, więc $G_L(u)\ge1-5u^2/L^2$ przez $1-\cos x\le x^2/2$ i reprezentację Fouriera.

Niech $A=0.93$, $D=0.34$,
$w=(1/4,(A+D)/2,AD+1/2,(A+D)/2,1/4)$ oraz $N=\sum w_i^2$. Wtedy

$$
 P(y)=\frac{(\cos y+A)^2(\cos y+D)^2}{N}
 =1+\sum_{j=1}^4 c_j\cos(jy),\qquad
 c_j=\frac2N\sum_{i=0}^{4-j}w_i w_{i+j}.
$$

Wynika to z kwadratu modułu $\sum_{m=0}^4 w_m e^{imy}$. Wszystkie $c_j>0$, $P(0)<5$.

Przy $0\le e\le0.00724$, $d=1/2-e$ definiujemy

$$
 b(u)=\frac{G_L(u)}{\cosh(du)},\quad B(t)=\int_{\mathbb R}b(u)e^{itu}\,du,\quad
 h(t)=\int_{\mathbb R} b(u)P(Tu)e^{itu}\,du .
$$

Gdy $|\mu|\le d$, transformata $G_L(u)\cosh(\mu u)/\cosh(du)$ jest nieujemna. Dla $|\mu|<d$ wynika to ze splotu i wzoru z całki beta na transformatę ilorazu,
$\frac\pi d\Re(1/\cosh(\pi(t+i\mu)/(2d)))\ge0$.
Dla równości sam iloraz wynosi 1. Zatem $\Re h(\gamma-i\mu)\ge0$ w tym zakresie, ponieważ $P$ wprowadza dodatnią kombinację przesunięć.

## 2. Iteracja i wynik dla kąta

W każdym wierszu wykażemy, że dla wszystkich zer $\rho=1/2+\mu+i\gamma$ o $|\gamma|\le Y$ mamy $|\mu|<1/2-\delta$. Wystarczy wykluczyć zero z $H<T=\gamma\le Y$ i $\mu\ge1/2-\delta$ przez weryfikację skończoną i symetrie. W pierwszym wierszu używamy $|\mu|<1/2$ dla wszystkich zer. W kolejnych wierszach używamy poprzedniego wniosku do wysokości $U$ równej poprzedniemu $Y$. Zawsze $U\ge4.2Y$.

| $Y$ | $e$ z poprzedniego kroku | $\delta$ do wykazania | $L$ | dolna granica zapasu w (6) |
|---:|---:|---:|---:|---:|
| 226 000 000 000 000 | 0 | 0.00581 | 191 | 0.1117 |
| 53 802 000 000 000 | 0.00581 | 0.00680 | 153 | 0.0922 |
| 12 810 000 000 000 | 0.00680 | 0.00724 | 143 | 0.0843 |
| 3 050 000 000 000 | 0.00724 | 0.00765 | 135 | 0.0966 |

Z ostatniego wiersza, przy $b_0=1-2\cdot0.00765=0.9847$, otrzymujemy dla wszystkich zer

$$
 \frac{2|\mu|}{|\gamma|}<\frac{b_0}{H},\qquad
 \frac{2|\mu|}{\gamma^2+\mu^2}<\frac{b_0}{H^2}.
 \tag{2}
$$

Do $H$ licznik znika, do ostatniego $Y$ działa tabela, a powyżej niego korzystamy z $2|\mu|<1$ i $b_0Y>H$.

## 3. Zera poza poprzednim zakresem

Dla $|\mu|\le1/2$ funkcja $F_\mu(u)=G_L(u)\cosh(\mu u)/\cosh(du)$ spełnia

$$
 \left|\int F_\mu(u)e^{iyu}\,du\right|\le 10^{10}|y|^{-4}\qquad(y\ne0).
 \tag{3}
$$

Istotnie na $|u|\le L$ mamy $2\exp(eL)<10$. Dzieląc pochodne licznika ilorazu przez $\cosh(du)$ dostajemy ograniczenie $10$ do rzędu cztery. Dla pochodnych ilorazu stosujemy rekurencję $C_0=10$, $C_j=10+\sum_{h=1}^j {j\choose h}2^{-h}C_{j-h}$, zatem $C_j<1000$ dla $j\le4$. Dla każdej jednostronnej pochodnej $G_L$ do rzędu cztery wystarcza 30 z (1), ponieważ $9/L<1$. Moduł czwartej pochodnej iloczynu na częściach gładkich jest najwyżej $16\cdot30\cdot1000$. Jego trzecia pochodna może skakać w $-L,0,L$ o najwyżej $2\cdot8\cdot30\cdot1000$. Po czterech całkowaniach przez części suma kosztów jest mniejsza niż $10^{10}$, co daje (3). Ten sam rachunek z innymi stałymi zapewnia zanik funkcji całkowitej $h$ jak $O((1+|\Re t|)^{-4})$ w każdym ustalonym pasie poziomym, wymagany przez wzór jawny.

Z faktoryzacji Hadamarda zgrupowanej przez symetrię względem $1/2$ mamy

$$
 \sum_\rho\frac{2-\Re\rho}{(2-\Re\rho)^2+\gamma^2}
 =\frac{\xi'(2)}{\xi(2)}
 =\frac32-\frac{\log\pi+\gamma_E}{2}+\frac{\zeta'(2)}{\zeta(2)}<\frac32.
$$

Dla $|\gamma|\ge2$ wyraz jest co najmniej $1/(2\gamma^2)$. Gdy $|\gamma|>U$, każda z częstości $\gamma\pm jT$, $0\le j\le4$, ma moduł co najmniej $|\gamma|/21$. Stąd

$$
 \sum_{|\gamma|>U}|\Re h(\gamma-i\mu)|
 \le 5\cdot10^{10}\cdot21^4\frac3{U^2}<10^{-7}.
$$

W pierwszym wierszu żadnego odcięcia nie potrzeba. W pozostałych $U\ge12\,810\,000\,000\,000$.

## 4. Wzór jawny i koszt składowej stałej

Niech $\psi=\Gamma'/\Gamma$,

$$
 J(v)=\int_{\mathbb R}
 \left(\Re\psi(1/4+i(t+v)/2)-\log\pi\right)B(t)\frac{dt}{2\pi}.
$$

W konwencji §1 wzór Guinand–Weila przyjmuje postać

$$
 \begin{aligned}
 \sum_\rho\Re h(\gamma-i\mu)
 &=4\int_0^L G_L(u)\frac{\cosh(u/2)}{\cosh(du)}P(Tu)\,du\\
 &\quad +J(0)+\sum_{j=1}^4c_jJ(jT)-\mathcal P,\\
 \mathcal P&=2\sum_{n\ge2}\frac{\Lambda_{\rm vM}(n)}{\sqrt n}
 \frac{G_L(\log n)}{\cosh(d\log n)}P(T\log n).
 \end{aligned}
 \tag{4}
$$

Rzeczywiście, w konwencji źródła $\widehat h(x)=2\pi b(2\pi x)P(2\pi Tx)$. Liczymy obie rzędne i krotności.

Dla rozważanego zera i jego trzech odbić zostawiamy przesunięcie do częstości zero z wyrazu $c_1\cos(Tu)$. Pozostałe składowe do $U$ są nieujemne przez §1. Ponieważ $1/2-\delta\le\mu\le d$, mamy dla $u\ge0$

$$
 \frac{\cosh(\mu u)}{\cosh(du)}
 =e^{(\mu-d)u}\frac{1+e^{-2\mu u}}{1+e^{-2du}}\ge e^{(e-\delta)u}.
$$

Lewa strona (4) jest więc co najmniej $4c_1\int_0^L G_L(u)e^{(e-\delta)u}\,du-10^{-7}$.

W pierwszej całce po prawej iloraz $\cosh(u/2)/\cosh(du)$ jest rosnący w słabym sensie i najwyżej $e^{eu}<10$. Zatem jego iloczyn z malejącą $G_L$ ma wahanie całkowite najwyżej 20. Całkując wyrazy kosinusowe przez części otrzymujemy łączny koszt najwyżej $4\sum c_j20/(jT)<10^{-7}$. Wyraz stały ograniczamy z góry przez $4\int_0^L G_L(u)e^{eu}\,du$.

## 5. Granice dla gammy i potęg liczb pierwszych

Miara $B(t)dt/(2\pi)$ jest symetrycznym prawdopodobieństwem z drugim momentem $d^2+426/(43L^2)<1$. Z reprezentacji całkowej $\psi$ po podstawieniu zmiennej $2u$ i uśrednieniu dostajemy

$$
 J(0)=-\gamma_E-\log\pi+
 2\int_0^\infty\frac{e^{-2u}-e^{-u/2}G_L(u)/\cosh(du)}{1-e^{-2u}}du .
$$

Wymianę uzasadnia drugi moment przy zerze i zanik wykładniczy w nieskończoności. Zastąpienie $d$ przez $1/2$ zwiększa prawą stronę lub zostawia ją bez zmian. Przy $G_L=1$ w tej ostatniej całce z czynnikiem 2 otrzymujemy $-1-2\log 2$ po podstawieniu $v=e^{-u}$. Zmiana od $1$ do $G_L$ kosztuje najwyżej
$20 L^{-2}\int_0^\infty u^2 e^{-u}/(1-e^{-2u})\,du<60/L^2$
przez szereg geometryczny. Zatem $J(0)<-4.10$.

Dla $x>0$ mamy $\Re\psi(x+iy)\le \frac12\log(x^2+y^2)+1/x$. W granicy $\log N-\sum_{j<N}(x+j)/((x+j)^2+y^2)$ porównujemy sumę z całką. Nadwyżka całki nad sumą lewych prostokątów jest najwyżej łącznym wzrostem funkcji podcałkowej, czyli najwyżej $1/x$. Przesunięcie argumentu o $10^6$ w prawo zwiększa część rzeczywistą $\psi$ przez rekurencję. Z wklęsłości logarytmu i granicy drugiego momentu wynika

$$
 J(jT)\le\log\frac{jY}{2\pi}+10^{-6}
 +\frac{4(10^6+1)^2+1}{2H^2}<\log\frac{jY}{2\pi}+2\cdot10^{-6}.
 \tag{5}
$$

W $\mathcal P$ składniki są nieujemne, a $d\le1/2$. Dla $p=2,3,5,7$ i $v=T\log p$ zatrzymujemy potęgi do ósmej. Ich wkład dla każdego $p$ jest co najmniej

$$
 \sum_{l=1}^8\frac{4\log p}{p^l+1}
 \left(1-5(l\log p/135)^2\right)P(lv).
$$

Dla dowolnego $v$ liczby te przekraczają odpowiednio $0.70,0.26,0.07,0.03$, co daje $\mathcal P>1.06$. [Skrypt](check_lambda_XIII.py) certyfikuje te cztery nierówności w bazie Bernsteina. Podstawiamy $\cos(ljv)=T_{lj}(2y-1)$ z wielomianem Czebyszewa, $0\le y\le1$. Każdą wagę przed nieujemnym $P$ zaokrąglamy w dół. Po odjęciu żądanej stałej wszystkie współczynniki Bernsteina stopnia 32 są dodatnie po podziałach na połowy. Współczynnik o numerze $k$ wielomianu $\sum a_i y^i$ to $\sum_{i\le k}a_i {k\choose i}/{32\choose i}$. Wystarczyło odpowiednio 5, 3, 3 i 3 końcowych odcinków.

## 6. Sprzeczność i kontrola liczbowa

Z (4)–(5) wynika koniecznie

$$
 \begin{aligned}
 4\int_0^L G_L(u)(c_1e^{(e-\delta)u}-e^{eu})\,du
 &\le -4.10-1.06+10^{-5}\\
 &\quad+\sum_{j=1}^4 c_j\left(\log\frac{jY}{2\pi}+2\cdot10^{-6}\right).
 \end{aligned}
 \tag{6}
$$

Dodatek pokrywa ogon zer i wyrazy oscylacyjne. W każdym wierszu §2 lewa strona **przekracza** prawą z zapasem ponad $0.08$. Wobec tego hipotetyczne zero nie istnieje w rozważanym zakresie. Pierwszy wiersz uzasadnia przesłankę drugiego, dalej postępujemy tak samo.

Kontrola (6) używa tylko ułamków. Po podstawieniu $z=u/L$ bierzemy dolny wielomian Taylora stopnia 19 dla pierwszej eksponenty. Dla drugiej używamy górnej granicy z wielomianu stopnia 20 i poprawki $5(eL)^{21}/21!$, bo $eL\le1.5$ i $\int_0^1G_L(Lz)dz\le1$. Każdą całkę wielomianową obliczamy dokładnie. Logarytmy liczymy po redukcji do $[1,2]$ przez 25 wyrazów szeregu dla $2\operatorname{artanh}((x-1)/(x+1))$ z resztą geometryczną. Używamy wzoru Machina na $\pi$ i dolnej granicy $\sum_{j=1}^{4096}1/j-\log4097$ dla $\gamma_E$.

## 7. Od kąta do całego wiersza przez macierz trójdiagonalną

Z [VI §1](LAMBDA_VI.md) mamy iloczyn $F(z)=\prod(1+xz)$, gdzie $x=1/(4(\gamma-i\mu)^2)$ dla zer z $\gamma>0$. Iloczyn jest bezwzględnie zbieżny lokalnie jednostajnie. Z (2)

$$
 \theta=|\arg x|=2\arctan(|\mu|/\gamma)<b_0/H.
$$

Pojedynczy dodatni $x$ daje górną macierz dwudiagonalną z dodatnimi wpisami na obu przekątnych. Para sprzężona o module $R$ daje górną macierz Toeplitza z trzema przekątnymi $1,2R\cos\theta,R^2$. Po przesunięciu numeracji kolumn o jeden jest ona częścią dwustronnej macierzy trójdiagonalnej z przekątną środkową $2R\cos\theta$ i sąsiednimi $1,R^2$.

Kolejny główny blok długości $l$ ma wyznacznik $K_l$ spełniający $K_0=1,\ K_1=2R\cos\theta$ i

$$
 K_l=2R\cos\theta\,K_{l-1}-R^2 K_{l-2}
 =R^l\frac{\sin((l+1)\theta)}{\sin\theta}.
$$

Jest zatem dodatni dla $l\le r$, gdy $(r+1)\theta<\pi$.

Każdy minor rzędu do $r$ jest nieujemny. Aby to zobaczyć, porównujemy rosnące listy wierszy i kolumn. Jeżeli są identyczne, dzielimy je na maksymalne kolejne bloki. W przeciwnym razie w pierwszym miejscu rozbieżności $s$ przyjmujemy przez transpozycję $i_s<j_s$. W pierwszych $s$ wierszach wszystkie wpisy w kolumnach po $s$ są zerowe, a w kolumnie $s$ może być niezerowy tylko ostatni z tych $s$ wpisów. Wyłączamy zatem poprzedni minor główny, pojedynczy wpis i minor końcowy. Dalsza redukcja jest indukcyjna.

Macierz współczynników iloczynu jest iloczynem górnych macierzy Toeplitza. Aby uzyskać ściśle dodatni wkład do $D(n,r)/\beta_0^r$, w pierwszych $n$ czynnikach przesuwamy cały zestaw $r$ kolejnych indeksów o 1, a potem zostawiamy go na miejscu. Dla pary przesunięcie daje $K_r>0$, dla pojedynczej litery $x^r>0$. Wszystkie pozostałe wkłady są nieujemne przez wzór Cauchy’ego–Bineta. Czynników jest nieskończenie wiele, więc dla ustalonego $n$ dodatnia dolna granica utrzymuje się w granicy. Dla $n=0$ wystarcza trójkątność.

Dla $r=9\,571\,776\,972\,686$ certyfikat sprawdza
$(r+1)b_0<\pi H<(r+2)b_0$.
To gwarantuje wynik w całym zadeklarowanym pasie. Druga nierówność określa zakres tego oszacowania, nie znak następnego wiersza.
