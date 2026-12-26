# Lambda VIIc. Pierwsze litery i oszacowanie masy ujemnych składników

26 grudnia 2026 · Λ.F9, H4, H6 · dodatkowy wniosek do recenzji

**Twierdzenie.** W normalizacji [VI](LAMBDA_VI.md) zachodzi

$$
\boxed{D(n,r)>0\quad\text{dla}\quad
0\le n\le12\,363\,153\,437\,128,\qquad r\ge1.}
$$

Daje to 91 kolejnych pełnych kolumn względem [VIIb](LAMBDA_VIIb.md). Próg jest o 10 mniejszy od liczby zer z weryfikacji Platta i Trudgiana. Wynik nie zakłada RH. Dowód wykorzystuje VIIb (1), jawne oszacowanie argumentu dzeta, obszar wolny od zer i dokładniejszy rachunek faz. [Skrypt wymierny](check_lambda_VIIc.py) kontroluje stałe.

## 1. Wybór alfabetu i liczenie par

Niech $H=3\,000\,175\,332\,800$, $P=12\,363\,153\,437\,138$, $n_*=P-10$. Korzystamy z [Platt–Trudgian, tw. 1](https://arxiv.org/pdf/2004.09765#page=2) dla $N(H)\ge P$ i położenia wszystkich tych zer na prostej. Ustawiamy ich dodatnie wysokości w porządku niemalejącym z krotnościami. Do $X$ wybieramy **pierwsze** $n_*$ liter $x_i=\gamma_i^{-2}$. Wystarczy wykazać dodatniość $s_\lambda(z)$ dla $\ell(\lambda)\le n_*$, jak w VIIb.

Dla $T_0=30\,610\,046\,000$ oraz $T_0\le t\le H+50$ używamy [Bellotti–Wong, tw. 1.4 i tablica 2, wiersz trzeci](https://arxiv.org/pdf/2412.15470#page=23). Dla $t$ poza rzędnymi zer daje to (zaokrąglamy stałą 2.89916 w górę)

$$
|S(t)|\le0.11200\log t+0.12567\log\log t+2.8992.
$$

Ze wzoru (5.1) tej pracy, $G(t)=t\log(t/(2\pi e))/(2\pi)$ i $|g(t)|\le1/(25t)$ z ich s. 9 mamy $N(t)=G(t)+7/8+S(t)+g(t)/2$. Na brzegu skoku stosujemy granice jednostronne. Ponieważ

$$
P-1.776<G(H)<P-1.775,\qquad
G'(H)<4.28,\qquad G'(H+50)<4.29,
$$

dostajemy

$$
N(t)>G(t)-5.665,\qquad N(H+s)-P<5.64+4.29s\quad(0\le s\le50).
\tag{1}
$$

Niech $a=4.28$. Dla $i=0,\ldots,n_*-1$ zachodzi

$$
\gamma_{n_*-i}\le H-0.714-(i+1/2)/a.
\tag{2}
$$

Istotnie prawa strona $t$ przekracza $T_0$ nawet dla ostatniego $i$. Ponieważ $G(t)\ge G(H)-a(H-t)$, mamy $N(t)>P-1.776-5.665-0.714a-i-1/2>P-11-i$. Całkowitość daje $N(t)\ge P-10-i=n_*-i$, także gdy wysokości się powtarzają. Nie używamy równości $N(\gamma_j)=j$.

Rozważmy pary nierzeczywiste o $H<T=|\rho-1/2|\le H+50$, uporządkowane według niemalejącego $T$ z krotnościami. Dla $j$-tej pary połóżmy

$$
D=T-H+0.714,\qquad D_j=0.714+\max(0,(2j-5.64)/4.29).
$$

Tu $D$ bez argumentów jest odległością pomocniczą. Każda para daje dwa zera o dodatnich rzędnych większych niż $H$ i nie większych niż $T$. Z (1) wynika $D\ge D_j$. Z [Mossinghoff–Trudgian–Yang, tw. 1.3](https://arxiv.org/pdf/2212.06867#page=3) i symetrii względem prostej krytycznej mamy

$$
\theta=2\arcsin(|\Re\rho-1/2|/T)
\le \frac{1.0001}{T}\left(1-\frac2{5.558691\cdot29}\right)<\frac{0.988}{T},
\tag{3}
$$

bo $\log\gamma<29$ w tym zakresie, a mnożnik 1.0001 dla arcsin wystarcza jak w VIIb.

## 2. Sumowanie przez parzystość

Pracujemy z alfabetami skończonymi zawierającymi $X$ i pełne pary. Używamy praw warunkowych z [VII §2](LAMBDA_VII.md) i [audytu VII §2](AUDYT_VII.md). Po ustaleniu kształtów pozostałych par, przed przemnożeniem przez moduł czynnika danej pary, piszemy

$$
C=\frac{\sin((d+1)\theta)}{(d+1)\sin\theta},\quad C_+=\max(C,0),\quad C_-=\max(-C,0).
$$

Dla każdej pary będziemy dowodzić $\mathbb E C_-\le q_j\mathbb E C_+$ z $\sum q_j<1$, jednostajnie w pozostałych kształtach. W prawie $P_*$ po przemnożeniu przez moduły wszystkich czynników oznacza to, że warunkowe prawdopodobieństwo znaku ujemnego jest co najwyżej $q_j$ razy prawdopodobieństwo dodatniego. W dowolnej konfiguracji z nieparzystą liczbą znaków ujemnych można wskazać przynajmniej jeden ujemny czynnik, dla którego liczba pozostałych ujemnych jest parzysta. Sumując po takich wskazaniach, dostajemy

$$
P_*(\mathrm{nieparzysta})\le\sum_j q_j P_*(\mathrm{parzysta}).
$$

Zatem stosunek sumy ze znakami do sumy modułów jest co najmniej $(1-\sum q_j)/(1+\sum q_j)$. Nie wymagamy niezależności par. Indeks $j$ dla bliskich par można brać z pełnej uporządkowanej listy, nawet gdy w danym obcięciu nie wszystkie występują.

## 3. Pierwsze cztery pary

Niech $W_i=(\gamma_i/T)^2/(1-(\gamma_i/T)^2)^2$. Dla różnicy wykładników $Z=M_1-M_2$ warunkowe prawo przy ustalonym kształcie $(b+d,b)$ jest jednostajne na $-d,-d+2,\ldots,d$. Obie strony VIIb (1) są parzyste w $v$, mają wartość 1 w zerze i są analityczne w pobliżu zera. Z porównania współczynników drugiego rzędu oraz uśredniania po kształtach dostajemy

$$
\mathbb E Z^2\le2\sum_i W_i,\qquad
\mathbb E[(d+1)^2]=1+3\mathbb E Z^2,\qquad
W_{n_*-i}\le \frac{T^2}{4(D+(i+1/2)/a)^2}.
\tag{4}
$$

Wprowadzamy $Y=((d+1)\theta)^2$. Dla funkcji wypukłej na przedziale jej wartość w środku jest najwyżej średnią z całki. Stosując to na kolejnych przedziałach długości $1/a$ do funkcji $x^{-2}$, po wydzieleniu pierwszych pięciu wyrazów, otrzymujemy

$$
\mathbb E Y\le 0.988^2\left[\frac1{H^2}+\frac32
\left(\sum_{i=0}^4 \frac1{(D_j+(i+1/2)/a)^2}+\frac{a}{D_j+5/a}\right)\right]<M_j.
$$

W tabeli podajemy stałe wystarczające do kontroli obu znaków.

| Numer pary | $M_j$ | $c_j$ | $q_j$ |
|---|---:|---:|---:|
| 1 i 2 | 8,71 | 0,029 | 0,308 |
| 3 | 7,81 | 0,0245 | 0,209 |
| 4 | 4,95 | 0,0173 | 0,086 |

Dla $f(y)=\sin(\sqrt y)/\sqrt y$, $f(0)=1$, w każdym wierszu mamy

$$
t f(y)+c_j(y-M_j)\ge0
\qquad(y\ge0,\quad t\in\{1,q_j\}).
\tag{5}
$$

Dla $y\ge25$ wystarczy $f(y)\ge-1/5$. Na $[0,25]$ zastępujemy $f$ przez dolny wielomian $\sum_{k=0}^9(-y)^k/(2k+1)!$. Reszta jest nieujemna z kryterium Leibniza zastosowanego do ogona. Dla każdego z 250 odcinków długości $1/10$ skrypt sprawdza dodatniość wszystkich współczynników w bazie Bernsteina stopnia 9 na tym odcinku. Rachunek jest wymierny. Wystarcza to dla wszystkich punktów, gdyż baza składa się z funkcji nieujemnych o sumie 1.

Przy $f(Y)\ge0$ stosujemy (5) z $t=q_j$, a przy $f(Y)<0$ z $t=1$. Otrzymujemy $q_j f(Y)_+-f(Y)_-\ge c_j(M_j-Y)$. Po uśrednieniu i pomnożeniu przez $\theta/\sin\theta>0$ wynika żądana nierówność z §2. Suma pierwszych czterech $q_j$ wynosi 0,911.

## 4. Kolejne pary do wysokości H + 50

Przy $j\ge5$ mamy $D\ge D_j>1.73$. Z (4) bez wydzielania wyrazów dostajemy $\sum W_i\le T^2a/(4D)$. Ponieważ $C=\mathbb E(\cos(\theta Z)\mid b,d)$, mamy

$$
\mathbb E C_+\ge\mathbb E C\ge 1-\theta^2\sum W_i>1-1.046/D.
$$

Do kontroli licznika wybieramy $v=1.25D/T<10^{-9}$, zatem $e^v(\gamma_i/T)^2<1$ na mocy (2) i $1-z\le e^{-z}$. Niech $b_*=1.251/2$. Z VIIb (1) i $2(\cosh v-1)\le (1.251D/T)^2$ wynika

$$
\log\mathbb E e^{vZ}
\le\sum_{i=0}^{n_*-1}-\log\left(1-\frac{(b_*D)^2}{(D+(i+1/2)/a)^2}\right)
\le aD\int_1^\infty -\log(1-b_*^2/u^2)\,du<1.806D.
$$

Użyliśmy tej samej nierówności środka przedziału. Wypukłość wynika z szeregu o dodatnich współczynnikach w $u^{-2}$. Całka wynosi $(1+b_*)\log(1+b_*)+(1-b_*)\log(1-b_*)$, np. przez różniczkowanie w $b_*$ i wartość 0 przy $b_*=0$.

Przy kształcie o ujemnym $C$ połóżmy $s=(d+1)\theta\ge\pi$ i $k=v/\theta$. Z sumy geometrycznej

$$
\frac{C_-}{\mathbb E(e^{vZ}\mid b,d)}
=\frac{|\sin s|\sinh v}{\sin\theta\sinh(ks)}
\le\frac{2}{e}\frac{\sinh v}{v}\frac{\theta}{\sin\theta}
\frac{e^{-\pi k}}{1-e^{-2\pi k}}<0.74 e^{-\pi k}.
$$

Użyto $|\sin s|\le s-\pi$, $k(s-\pi)e^{-k(s-\pi)}\le1/e$ oraz $\pi k>6$. Dla dodatniego lub zerowego $C$ nierówność z prawą stroną pozostaje prawdziwa. Stąd $\mathbb E C_-<0.74e^{-2.15D}$. Można wziąć $q_j=0.74e^{-2.15D_j}/(1-1.046/D_j)$. Sumując szereg geometryczny z pierwszym wykładnikiem dla 1,73 i krokiem $2/4.29$ oraz z najmniejszym mianownikiem, otrzymujemy $\sum_{j\ge5,\ T\le H+50}q_j<0.074$.

## 5. Pozostały ogon

Dla $T>H+50$ stosujemy VIIb §§2–3 z $U=H-0.714$. Warunek $\gamma_i\le U$ wynika z (2). Teraz $\Delta=T-U>50$, więc wszystkie ograniczenia wykorzystujące $\Delta\ge20$ pozostają ważne. Wystarczają $\mathbb E C_-\le\epsilon_j$ oraz $\mathbb E C_+\ge(1-\epsilon_j)/400$ dla $\epsilon_j=20e^{-0.97\Delta}$. Na przedziałach jednostkowych od $H+50$ do $2H$ stosujemy ograniczenie 40 par, a od $2H$ szereg z VIIb. Stąd

$$
\sum\epsilon_j\le 20\cdot40\cdot2\cdot10^{-18}
 +60H^2\frac4{10^{40}-4},\qquad
\sum_{T>H+50} q_j\le\frac{400\sum\epsilon_j}{1-\sum\epsilon_j}<0.001 .
$$

Łącznie $\sum q_j<0.911+0.074+0.001=0.986$. Dolne ograniczenie z §2 mnożymy przez co najmniej $s_\lambda(X)>0$ i przechodzimy do granicy po skończonych alfabetach tak jak w VII. Wynik nie daje kontroli kolumn $n>n_*$. Nie przesądza też, czy występuje pierwsza para poza prostą krytyczną.

## Odtworzenie

Uruchomić `python -B check_lambda_VIIb.py` i `python -B check_lambda_VIIc.py` w katalogu zawierającym także `check_lambda_VII.py`. Dwa testy używają wyłącznie standardowej biblioteki Pythona, liczb wymiernych i jawnych reszt szeregów. Nie wykonują ponownie zewnętrznej weryfikacji zer. Obliczeniowy fragment (5) stanowi część dowodu.
