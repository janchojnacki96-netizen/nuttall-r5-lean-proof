# Lambda VII. Pełne kolumny D(n,r) przez warunkowanie na pozostałych parach

26 grudnia 2026 · Λ.F9, H4, H6 · dowód analityczny do recenzji

**Twierdzenie 1.** Dla definicji z [VI §1](LAMBDA_VI.md), bez zakładania RH,

$$
\boxed{0\le n\le11\,464\,000\,000\,000,\qquad r\ge1
\quad\Longrightarrow\quad D(n,r)>0.}
\tag{1}
$$

Ważna jest dowolność $r$. W tym zakresie nie zostaje luka między małymi rzędami a ogonem z VI. Dowodzimy mocniej dodatniości wszystkich funkcji Schura o długości do wskazanej granicy w alfabecie zer. Wykorzystujemy skończone twierdzenie Platta i Trudgiana oraz jawne oszacowanie liczby zer. Nie korzystamy z asymptotyki zmieniającej kolejność granic $n,r$.

Pomysł wyboru par i zmiennych geometrycznych rozwija [klin Schura z PR #248, §§2.1 i 2.4](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/54b2afb71e8406d96db9785479433765a9cb75b8/papers/clpec-right-edge-2n/Klin_Schura.md). Tu dla każdej pary ustalamy kształty **wszystkich pozostałych par**. Pozwala to odnieść ujemną część do sumy modułów po wprowadzeniu faz. Dzięki temu nie tracimy oszacowania na iloczynie dużej liczby małych dodatnich czynników.

## 1. Alfabet i lemat o jednej literze

Niech $\rho=\beta+i\gamma$ przebiega zera z $\gamma>0$ z krotnościami, $T_\rho=|\rho-1/2|$ i $z_\rho=-(\rho-1/2)^{-2}$. Z [VI (1)](LAMBDA_VI.md) i dualnego wzoru Jacobiego–Trudiego wynika

$$
4^{nr}\beta_0^{-r}D(n,r)=s_{(r^n)}(z).
$$

Czynnik 4 pochodzi z $z_\rho=4a$ w notacji VI. Wystarczy pracować na skończonym alfabecie i przejść do granicy, gdyż $\sum|z_\rho|<\infty$ z IV (1). Każdy ustalony wielomian Schura zbiega absolutnie, np. przez majorantę $(\sum|z_\rho|)^{|\lambda|}$ z definicji tablicowej. W tym rozdziale $\lambda$ oznacza partycję.

**Lemat 1.** Wybierzmy $n$ dodatnich liter $X=(x_1,\ldots,x_n)$, dodatkowe dodatnie litery $Z$ i jedną literę $0<y<\min X$. Niech $\ell(\lambda)\le n$. Losujemy jednomian w $s_\lambda(X,Z,y)$ proporcjonalnie do wartości, z uwzględnieniem współczynnika. Dla wykładnika $M$ litery $y$ i $1\le u<\min_i x_i/y$ mamy

$$
\mathbb E u^M\le \prod_{i=1}^n\frac{1-y/x_i}{1-uy/x_i}.
\tag{2}
$$

**Dowód.** Rozwinięcie na alfabetach względem $Z$ daje mieszaninę rozkładów z $s_\mu(X,y)$ dla $\mu\subseteq\lambda$. Wolno więc pominąć $Z$ i zastąpić $\lambda$ przez dowolną taką $\mu$. Niech $R=\mu_1$ (dla pustej partycji $R=0$) i $\eta=(R-\mu_n,\ldots,R-\mu_1)$. Współczynnik $y^k$ to suma $s_\tau(X)$ po $\tau\subseteq\mu$ z poziomym paskiem $\mu/\tau$ rozmiaru $k$. Dopełnienie w prostokącie i odwrócenie porządku daje

$$
[y^k]s_\mu(X,y)
=(\prod_i x_i)^R\sum_{\substack{\zeta/\eta\ \mathrm{poziomy\ pasek}\\
|\zeta|-|\eta|=k,\ \zeta_1\le R}}s_\zeta(X^{-1}).
$$

Dopełnienie to tożsamość z ilorazu alternant, a kształty dłuższe niż $n$ wnoszą zero. Po usunięciu warunku $\zeta_1\le R$ suma jest równa $s_\eta(X^{-1})h_k(X^{-1})$ przez regułę Pieriego.

Rozpatrzmy jej bijekcję. Do półstandardowej tablicy kształtu $\eta$, losowanej według $X^{-1}$, wstawiamy wierszowo niemalejące słowo z $G_i$ kopiami litery $i$. Zmienne $G_i$ są niezależne od siebie i od tablicy, z prawdopodobieństwami $(1-q_i)q_i^k$ dla $k\ge0$, gdzie $q_i=y/x_i$. Wstawianie jest odwracalne dla ustalonego paska przez usuwanie jego pól od prawej. Zachowuje krotności liter. Wynika stąd, że $M$ ma rozkład $\sum_i G_i$ pod warunkiem $E=\{\zeta_1\le R\}$.

Przy ustalonej tablicy długość pierwszego wiersza nie maleje po dodaniu liter do słowa z zachowaniem porządku. Istotnie pierwszy wiersz po wstawieniach ma długość najdłuższego niemalejącego podciągu w konkatenacji starego pierwszego wiersza ze słowem. W algorytmie podmiany pierwszego wpisu ściśle większego od wstawianego wpis na pozycji $j$ jest minimalnym możliwym końcem podciągu długości $j$, co daje ten fakt indukcyjnie. Zdarzenie $E$ jest więc malejące. Mnożenie wag przez $u^{\sum G_i}$ zmienia parametry na $u q_i$ i daje czynnik po prawej stronie (2). Pozostały iloraz prawdopodobieństw $\Pr_{u q}(E)/\Pr_q(E)$ jest najwyżej 1 przez sprzężenie geometrycznych zmiennych tymi samymi kwantylami. Mianownik jest dodatni, bo słowo może być puste. To dowodzi (2).

## 2. Znak po ustaleniu innych par

Niech $X$ będzie jak w lemacie, poza nim mamy dowolne litery dodatnie i pary $y_j e^{\pm i\theta_j}$, $0<\theta_j<\pi$, $y_j<\min X$. Stosujemy rozgałęzienie Littlewooda–Richardsona dla każdej pary. Dla kształtu $(b+d,b)$ jej wartość po podzieleniu przez wartość na modułach wynosi

$$
C_j(d)=\frac{\sin((d+1)\theta_j)}{(d+1)\sin\theta_j}.
$$

Wynika to z sumy $d+1$ jednomianów $(xy)^b x^l y^{d-l}$, $0\le l\le d$. Stąd $|C_j|\le1$. Oznaczmy przez $P$ prawo kształtów par przy wagach na modułach, a przez $P_*$ prawo po przemnożeniu wag przez $\prod_j|C_j|$ i ponownym unormowaniu. Suma bezwzględnych wag $B$ jest dodatnia, bo wybór pustych kształtów wszystkich par daje co najmniej $s_\lambda(X)>0$.

Ustalmy wszystkie kształty poza $j$ z dodatnim prawdopodobieństwem. **Przed** wprowadzeniem $|C_j|$ otrzymujemy dla pary mieszaninę rozkładów z $s_\mu(X,Z,y_j,y_j)$, $\mu\subseteq\lambda$, gdzie $Z$ to pozostałe dodatnie litery. Rzeczywiście rozwijamy najpierw względem wszystkich innych par. Dla ustalonych ich kształtów współczynniki przy $s_\mu$ są nieujemne przez regułę Littlewooda–Richardsona. Wagi bezwzględne innych par są stałe. Po oznaczeniu jednej litery pary i rozwinięciu jej jednomianów przy ustalonych $b,d$ jej wykładnik $M$ jest jednostajny na $\{b,\ldots,b+d\}$. W (2) druga litera może wejść do $Z$.

Zatem przy $L\ge1$ i $1<u<\min_i x_i/y_j$ spełniającym $u\ge 1+1/(\lceil L\rceil+1)$ mamy dla tego warunkowego prawa przed wprowadzeniem $|C_j|$

$$
\Pr(d\ge L)\le
(\lceil L\rceil+1)u^{-\lceil L\rceil}
\prod_{i=1}^n\frac{1-y_j/x_i}{1-u y_j/x_i}.
\tag{3}
$$

Istotnie $\mathbb E(u^M\mid b,d)\ge u^d/(d+1)$, a prawa strona tego ostatniego oszacowania rośnie dla $d\ge\lceil L\rceil$. Gdy $C_j(d)\ge c>0$ dla $d<L$, a (3) daje ograniczenie $\epsilon_j<1$, w prawie $P_*$ dostajemy

$$
P_*(C_j<0\mid\text{pozostałe kształty})\le
\frac{\epsilon_j}{c(1-\epsilon_j)}.
$$

Licznik korzysta z $|C_j|\le1$, mianownik z dobrego zdarzenia. To działa bez niezależności par. Na mocy nierówności sumy

$$
s_\lambda(z)\ge B\left(1-2\sum_j\frac{\epsilon_j}{c(1-\epsilon_j)}\right).
\tag{4}
$$

Wystarczy oszacować sumę jednostajnie po skończonych obcięciach, bez globalnego szacowania iloczynu dodatnich ilorazów sinusowych.

## 3. Wybór rzeczywistych liter

Niech $H=3\cdot10^{12}$, $a=0.93$, $U=aH$. Z [Platt–Trudgian, twierdzenie 1](https://arxiv.org/pdf/2004.09765) wszystkie zera do wysokości $H$ leżą na prostej. Dla
$G(t)=t\log(t/(2\pi e))/(2\pi)$ oraz liczby zer $N(t)$ z dodatnią częścią urojoną co najwyżej $t$, liczonej z krotnościami, [Hasanalizade–Shen–Wong, wniosek 1.2](https://arxiv.org/pdf/2107.06506) (z [korektą stałej do 9.4925, Bellotti–Wong, s. 2, przypis 1](https://arxiv.org/pdf/2412.15470#page=2)) daje

$$
|N(t)-G(t)|\le 0.1038\log t+0.2573\log\log t+9.4925\quad(t\ge e).
$$

Na $[3,H]$ prawa strona jest mniejsza niż 14. Stąd $N(U)\ge G(U)-14>11\,464\,000\,000\,000$. Wybieramy $n$ dowolnych spośród tych zer, więc $x_i=\gamma_i^{-2}$. Każda nierzeczywista litera ma $T=T_\rho>H$, $y=T^{-2}$ oraz
$\theta=2\arcsin(|\beta-1/2|/T)\le1.0001/T$.

Potrzebujemy dokładnej sumy zamiast mnożenia przez najgorszy iloraz wag. Dla $w(t)=t^2/(H^2-t^2)$ mamy

$$
\sum_i \frac{y/x_i}{1-y/x_i}\le
\int_{(0,U]}w(t)\,dN(t)
\le 4.27H(\operatorname{artanh}a-a)+40w(U)<3.111H.
\tag{5}
$$

Na $[3,U]$ mamy $G'(t)\le4.27$. Przez części na $(3,U]$ błąd z $N-G$ wynosi co najwyżej $14(w(U)+w(3)+w(U)-w(3))$. Wkład do 3 to co najwyżej $N(3)w(3)\le12w(U)$, bo $N(3)\le G(3)+0.1038\log 3+0.2573\log\log 3+9.4925<12$. Całka z $w$ od zera do $U$ daje podany czynnik.

## 4. Jednostajny rachunek błędu

Bierzemy $u=1+10^{-4}$, $L=3.13T$. Dla każdej litery $q_i=y/x_i\le a^2$, więc $u q_i<1$. Używając $-\log(1-z)\le z/(1-z)$ dla $0\le z<1$ i (5), dostajemy

$$
\log\prod_i\frac{1-q_i}{1-uq_i}
\le\frac{10^{-4}\cdot 3.111H}{1-10^{-4}w(U)}.
$$

Ponieważ $\log(1+h)\ge h-h^2/2$ dla $h\ge0$, (3) daje

$$
\epsilon_j\le (3.13 T+2)\exp(-1.6\cdot10^{-6}T)\le e^{-10^{-6}T}.
$$

Ostatnia nierówność wynika z $\log(4T)\le0.6\cdot10^{-6}T$ dla $T\ge H$. Przy $d<L$ mamy $(d+1)\theta<3.131$ i $C_j(d)\ge\sin(3.131)/3.131>1/400$ przez monotoniczność sinusa kardynalnego na $(0,\pi)$. Wystarczy więc $c=1/400$.

Na przedziale $kH\le T<(k+1)H$ dla $k\ge1$ liczba par jest co najwyżej $N((k+1)H)\le ((k+1)H)^2$, co wynika bezpośrednio z podanego oszacowania $N$. Stąd

$$
\sum_j\epsilon_j\le H^2\sum_{k\ge1}(k+1)^2e^{-3\,000\,000 k}
<10^{-10}.
$$

Wystarczy $(k+1)^2\le4^k$ i $e^{-3\,000\,000}<10^{-40}$. W (4) nawias jest większy niż $1/2$. Granica po skończonych alfabetach zachowuje dolne ograniczenie $s_\lambda(X)/2>0$. Przypadek $n=0$ jest trójkątny. To kończy dowód (1).

## 5. Granica tego wniosku

Warunek (5) jest jednostronny. Przy kolejnych literach w pobliżu pierwszego możliwego nierzeczywistego modułu koszt geometryczny rośnie. Jeżeli któraś z $n$ niezbędnych liter jest mniejsza od $y$, parametr geometryczny może przekroczyć 1. Nie mamy uzasadnienia (2) w takim zakresie. Sam wynik nie wyklucza pierwszej pary poza zweryfikowaną wysokością.

[Skrypt](check_lambda_VII.py) sprawdza rachunek stałych wymiernymi oszacowaniami i testuje (2) na małych kształtach. Źródła klasycznej algebry funkcji Schura, w tym reguł Pieriego i Littlewooda–Richardsona, to R. P. Stanley, *Enumerative Combinatorics*, t. 2, rozdział 7, w tym [dodatek S. Fomina](https://math.berkeley.edu/~corteel/MATH249/08.0_pp_286_560_Symmetric_Functions.pdf) oraz [katalog funkcji symetrycznych](https://www.symmetricfunctions.com/schur.htm).
