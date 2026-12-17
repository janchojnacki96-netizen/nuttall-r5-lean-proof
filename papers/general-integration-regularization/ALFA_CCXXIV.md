# Alfa CCXXIV · klasy A i wszystkie możliwe przedziały granic częściowych

17 grudnia 2026 · [A8](ARCHIWUM_A.md) · [Podział](ALFA_CCVII.md) · [Granice](ALFA_CCVIII.md) · [Złożenie](ALFA_CCXVIII.md) · [Test](check_alfa_ccxxiv.py)

**Wynik skalarny.** W klasie (207.1) zbiór granic częściowych profilu jest zawsze całym przedziałem między liczbami z (208.1). Dla ustalonego $0<k<1/2$ każdy domknięty niepusty podprzedział $[L,H]\subset[B_k,\mathcal C(k)]$, również jednopunktowy, realizuje szereg dodatni złożony z pierwszej wagi i par o współczynnikach $+1,-1$. Przeniesienie tych zdań na $E_r$ jest warunkowe przez (218.1). Twierdzenie o samym profilu nie korzysta z analizy macierzowej.

## 1. Tabela zakresów

Piszemy $T=\log r$, $E_r=kT(m_f(r)-2r)/(2r)$, $B_k=\max(0,\pi(1-k)/2-1)$, $\mathcal C(k)=R_k(\sigma_k)$ z (77.3)–(77.4). Zachowujemy założenia wzrostu, stopni i dodatniości XXXV §1. Wszystkie wnioski o minimum w tabeli są **projektami przy wejściach analitycznych** wskazanych w ostatniej kolumnie.

| Dane | Granica $m_f(r)/r$ | Poprawka $E_r$ | Zakres i źródło |
|---|---|---|---|
| (176.1) tylko na wybranym ciągu | 2 na tym ciągu | $M_{\rm bl}(r)+o(1)$, granica dokładnie przy zbieżności tych wyników bloków | [CCXVIII](ALFA_CCXVIII.md), dowolne dopuszczalne cięcia |
| (207.1), czyli wykładnik liczności najwyżej 1 na całej półosi | 2 | $P(\log r)+o(1)$ z (207.4), obie granice (208.1), warunek zbieżności (208.2) lub $C_*=B_k$ | [CCVII](ALFA_CCVII.md)–[CCVIII](ALFA_CCVIII.md), (218.1) |
| Pełna $\Phi(t^k)$ | 2 | $\mathcal C(k)+o(1)$ | [LIV](ALFA_LIV.md) i §2 |
| Pary z §3 | 2 | dowolny przedział granic częściowych $[L,H]$ w dopuszczalnym zakresie | (207.1), (218.1) |
| $a_j=j^\delta$, współczynniki 1, $0<\delta<1$, $c=0,b_0=1$ | 2 | $\max(0,R_k(\min(\delta,\sigma_k)))+o(1)$ | [CCXIV](ALFA_CCXIV.md) dla $\delta\ge\sigma_k$, [CCXXV](ALFA_CCXXV.md) i [CCXXVI](ALFA_CCXXVI.md) poniżej progu, wzór (226.1) |
| Te same $j^\delta$ dla $\delta<\sigma_k$, współczynniki $1+d_j$ z (227.2) | 2 | $H+o(1)$ dla dowolnego wybranego $H\in(\mathcal M_k(\delta),\mathcal C(k)]$ | [CCXXVII](ALFA_CCXXVII.md), dowolnie mała suma przyrostów |
| Grupy (214.2), w szczególności po $\lceil e^{n/\delta}\rceil$ wag | 2 | $\mathcal C(k)+o(1)$ | [CCXIV §§2–3](ALFA_CCXIV.md), dolna granica sumy współczynników i szerokość grup są istotne |

W pierwszym wierszu przejście na pełny ciąg wymaga warunku na pełnym ciągu. W drugim wierszu (193.1) jest wystarczające, także dla (35.2), lecz z (207.1) nie wynika (193.1). Przy zaniku profilu (35.2) daje CCVI. Poza tabelą zostają m.in. dowolne konfiguracje o wykładniku liczności większym niż 1, dowolne współczynniki przy rozproszonych $j^\delta$ oraz $k\ge1/2$. Granica 2 nie ustala znaku pierwszego niezerowego wyrazu przy $E_r\to0$. Tym zajmuje się B.

## 2. Brak luk i przypadek theta

Dla każdego $\eta>0$ wyniki w (207.4) powyżej $B_k+\eta$ pochodzą z $u_i/T$ na zwartym podprzedziale $(0,1)$, a kara ma ograniczoną wartość. Dla tej samej komórki przy $|T'-T|\le 1$ położenie pozostaje na nieco większym zwartym przedziale, kara zmienia się o ograniczony czynnik. Pochodna wyniku po $T'$ jest ograniczona przez stałą zależną od $\eta$ przez (77.3) i różniczkowanie $T'e^{-T'}/v_{u_i/T'}$. Porównując od strony większego maksimum, dostajemy
$$
 |P(\log(r+1))-P(\log r)|\le\eta+C_\eta/r .
$$
Jeżeli oba wyniki są niskie, wystarcza $\eta$. Zatem przyrosty zanikają także po dodaniu $o(1)$. Przy każdym poziomie ściśle między dolną i górną granicą są dowolnie późne przejścia przez tę wartość, a błąd w pierwszym przekroczeniu znika. Daje to cały przedział, z końcami przez definicję granic.

W przypadku theta $a_j=\pi j^2$, $c=1,b_0=4$, $P_j(Y)=2a_j^2Y^2-3a_jY$. W (207.2) na pierwszym momencie każdy węzeł daje dokładnie
$$
 3a_j/a_j+2a_j^2(-1/a_j^2)=1.
$$
Zatem $D_i=0$ we wszystkich niepustych komórkach. Liczność jest $O(\sqrt X)$, a odstęp kolejnych $2\log j$ zanika. Wybieramy komórkę z $u_i/T\to\sigma_k$. Dostajemy pełne maksimum i współczynnik $2\mathcal C(k)/k$ w (54.1), dla $k=1/4$ w przedziale $(2.140416,2.140424)$ z LIV. Argument nie obejmuje $k=1$.

## 3. Jednoczesny wybór obu końców

Niech $u_n\to\infty$ z odstępem co najmniej 1, $u_{n+1}/u_n\to\rho\in[1,\infty]$. Dla $\gamma>0$ kładziemy $h_n=\exp(-\exp(\gamma u_n))$, dla $\gamma=0$ bierzemy $h_n=e^{-u_n}$. Piszemy $Y=e^{t^k}$ i
$$
 f=e^{-Y}+\sum_n\big(e^{-e^{u_n}Y}-e^{-e^{u_n+h_n}Y}\big).
$$
Funkcja jest dodatnia, $n(X)=O(1+\log X)$. W CCVII §2 wybieramy cięcia poza parami. Istotnie w otoczeniu dużego $u_n$ długość zakazana przez całą parę wraz z zapasem $e^{-3\sqrt j}$ jest $O(e^{-u_n})$, a przedział wyboru ma długość rzędu $1/u_n$. Każda późna niepusta komórka zawiera dokładnie jedną parę. Jej środek $w_n=u_n+O(1/u_n)$, moment zerowy znika, pierwszy wynosi $-h_n$. Są tylko dwa węzły. Zatem $D_n=-\log h_n$ i $g_n/w_n=\log(1+D_n)/w_n\to\gamma$. Wynik nie zależy od późniejszej zmiany cięć przez (207.3).

Dla $B_k<y<\mathcal C(k)$ niech $[a_y,b_y]$ będzie przedziałem $R_k\ge y$. Z (208.1) wynika
$$
 H=\mathcal M_k(\min(1,1/\gamma)),\quad
 L=\sup\big(\{B_k\}\cup\{y\in(B_k,H):\rho\, a_y<\min(b_y,1/\gamma)\}\big).
 \tag{224.1}
$$
Przy $\gamma=0$ kładziemy $1/\gamma=\infty$. Rzeczywiście lewe końce $I_n(y)$ podzielone przez $w_n$ dążą do $\max(1/b_y,\gamma)$, prawe są $w_n/a_y$. Przy ścisłej nierówności kolejne przedziały zachodzą na siebie od pewnego miejsca. Przy odwrotnej ścisłej nierówności między $n$ i $n+1$ pozostaje luka. Wszystkie wcześniejsze prawe końce są mniejsze lub równe $w_n/a_y$, a późniejsze lewe końce mają wspólne dolne ograniczenie $w_{n+1}(\max(1/b_y,\gamma)-o(1))$. Równość nie zmienia kresu, bo $a_y$ ściśle rośnie, $b_y$ maleje. Przy $\rho=\infty$ mamy $L=B_k$.

**Konstrukcja dla zadanych $L,H$.** Gdy $H>B_k$, wybieramy $\gamma=1/a_H$ z $a_{\mathcal C(k)}=\sigma_k$. Wówczas $H$ jest żądane. Dla $B_k<L<H$ bierzemy $\rho=a_H/a_L$, bo na $y<H$ mamy $b_y>a_H$. Dla $L=H$ bierzemy $\rho=1$, dla $L=B_k$ bierzemy $\rho=\infty$. Jeżeli $H=B_k$, wystarczy zamiast $h_n$ przyjąć $\exp(-\exp(u_n^2))$, co daje $\Gamma=\infty$. Ciągi $u_n$ realizują odpowiednio postęp geometryczny z dużym początkiem, postęp arytmetyczny lub $u_{n+1}=u_n^2$. Nie użyto zerowych surowych współczynników.

**Porównanie z wcześniejszymi przykładami.** Przy $u_{n+1}=u_n^2$ pojedyncze wagi z CCVIII §4 dają $[B_k,\mathcal C(k)]$. W parach z CXCII §3 odstęp w logarytmie wynosi $\log(1+\delta_n/A_n)$. Stąd $\gamma=1$ przy $\delta_n=e^{-A_n}$ oraz $\Gamma=\infty$ przy $\delta_n=e^{-\exp(A_n)}$. Pierwszy wybór daje cały ten sam przedział, drugi tylko $\{B_k\}$. W zakresie B jest $B_k=0$. Druga para nie spełnia ostatniej osłony (190.1), więc nie wolno wyprowadzać dla niej drugiej poprawki z (192.1).
