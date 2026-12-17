# Alfa CXXXVIII · dwie granice i brak granicy na tej samej skali wag

17 grudnia 2026 · [Kryterium](ALFA_CXXXIV.md) · [Koszt grupy](ALFA_LXXVIII.md) · [Testy](check_alfa_cxxxv.py)

Wszystkie wnioski o $m_f$ poniżej mają status projektu [CXXXIV](ALFA_CXXXIV.md). Obliczenia kosztów i sprawdzenie hipotez o wagach są niezależne od konturu. Ustalmy $k=1/4$, $Y=e^{t^k}$, $A_n=n^{1/3}$, $u_n=\log n/3$. W [XCVIII](ALFA_XCVIII.md) sprawdzono $1/3<\sigma_k$. Wartości przybliżone z (77.3) to
$$
 c_1=R_{1/4}(1/3)\simeq0.2637055193,\qquad
 c_2=R_{1/4}(1/6)\simeq0.2396934945 .
$$
Mamy $B_k<c_2<c_1$ przez LX. W przykładach sumujemy od $n=4$. Wszystkie funkcje są dodatnie, ponieważ $A_n>1$ i $2\sum_{n\ge4} e^{-n}<1$. Liczba wag do $A$ wynosi $O(A^3)$, a współczynniki są ograniczone.

## 1. Znak może być dowolny

Dla $f=e^{-Y}+\sum_n\epsilon_n e^{-n-A_nY}$, $\epsilon_n=\pm1$, mamy $\Gamma=3$, $D_n=n$. Odstępy między logarytmami są $\ge 1/(3(n+1))$. Zatem (134.1)–(134.2) i (134.4) zachodzą. Dostajemy $E_r\to c_1$. Ten przypadek ma też wcześniejszy dowód w projekcie CVIII.

## 2. Para, która zmienia wynik mimo niezmienionych modułów

Weźmy $w_n=e^{-n^2}$ oraz
$$
 f=e^{-Y}+\sum_n\epsilon_n e^{-n}
       \left(e^{-A_n Y}-e^{-A_n(1+w_n)Y}\right).
$$
Rozpatrzmy podział na pary. Mamy $d_0=0$, $N_n=2$ i
$$
 B_n(z)=\epsilon_n e^{-n}(1-e^{-w_n z}),\qquad
 b_{n,0}=0,\quad b_{n,1}=\epsilon_n e^{-n-n^2},\qquad D_n=n+n^2.
$$
Stąd $\Gamma=6$. Każda para jest oddzielona od kolejnej o co najmniej $1/(6(n+1))$ w logarytmie. Liczba wag do $U$ w skali logarytmicznej jest $\le2e^{3U}$. Warunki (134.1), (134.2) i (134.4) są spełnione dla $s_*=1/6$. Zatem $E_r\to c_2$.

Gdyby traktować te same wagi osobno, otrzymalibyśmy $\Gamma=3$, nadal z (134.1) i (134.4), lecz z odstępem $\log(1+w_n)<e^{-n^2}$, który narusza (134.2) dla każdego $A$. Usunięcie warunku izolacji bez żadnego zamiennika prowadziłoby do sprzecznego wniosku $E_r\to c_1$. To wyjaśnia, dlaczego sprawdzamy odstępy po wybraniu podziału.

## 3. Tylko rzadkie współczynniki zachowują pierwotny koszt

Wróćmy do pojedynczych wag. Niech $n_j=2^{2^j}$, $j\ge1$,
$$
 f=e^{-Y}+\sum_n\epsilon_n e^{-D_n-A_nY},\qquad
 D_n=\begin{cases} n,& n=n_j\text{ dla pewnego }j,\\ n^2,&\text{w przeciwnym razie}.\end{cases}
$$
Wtedy $\Gamma=3$, a rozstaw i liczność są jak w §1. W (134.4) od pewnego momentu można brać tylko $n_j$, gdyż pozostałe wykładniki dążą do 6. Stosunek dwóch kolejnych wybranych $u$ jest co najmniej 2. Dostajemy $\limsup E_r=c_1$ i **brak granicy**.

Widoczną lukę daje już górne oszacowanie. Niech $L_j=\log n_j$ i $r_j=\lfloor e^{2L_j-\sqrt{L_j}}\rfloor$. Do $n_j$ położenia $u_n/\log r_j$ wynoszą najwyżej $1/6+o(1)$. Powyżej $n_j$ wszystkie koszty są $\ge n_j^2$, również dla kolejnego specjalnego $n_{j+1}=n_j^2$. Zatem $kD_n\log r_j/(2r_j)\to\infty$ jednostajnie w tej części. Ponieważ $v_xR_k(x)\le\pi/2$, te indeksy nie podnoszą maksimum w (77.5). Stąd
$$
 \liminf E_r\le\limsup_j E_{r_j}\le c_2<c_1 .
$$
Sama ta osłona nie daje równości. [CXXXIX](ALFA_CXXXIX.md) i [CXL](ALFA_CXL.md) wyprowadzają dodatkową dolną granicę, cały przedział oscylacji i częstości.

**Zakres kontroli.** [Skrypt](check_alfa_cxxxv.py) odtwarza obie liczby, sprawdza koszt par oraz rachunek na podciągu, a także model wzrostu z CXXXV. Nie oblicza $m_f(r)$ dla dużych rzędów.
