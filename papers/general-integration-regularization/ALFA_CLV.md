# Alfa CLV · liczenie rzeczywistego kosztu interpolacji

17 grudnia 2026 · A · [Profil](ALFA_CLI.md) · [Interpolacja](ALFA_CXXXII.md)

**Projekt rozszerzenia (151.1).** W podstawowej wersji CLI z (78.2) zastąpmy zarówno (144.1), jak i izolację jednym warunkiem. Na każdym zwartym przedziale $J\subset(0,1)$ bierzemy grupy $u_i/T\in J$, $D_i\le2r$, $T=\log r$. Niech $I_i$ będzie najmniejszym domkniętym przedziałem zawierającym położenia logarytmiczne wag grupy podzielone przez $T$. Piszemy $d_{ij}=\operatorname{dist}(I_i,I_j)$, $d_i=\min(\{1\}\cup\{d_{ij}:j\ne i\})$. Wymagamy
$$
 \max_i\left[
 N_i\log(2/d_i)+\sum_{j\ne i}N_j\log(2/d_{ij})
 \right]=o(r/T).\tag{155.1}
$$
Pustą listę pomijamy. Dotychczasowe warunki implikują (155.1) przez osłonę każdego logarytmu przez $O(T)$. Przy (155.1) mamy $\sum N_i=o(r/T)$, ponieważ odległości są mniejsze od 1. Nie trzeba ograniczać każdego logarytmu osobno przez $O(T)$.

**Dowód.** Zmienia się wyłącznie interpolacja w CXLV §2–3. Na karcie używamy nieco większego $J$ i $q\sim r$. Przejście na $\log q$ skaluje odległości wspólnym czynnikiem $1+o(1)$, a pominięcie grup z $D_i>q$ zmniejsza sumy. W iloczynie (132.3) bez pierwszej potęgi każdy czynnik dla grupy $j$ ma na dysku moduł co najwyżej $C/d_{*j}$. Wokół $I_*$ prowadzimy prostokąt z marginesem
$$
 \rho_*=\min(q^{-2},d_*/8)
$$
w nowych współrzędnych. Na nim każda odwrotność czynnika ma moduł $\le C/d_{*j}$ przez odległość od całego przedziału. Obie normy iloczynów kosztują więc $\exp(o(q/\log q))$. Średnica prostokąta jest $o(1/T)$ przez szerokość grupy. W interpolacji Newtona z CXXXII §2 płacimy dodatkowo
$$
 N_*\log(C/\rho_*)\le O(N_*T)+N_*\log(2/d_*)=o(q/\log q)
$$
w logarytmie, przez (78.2) i (155.1). Długość obwodu jest ograniczona z góry bez względu na mały margines. Pozostałe osłony $H_0$ są niezmienione. Tym samym zachowujemy (132.5), wyodrębnienie współczynnika i oba zastosowania CXLV §1. Zewnętrzne osłony i argument dwóch kart CLI nie używają odstępów między grupami.

## Dwa rozłączne ulepszenia

Ustalmy $k=1/4$, $0<a<\sigma_k<b<1$, $T_{j+1}=T_j^2$ z dużym $T_1$, $r_j=\lfloor e^{T_j}\rfloor$. Do pierwszej wagi 1 dodajemy pojedyncze wagi $\exp(u)$ w blokach $u\in[aT_j,bT_j]$ ze współczynnikami 1. Wzrost liczby wag jest wielomianowy w wadze, bo $e^{T_j}\le e^{u/a}$ w tym bloku. Koszty są zerowe. Na każdym stałym $J$ przy rzędzie $r_j$ występuje najwyżej jeden blok od pewnego miejsca.

- Wstawmy równomiernie $n_j=\lfloor e^{T_j}/T_j^{3/2}\rfloor$ położeń w całym bloku. Dla dowolnego węzła suma kosztów jest $O(n_j)$ przez $\sum_{l=1}^{n_j}\log(C n_j/l)=O(n_j)$, z najwyżej dwoma węzłami na odległość. To spełnia (155.1), choć (144.1) zawodzi na przedziale obejmującym blok.
- Zamiast siatki wstawmy tylko $u=\sigma_k T_j$ oraz $u+\exp(-e^{T_j/2})$. Koszt (155.1) to $O(e^{T_j/2}+\log T_j)$, ale żaden stały wykładnik izolacji CXLIV nie wystarcza.

W obu przypadkach $M(r_j)\to R_k(\sigma_k)>B_k$, więc działa (151.1). Przykłady pokazują różnicę hipotez. Nie stanowią samodzielnego testu analizy konturu.
