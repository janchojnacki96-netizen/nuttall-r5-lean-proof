# Alfa CLXXIV · lewa strona prostokąta i suma wszystkich wag

17 grudnia 2026 · B · [Siodło](ALFA_CLXXIII.md) · [Sumowanie](ALFA_CLXX.md) · [Wniosek](ALFA_CLXXV.md)

**Projekt dolnej granicy.** Przy $c/b\to\infty$ z CLXXII otrzymujemy
$$
 E_r=\max(M_d,1/U)+o(U^{-2}).\tag{174.1}
$$
Górna granica to (172.3). Jeżeli na podciągu $U^2(M_d-1/U)$ ma nieujemną granicę rozszerzoną, wystarcza (171.1). Pozostaje $M_d\le1/U-\eta/U^2$ dla stałej $\eta>0$. Wybieramy zamknięty przedział dodatniej długości wewnątrz $0<h<\eta/3$. Przy $q$ z CLXXII zapas zatrzymanych kart jest $\gtrsim\eta/U^2$ przez CXIX, $W/T+c^2=o(U^{-2})$. Skok znika dokładnie, gdyż $z$ pozostaje oddzielone od 0, jeśli $c^2\gg\varepsilon^2$ w sensie ilorazu dążącego do nieskończoności. W każdym przypadku $q-q_J\gg r/(TW^2)$ przez (172.1), więc (38.2)–(38.3) dają zanik potrzebny w CLXX.

## 1. Lokalizacja i łączniki

Przy $z$ bliskim $1-e^{-2h}$ wagi z $\ell\le1-\delta_1$ dla małego stałego $\delta_1>0$ liczymy na drodze CLXXII z $A=1/(1-z)$ wspólnym dla nich. Dla małych iloczynów $X\le1-z-\delta_1+o(1)$, więc (172.2) daje ścisłą stratę względem 0 po zwężeniu otoczenia $z$. Wagi z $u_j>T$ nie mają małych iloczynów. Duże iloczyny obsługuje CLXXII §2.

Dla pozostałych używamy osobno pionu $\Re v=\Re v_*$ z łukiem. Przy rzeczywistym $X$ część rzeczywista $vX$ na pionie nie zależy od $t=\Im v$. Poza stałymi małymi otoczeniami $\pm\Im v_*$ mamy ubytek $\gtrsim\tau$ względem $\Re S_*$ przez (172.2), $X\le\mu+o(1)$ przy małym iloczynie i §2 CLXXII. Podobnie przy $X<\mu-\rho_0$ z ustalonym małym $\rho_0>0$, przez liniowy spadek. Przy $X>\mu+\rho_0$ zachodzi przypadek dużego iloczynu. Te porównania są jednostajne przy małym $\delta_1$.

W górnym otoczeniu przesuwamy **cały** przedział $[\mu-\rho_0,\mu+\rho_0]$ w $X$ o $i\Im X_*$, w dolnym sprzężenie. Na górnej krawędzi $\Im g$ jest dodatnia i maleje w prawo, gdyż $0<k<1$ i $\Im X_*>0$. Na prawym łączniku rośnie w górę, więc $\Re e^g\gtrsim\tau \exp(c_1 D)$ z pewnym $c_1>0$. Na lewym łączniku $|e^g|\le\exp(-c_1 D)$, zaś koszt ruchu $O(1/D)$ jest $o(\tau)$.

## 2. Zanik na poziomej drodze

Piszemy $x'=\Re X$, $x_*=\Re X_*$. Na całej górnej krawędzi mamy $\Im g'=O(1)$ i $\arg g'=O(1/D)$. Dla $x'\ge x_*-\gamma\tau$ przy małym stałym $\gamma>0$ z CLXXIII §3 wynika
$$
 \Re(e^g((g')^2+g''))\gtrsim \tau D^2 e^{\Re g}.
$$
Rzeczywiście błąd kąta od $g'$ i $g''/(g')^2$ jest $O(1/D)=o(\tau)$, a zmiana $\Im g$ w lewo kosztuje najwyżej $C\gamma\tau$. Na odległości do $1/D$ od środka osłona wynosi co najmniej $c_2\tau D$. Dalej w tym zakresie wystarcza wklęsłość.

Po lewej przy $d'=x_*-x'\ge\gamma\tau$ dopuszczamy ujemny cosinus. Jego część ujemna jest najwyżej $C d'$ przez ograniczenie $\Im g'$. Ponieważ $\Re g'\gtrsim D$, niekorzystny wkład do części rzeczywistej działania wynosi co najwyżej
$$
 C d' D^{-1}\exp(-c_3 D d')=o(\tau d').
$$
W porównaniu ze środkiem dochodzi $O(\tau/D)=o(\tau d')$. Tymczasem sam składnik liniowy traci $\Re v_* d'\gtrsim \tau d'$.

W zmiennej $t$ mamy lokalnie ujemną krzywiznę o module $\gtrsim\tau$ przez (172.2). Przesunięcie $X$ dodaje wyraz liniowy w $t$, środek jest dokładnie stacjonarny. Pochodna mieszana to $i$, więc obie rzeczywiste straty dodają się. Poza oknem o promieniach $N^{-2/5}$ tracimy w wykładniku co najmniej stałą razy $\tau N^{1/5}$, co dominuje każdą potęgę $T$.

## 3. Całka i znak

W hesjanie CLXVI §3 mamy $F_{vv}\to-4/v_\infty^3\ne0$, $H_{22}/D\to v_\infty k\ell^{k-1}\ne0$ przy $v_\infty=i\sqrt{2/\mu}$, więc $|\det H|\asymp D$. Obie części rzeczywiste na przekątnej są dodatnie, odpowiednio $\gtrsim\tau,\gtrsim\tau D$. Całka z modułu kosztuje najwyżej $O(1/\tau)$ razy moduł całki Gaussa. Na oknie pochodne trzeciego rzędu kosztują potęgę $T$ jak w CLXVI, gdyż $D N^{-2/5}\to0$. Stąd (166.3) ze skalą $c$ ma względny błąd $O_{\log}(N^{-1/5})$. Logarytmiczne pochodne prefaktora są $O_{\log}(1)$ przez lokalne równania CLXXIII, niezerowe granice po podzieleniu przez potęgi i (20.3).

To sprawdza dane CLXX, włącznie z wariacją i zdalnymi wkładami. W §2 CLXX wybieramy poziom z powyższego przedziału, następnie oba czasy. (170.1) daje $m_f(r)>2q$. Zatem $\liminf U^2(E_r-1/U)\ge-\sup h$ na badanym podciągu. Dowolnie zbliżamy cały przedział do zera. To domyka (174.1) przy wejściach analitycznych wskazanych w CLXXI–CLXXIII.
