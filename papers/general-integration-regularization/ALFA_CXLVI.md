# Alfa CXLVI · kontrola błędu na bokach i status A–D

17 grudnia 2026 · [Profil](ALFA_CXLV.md) · [Test](check_alfa_cxliii.py) · [Plan](STATUS.md#kolejnosc)

## 1. Lemat o błędzie absolutnym po złożeniu grupy

W (139.3) wysokość po odjęciu kosztu jest mała, ale sama waga przed zsumowaniem może być wykładniczo duża. Poniższe oszacowanie wyjaśnia, gdzie musi wejść koszt. Na stałej karcie $u_i/T\in J\Subset(0,1)$, $T=\log q$, $R=q/T$, dla funkcji holomorficznej $E$ w otoczeniu domkniętego dysku $|y|\le r_i=e^{-\gamma u_i}$, $0<\gamma<c_0$, połóżmy
$$
 L_i E=\sum_{j\in i,d}p_{jd} A_i^{-d}(-1)^d E^{(d)}(h_j).
$$
Mamy bez żadnej hipotezy o znaku ani niezerowości $E$
$$
 |L_i E|\le
 \frac{\max_{|y|=r_i}|E(y)|\,E_i^*
   \exp(CN_i(1+\log(N_i+1)+u_i^2))}
 {1-4\max(w_i,e^{-u_i^2})/r_i}.\tag{146.1}
$$
Dla dużych $q$ mianownik jest dodatni. Istotnie $L_i y^l=(-1)^l l!b_{i,l}$ przez (78.2), włącznie z $l<d$ dającym wkład zero dla danej pochodnej. Stosujemy wzór Cauchy'ego do współczynników $E$ i (78.4). Szereg geometryczny daje dokładnie (146.1). Różniczkowanie jest dozwolone, bo wszystkie $h_j$ leżą wewnątrz dysku. Logarytm czynnika przy maksimum jest $\le-D_i+o(R)$ jednostajnie, ponieważ $N_i\le q^{1/2}$ na tej karcie i $E_i^*\le e^{-D_i+O(T)}$.

## 2. Kontrola w dwóch zmiennych całkowania

Stosujemy (146.1) do różnicy dwóch całek dla jednej wagi $A_i(1+y)$, z czynnikiem testowym holomorficznym o normie do 1 na nieco większym dysku w $w$. Pierwszą liczymy na własnym prostokącie (122.1), drugą na prostokącie środka grupy. Parametryzacje przez rzeczywiste odcinki są holomorficzne w $y$ przez kartę LII. Zmiana w $u$ wynosi $\log(1+y)=O(r_i)$, a w $w$ jest $O(r_i)$. Na przesuwanym boku przy liniowym połączeniu parametrów co najmniej jedna z rzeczywistych współrzędnych ma moduł oddzielony od zera. Z osłon kwadratowych CXXII §3 wynika ubytek $cR$ przy koszcie przesunięcia $O(q r_i^2)$, koszt zmiany centralnego działania to $O(qr_i/T)$. Oba są $o(R)$ jednostajnie na $J$. Długości i jakobiany dają logarytm $O(T)$. Przy zamrożeniu dodatkowo w czasie na zakresie $|T\Delta\theta|\le C$, $\Delta\lambda=O(1/T)$, zamiast $r_i$ w osłonie przesunięcia używamy $r_i+1/T$, działanie centralne bierzemy przy aktualnych parametrach. Stosujemy zamkniętość holomorficznej formy jak w CXXII.

Otrzymujemy zatem po zsumowaniu grupy błąd w normie testów
$$
 \le\exp\{\Re\mathcal P_i-D_i-cR+o(R)\}.\tag{146.2}
$$
Współrzędną testową w obu całkach trzeba wyrazić w tym samym układzie fizycznym według (122.4). Nie różniczkujemy funkcji testowej zależnej od numeru wagi. Po stronie nieruchomej $L_i$ działa na wykładnik przy ustalonej drodze, więc daje wymagane wielomiany. Po stronie ruchomej uwzględnia pochodne końców. Gdy maksymalna wysokość jest $\le o(R)$, liczba grup z XXXV pozwala sumować (146.2). Wariację na nieruchomych prostokątach szacujemy osobno z (78.5) i (122.5). Osłona (146.2) dotyczy działania na testach, nie odległości miar w wariacji.

## 3. Granice kontroli

| Punkt | Co daje ten etap | Czego nadal wymaga |
|---|---|---|
| A | [CXLIV](ALFA_CXLIV.md)–[CXLV](ALFA_CXLV.md) pozwalają na nieprzeliczalne zbiory graniczne przy warunku wyboru. | Sprawdzić przypadek trwałego remisu dwóch różnych położeń, przekroczenie (144.1) i zanik zapasu nad $B_k$. |
| B | [CXLIII](ALFA_CXLIII.md) obniża wymagany koszt do skali $r/\log r$. | Dla tańszych grup przy $u_i/T\to1$ nie ma tu kontroli siodła przy $X\to0$. |
| C | [CXLI](ALFA_CXLI.md) jest dokładną algebrą. [CXLII](ALFA_CXLII.md) daje jeden test w pasie (38.7). | Efektywny początek, certyfikacja momentów dla zadanej funkcji i osobny pas CXIV. |
| D | (146.1)–(146.2) weryfikują zachowanie kosztu pod warunkiem lokalnych osłon. | To kontrola wewnętrzna. Nadal potrzebne są niezależna weryfikacja XX.2, XXIII, LII–LIII, LXXIX, zgodność normalizacji (122.4) oraz przejście (125.2)–(126.2). |

W szczególności nie używamy fałszywej implikacji, że dowolny błąd $o(R)$ jest automatycznie $o(\delta R)$ przy $\delta\to0$. Krok dla ustalonego podniesienia w CXLV §3 musi poprzedzać wybór ciągu podniesień.
