# Alfa CC · znak po całkowaniu przy dowolnej skończonej liczbie zmian

17 grudnia 2026 · [C2 i C3](PLAN_ABC_PO_CXCVIII.md) · [Tożsamość w górę](ALFA_CXCVI.md) · [Tożsamość w dół](ALFA_CXLI.md) · [Test](check_alfa_cc.py)

Niech $A_p=T_{p,m}$, $B_p=T_{p,m+1}$, $T_{p,m}=\epsilon_p\det[g_m^{(i+j)}]_{i,j=0}^{p-1}$, $\epsilon_p=(-1)^{p(p-1)/2}$ i $A_0=B_0=1$.

## 1. Niezależne sprawdzenie obu znaków

Stosujemy eliminację kolumnową. Dla $b=g_{m+1}$ piszemy $C_j=(b^{(i+j)})_{0\le i<p}$, $D_p^s=\det(C_s,\ldots,C_{s+p-1})$. Krótsze wyznaczniki używają początkowych wierszy. Gdy $D_p^0\ne0$, rozpisujemy $C_p=\sum_{i<p}d_i C_i$. Różniczkowanie zastępuje ostatnią kolumnę następną. Dla $p\ge2$ wynika stąd
$$
 (D_p^0)'=d_{p-1}D_p^0,\quad
 (D_{p-1}^1)'=d_{p-1}D_{p-1}^1+(-1)^{p-2}d_0D_{p-1}^0,\quad
 D_p^1=(-1)^{p-1}d_0D_p^0 .
$$
Po wyeliminowaniu $d_i$ dostajemy tożsamość wielomianową w pochodnych, ważną też przy zerowym wyznaczniku przez gęstość. Istotnie $D_p^0$ nie jest zerowym wielomianem, wystarczy ustawić tylko pochodną rzędu $p-1$ na 1. Ponieważ $B_p=\epsilon_pD_p^0$ i $A_p=(-1)^p\epsilon_pD_p^1$, mamy
$$
 B_p'A_{p-1}-B_pA_{p-1}'=-A_pB_{p-1}.
$$
Dla $p=1$ to $b'=-g_m$. W drugą stronę dopełnienie Schura w macierzy rozmiaru $p+1$ po usunięciu pierwszego i ostatniego wiersza oraz dwóch ostatnich kolumn daje
$$
 D_{p+1}^0D_{p-1}^1=D_p^0(D_p^1)'-(D_p^0)'D_p^1 .
$$
Dopełnienie wymaga $D_{p-1}^1\ne0$, co najpierw zakładamy i ponownie usuwamy przez tożsamość wielomianową. Dwa wyznaczniki z pochodną mają kolumny $0,\ldots,p-2,p$. Otrzymujemy $A_p'B_p-A_pB_p'=A_{p-1}B_{p+1}$ jak w (141.1). W górę wystarcza rozmiar $p$, w dół pojawia się $p+1$.

## 2. Warunek w nieskończoności

Dla klasy CLXXX przy stałych $p,m$ osłona (180.1) po ustaleniu odcięcia $Y_0$ i przejściu $t\to\infty$ zostawia wyłącznie ogon z czynnikiem $e^{-Y_0/2}$. Potem wysyłamy $Y_0$ do nieskończoności. Wzór Cauchy'ego daje zbieżność wszystkich potrzebnych pochodnych. W zmiennych CLXXX każdy wyznacznik rozmiaru $j$ zyskuje czynnik $(L\alpha^{-m})^j d^{j(j-1)}$, bo suma rzędów w obu indeksach to $j(j-1)$. Przy mnożeniu przez wykładniczą liniową macierz zmienia się przez dwie macierze Pascala z przekątną 1. Graniczna macierz po usunięciu czynników jednozmiennych z $e^{-(z+w)^2/2}$ jest diagonalna z wpisami $(-1)^i i!$. W szczególności
$$
 B_p/A_{p-1}\sim (p-1)!\,L\alpha^{-m-p}d^{2p-2}\longrightarrow0.
$$
Potęgi $\alpha,d$ mają logarytmy $O(t^k+|\log t|)$, podczas gdy $\log L=-a_1e^{b_0t^k}+O(1+t^k)$. To sprawdza stałą całkowania dla każdego stałego poziomu. W zastosowaniach poza tą klasą wymagamy granicy osobno.

## 3. Lista koniecznych i wystarczających testów

Załóżmy analityczność na $t>0$, ścisłość $A_j>0$ dla $j<p$ na tym przedziale, dodatni ogon $A_p$ i granice z §2 do rozmiaru $p$. Nie wymagamy znaku w samym zerze. Z (196.2) indukcyjnie $B_j>0$ dla $j<p$, a więc
$$
 R_p=\frac{B_p}{A_{p-1}},\qquad R_p'=-A_p\,\frac{B_{p-1}}{A_{p-1}^2},\qquad R_p(+\infty)=0.\tag{200.1}
$$
Niech $x_1<\dots<x_n$ będą wszystkimi **zmianami znaku** $A_p$ na dodatniej półosi, $n<\infty$. Na każdym otwartym odcinku między nimi $R_p$ jest ściśle monotoniczny. Izolowane zera bez zmiany znaku tego nie zmieniają. Ostatni odcinek jest malejący i dodatni.

- W każdym przejściu $A_p$ z plusa na minus badamy $B_p(x_i)$. Są to minima ilorazu. Wymagamy $\ge0$ dla $p=r$ i $>0$ dla $p<r$.
- Jeśli $n$ jest nieparzyste, dodatkowo wymagamy $\lim_{t\downarrow0}R_p(t)\ge0$. Granica istnieje w rozszerzonej prostej przez monotoniczność. Nawet przy wymaganej ścisłości we wnętrzu równość na brzegu wystarcza. Gdy $A_{p-1}(0)>0$ i obie funkcje są ciągłe, badamy po prostu $B_p(0)\ge0$. W innych przypadkach można użyć pierwszych wyrazów z CLIII. Samo $B_p(0)=0$ przy zerowym mianowniku niczego nie rozstrzyga.

Lista jest równoważna wymaganemu znakowi na całym wnętrzu, bo obejmuje wszystkie minima poza dodatnim końcem. Dla $n=2l$ pozostaje $l$ minimów wewnętrznych, dla $n=2l+1$ również $l$ oraz lewy brzeg. Łącznie najwyżej $\lceil n/2\rceil$ końcowych porównań, niezależnie od liczby styków bez zmiany znaku. Przy $n=0$ wynik jest ścisły bez porównań. Przy $n=1$ wystarcza brzeg. Przy $n=2$ znaki to $+,-,+$, więc badamy wyłącznie pierwsze przejście. Przy $n=3$ badamy brzeg i drugie przejście.

**Krotności.** Jeśli $A_p$ znika w $x$ z rzędem $d$ i $B_p(x)=0$, wówczas (200.1) daje dokładnie rząd $d+1$ dla $B_p$. Przy parzystym $d$ nowy wyznacznik zmienia znak. Przy nieparzystym $d$ ma styk, którego kierunek rozstrzyga znak pochodnej ilorazu po obu stronach. Styk w minimum wolno zaakceptować tylko dla ostatniego rozmiaru.

## 4. Powtarzanie i granice metody

Liczba zmian znaku nie rośnie przez argument całkowy CXCVI. Aby wyznaczyć zmiany na następny poziom, wystarczy dodatkowo znać znaki $R_p$ na wszystkich punktach podziału i na lewym brzegu. Na każdym otwartym odcinku o przeciwnych końcach jest jedno zero. Przy zerze na punkcie podziału stosujemy §3. Wystarcza najwyżej $n+1$ porównań wartości lub granic do podziału i najwyżej $n+1$ zadań znalezienia jedynego zera na odcinku. Nie sumujemy tych kosztów z liczbą końcowych testów dla jednej decyzji. Obliczenie znaku w takim zerze może nadal wymagać modelu CLXXXI.

W szczególności jeśli znamy $SR_{r-1}(g_m)$, trzeba **jeszcze** sprawdzić ścisłość $A_{r-1}$ we wnętrzu. Gdy zawodzi, iloraz może mieć biegun i powyższa liczba testów nie jest uzasadniona. Po uzyskaniu ścisłości wszystkich niższych rozmiarów zachowujemy ją na kolejnych poziomach. Przy dowolnym znaku niższych rozmiarów pozostaje pełne badanie (67.1) lub start od późniejszego poziomu. Nie wyprowadzamy (196.3) z samej ciągłości przy $t=0$ na poziomie początkowym.
