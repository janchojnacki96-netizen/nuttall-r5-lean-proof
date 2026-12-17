# Alfa CLXXVII · profil z kosztem po kasowaniu

17 grudnia 2026 · A · [Koszt](ALFA_CLXXVI.md) · [Dwa maksima](ALFA_CLI.md) · [Przykład](ALFA_CLXXVIII.md)

**Projekt twierdzenia.** Przy $0<k<1/2$, XXXV i (176.1) zastępujemy (77.5) przez
$$
 M_{\rm bl}(r)=\max\left(\{B_k\}\cup
 \left\{R_k(\xi_B)-\frac{kT D_B}{2r v_{\xi_B}}:B\text{ niepusty}\right\}\right).
$$
Przyjmujemy wejścia analityczne CLI. Mamy
$$
 E_r\le M_{\rm bl}(r)+o(1),\qquad E_r=M_{\rm bl}(r)+o(1)
 \quad\text{gdy }M_{\rm bl}\to m_0>B_k.\tag{177.1}
$$
Równość zachodzi też przy $M_{\rm bl}\to0$ i (35.2). W szczególności dla $k_c\le k<1/2$ i (35.2) otrzymujemy równość na całym badanym ciągu. W tym zakresie dowolne dopuszczalne cięcia dają profile różniące się o $o(1)$, przez porównanie z $E_r$. Dla dodatniej wartości brzegowej zob. [CLXXIX](ALFA_CLXXIX.md).

## 1. Osłona górna

Używamy cięć z CLXXVI, bez ponownego grupowania po zmianie poziomu. W LXXIX §2 osłona względna potrzebna jest na zwartym zakresie położeń wewnątrz $(0,1)$, bo przy $C$ powyżej granicy profilu ze stałym zapasem spełniamy obie nierówności (44.2). Poza nim stosujemy pierwotne składniki XXXV. Obejmuje to również wagi z $x_j\ge1$. Można powiększyć zwartą kartę o stały margines i przy podziale na karty zachować całe bloki. W (79.2) korzystamy z $u_B=T\xi_B$.

W (79.3) przy stałej drodze środka bloku argument $q\varepsilon e^u$ dla zmiennej $x$ zastępujemy przez $q\varepsilon e^u\exp(T(x-\xi_B))$. Fizyczna zmienna całkowania i czynnik $e^{ct^k}$ w funkcji pozostają wspólne. Na dysku z (176.4) przy $\Re u$ ograniczonej z góry zmiana wykładnika kosztuje $O(q/T^2)=o(R)$. Stosujemy (176.4) przed wzięciem modułu całki. Odzyskujemy koszt $-D_B$ w (79.4) przy obu spadkach kwadratowych. Na prawym dalekim końcu, gdzie $\Re u$ może rosnąć, korzystamy z sumy modułów i $\exp(T(x_j-\xi_B))=1+O(1/T)>1/2$. Przy bezwzględnych stratach na pozostałych odcinkach też wystarcza XXXV. Zatem LXXIX §3 daje pierwszą osłonę (177.1). Przy $M_{\rm bl}\to0$ stosujemy ten sam rachunek w rozmiarze pomocniczym LXXXI §4, potem (35.2) i XXXIII jak tam.

## 2. Dolna osłona normy funkcjonału

Przy $m_0>B_k$ wybieramy graniczny zbiór par $(\xi_B,kTD_B/(2r))$ jak w CXLIV. Na zwartej karcie położenia dla (131.2) przeliczamy przez $x\mapsto xT/\log q$. W dalszych wzorach $W,\mathcal P$ oznaczają złożenie z tym przeliczeniem. Na dysku promienia $4/T^2$ zmiana centralnego działania kosztuje $O(q/T^2)=o(R)$ przez $\mathcal P_x=O(q)$. Czynnik po wyjęciu wykładnika i jego odwrotność kosztują $e^{O(T)}$ na mocy CXXXI §2. Zatem (176.4) daje (131.5) dla każdego testu o normie do 1 na nieco większym dysku.

Na karcie CXLV §2 wybieramy blok $*$ maksymalizujący $\Re\mathcal P(\xi_B,0)-D_B$ i indeks $l$ realizujący $L_*$. Na tym bloku w CLXXVI §3 przepisujemy
$$
 H_*(x)=(x-\xi_*)^l\,\exp(\mathcal P(\xi_*,0))/W(x,0).
$$
Na pozostałych blokach karty przepisujemy zera. Norma danych jest $\le e^{o(R)}$, więc taki jest też koszt wielomianu $P$ na dysku testów. Dokładnie
$$
 \left|e^{D_*-\mathcal P(\xi_*,0)}\sum_B\Lambda_B(W(\cdot,0)P)\right|
 =e^{D_*}L_*\ge1.
$$
Wystarczy podzielić przez normę testu. To przywraca $\log\|I_0\|=o(R)$ w (145.3), także przy małym stałym obniżeniu $C$ w CXLV §3. W tym kroku nie szacujemy iloczynu odwrotności odległości wewnątrz zwycięskiego bloku.

## 3. Boki i zmiana parametrów

Dla różnicy dwóch całek CXLVI §2 stosujemy (176.4) do ich holomorficznej różnicy na tym samym dysku. Przesunięcie w $u$ jest $O(1/T)$, w $w$ najwyżej $O(1/T)$, zatem strata na boku wynosi $c_0R$ wobec kosztu $O(q/T^2)$ od przesunięć i zmiany centralnego działania. Dotyczy to również zamrożenia w czasie na $|T\Delta\theta|\le C$. Uzyskujemy (146.2) z $D_B$. Na nieruchomym prostokącie (176.4) działa punktowo jak w §1 i daje potrzebną osłonę wariacji. W obu całkach test zapisujemy w tej samej współrzędnej fizycznej. Pochodne ruchu końców zawarte są w różnicy, jak wymaga (131.4).

W CXLV §§2–3 jedyne zastosowania ograniczeń grup zastępują powyższe trzy osłony. Wybór małego czasu i wysokości, dwa możliwe maksima oraz zmiana całkowitych parametrów i znak to teraz CLI §§1–5. Mnożniki z (125.2) pozostają wspólne na drogach fizycznych. To daje drugą część (177.1). Wynik zastępuje wymóg izolacji na kartach spełniających (176.1), nie wymaga (78.2) dla liczności nowego bloku. Nie rozstrzyga gęstości dowolnego rzędu.
