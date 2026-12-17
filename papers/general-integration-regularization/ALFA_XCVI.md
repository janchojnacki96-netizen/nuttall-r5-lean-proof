# Alfa XCVI · przejście przez krytyczny odstęp i kontrola sumy siodeł

17 grudnia 2026 · [Punkty 2, 5 i 8](STATUS.md#kolejnosc) · [Wcześniejszy zakres](ALFA_LXXXV.md) · [Wybór czasu](ALFA_XCIV.md) · [Fazy](ALFA_XCV.md)

**Projekt twierdzenia.** Przyjmujemy klasę jednomianów i różnic dzielonych ograniczonego rzędu z LXXXV, warunki (85.1) oraz przesłanki analityczne LXXIX, w tym XX.2 i XXIII. Dla $s_*=\min(\sigma_k,1/\Gamma)$ i $C_*=\max(0,R_k(s_*))>0$ projekt daje
$$
 \boxed{E_r\to C_*}
\tag{96.1}
$$
w każdym z dwóch zakresów
$$
 \begin{array}{ll}
 \Gamma\sigma_k\le1:& \tau\sigma_k\le1,\\
 \Gamma\sigma_k>1:& \tau/\Gamma<1 .
 \end{array}
\tag{96.2}
$$
Wystarczy $w_n=0$ lub $\liminf(-\log w_n)/u_n>1/s_*$ z wartością $+\infty$ przy zerze. Jest to osłabienie warunku szerokości z LXXXV. Gdy $C_*=0$ stosujemy jak tam (35.2), LXXXI §4 i (78.5) bez warunku na odstępy. Niniejsza notatka nie wymaga konturu XC ani rozszerzenia XCIII.

## 1. Dane do uśrednienia

Górna granica wynika z (77.7) i (79.1). Dla dodatniej wartości mamy $C_*>B_k$. Ustalmy małe $0<6\eta<C_*-B_k$ i
$$
 Q=\left\lfloor r+\frac{r}{k\log r}(C_*-3\eta)\right\rfloor,\qquad T=\log Q .
$$
Wybieramy przedział $I$ z (95.2) tak blisko 0, by graniczny próg różnił się od $C_*$ o mniej niż $\eta/2$ i odpowiedni wykres miał zapas w (44.2). W (96.2) dostajemy na dostatecznie małym prostokącie (94.3) ze stałą $1/2<\rho<1$. W pierwszym wierszu w przypadku równości $\tau\sigma_k=1$ potrzebne jest przesunięcie $s(\theta)<\sigma_k$ z LX. Przez warunek szerokości po zmniejszeniu prostokąta mamy tam $q w_i\le Q^{-\nu}$ dla pewnego $\nu>0$. Poza nim dla (78.5) wystarczy pierwotna dodatnia wykładnicza szybkość zaniku szerokości.

Dla indeksów z (94.3) używamy **dokładnej** amplitudy $B_i(z)$ w (79.3). Dla różnicy dzielonej rzędu $j$ jest ona równa
$$
 b_{i,j} z^j U_i(z),\qquad U_i(z)=\int e^{-z t}\,d\pi_i(t)
$$
z miarą prawdopodobieństwa na $[0,w_i]$ przez LXXXIV §3. Dla jednomianu $U_i=1$. Na $|z|\le K q$ mamy $U_i=1+O(qw_i)$ i $(z\partial_z)^l U_i=O_l(qw_i)$ dla każdego ustalonego $l\ge1$. Czynnik $U_i$ zostawiamy w każdym wyrazie, gdyż nie chcemy sumować jego błędów. Moduł $b_{i,j}$ wynosi $e^{-D_i}$ z dokładnością do czynnika między 1 a $q^A$ przez XXXV i definicję kosztu.

Stosujemy XCIV–XCV dla $0<\epsilon<(1-\rho)/12$. Na krzywej (95.3) niech $a_i(\lambda)e^{i\psi_i(\lambda)}$ oznacza prawą stronę (61.4) bez błędu, z (79.3), z czynnikiem $q^{-1/2}e^{qF_{*,i}}$, **bez** jądra diagonalnego. Zatem jest to model masy górnej. Wszystkie czynniki poza wykładnikiem i $b_{i,j}$ mają moduły między dwiema ustalonymi potęgami $Q$. Ich pochodne logarytmiczne po $\lambda$ są ograniczone przez potęgę $T$, gdyż stopnie są ograniczone, a karty z (53.3) są regularne. Część rzeczywista wykładnika po usunięciu kosztu wynosi
$$
 H_i(\lambda)=\frac{2Q}{kT}(J_\lambda(x_i)-b_i).
$$
Z (95.5) pochodna jest $O(QW^2/T)=O(Q^{2\epsilon}/T)$. Mamy więc założenia (95.7). Ponadto $H_i\le0$, a $H_0=0$, skąd $Q^{-A'}\le\sqrt{S_2}\le Q^{A'}$ dla pewnego $A'$. Wybieramy $\lambda$ według (95.7).

Przy indeksach poza (94.3), lecz w prostokącie, mamy $H_i\le-c Q^{2\epsilon}/T$. W innych kartach spadek jest rzędu $Q/T$ albo używamy osłony zewnętrznej LXXIX. Wszystkie te oszacowania pozostają wystarczające po zmianie działań o $O(T^3)$. Liczba wyrazów w kartach rośnie najwyżej wielomianowo przez XXXV.

## 2. Zaokrąglenie i jeden wspólny obrót

Przechodzimy od $q=Qe^\lambda$ do najbliższego całkowitego $\widehat q$, a od $p=q(1-C(\lambda)/(kL))$ do $\widehat p=\lfloor p\rfloor$. Mamy $1\le\widehat p\le r$, gdyż $q-Q=O(Q^{1-4\epsilon})=o(r/\log r)$ i $C(\lambda)>C_*-2\eta$. Zachowujemy te liczby i dopuszczamy czasy w odległości $\le A_0 T^2/Q$ od $\theta(\lambda)$. Model masy po zmianach oznaczmy $m_i'$ oraz przed zmianami $m_i$. Niech $R=m_0'/m_0$. W całym tym przedziale
$$
 m_i'=R\,m_i(1+O(T^B W))
\tag{96.3}
$$
dla stałego $B$. Aby to sprawdzić, najpierw porównujemy zmiany wykładników. Przyrosty $\log q,C,\theta$ wynoszą $O(T^2/Q)$, ponieważ przy ustalonych $\widehat p,\widehat q$ zmiana $C$ z czasem kosztuje $O(|\Delta\theta|/L)$. Różnice przyrostów $q F_{*,i}-q F_{*,0}$ są $O(T^2|x_i-x_0|)$ przez ograniczone pochodne mieszane działania w stałej karcie. Współczynniki $b_{i,j}$ nie zmieniają się. Pozostałe czynniki mają względne zmiany $O(T^B/Q)$ z §1, także gdy stopnie są różne. Przy zmianie gałęzi fazy należy stosować jedno analityczne przedłużenie w całej karcie. Wartości rzeczywistej całki używamy wyłącznie na końcowych liczbach całkowitych.

W szczególności przy $\mathfrak m=\sum m_i$ mamy
$$
 \sum m_i'=R\mathfrak m(1+o(1)),\quad
 \sum|m_i'|\le C\sqrt N\,|R\mathfrak m|,
\tag{96.4}
$$
bo $\sqrt N\,T^B W=o(1)$ z (94.3). Osłony są jednostajne w oknie. Dla dokładnej miary w (53.1)–(61.4) błąd względny każdego wyrazu wynosi $O_{\log}(Q^{-1/2})$. Wynika to z reszty sześciennej na końcu LIII, dwóch odcinków gaussowskich i kontroli pochodnych z §1. Błąd sumy względem $|R\mathfrak m|$ jest więc $o(1)$. Na tym etapie nie przybliżamy oddzielnie jądra macierzowego dla każdego składnika.

Dobieramy czas tak, by $Z=K_*(w_{*,0},w_{*,0})R\mathfrak m$ osiągnęło moduł 1. W środku okna logarytm jego modułu to $O(T)$ przez wybór $\lambda$, (95.7), regularność jądra i samą zmianę $q,p$ o $O(1)$. Przy ustalonych $\widehat p,\widehat q$ pochodna logarytmu modułu po czasie jest ujemna rzędu $Q/T$, a pochodna argumentu ujemna rzędu $Q$ przez (81.2) i (77.2). Tu używamy samego indeksu 0, nie różniczkujemy sumy z (96.4). Dobieramy najpierw $A_0$ dostatecznie duże, potem w odległości $O(1/Q)$ od czasu o module 1 otrzymujemy dwa czasy z $Z=\pm1+o(1)$.

## 3. Błąd w wyznaczniku

W tych dwóch czasach górne odcinki leżą w jednym dysku o średnicy $h_1=O(W)$ wokół $w_{*,0}$ przez regularność po $x$ i $Q^{-1/2}\log^2 Q=o(W)$. Na dole bierzemy sprzężenie. Na sumie obu dysków wariacja wynosi $M=O(1+\sqrt N)$ przez (96.4) i osłonę Gaussa. Poza nimi pozostaje wariacja mniejsza od dowolnej potęgi $1/Q$. Na czterech iloczynach dysków dokładne jądro i jego pochodne są ograniczone przez (23.3) na stałej odległości od $K$. W lemacie XVIII §3 wystarczają odcinki łączące punkty wewnątrz dysków. Dostajemy błędy
$$
 O(M^2 h_1+M^3 h_1^2)=o(1),\qquad
 N W=O(Q^{\rho-1+2\epsilon})=o(1).
$$
Najpierw zastępujemy punkty środkami **w dokładnym jądrze**. Dopiero potem przybliżamy jego cztery wartości przez $K_*$ z (23.3). Mnożymy teraz przez zsumowane masy $O(1)$, więc błąd $O_{\log}(Q^{-1/5})$ jest wystarczający niezależnie od $N$. Z (54.5) otrzymujemy
$$
 \det M_{\rm pełna}/\det M^\circ=|1+Z|^2-\beta^2|Z|^2+o(1)
$$
z $\beta$ oddzielonym od 0 i 1. Znaki są przeciwne. Jak w LIV jeden wrońskian jest ujemny i $m_f(r)>2\widehat q$. Zmniejszając $\eta$ otrzymujemy (96.1).

**Przykład.** Dla $u_n=\beta_0\log(n+1)$ i współczynników $\exp(-\exp(\Gamma u_n))$ z LXXXV przy $\Gamma\sigma_k>1$, $C_*>0$ wystarczy $\beta_0>1/\Gamma$. Obejmuje to dawną równość $\beta_0=2/\Gamma$ oraz część mniejszych odstępów. Przy $\Gamma\sigma_k\le1$ wystarczy $\beta_0\ge\sigma_k$.

**Do audytu.** Niezależnie sprawdzić jednostajność (95.3), fazę względną po zaokrągleniu, osłonę całki modułu i kolejność przejść w §3. Nowym ograniczeniem metody jest $\tau/\Gamma=1$ przy obciętym maksimum. Zawodzą wtedy oszacowania sumy wiersza w (95.7) i $NW$ w §3 przy dopuszczalnej stracie $Q^{o(1)}$. Nie wynika z tego, że granica w tym przypadku jest inna.
