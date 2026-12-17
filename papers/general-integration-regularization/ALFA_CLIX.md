# Alfa CLIX · te same moduły i dwie różne granice na podciągu

17 grudnia 2026 · A · [Warunek interpolacji](ALFA_CLV.md) · [Grupy jednego znaku](ALFA_LXXVIII.md) · [Kontrola](check_alfa_clix.py)

**Projekt kontrprzykładu.** Przy wcześniejszych wejściach analitycznych nie można w (155.1) zamienić $o(r/T)$ na dowolne $O(r/T)$, nawet przy wielomianowym rozdzieleniu wag. Dwa dodatnie szeregi o identycznych wagach i modułach współczynników mają ten sam profil liczony dla pojedynczych wag, a na tych samych rzędach
$$
 E^+_{r_j}\longrightarrow\mathcal C(k)>0,\qquad
 E^-_{r_j}\longrightarrow0 .\tag{159.1}
$$

## 1. Konstrukcja

Ustalmy $k_c<k<1/2$, $\sigma=\sigma_k$, $Y=\exp(t^k)$. Wybieramy rosnące całkowite $r_j$, $T_j=\log r_j$, np. $r_{j+1}=\lceil\exp(T_j^2)\rceil$, z dużym początkiem. W bloku $j$ piszemy
$$
 A_j=r_j^\sigma,\quad n_j=\lfloor r_j/T_j^2\rfloor,\quad h_j=r_j^{-H}
$$
z dużą stałą $H>4$ wybraną poniżej. Definiujemy
$$
 f_\pm(t)=e^{-Y}+\sum_j e^{-A_jY}
   \left(\frac{1\pm e^{-h_jY}}2\right)^{n_j}.
$$
Są dodatnie. Po rozwinięciu wagi to $A_j+l h_j$ dla $0\le l\le n_j$, współczynniki mają moduły $2^{-n_j}\binom{n_j}l$. Spełniamy XXXV, gdyż liczba wag do $A$ jest $O(1+A^{2/\sigma})$ i współczynniki są ograniczone. Każdy blok ma sumę modułów 1. Przy podziale na pojedyncze wagi działa (78.2), a logarytmiczna odległość kolejnych wag w bloku jest rzędu $r_j^{-H-\sigma}$. Na zwartym zakresie położeń wewnątrz $(0,1)$ przy $r=r_j$ występuje najwyżej ten blok. Gdy przedział zawiera $\sigma$ we wnętrzu, lewa strona (155.1) jest rzędu $n_j T_j\asymp r_j/T_j$, bo także cała szerokość jest wykładniczo mała w $T_j$. Wszystkie koszty są $\le n_j\log 2=o(r_j/T_j)$. Obydwa profile pojedynczych wag dążą do $\mathcal C(k)$.

Dla znaku plus łączymy cały blok przez (78.3). Koszt jest zerowy, a szerokość $\le r_j^{1-H-\sigma}$. Przy $r=r_j$ tylko blok $j$ może być blisko maksimum. Działają (80.1), (80.3) i punkt 1 LXXXI, co dowodzi pierwszej granicy.

## 2. Zanik bloku naprzemiennego

Dla znaku minus ustalmy $0<\eta<1$, $r=r_j$, $T=T_j$, $q=\lceil r+\eta r/(kT)\rceil$. Dla $p\le r$ w pasie (36.1) mamy $s\gtrsim_\eta 1/T$. Wystarczy rozważać ciągi z $\theta\to\theta_\infty<1$ przez (34.2) i redukcję XLIV dla pełnej funkcji. Bieżący blok i wszystkie późniejsze liczymy na dodatniej osi bez interpolacji na $K+\varepsilon^5$ z pionami, jak w CXVIII. Późniejsze mają $A_i>r^3$ i są natychmiast zaniedbywalne. W bieżącym przy $Y>r^2$ wystarcza zanik $e^{-A_jY}$ jak w CXVIII. Przy $Y\le r^2$ mamy dokładnie
$$
 \left(\frac{1-e^{-h_jY}}2\right)^{n_j}
 \le \exp(-(H-2)n_j T).\tag{159.2}
$$
Gdy $A_jY>rT^2$ wystarczy sam czynnik $e^{-A_jY}$ wobec kosztu $\exp(O(q))$. W przeciwnym razie
$$
 \theta+(1-\theta)x\le(1-\sigma+o(1))^{1/k}<1,
$$
więc zarówno $x$, jak i $\theta$ są ograniczone przez stałe $\zeta<1$ zależne wyłącznie od $k$. Na łuku $D+ux=-(1-x)u-\varepsilon\Re F_0+o(\varepsilon)\le C/T$ jak w CXLIII. Na pionie $u=O(1/T)$, (36.2) i (36.4) dają $D+ux\le C/T-s\log l$ po zwiększeniu $C$, gdzie $l\ge1$ jest wysokością z XXXVI. Stałą $C$ można ustalić niezależnie od $H,\eta$ w tym zakresie. Istotnie odniesienie wykorzystuje tylko pierwszą wagę, $\theta\le\zeta$ i $s\le C_0/T$ w wybranym pasie. Aby uniknąć zależności $C_0$ od funkcji z (34.2), można też bezpośrednio użyć jednostajnego wzoru CLII §1. Na pionie część liniowa od $s$ wraz z $ux$ to $-2s(1+A_3(l)-x)$, więc wystarczy zachować $-s\log l$ dla $l\ge e^2$ i pominąć ją dla $1\le l<e^2$. Reszta $O_{C_0}(T^{-2})$ nie wpływa na wybór $C$. Na łuku $-(1-x)u\le0$. Wybieramy raz $H>2C+5$. Z (159.2) po scałkowaniu dostajemy błąd w wariacji $O(\exp(-r/T))$.

## 3. Znak i dolna granica

Wszystkie wcześniejsze bloki mają $u_i/T=o(1)$ i łącznie $r^{o(1)}$ składników. W dowodzie LXXIX §2 dla $C_{\rm faz}=kL(1-p/q)\ge\eta/2$ i $k>k_c$ zachodzą oba ścisłe warunki końcowe, a na zwartej karcie środkowej brak kandydatów. Wcześniejsze wagi i pierwsza należą do zakresu małych $u_i$ w tym dowodzie. Wybieramy jedno odniesienie z XLIV §2 dla sumy do bloku $j-1$ wraz z pierwszą wagą, z interpolacją w $X_c$. Bieżący i późniejsze bloki dodajemy jako osobne wpisy na osi. Osłony XXXVI §4 są jednostajne przez majorantę z XXXV dla sumy modułów i wspólną pierwszą wagę. Z osłony jądra (23.3) i małej wariacji wszystkich poprawek iloraz dąży do 1. Jak w LXXIX §3 wykluczamy zera i ustalamy znak od dodatniego ogona. Stąd $\limsup E^-_{r_j}\le\eta$.

Dla dolnej granicy stosujemy argument LXXXI §4. W potrzebnym tam punkcie $q\sim r_j$ i $kL(1-p/q)\to3\eta$ ten sam dowód dodatniości w zerze działa ze stałą $H$ wybraną wyżej, ponieważ liniowy koszt dodatni nie zależy od $s$. Dla $f_-$ zachodzi (35.2) już dla indeksu 1. Pochodna po $Y$ każdego bloku przy $Y=1$ ma moduł $\le(A_i+n_i h_i)e^{-A_i}$, a suma jest mniejsza od $e^{-1}/2$ przy dużym początku. XXXIII i XXXIV §3 dają więc $\liminf E^-_{r_j}\ge-4\eta$. Zmniejszamy $\eta$ do zera.

**Zakres.** Wniosek dotyczy profilu przy ustalonym podziale na pojedyncze wagi. Łączenie całego naprzemiennego bloku naruszyłoby ograniczenie na $N_i$ w (78.2). Przykład wskazuje konieczność uwzględnienia rzeczywistego kasowania dużych bloków poza (155.1).
