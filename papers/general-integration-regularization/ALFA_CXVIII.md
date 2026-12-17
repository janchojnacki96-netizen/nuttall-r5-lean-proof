# Alfa CXVIII · odcięcie zależne od rzędu przed deformacją

17 grudnia 2026 · [Punkty 2 i 4](STATUS.md#kolejnosc) · [Grupy](ALFA_XCIX.md) · [Skok](ALFA_CIV.md) · [Tempo](ALFA_CXIX.md)

**Problem.** W CV z $C_*=0$ wynikało, że istotne wagi leżą przy $\sigma_z$ lub przy zerze. Na podciągu $M(r)\to0$ nie musi tak być. Podajemy warunek wystarczający pozwalający zachować cały stały przedział położeń. Nie wymagamy $M(r)\to0$.

Bierzemy obie klasy XCIX osobno, $k_c=1-2/\pi\le k<1/2$, $T=\log r$ i ich stałe grupy z kosztami $D_n$. Zakładamy na badanych rzędach dla pewnych stałych $0<d<1$ i $0<\delta_0<1/4$
$$
 dT<u_n\le (1+\delta_0)T\quad\Longrightarrow\quad D_n\ge r^{1+\delta_0}.\tag{118.1}
$$
Przedział może być pusty. Jeżeli $\Gamma=\liminf\log(1+D_n)/u_n>1$, warunek działa dla **wszystkich** dużych rzędów. Wystarczy $1<\gamma<\Gamma$, $d>1/\gamma$ i $1+\delta_0<\gamma d$. W (77.5) usunięte grupy nie mogą dać dodatniego kandydata, bo $v_x R_k(x)\le\pi/2$ i $kTD_n/(2r)>\pi/2$ dla tych z $x=u_n/T<1$.

## 1. Osłona na dodatniej osi

Zachowujemy pierwszą wagę i wszystkie całe grupy do $dT$. W (36.1) przy $q=r+O(r/T)$, $\theta\le\theta_c<1$, resztę przenosimy na $K+\varepsilon^5$ z pionami, jak w CIV §1, **bez** interpolacji i bez przechodzenia w $x$ poza rzeczywistą dodatnią półoś. Niech $Y=\exp(L(\theta+(1-\theta)x)^k)\ge1$. Dzielimy przypadki w zależności od iloczynu $A_nY$.

- Jeżeli $A_nY\le r^{1+\delta_0/2}$, to dla usuwanej grupy zachodzi (118.1) przy dużym $r$. Sumując (78.4) po stopniu dostajemy
$$
 \log|e^{-A_nY}B_n(A_nY)|
 \le-D_n+O(1+u_n+N_n(1+\log(N_n+1)+u_n^2))+4A_nY.
$$
W (78.2) mamy $N_n\le\exp((1/2+o(1))u_n)$, a w (78.3) przyjmujemy $N_n$ stałe. Zatem prawa strona jest $\le-r^{1+\delta_0}/2$. Użyliśmy tu stałych grup przed rozdrabnianiem.
- Gdy $A_nY>r^{1+\delta_0/2}$, wracamy do pierwotnych składników z $a_j\ge A_n$. Po oddaniu połowy zaniku na sumowanie według XXXV zostaje czynnik co najwyżej $\exp(-r^{1+\delta_0/2}/2)$.

Przy $Y\le r^2$ mamy $x=O(1)$, wielomianowy koszt pozostałych czynników i co najwyżej $\exp(O(q))$ za normalizację i $e^{qwx}$, z całkowalnym czynnikiem na nieograniczonym pionie z (36.4), $qs\to\infty$. Przy $Y>r^2$ wystarcza zanik $e^{-c'Y}$ po zsumowaniu, bo $x=O((1+\log Y)^{1/k})$. Jak w CIV §1 otrzymujemy błąd w wariacji
$$
 O\big(\exp(-r^{1+\delta_0/3})\big).
$$
Ograniczenie samego $Y$ przez $r^2$ w pierwszym przypadku bez podziału według iloczynu nie dawałoby potrzebnego wyniku.

## 2. Skok sumy zatrzymanej

Zachowana suma jest skończona i $a_j\le C r^d$. Skok w (37.1) przy $\theta/(1-\theta)<B\varepsilon^2$ liczymy **dla niej**. Nie zakładamy przedłużenia całego szeregu na długim odcinku zespolonym. Przy $z=-x$, $\rho=\theta/(1-\theta)$ i $0<z-\rho\le q^{-1/2}$ argument $v=(t+(T_0-t)x)^k$ ma moduł $\le (T_0 q^{-1/2})^k=o(1)$. Na stałym małym dysku wokół 0 mamy $\Re e^{b_0v}\ge1/2$. Odcięty ogon ma tam osłonę z §1, bo przy małym iloczynie można użyć $A_n|Y|$ w (78.4), a przy dużym $\Re Y\gtrsim|Y|$. Stąd różnica funkcji i każdej ustalonej pochodnej na mniejszym dysku jest $O(\exp(-r^{1+\delta_0/3}))$. Wolno wstawić pełny skok na tym krótkim odcinku z błędem bezwzględnym pochłaniającym normalizację $\exp(O(q))$ oraz całkowanie z (36.3). Nie dzielimy błędu przez $(z-\rho)^\mu$ przy samym końcu. Pierwszą potęgę pełnego szeregu mamy z [CIII](ALFA_CIII.md).

Przy $q^{-1/2}<z-\rho\le c_0/T_0$ dla małego $c_0$ działa ta sama osłona na dysku i czynnik $e^{-u\sqrt q}$ z (37.6). Dalej do $B\varepsilon^2$, na obu brzegach, $|Y|\le\exp(O(L\varepsilon^{2k}))=q^{o(1)}$, więc zatrzymana suma ma moduł co najwyżej $\exp(q^{d+o(1)})$ po uwzględnieniu liczby składników. Teraz tłumi ją $e^{-c_0 q u/T_0}$, $u\ge w_0\gtrsim1$. Zachowujemy co najmniej połowę tego zaniku. Jest to osłona względem czynnika $e^{qD(u)-qu\rho}$ jak w (37.6). Podział na dwa zakresy jest potrzebny, bo przy $d>1/2$ sam $e^{-u\sqrt q}$ mógłby nie wystarczyć.

## 3. Jedna macierz odniesienia i dwa zakresy wag

Używamy tylko pierwszej transformaty z interpolacją jako $M^\circ$ według CI. Na $\theta\le\theta_c<1$ wybieramy stałe XLI, potem małe $\rho_0<d$ jak w XC §1. Grupy zatrzymane do $\rho_0 T$ obsługujemy przez początek CIV §§2–3 i XC §§2–5. Interpolacja w tej części jest liniowa. Na lewo od $X_c$ stosujemy parabolę z XXXVII, na skośnej części rozdzielenie w $x_\natural$. Osłony wykorzystują $s=O(\varepsilon)$, $s\ge0$, (101.1) oraz $u_n/L\le2\rho_0$. W CIV założenie o dalekim ogonie służyło wyłącznie do jego odrzucenia i przywrócenia skoku. Tutaj te czynności zastępują §§1–2. Dla $k>k_c$ te same lokalne nierówności obowiązują przez XLI i (89.1), niezależnie od znaku $P(1-k)-1$.

Dla $\rho_0 T<u_n\le dT$ stosujemy całkę od zera bez interpolacji jak w XC §1. Jej skok dodajemy do poprzedniego przed użyciem §2. Na prawym końcu wybieramy $U_+<1$ z $1-(\theta+(1-\theta)U_+)^k<\rho_0/3$. Działa zanik z XC §1 od $P-\delta$ do osi i na dalszej osi. Wystarczy $qs\to\infty$ w (36.4). Na lewym końcu rozróżniamy dwie granice czasu.

1. Gdy $\theta\to0$, wybieramy $U_->0$ tak małe, by na części od paraboli do $U_-$ przy wysokościach $O_H(\varepsilon)$ było $|\theta+(1-\theta)x|^k\le1-d-\xi$ z pewnym $\xi>0$. Stałe $H$ dobieramy jak w LXXIX §2 po ustaleniu $U_-$. Dzięki $a_j\le Cr^d$ mamy tu osłonę $\exp(q^{1-\xi/2})$ potrzebną w XXXVII. Idziemy do $P+H$ jak w C §2. Każda z tych grup ma przy $U_-$ wartość $\Re(z+u_n)\le-cL$, więc jej dalsza droga zaczyna się na wysokości $P+H$. Ewentualny pion do $P-\delta$ i powrót kasują się na tej samej drodze w $w$ przed oszacowaniem zgodnie z CIV §4. Wszystkie siodła tego zakresu są oddzielone od $X=0,1$.
2. Przy $\theta\to\theta_\infty\in(0,1)$ stosujemy lewy koniec C §2. Na małej paraboli mamy zapas do $P$, a w $U_-$ również (44.3) przy $S=0$. Dla siodeł przy tym łączniku działa stały ubytek. Nie potrzeba rozdzielania szeregu poza pierwszym pasem, bo pozostała suma jest skończona.

W środku stosujemy LXXIX §2 z dokładnymi działaniami (79.2). Znaki odnosimy do tej samej pierwszej wagi. Przy łączeniu grup z XCII §2 odległych od siebie o $O(q^{-7/8})$ na granicy $\rho_0 T$ wybieramy dla całej łączonej rodziny jedną z dwóch reprezentacji. Obie dopuszczają przesunięcie podziału o $o(1)$ w $u$ dzięki zapasowi w $\rho_0$, a (89.1) identyfikuje działanie. Dla $\theta\to1$ używamy osobno XXXVIII §4 dla pełnej funkcji.

W efekcie przy (118.1) wolno użyć jednocześnie skoku z §2 i kart dla wszystkich aktywnych położeń $0<u_n/T\le d+o(1)$. Zależności od wcześniejszych osłon operatorowych i deformacji pozostają jak w CV. [CXIX](ALFA_CXIX.md) stosuje ten rozkład do podciągów zerowych.
