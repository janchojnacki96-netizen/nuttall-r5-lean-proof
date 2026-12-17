# Alfa CXIX · tempo przy zaniku profilu na podciągu

17 grudnia 2026 · [Punkty 2, 4 i 5](STATUS.md#kolejnosc) · [Odcięcie](ALFA_CXVIII.md) · [Porównanie progów](ALFA_CV.md) · [Test](check_alfa_cxix.py)

**Projekt twierdzenia.** W obu klasach XCIX, dla $k_c\le k<1/2$, na wszystkich rzędach objętych (118.1) mamy przy tych samych założeniach analitycznych co w CV i CXVIII
$$
 \boxed{E_r=\max\{M(r),J(r)\}+O(W/T),\qquad
 T=\log r,\quad W=\log T,\quad J(r)=\frac{kT}{2r}(X_f(r)-2r).}\tag{119.1}
$$
Tutaj $M(r)$ pochodzi z **ustalonych** grup, a $X_f$ z (38.4) dla pełnej funkcji. W szczególności gdy $\Gamma>1$, nie potrzeba założenia o granicy $M$ ani $C_*=0$. Obejmuje to przypadek $\liminf M=0<\limsup M$. Dla $\Gamma\le1$ wystarczy lokalne (118.1) na badanym podciągu.

## 1. Jeden prostokąt zamiast otoczenia pojedynczego zera

Zatrzymujemy wszystkie grupy z $u_n\le dT$ przed zmianą $q$. Przy rozdrobnieniu według XCIII §1 i (99.1) każda nowa część ma $u_i/T\le d+O(1/T)<d_1<1$ dla ustalonego $d_1$. Rozdrabniamy wyłącznie grupy zatrzymane. Na granicy nie dodajemy punktów z usuniętej grupy. Z (118.1) i CXVIII §1 dotyczy to jednocześnie profilu i błędu na osi. Do obliczania $P_r(q)$ jak w (105.2) bierzemy wszystkie takie części z $kT^2D_i/(2ru_i)\le B$ przy dużym stałym $B$. Przez (89.3)–(89.4) mamy jeden prostokąt $[0,d_1]\times[0,2B]$ oraz małe czasy, dla których $\theta<(1-d_1)^{1/k}$ z zapasem. Poza granicą kosztu jest ubytek $\gtrsim q x_i/T$ w wykładniku, $x_i=u_i/T$.

Na każdym stałym zakresie z dala od zera porównanie minimalnego kosztu i zmiany położeń z CV §1 daje $O(1/T)+r^{-1+o(1)}$ w profilu. Blisko 0 przy $k>k_c$ mamy $R_k<0$ z zapasem, więc maksymalizacja z zerem usuwa cały ten początek. Przy $k_c$ mamy $R_k(x)=O(x)$ i argument z kosztem $O(x^2)$ z CV §1 stosuje się bez zmiany. A zatem
$$
 P_r(q)=M(r)+O(W/T),\qquad
 |P_r(q)-P_r(q')|\le K|\log(q/q')| \qquad
 (r\le q,q'\le r+A r/T).
$$
W drugiej nierówności używamy wyłącznie (89.3) na prostokącie, z tym samym zbiorem indeksów. Argument $x$ w (89.3) to $u_i/\log q$. Błąd zastąpienia go przez $u_i/T$ jest jednostajny łącznie z kosztem podzielonym przez $x$.

Wybieramy $A$ tak duże, by $kA>\mathcal C(k)+2$. Wtedy $C_r(q)=kL(q,0)(1-r/q)$ przekracza wszystkie progi na prawym końcu. Jak w CV §2 istnieje jedno rozwiązanie $q_S$ równania $C_r=P_r$. Przy $q_J=X_f(r)/2$ i $q_0=\max(q_S,q_J)$ mamy $q_0-r=O(r/T)$, $C_r(q_0)\gtrsim1/W$ przez rozwinięcie $J^{-1}$ w (105.1). Wystarczy wykazać (105.4) dla tego $q_0$.

## 2. Kontrola wszystkich rozmiarów i dwóch znaków

Bierzemy $\Delta=r^{-\delta}$ z odpowiednio małym stałym $\delta>0$. Przy $q_+=\lceil q_0+\Delta r/T\rceil$ w zerze $C_r-P_r\ge c_1\Delta$. Dla każdego $p\le r$ w pasie (36.1) mamy (105.5) ze wszystkich kart. Zmiana czasu przy stałym $q,p$ zachowuje osłonę z mniejszą stałą dla małych $\theta$ przez (77.2), (89.2) i ograniczone pochodne na prostokącie. Przy granicy czasu dodatniej na kartach wewnętrznych stosujemy
$$
 G(\sigma,C,\theta)<G(\sigma,C,0)
$$
z jednostajnym zapasem na zwartych zakresach przez (77.2). Wartości $C$ i $\sigma$ w tych dwóch czasach różnią się o $O(1/T)$ dla $\theta\le\theta_c<1$. Zestawiamy działania po normalizacji $kL/2$, przy ograniczonym koszcie w tej normalizacji. Większy koszt pochłania ograniczone maksimum działania. W karcie przy $\sigma\to0$ granica $g(0,C,\theta,0)=(P(1-k)-1/(1-\theta)-C)/(k(1-\theta))$ jest ściśle ujemna. Tutaj $P=\pi/2$. Przy małym $\sigma$ i granicy czasu bliskiej 1 można od początku zmniejszyć pomocnicze $\rho_0$ w CXVIII, nie zmieniając pierwszej wagi. Poza kartami stosujemy CXVIII §3. Wariacja skoku znika z zapasem przez (38.5) jak w CV §3, bo $q_+\ge q_J+\Delta r/T$. To daje $m_f(r)\le2q_+$.

Jeżeli $C_r(q_0)-P_r(q_0)>\Delta$, to $q_0=q_J$, a poziomy z CV §4 zachowują zapas wszystkich kart. Wspólny znak odniesienia i (38.7) stosujemy przez CXVIII §2. W pozostałym przypadku $P_r(q_0)\gtrsim1/W$. Na tym samym prostokącie bierzemy $q_-$, $\theta_*$ i $p\le r$ z CV §5. Warunki dla wyboru XCII są z XCIII §1, a (89.6) obowiązuje na całym prostokącie. Zmniejszamy $\delta$ po jego ustaleniu. Ubytek od zmiany $q$ w $P_r$ jest $O(\Delta/T)$ przy ustalonym $K_0$, od czasu $O(\Delta)$, podczas gdy $C_r$ maleje o $(k+o(1))K_0\Delta$. Zapewnia to $p=r+O(\Delta r/T)$ i dodatni zwycięski próg $\gtrsim1/W$.

Występują dwie możliwości po przejściu do podciągu.

- Przy $x_*\to0$ dodatni próg wymaga $k=k_c$ oraz $x_*\gtrsim1/W$ z (89.5) i błędu $O(W/T)$. Zachodzi (89.7) jak w CV §5.
- Przy $x_*$ oddzielonym od zera jego granica może być dowolna w $(0,d_1]$. Dla tych kart (81.2) i $\beta\gtrsim1$ wynikają z (77.2) i geometrii LIII. Nie wymaga to już $x_*\to\sigma_z$.

W obu przypadkach $Tx_*\to\infty$ i działa (93.3). Przy $q_0\ge q_J$ mamy $\mathcal H(r,q_0)\le0$, a (38.5) daje dla badanego $p,q_-$ osłonę $d_0(p,q_-)\le O(\Delta W/T+T/r)=o(\Delta)$ jak w CV §5. W obu oknach czasu $\theta\ge\Delta/2$, więc z (38.3) i CXVIII §2 skok jest wykładniczo mały, również przy remisie progów. Z (93.4) i CI otrzymujemy ujemny wyznacznik w jednym czasie. Zatem $m_f(r)>2q_-$, co daje (105.4). Przejście do (119.1) kosztuje $O(W/T)$ także gdy $P_r$ nie maleje do zera, bo $P_r=O(1)$ i $(T/L)(q_S/r)=1+O(W/T)$.

## 3. Przykład bez globalnego warunku na koszt

Niech $u_1=4$, $u_{n+1}=u_n^2$ i
$$
 Y=e^{t^k},\qquad f(t)=e^{-Y}+\sum_{n\ge1}\exp(-e^{u_n}Y).
$$
Są to pojedyncze wagi o $D_n=0$, $\Gamma=0$, spełniające (91.5). Przy $r_n=\lfloor\exp(u_n^{3/2})\rfloor$ przedział (118.1) jest pusty dla dużych $n$, np. przy $d=3/4$, $\delta_0=1/10$. Wszystkie dopuszczalne $x_i$ są $\le(1+o(1))/\sqrt{u_n}$. Zatem przy $k>k_c$ mamy $M(r_n)=0$, a przy $k_c$ jest $M(r_n)=O(1/\sqrt{u_n})=o(J(r_n))$. Dostajemy na tym podciągu
$$
 m_f(r_n)-2r_n\sim \frac{2r_n}{k\log r_n\log\log r_n}.
$$
Przy $r_n'=\lfloor\exp(u_n/\sigma_k)\rfloor$ jeden kandydat dąży do $\mathcal C(k)$, zatem $E_{r_n'}\to\mathcal C(k)>0$ przez (103.4). To różne skale tej samej funkcji. [Test](check_alfa_cxix.py) nie tworzy wielkich liczb $r_n$, operuje na ich logarytmach.

**Granica argumentu.** Przy $\Gamma\le1$ bez (118.1) możliwe są wagi z $u_n/T\to1$ o kosztach zbyt małych do odrzucenia na osi. Zbliżenie siodła do $X=0$ wymaga wtedy nowych osłon. Nie wnioskujemy też o dowolnych szeregach spoza klas XCIX.
