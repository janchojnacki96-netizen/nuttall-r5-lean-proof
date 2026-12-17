# Alfa CXV · dowolne znaki i moduły, wspólne środki dla wielu rzędów

17 grudnia 2026 · [Punkty 2, 5 i 7](STATUS.md#kolejnosc) · [Siatka](ALFA_CIX.md) · [Zastosowanie](ALFA_CXVI.md) · [Test](check_alfa_cxv.py)

**Cel.** Przyjmujemy $0<k<1/2$, $s<\sigma_k$, $s>0$, $c=R_k(s)>0$, (109.1) i szereg (109.2) z dowolnymi rzeczywistymi $|d_n|\le1$. W tej części nie zakładamy żadnego z dwóch warunków na mnożniki w CIX. Pokażemy, że porażki (107.5) nie mogą utrzymywać się w zbyt wielu rozdzielonych rzędach, jeśli na każdej stałej względnej skali pozostaje dodatnia średnia kwadratów. Rozdzielamy argument geometryczny i przejście do wyznaczników.

## 1. Kąt jako funkcja dwóch logarytmów

Zachowujemy $T=\log q$ i $N_*,\omega$ z (109.5)–(109.7). Przy ustalonym małym $\eta>0$ bierzemy przedział czasów CVII §1, zmniejszając go poniżej jeszcze przed doborem $\lambda,\delta$. Oznaczmy
$$
 g(\theta)=G_x(s,C_b(\theta),\theta),\quad
 A(\theta)=2s g(\theta)/k,\quad L_1(\theta)=\log A(\theta),\quad
 R(\theta)=\frac{k\Phi_x(s,\theta)}{2g(\theta)}.
$$
Pochodna $G_x$ jest wzięta przy stałym $C$ przed podstawieniem. Przez (95.1)–(95.2) mamy $g>0$, $g'=vH_x\ne0$ i $R'\ne0$. Można dodatkowo wymagać, by dla $P=R\circ L_1^{-1}$ na całym wybranym przedziale argumentów
$$
 |P''|\ge c_0>0.\tag{115.1}
$$
Inaczej na otwartym przedziale $R=\alpha\log A+\beta$. Wszystkie funkcje są rzeczywiście analityczne na składowej $\{g>0\}$ sięgającej do małych dodatnich czasów. Po prawej kończy się ona zerem $g$ wewnątrz $(0,Z)$, bo przy $\theta\uparrow Z=(1-s)^{1/k}$ mamy $G_x<0$ przez rozwinięcie XCV §1 i $Z'<0$. Tożsamość przedłużyłaby się do tego końca od lewej. Po pomnożeniu przez $g$ prawa strona dążyłaby do 0, a $k\Phi_x/2$ ma niezerową granicę przez (95.1). Sprzeczność. Wystarczy wybrać mniejszy domknięty przedział dodatniej długości z zapasem.

Przy $y=\log n$ rozwiązujemy równanie $\log N_*(T,\theta)=y$ względem $\theta$ na tym przedziale i oznaczamy otrzymaną fazę przez $\Omega(T,y)$. Ustalamy duże $T_0$ i piszemy
$$
 T=T_0+t,\quad L_*=\ell(T_0-2\log T_0),\qquad
 y=T_0-2\log T_0-\log L_*+u .
$$
Istnieje prostokąt $|t|\le h$, $u\in J$ o stałych dodatnich wymiarach, na którym powyższa procedura jest określona i
$$
 T_0^{-1}\Omega(T,y)= L_* P(u-t)+o(1)\qquad\text{w normie } C^3(t,u).
 \tag{115.2}
$$
Rzeczywiście (109.5) daje $\log N_*=T-2\log T+\log A(\theta)-\log L_*+o(1)$ i (109.7) daje $\omega/T_0=L_*R(\theta)+o(1)$. Dla pochodnych do trzeciej włącznie przechodzimy w samych równaniach (109.5) do zmiennych $t,\theta,a,C$. Wszystkie przesunięcia argumentu $T_0-2\log T_0$ w $b',\ell$ są ograniczone na karcie. Mamy $b'\to s$, $\ell=L_*+o(1)$, $d=\ell+\ell'=L_*+o(1)$ z pochodnymi do rzędu 3, $b(v_*)/T\to s$ z tymi pochodnymi. Funkcje $J,P_0$ z XCVII i ich pochodne po $x$ mają po podstawieniu te same granice jak w XCV §1, używamy wyłącznie $P_{0,x}$. Graniczna macierz względem $a,C$ jest odwracalna jednostajnie po $l_0\le L_*\le l_1$. Kolejne różniczkowania równań zachowują więc zbieżność z podanymi pochodnymi. Wybieramy $J$ we wnętrzu obrazu $L_1$, $h$ małe, by $u-t$ pozostawało wewnątrz z zapasem. Odwrócenie po $\theta$ jest jednostajne przez $L_1'\ne0$. To dowodzi (115.2) bez założenia granicy $L_*$.

## 2. Rozdzielenie wielu kątów

Dla $T_i\in[T_0-h,T_0+h]$ piszemy $\Omega_i(u)=\Omega(T_i,y(u))$. Z (115.1)–(115.2) mamy na $J$
$$
 |(\Omega_i-\Omega_j)'|\gtrsim T_0|T_i-T_j|,\qquad
 |(\Omega_i-\Omega_j)''|\lesssim T_0|T_i-T_j|.
$$
Pierwsze oszacowanie wynika z jednego znaku pochodnej mieszanej, drugie z ograniczenia trzeciej pochodnej. W szczególności błąd nie jest różnicą dwóch niekontrolowanych $o(T_0)$. Dla całkowitego $b\ne0$ przez całkowanie przez części
$$
 \left|\int_J e^{ib(\Omega_i-\Omega_j)}du\right|
 \le\frac{C}{|b|T_0|T_i-T_j|}.\tag{115.3}
$$

Wybierzmy $m$ liczb $T_i$ oddalonych parami o co najmniej $1/T_0$, w kolejności rosnącej. Rozwinięcie kwadratu i (115.3) dają
$$
 \int_J\left|\frac1m\sum_{i=1}^m e^{ib\Omega_i(u)}\right|^2du
 \le C\frac{\log(2m)}m.\tag{115.4}
$$
Dla każdego ustalonego $b$ i $m$ mamy to samo z błędem $o(1)$ w sumie po całkowitych $n$ z $u_n=\log n-T_0+2\log T_0+\log L_*\in J$, z wagą $1/n$. Mamy bowiem krok $1/n+O(1/n^2)$, pochodną integrandu $O_b(T_0)$ i $n\asymp\exp(T_0)/T_0^2$. Tu $u_n$ jest tylko lokalną współrzędną na $J$.

**Wniosek.** Dla dowolnego promienia $\lambda>0$ i $\epsilon>0$ można ustalić $m$ tak duże, by dla wszystkich dużych $T_0$ kąty $\Omega_i(u_n)$ tworzyły sieć o promieniu $\lambda/2$ na okręgu poza zbiorem indeksów o sumie wag $1/n$ mniejszej niż $\epsilon$. Wystarczy podzielić okrąg na skończenie wiele łuków długości $<\lambda/2$ i wewnątrz każdego wziąć gładką nieujemną funkcję o dodatniej średniej. Obcinamy szereg Fouriera z błędem jednostajnym poniżej ćwierci średniej. Brak kąta w tym łuku wymusza odchylenie kombinacji skończenie wielu niezerowych częstości o co najmniej połowę średniej. Stosujemy (115.4), nierówność dla miary przez drugi moment i sumujemy po łukach. Stałe dobieramy w kolejności $\lambda,\epsilon$, obcięcie, $m$, a dopiero potem $T_0$.
