# Alfa CCXVIII · odbiór trwałego styku i złożenie profilu

17 grudnia 2026 · [A3–A4](PLAN_ABC_PO_CXCVIII.md) · [Dwa maksima](ALFA_CLXXXVII.md) · [Interakcja](ALFA_CLXXXVIII.md) · [Macierz](ALFA_CCXVII.md)

**Twierdzenie warunkowe.** Dla nieskończonego szeregu XXXV §1 przy $0<k<1/2$ i (176.1) na badanym ciągu, przy wejściach skalarnych i konturowych CLXXVII, CLXXIX, XC–XCIII, CXXII i (101.2), otrzymujemy dla każdych dopuszczalnych cięć
$$
 E_r=M_{\rm bl}(r)+o(1),\qquad
 m_f(r)=2r+\frac{2r}{k\log r}\big(M_{\rm bl}(r)+o(1)\big). \tag{218.1}
$$
Sprawdzamy tutaj krok CLXXXVI–CLXXXVIII przy wspólnych wejściach. Zależności powyżej nie obejmują już jako założenia samego (188.1). Równość (218.1) nie daje progu efektywnego. Dla gęstości spoza (176.1) nie wnioskujemy jej przez przybliżenie.

## 1. Audyt wyboru i dwóch skal

Rozpatrzmy trwały styk z CLXXIX §3, $0<6\eta<B_k$, $q=\lfloor r+(B_k-3\eta)r/(k\log r)\rfloor$, $T=\log q$, $R=q/T$. Na lewo od cięcia używamy (89.3), na prawo (176.4) i zamrożenia (122.4). Na prawej karcie położenia $x$ mają środek graniczny $x_0>0$ przez ścisły znak trzeciej pochodnej z CLXXIX i dodatnią drugą w 0. Cięcie dobieramy w $(\rho_j,2\rho_j)$ przy $\rho_j\downarrow0$, z (176.2) oraz unikaniem $2/r$ na karcie tego cięcia. Jest to możliwe po zwiększeniu progów dla każdego ustalonego małego $\rho_j$, bo liczność przy cięciu jest $\le q^{C\rho_j}$, a obszar wyboru ma długość rzędu $T^{-2}$. Podział XCI po lewej nie narusza prawego bloku.

**Kolejność.** Najpierw bierzemy stałe dyski testów $D\Subset D'$ i nieco większą dziedzinę jądra wokół $w_0=2i\cosh v_0$. W $D$ iloraz różnicowy (124.2) jest oddzielony od zera, $\Re F_p\ge c_0>0$ przez (125.3) i ciągłość. Potem dobieramy boki prostokątów i małą stałą kartę $x$. Następnie dla każdego $j$ ustalamy dodatni czas $\theta_j\downarrow0$ i cięcie jak wyżej. Przy tym czasie poza otoczeniem $|x-x(\theta_j)|<1/j$ na prawej karcie istnieje stała strata $d_j>0$, z jedyności dodatniego styku i zwartości. Wybieramy $a_j\le1/j$ z $C a_j<d_j/4$, dopiero potem rząd początkowy schodka. Wymagamy
$$
 3Tq^{-1/2}=o(a_j),\quad 1/T=o(a_j),\quad T\theta_j\to\infty,
 \quad q^{-j}\gg e^{-c_j R},
$$
gdzie $c_j>0$ obejmuje także stratę poza kartą z CLXXIX §2. W każdym warunku małości można żądać czynnika $1/j$ na całym schodku. Błędy zbieżności zbiorów i (176.4) po podzieleniu przez $R$ bierzemy $\le a_j/j$. Żaden krok nie wymaga dodatniego $d_j$ niezależnego od $j$.

W zmiennej $z=T(\theta-\theta_j)$ wykres $p_e$ jest minimum progów rozmiaru z CLXXXVII §2. Aktywne $x,b'$ dążą do 0, co wynika z porównania z ustaloną dalszą wagą, (89.4) i $x\le2\rho_j+o(1)$. Dostajemy $p_e=p_b+o(R)$, $\operatorname{Lip}_z(p_e-p_b)=o(R/T)$, bo $\partial_\theta C_i-\partial_\theta C_e=o(1)$ na aktywnych gałęziach. Osłona przechodzi na minimum przez całkowanie po rzeczywistej osi. W drugą stronę, co istotne dla kontroli prawej karty, $p_e\le p_b+O(R\log T/T)$ z jednej ustalonej wagi. Przy $p\le p_e-q^{1/50}/2$ ubytek każdej lewej grupy to co najmniej $c q^{1/50}/T$ przez $x\gtrsim1/T$ w (89.2). Pochłania koszt $q^{o(1)}$ w logarytmie.

Na pierwszym wykresie CLXXXVII §3 maksimum wewnętrzne osiąga się po ewentualnym obniżeniu, bo mnożenie testów przez wykładnik przesunięcia w obie strony daje (186.5). Karę $\delta_q R$ dobieramy po osłonie w $p_e$, większą od dodatniej części logarytmu normy podzielonej przez $c_0$ z zapasem rosnącym do nieskończoności, nadal $o(R)$. Na afinicznej stycznej z nachyleniem gładkiej części, po usunięciu obrotu z (124.2), mamy na promieniu $a_j$ logarytm dodatni normy $o(Ra_j)$. Poza otoczeniem styku koszt przesunięcia $Ca_jR$ pochłania $d_jR$. Wewnątrz zmiana po obrocie ma osłonę
$$
 C R a_j(1/j+|x(\theta_j)-x_0|+\theta_j+\delta_q+o(1))+O(q/T^2).
$$
Ostatni koszt to (122.5). Poziom mniejszy od $p_b$ tylko obniża normę na osi, dodatnia nadwyżka jest $O(R\log T/T)$, którą również wybieramy $\le Ra_j/j$. Ewentualny stały spadek rozmiaru przenosimy mnożnikiem z $\Re F_p>0$ na dysku. Nie stosujemy jednostajnej luki przy $\theta=0$.

**Załamanie.** Przy $u\le a_j/2$ całka Poissona osłony $CR(\eta_R|t|+O(t^2))$ na średnicy i miara harmoniczna łuku dają
$$
 \log^+(\|L\|/M)\le R u\,[o(1)+O(a_j)+O(\eta_R(1+\log(3a_j/u)))]
$$
na dysku promienia $u$. Tu $\eta_R=o(1/T)$, więc nawias znika jednocześnie dla $u=A/R$ z dowolnym stałym $A$ i $u=3T/\sqrt q$. Dzieląc $g-g(w_0)$ przez $b_R-b_R(w_0)$ jak w (186.4), dostajemy błąd normy $\le C M/A+o(1)$ z pochodnej Cauchy'ego. Najpierw granica po rzędach, potem $A\to\infty$. Otrzymujemy jedną masę w maksimum o normie $M$.

Gdy pierwsze maksimum jest za małe, wybieramy $\theta_*$ z XCII w $|z|\le1/3$. Wyjątkowa długość z (89.6) to $o(1/T)$. Na $|\theta-\theta_*|\le2/\sqrt q$ pozostaje jedna analityczna gałąź $p_e$ z zapasem (92.1) poza połączoną grupą. W drugim wykresie używamy $y=\sqrt q(\theta-\theta_*)$. Nachylenie afiniczne pierwszego wykresu można zmienić na rzeczywistą pochodną aktywnej gałęzi. Koszt tej zamiany dla $|y|\le2$ wynosi $o(R/T)\cdot O(T/\sqrt q)=o(\sqrt q)$. Koszt pozostałych zmian to $O(q^{1/50}+R/q)=o(\sqrt q)$, a pierwszy szacunek na promieniu $3T/\sqrt q$ już daje $o(\sqrt q)$. Można więc użyć prawdziwego analitycznego wykresu $P_2$ z CLXXXVII §4 przy $R_2=\sqrt q$, bez błędu na średnicy. Dla $|y|\ge9/10$ kara przewyższa $2q^{1/50}$, zatem ewentualne maksimum $M$ jest wewnętrzne. Zastosowanie (186.4) jest uprawnione także w tej skali.

## 2. Kontrola interakcji bez odwrotności małego bloku

Niech $\beta\sim x_*/k$ będzie parametrem końca. Mamy $\beta\to0$, $T\beta\to\infty$ z XCIII §2, bo każdą ustaloną wagę ostatecznie wyprzedza następna przez (89.5). Niech $J$ oznacza funkcjonał wnętrza na $D'$ po zaokrągleniu, wraz z jego sprzężeniem, $u=|1+Z|$, gdzie $Z$ jest znormalizowaną masą końca. Dla $|Z|\le2$, $\|J\|\le M_1$ mamy
$$
 |\mathcal D-(u^2-\beta^2 |Z|^2)\mathcal D_i|
 \le C_{M_1}\|J\|(\beta u+\beta^2)+o(\beta^2).\tag{218.2}
$$
Istotny jest czynnik $\|J\|$ przy obu składnikach.

Najpierw zastępujemy miary końca punktami. W stopniu $j+n$ z $j$ punktami końca i $n$ wewnętrznymi dzielimy wiersze i kolumny końca przez $T^C$. Z (23.3) i (92.5) po odjęciu powtórzonych wierszy koszt jest najwyżej
$$
 \frac{(2e C')^{j+n}}{(j+n)^{(j+n)/2}}\ T^{C' j}q^{-c(j-2)_+}.
$$
Dla $j\ge3$ wyłączamy $T^{3C'}q^{-c}$, pozostałe potęgi $T^{C'}q^{-c}$ są $\le1$. Przy $j\le2$ zamiana mas i wpisów na model kosztuje $O(T^{C''}q^{-c'})$ po zsumowaniu, dzięki Cauchy'emu na większych dyskach i błędom potęgowym. Oba koszty to $o(\beta^2)$. Resztę zewnętrzną o wariacji mniejszej od każdej potęgi szacujemy tak samo, z dodatkowym czynnikiem malejącym dla każdego jej punktu. Operujemy na jądrach holomorficznych w zmiennych wewnętrznych, więc stosowanie norm kolejno po zmiennych jest legalne.

Po podzieleniu wierszy i kolumn końca przez pierwiastki przekątnych końcowy blok z jednostką ma wyznacznik $u^2-\beta^2|Z|^2$ i wpisy $O(u+\beta)$. Wpis mieszany to $O(\sqrt\beta)$, gdyż w modelu $\sinh$ kosztuje $O(\beta^{-1/2})$, a odwrotny pierwiastek przekątnej $O(\beta)$. Odległość dysków od końca jest stała. W rozwoju z dwoma dołączonymi wierszami użycie jednej pary przejść między blokami kosztuje $O(\beta(u+\beta))$, dwóch par $O(\beta^2)$. Po wybraniu tych wpisów zostaje minor wewnętrzny ograniczony przez $C^n n^{n/2}$. Liczba wyborów jest $\le C(n+1)^4$. Występuje przynajmniej jeden punkt wewnętrzny, więc wyłączamy $\|J\|$, a szereg po podzieleniu przez $n!$ jest zbieżny dla każdego stałego $M_1$. To dowodzi (218.2).

## 3. Jedna para rozmiarów na oba czasy

Gdy któreś maksimum osiąga $M=\cosh v_0/|K_0|$, wybieramy $h$ najbliższe rzeczywistemu $p_*$ w $\frac12\mathbb Z$. Ustawiamy $\Delta q=0$ lub $1/2$ tak, by $p'=h+\Delta q$ było całkowite. Mamy $|\Delta p-\Delta q|\le1/4$. Z (125.2)–(125.5) logarytm znormalizowanego modułu względem środka przedziału (125.1) ma moduł $\le v_0/2+o(1)$, a półszerokość wynosi $v_0$. Ruch o $Y/q$ daje fazę o prędkości granicznej $-2\sinh v_0$. Na każdym ustalonym odcinku długości $>2\pi/(2\sinh v_0)$ iloraz wewnętrzny osiąga zatem oba znaki z zapasem $\sigma>0$ niezależnym od początku odcinka. Osłona normy po przejściu $D\to D'$ też może być ustalona przed wyborem odcinków. Dla każdego ustalonego zakresu $Y$ błąd (186.4) razy koszt mnożnika znika, a jego wartość w środku ma graniczny moduł niezależny od $Y$.

Przy pierwszym maksimum lewa część znika. Przy drugim, jeśli $|Z|\ge1/2$ na początku, obszar $u<K\beta$ wymaga odległości fazy $O(K\beta)$ od $\pi$ modulo $2\pi$. Z (89.7), (92.5) prędkość wynosi $-(2+o(1))\beta$, a zmiana logarytmu modułu na jednostkę $Y$ to $O(\beta/T)+O_{\log}(q^{-2/3})$. Na dwóch takich odcinkach z przerwą $C K$ przy dostatecznie dużym $C$ całkowity obrót jest $o(1)$ dla ustalonego $K$, więc jeden odcinek w całości omija zły zbiór. Przy $|Z|<1/2$ wystarczy jeden odcinek. Dzieląc (218.2) przez $u^2$ tam, gdzie $u\ge K\beta$, dostajemy koszt $\le C_{M_1}M_1(K^{-1}+K^{-2})+o(1)$ wobec zapasu $\sigma(1-4/K^2)$. Wybieramy $K$ przed granicą po rzędach. Po zmianie $q$ o pół kroku przeliczamy fazę początkową, która może być dowolna. Zmiana progu rozmiaru o $O(1)$ daje zmianę logarytmu modułu końca $O(\beta)$ przez (89.2)–(89.3).

Jeżeli drugie maksimum jest poniżej $M$, zachowujemy $q$ całkowite i zaokrąglamy $p_e(\theta_*)+b_*$ z CLXXXVII do najbliższego całkowitego $p$. Błąd modułu w logarytmie to $O(\beta)$. Z (93.3) odzyskujemy moduł 1 ruchem o $O(T/q)$, a dwa argumenty $0,\pi$ w dalszym czasie $O(1/(q\beta))$. W obu czasach $|\log|Z||=O(1/T)=o(\beta)$. Wykres $P_2$ jest wyżej o co najmniej $A-O(1)$, bo $\partial_\theta p_e=O(R)$ i $q^{1/50}y^2=o(1)$. Zatem $\|J\|\le C M e^{-c_0 A}+o(1)$. Ustalamy $M_1=1$, potem $A$ tak duże, by $|\mathcal D_i-1|\le1/4$ i $C_1\|J\|\le1/8$ dla dużych rzędów. Przy $\pi$ po podzieleniu przez $\beta^2$ główny wyraz jest $\le-3/4+o(1)$, błąd $\le1/8+o(1)$. Przy 0 główny wyraz jest $\ge3+o(1)$, a błąd zanika.

W każdej próbie oba czasy dotyczą tych samych $p',2q'$ i tego samego ciągłego, rzeczywistego, nieosobliwego odniesienia XC. Zapas $3\eta r/(k\log r)+o(r/\log r)$ w rozmiarze zapewnia $p'\le r$. Zatem $m_f(r)>2q$. Zmniejszając $\eta$ otrzymujemy dolną granicę w (188.1).

## 4. Domknięcie logiczne

| Granica profilu na podciągu | Góra | Dół |
|---|---|---|
| $m_0>B_k$ | CLXXVII §1 | CLXXVII §§2–3, CCV i CLI |
| $m_0=B_k>0$ | CLXXVII §1 | CLXXIX §§1–2 albo §§1–3 powyżej |
| $m_0=0$ | CLXXVII §1 przy dowolnym stałym zapasie | CCVI daje (35.2), potem LXXXI §4 |

Każdy podciąg ma dalszy z granicą profilu w zwartym $[B_k,\mathcal C(k)]$, więc różnica z (218.1) znika. Wymiana cięć zmienia profil o $o(1)$ już przez (207.3) w obu kierunkach. Warunek (193.1) wystarcza do (176.1), bo na karcie $x\le d<1$ mamy $o(r^d)$ wag, i samodzielnie do (35.2). Przy (176.1) bez (193.1) pierwsza potęga jest potrzebna w tabeli tylko w trzecim wierszu, gdzie wymusza ją (206.1). Przy (207.1) przechodzą na $E_r$ obie granice i kryterium (208.1)–(208.2). Zawsze w (218.1) mamy $m_f(r)/r\to2$ na badanym ciągu, także przy oscylacjach $E_r$.
