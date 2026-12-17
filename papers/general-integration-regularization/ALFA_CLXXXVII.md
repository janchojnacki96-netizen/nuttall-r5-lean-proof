# Alfa CLXXXVII · dwa przedziały przy trwałym styku

17 grudnia 2026 · A · [Załamanie](ALFA_CLXXXVI.md) · [Znak](ALFA_CLXXXVIII.md)

Rozpatrujemy wyłącznie pozostawiony w CLXXIX przypadek $M_{\rm bl}\to B_k>0$ i granicę $K$ z trwałym stykiem. Zachowujemy wszystkie wejścia analityczne tamtej notatki oraz §2 CLXXVII. Niech $0<6\eta<B_k$, $q=\lfloor r+(B_k-3\eta)r/(k\log r)\rfloor$, $T=\log q$, $R=q/T$. Podział na bloki i ich koszty pozostają związane z $r$.

## 1. Dwie części

Z CLXXIX §3 dla wszystkich dostatecznie małych $\theta>0$ jest dokładnie jedno dodatnie położenie styku $x(\theta)$. Przy $\theta\downarrow0$ ma granicę $x_0$ wewnątrz $(0,1)$. Istotnie dodatnia druga pochodna $F+v$ w 0 i wspólna osłona trzeciej wykluczają $v\to0$, a prawy koniec już usunięto. Każda granica spełnia równanie CLXXIX §3 dla $h=1$, gdzie dodatnie rozwiązanie jest co najwyżej jedno. Nie wymagamy, aby w samym czasie zero nie było innych remisów wartości.

Wybieramy $\theta_j\downarrow0$ i cięcie między $\rho_j$ i $2\rho_j$ z $\rho_j\downarrow0$ jak w CLXXIX §2. W każdym kroku zachowujemy po prawej jedną stałą małą kartę wokół $x_0$. Poza nią po prawej jest ścisły ubytek dla ustalonego $j$ na otoczeniu $\theta_j$ przy $C=C_e(\theta)$, przez jednoznaczność i zwartość od $\rho_j/2$ wzwyż. Po lewej stosujemy XCI z odstępem $1/r$ jak tam. Dalej zwiększamy $j$ schodkowo tak wolno, aby działały poniższe osłony, w tym na całym $|z|\le 3$ dla
$$
 \theta=\theta_j+z/T .
$$
Dla rzeczywistych czasów $|z|\le3$ i $C\ge C_e(\theta)-O(W/T)$, $W=\log T$, ubytek poza kartą po prawej daje wariację $\le q^{-j}$ przez CLXXIX §2 i (176.4). Stałą w $O(W/T)$ wybieramy z porównania jednej ustalonej wagi poniżej. Na karcie górne wysokości w skali $R$ są $\le o(1)$ przy $C=C_e+o(1)$ przez $M_{\rm bl}\to B_k$. Do (186.2) potrzeba jeszcze, aby położenia o wysokości bliskiej zeru skupiały się w $x_0$. Możliwe dodatkowe styki w czasie zero wymagają osobnego sprawdzenia.

**Usunięcie dodatkowych styków w zerze.** Jeżeli $(x,b)\in K$ ma $x>0$ i $D(x,0)=b$, to $D_\theta(x,0)\le0$ przez założenie o trwałym styku. Dla $x<x_0$ pochodna jest dodatnia, bo $F+v>0$ aż do pierwszego dodatniego pierwiastka. Dla $x>x_0$ pochodna jest ujemna, lecz takie punkty mogą zbliżać się do $x_0$. Aby nie zakładać (145.2) dla tej granicy, poniżej **najpierw ustalamy dodatni czas**, a następnie przechodzimy do coraz mniejszych czasów. Uściślamy to przez dobór promieni w §3.

## 2. Ograniczenie rozmiaru przez lewą część

Dla grup po lewej na prostokącie (89.3) piszemy
$$
 p_e(\theta)=\min_i q(1-C_i(\theta)/(kL(q,\theta))),\quad
 p_b(\theta)=q(1-C_e(\theta)/(kL(q,\theta))).
$$
Indeksy poza prostokątem mają zapas LXXXIX §2. Liczność wynosi $q^{o(1)}$ przez XXXV. Ustalona dalsza waga ostatecznie jest sama i daje $C_i=C_e+O(W/T)$ przez (89.3) i rozwinięcie w $1/L$. W każdym aktywnym indeksie $x_i\to0$, $b'_i\to0$ przez (89.4) i nieujemność kosztu. Stąd $p_e=p_b+o(R)$, a różnica $p_e-p_b$ ma stałą Lipschitza $o(R/T)$ w zmiennej $z$. Istotnie na każdej aktywnej gałęzi pochodne progów po $\theta$ różnią się o $o(1)$, przez zbieżność z pochodnymi w (89.3). Minimum skończenie wielu funkcji dziedziczy ograniczenie pochodnych w punktach aktywności przez całkowanie prawie wszędzie.

Dla $p\le p_e-q^\alpha/2$ z $\alpha=1/50$, $p=p_b+o(R)$, lewa perturbacja jest mniejsza od dowolnej potęgi $q^{-1}$ w wariacji. W rzeczywistym wykładniku ubytek wynosi co najmniej $c x_i q^\alpha$ przez (89.2) i $g_C<0$, a $x_i\gtrsim 1/T$. Osłona (91.4) kosztuje $q^{o(1)}$ w logarytmie. Stosujemy XC na całych grupach, z daleką częścią po prawej jak w §1. Ta sama osłona wystarcza po zaokrągleniu z CXXV i ruchu czasu o $O(1/q)$ przy początkowym zapasie $q^\alpha$. Własne progi przy zmianie $q$ o $1/2$ przesuwają $p_e$ o $O(1)$ przez (89.3), gdyż pochodne po $\log q$ wszystkich parametrów na prostokącie są ograniczone.

## 3. Pierwsze maksimum i porządek wyboru stałych

Na prawej karcie używamy funkcjonału $I(z,p)$ górnych nieruchomych prostokątów (122.2)–(122.4), z (176.4) i CLXXVII §3. Współrzędna testu to stare $w$. Stały dysk $D$ o środku $w_0=2i\cosh v_0$ odpowiada granicznemu $x_0,\theta=0$. Bierzemy go z zapasem. Po zmniejszeniu karty w $x$ i prostokątów wszystkie drogi są w środkowej części $D$. Dla wykładnika mnożnika $F=\log B$ mamy $\Re F_p\ge c_0>0$ na $D$, $|F_p|\le C$, gdyż w środku granica części rzeczywistej to $2v_0$ z (125.3). Oznaczamy $M=\cosh v_0/|K_0|$ z CXXV.

Bierzemy gładką nieujemną funkcję $\psi$ na $[-2,2]$, równą 0 na $[-1,1]$ i 1 dla $|z|\ge3/2$. Przy pewnym $\delta_q\downarrow0$ ustawiamy
$$
 P(z)=p_e(\theta)-q^\alpha-\delta_q R\psi(z).
$$
Wybieramy $\delta_q$ tak wolno malejące, by na końcach $\|I(z,P(z))\|=o(1)$ i przy obniżeniu całej drogi dodatkowo o $\delta_qR$ to samo zachodziło wszędzie. Wystarcza (186.5) oraz jednolita osłona $\exp(o(R))$ w $p_e$ z CLXXVII. Jeśli maksimum normy przekracza $M$, obniżamy wykres o wspólną stałą do maksimum $M$. Przy równości bierzemy pierwotny wykres. Punkt maksimum jest wewnętrzny. W (186.1) używamy pochodnej $p_b-\delta_q R\psi$ oraz rzeczywistej wartości wykresu w środku. Mamy $\eta_R=o(1/T)$ i $P_s'=o(R)$.

Podajemy dokładny wybór dla (186.2), aby nie korzystać z jednostajnego zapasu w czasie zero. Dla ustalonego $j$ na prawej karcie poza otoczeniem $|x-x(\theta_j)|<1/j$ mamy w granicy po rzędach ubytek $d_j>0$ w skali $R$. Ustalamy $a_j\downarrow0$ tak małe, by $C a_j<d_j/4$ dla wspólnej osłony ruchu zespolonego. Po usunięciu obrotu z (124.2) względem $w_0$ i przy $|t|\le a_j$ zmiana centralnej wysokości jest ograniczona z góry przez
$$
 C |t|\big(|x-x_0|+|\theta_j|+o(1)+\delta_q\big)
$$
w skali $R$ przez stacjonarność, (122.4) i (124.2). Dla danego $j$ można zamiast $o(1)$ od położenia końca użyć $O(\rho_j)$, jeśli występuje ono przy aktywnym progu. W (122.5) koszt przesunięcia zamrożonych dróg to $O(q/T^2)$ przy $|z|\le3$, również dla $p$ zmienionego o $o(R)$, ponieważ zmiana $\lambda$ jest $O(1/T)$. Ustalamy jako bazę $p_b(\theta_j)$. Przy $p\ge p_b$ ewentualne zwiększenie wysokości na prawej karcie jest najwyżej $O(W/T)$ w skali $R$ przez porównanie z ustaloną wagą. Dla mniejszego $p$ wysokość tylko maleje. Przy ustalonym $j$ wszystkie błędy zbieżności zbiorów, ruchu i osłony (176.4) w skali $R$ uczynimy mniejszymi od $a_j/j$ przez zwiększenie rzędu. Wtedy
$$
 \log^+\sup_{|t|\le a_j}\|L(t)\|=o(Ra_j)
$$
wzdłuż wyboru schodkowego. Osłona jest wspólna dla środków $|s|\le3/2$. Nie używamy zbieżności na stałym promieniu przy $j\to\infty$.

W CLXXXVI §1 wystarczy ten **jeden zmienny promień** $a_j$. We wzorze (186.3) zastępujemy $\epsilon(a)+a$ przez osłonę z półokręgu podzieloną przez $Ra_j$ oraz $O(1/(Ra_j))$. Wybieramy progi tak, by $a_j\gg Tq^{-1/2}$ i $Ra_j\to\infty$. Wtedy oba wnioski CLXXXVI działają dla $A/R$ i $r_R=3Tq^{-1/2}$. Pochodna graniczna po obrocie to $b_0(w)-b_0(w_0)$ z (124.2), gdyż nachylenie afiniczne jest $o(R)$. Gdy uzyskano maksimum $M$, (186.4), (125.5) i (126.2) dają dwa znaki, bo lewa część znika przez §2. Pozostaje przypadek $\|I(z,p_e-q^\alpha)\|\le M$ na $[-1,1]$. Mamy również powyższą osłonę na mniejszych dyskach wokół każdego $|s|\le1/2$ po usunięciu obrotu.

## 4. Drugie maksimum

W $|z|\le1/3$ wybieramy $\theta_*$ dla lewej części według XCII. Przedział ma długość rzędu $1/T$ w czasie, więc usunięta miara (89.6) i okno $q^{-1/5}$ mieszczą się z zapasem. Przez (92.1) i wybór w (92.5) na $|\theta-\theta_*|\le2q^{-1/2}$ wygrywa jedna połączona grupa o położeniu $x\to0$, $Tx\to\infty$ jak w XCIII §2. Tu $p_e$ jest jedną analityczną gałęzią z pochodnymi stałych rzędów $O(R)$ po $\theta$ i wspólnym promieniem przez (89.3). Przy rzeczywistym $p=p_e(\theta_*)$ model (90.4) ma logarytm modułu $O(q^{o(1)})$ przez (92.3)–(92.5). Przez (89.2) pochodna po $p$ logarytmu modułu działania wykładniczego jest $(2/k+o(1))x$. Pochodne pozostałych czynników są $O_{\log}(1/q)+O_{\log}(q^{-2/3})$ przez (92.5) i karty XC. Wybieramy $b_*=q^{o(1)}$ w sensie osłony modułu, tak by przy $p=p_e(\theta_*)+b_*$ moduł modelu wynosił 1. Dla całego krótkiego przedziału przy $p=p_e(\theta)+b_*$ logarytm modułu jest $o(x)$. Wzdłuż $p_e$ rzeczywiste działanie po odjęciu kosztu jest tożsamościowo zerowe, zmiana prefaktorów kosztuje $O_{\log}(q^{-1/2})$, amplitudy $O(q^{-1/11})$ i zmiana efektu $b_*$ jest $q^{-1/2+o(1)}$ przez (89.2). Wszystkie osłony amplitudy obowiązują też przy $|p-p_e|\le 6 q^\alpha$, przez zmianę względnego argumentu $O_{\log}(q^{\alpha-1})$. Luka do innych grup $q^{1/16}$ pochłania tę zmianę w wykładniku.

Ustalmy dużą stałą $A>0$. Przy $y=\sqrt q(\theta-\theta_*)$, $|y|\le1$, weźmy
$$
 P_2(y)=p_e(\theta)+b_*+A-3q^\alpha y^2 .
$$
Przy $|y|\ge 9/10$ norma jest $o(1)$ przez (186.5) i ograniczenie z §3. Jeśli osiąga co najmniej $M$, obniżamy cały wykres o co najwyżej $2q^\alpha$ do maksimum $M$. W zmiennej $y$ stosujemy CLXXXVI z $R_2=\sqrt q$ i samym **analitycznym** wykresem zamiast afinicznego. Na dysku promienia 2 wokół 0 wzrost logarytmu normy po obrocie jest $o(\sqrt q)$ przez ostatnią osłonę §3. Istotnie różnica do wykresu afinicznego w środku to $O(q^\alpha+R/q)$ przez rozwinięcie gałęzi $p_e$ z jej własną pochodną. Tutaj na małym odcinku wolno użyć tej pochodnej zamiast pochodnej $p_b$, bo różnią się o $o(R/T)$ w skali $z$. Mnożnik przejścia kosztuje $\exp(O(q^\alpha+R/q))$. Pochodna wykresu $P_2$ po $y$ jest $o(\sqrt q)$, stąd ten sam iloraz różnicowy. W (186.3) znika błąd średnicy, bo na niej pracujemy z dokładnym wykresem. Uzyskujemy (186.4) w punkcie maksimum. Gdy maksimum nie osiąga $M$, zachowujemy ograniczenie normy na nieobniżonym wykresie. Oba przypadki kończy [CLXXXVIII](ALFA_CLXXXVIII.md).
