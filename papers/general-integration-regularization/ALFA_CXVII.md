# Alfa CXVII · dlaczego pojedynczy przedział faz może nie wystarczyć

17 grudnia 2026 · [Suma lokalna](ALFA_CVII.md) · [Wiele rzędów](ALFA_CXVI.md) · [Próba skończona](check_alfa_cxv.py)

**Kontrprzykład do rozszerzenia lematu o sumie.** Bierzemy regularną siatkę i koszt w (107.1), z $0<s=1/\Gamma<\sigma_k$ i $R_k(s)>0$. Ustalamy jeden przedział $I_1$ z CXV z zapasem po obu stronach, przy $g'$ oddzielonym od zera. Dla wystarczająco małego stałego $\delta>0$ istnieje jeden ciąg rzeczywisty z
$$
 1/2\le |d_n|\le1
$$
i nieskończony podciąg $r_i$, na którym dla wszystkich par $q,\theta$ z $|\log(q/Q_{r_i})|\le\delta/\log Q_{r_i}$ oraz $\theta\in I_1$ o całkowitym środku $N_*=N$ mamy
$$
 \left|\sum_{|j|\le J_N} d_{N+j}e^{ij\omega}a_j(\omega)\right|
 =O_D(N^{-D})\quad\text{dla każdego stałego }D>0.\tag{117.1}
$$
Można na początku wziąć nieco większy przedział, aby objąć także krótkie przesunięcia czasu z CVII §1. Wynik wyklucza automatyczne przeniesienie (107.5) na ten zbiór parametrów przy samym ograniczeniu modułu z obu stron. **Nie jest to kontrprzykład do granicy $E_r\to c$.** Tłumimy model sumy na wybranym zakresie. Nie tłumimy całego wyznacznika i nie wykluczamy innych wyborów parametrów.

## 1. Ruchome pasmo

Piszemy $T=\log Q_{r_i}$, $X=\exp(T)/T^2$. Dla każdego rzeczywistego indeksu $n$ z przedziału środków, poszerzonego z obu stron o stałą razy $X$, określamy $\nu(n)=\Omega(T,\log n)$ z CXV przez odwrotność po $\theta$. Poszerzenie jest możliwe dzięki zapasowi przedziału, $g'\ne0$ i $\partial_\theta N_*\asymp X$ co do modułu. Dla tej analitycznej siatki wszystkie osłony w (115.2) zachodzą do dowolnego ustalonego rzędu przez (97.3). Zatem
$$
 |\nu^{(a)}(n)|\le C_a T X^{-a}\quad(a\ge1),\qquad
 \operatorname{dist}_{2\pi}(\omega,\nu(N))\le C\delta.
$$
Druga osłona wynika z pochodnej po $T$ przy ustalonym $N$. Możemy przedłużyć $\nu$ gładko na prostą z tymi samymi osłonami, np. podstawiając zamiast $n/X$ gładkie obcięcie do nieco większego przedziału. Dla kolejnych $r_i$ wybieramy tak duże odstępy, by poszerzone bloki indeksów były rozłączne.

## 2. Rzeczywiste mnożniki oddzielone od zera

Niech $b$ będzie parzystą gładką funkcją na okręgu, równą 1 dla odległości od 0 do $\rho$, zerową dla odległości od $2\rho$ wzwyż, $0\le b\le1$, uzyskaną przez przeskalowanie stałego profilu. Ustalamy małe $\rho<\pi/16$ i następnie $C\delta<\rho/4$. Piszemy
$$
 H_\alpha(x)=1-(1-b(x-\alpha))(1-b(x+\alpha))
        =\sum_{l\in\mathbb Z} K_\alpha(l)e^{ilx}.
$$
Współczynniki są parzyste i rzeczywiste. Dla dowolnych stałych $a,M$ mamy $|\partial_\alpha^a K_\alpha(l)|\le C_{a,M,\rho}(1+|l|)^{-M}$ przez całkowanie przez części. Dodatkowo, z całek na nośniku długości $O(\rho)$,
$$
 |K_\alpha(l)|\le C_M\rho(1+\rho|l|)^{-M}
$$
jednostajnie również przy nakładaniu się dwóch łuków. Rzeczywiście pochodne rzędu $M$ po $x$ mają normę całkową $O_M(\rho^{1-M})$.

Tworzymy ciąg pomocniczy $u_n=\pm1$ na całej prostej całkowitej dla każdego bloku osobno. Na kolejnych odcinkach długości $\lfloor X^{1/3}\rfloor$ wybieramy $u_n=1$ albo $u_n=(-1)^n$. Wybieramy tę częstość z $0,\pi$, która jest dalej od $\nu$ w środku odcinka. Definiujemy na poszerzonym bloku
$$
 d_n=\frac45\left(u_n-\sum_l K_{\nu(n)}(l)u_{n-l}\right).\tag{117.2}
$$
W sumie dla $|l|\le X^{1/3}/4$ występują co najwyżej dwa odcinki. Obie użyte częstości są oddalone od $\pm\nu(n)$ o co najmniej $\pi/3$ dla dużych $X$ przez osłonę $\nu'$. Na każdym z tych dwóch zakresów suma jest $O(\rho)$, bo po wstawieniu całki definiującej $K$ częściowa suma geometryczna na nośniku $H$ jest ograniczona przez stałą. Dalszy ogon to $o(1)$ z osłony współczynników. Wybieramy $\rho$ tak, by suma modułów tych dwóch wkładów z ogonem była $<1/4$. Stąd $3/5\le|d_n|\le1$. Poza blokami kładziemy $d_n=1$. Odrzucenie skończenie wielu początkowych bloków niczego nie zmienia.

## 3. Zanik sumy do każdego ustalonego rzędu

Ustalmy dowolną parę z §1. Niech $a(x)$ będzie gładkim przedłużeniem $a_{n-N}(\omega)$ na indeks rzeczywisty $x=n$, otrzymanym z (107.3) i odcięcia równego 1 dla $|x-N|\le J_N/2$, zerowego przy $|x-N|\ge J_N$. Pochodne odcięcia rzędu $h$ kosztują $O_h(J_N^{-h})$. Zmiana sumy to $O_D(X^{-D})$ dla każdego $D$ przez (107.4). Dla ustalonego $h$ mamy
$$
 |a^{(h)}(x)|\le C_h T^{C_h}X^{-h/2}.
$$
Rzeczywiście pierwsza pochodna wykładnika po odjęciu części liniowej jest $O(T|x-N|/X)$ przez (97.4) i osłonę $\psi''$. Wyższe pochodne rzędu $j\ge2$ są $O_j(T X^{1-j})$ przez (97.3), różniczkowanie $\log x$ i analityczność na zwartej karcie. Mnożnik $A(x)/A(N)$ ma pochodne rzędu $j$ ograniczone przez $C_j X^{-j}$.

Po wstawieniu (117.2) i zmianie indeksu współczynnik przy $(4/5)u_n e^{i\omega(n-N)}$ ma postać
$$
 a(n)-\sum_l e^{i\omega l} K_{\nu(n+l)}(l)a(n+l).\tag{117.3}
$$
Dla indeksów dalej niż $2J_N$ od $N$ łączny koszt jest mniejszy od każdej potęgi $1/X$ przez sumowanie ogona $|l|\ge J_N$ najpierw względem przesunięć przy ustalonym punkcie nośnika $a$. Dla pozostałych $|\nu(n)-\nu(N)|=o(1)$. Stąd $H_{\nu(x)}(y)=1$ w otoczeniu $(n,\omega)$, z uwzględnieniem okresu.

Rozwijamy $K_{\nu(x)}(l)a(x)$ w $x=n$ do rzędu $h-1$ i podstawiamy $x=n+l$. Po zsumowaniu wyraz rzędu $j<h$ to
$$
 \frac{i^{-j}}{j!}\left.
  \partial_x^j\left(a(x)\partial_y^j H_{\nu(x)}(y)\right)
                \right|_{x=n,\ y=\omega}.
$$
Dla $j=0$ dostajemy $a(n)$, dla $j>0$ zero. Suma modułów reszt jest $O_h(T^{C_h}X^{-h/2})$, ponieważ pochodne $K$ mają dowolny ustalony zanik w $l$, a rozwinięcie kosztuje $|l|^h$. Mnożymy przez $O(J_N)$ indeksów i wybieramy $h>2D+3$. To dowodzi (117.1).

**Znaczenie.** Dla dowolnych modułów trzeba kontrolować także wyrazy mniejsze od każdego ustalonego rzędu rozwinięcia albo znaleźć inne źródło znaku. Samo podniesienie dokładności (107.4) o skończenie wiele potęg nie naprawi braku dolnej granicy (107.5) na takim przedziale.
