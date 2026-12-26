# Lambda III. Eliminacja deformacji i ewolucja wyznaczników

26 grudnia 2026 · Λ.D1–D8 · dowody analityczne do audytu

Przy wspólnym argumencie jądra da się dokładnie odzyskać wyznacznik bez deformacji. Koszt zależy od danych. Wystarczy jeden zestaw pochodnych do rzędu $2r-2$. Jeżeli znamy tylko wartości wyznacznika, podajemy inną procedurę, opartą na interpolacji. W obu przypadkach pozostaje osobne pytanie o znak.

## 1. Wspólny argument i odwrotność (D1)

Niech $f$ będzie holomorficzna w otoczeniu $x\ne0$. Ustalamy podniesienie $u$ z $e^u=x$, $E=x\partial_x=\partial_u$, $q=1/\lambda$ i $t=e^{qu}$. Dla $q\ne0$ liczymy $g_\lambda(t)=f(\exp(\lambda\log t))$ z lokalnym logarytmem przyjmującym wartość $qu$. Na pokryciu deformacja to mnożenie współrzędnej logarytmicznej przez $\lambda$, więc składa się przez mnożenie i ma odwrotność o parametrze $1/\lambda$. Po projekcji nowe podniesienie $qu+2\pi i k$ daje argument $x e^{2\pi i k/q}$, co wymaga ponownego sprawdzenia dziedziny i wartości. Przy sprzężeniu wszystkich danych i $f(\bar x)=\overline{f(x)}$ wyniki się sprzęgają. Porównanie $q$ i $1/q$ przy tym samym $x$ używa na ogół dwóch różnych punktów $t$.

Definiujemy

$$
p_j^q(y)=\prod_{h=0}^{j-1}(y-hq),\qquad
m_j(q)=p_j^q(E)f(x),\qquad
H_r(q)=(m_{i+j}(q))_{0\le i,j<r},\qquad
\Delta_r(q)=\det H_r(q),\quad \Delta_0=1.
$$

Ponieważ $E=qt\partial_t$ na kompozycji, $E m_j=m_{j+1}+jq m_j$ i przez indukcję

$$
m_j(q)=(qt)^j g_\lambda^{(j)}(t),\qquad
\Delta_r(q)=(qt)^{r(r-1)}\det(g_\lambda^{(i+j)}(t)).
$$

Wartość $q=0$ niżej jest specjalizacją wielomianu w $q$. Przy $q=1$ odzyskujemy $x^{r(r-1)}\det(f^{(i+j)}(x))$.

## 2. Ile danych wymaga eliminacja? (D2–D3)

Przy $f(x)\ne0$ i lokalnym $L=\log f$ mamy

$$
C_\lambda=\Delta_2(q)/f^2=(E^2-qE)L
=x^2 L''+(1-q)xL',\qquad
\frac{\lambda C_\lambda+C_{1/\lambda}}{\lambda+1}=x^2L''
$$

dla $\lambda\ne0,-1$. Znika składnik liniowy zależny od deformacji. Osobno można usunąć wspólny czynnik wykładniczy w zwykłej zmiennej. Dla $F(v)=e^{av}h(v)$ reguła Leibniza i splot dwumianowy dają

$$
(F^{(i+j)})=e^{av} B(a)(h^{(i+j)}) B(a)^{\mathsf T},
\qquad B(a)_{ij}=\binom ij a^{i-j}\quad(i\ge j),
$$

z zerami nad przekątną. Wyznacznik mnoży się przez $e^{rav}$. Usunięcie wspólnego czynnika nie usuwa automatycznie pojedynczego wyrazu sumy wykładniczej.

**Twierdzenie 1.** Dla $r\ge2$ stopień $\Delta_r(q)$ względem $q$ jest co najwyżej $d=(r-1)^2$, a współczynnik najwyższej możliwej potęgi wynosi

$$
[q^d]\Delta_r(q)=(-1)^{r-1}f(x)(Ef(x))^{r-1}
\prod_{k=0}^{r-2}k!(k+1)!.
$$

**Dowód.** Dla $j\ge1$ najwyższy możliwy wyraz $m_j$ to $(-q)^{j-1}(j-1)!Ef$. W każdym iloczynie w rozwinięciu wyznacznika suma indeksów wynosi $r(r-1)$. Przy wyborze $m_0$ odejmujemy od tej sumy $r-1$ za pozostałe czynniki, w innych iloczynach odejmujemy $r$. W pierwszym przypadku współczynnik ma znak $(-1)^d$ przed czynnikiem $f(Ef)^{r-1}$ i wyznacznikiem $((i+j+1)!)_{0\le i,j<r-1}$. Wyłączając $(i+1)!$ z wierszy dostajemy w kolumnie $j$ wartości wielomianu monicznego stopnia $j$ w $i$. Wyznacznik Vandermonde’a daje pozostałe $\prod k!$. To dowodzi również ostrości stopnia, gdy $fEf\ne0$. ∎

Z $d+1$ różnych punktów $q_j$ odzyskujemy

$$
\Delta_r(1)=\sum_j \Delta_r(q_j)\prod_{k\ne j}\frac{1-q_k}{q_j-q_k}.
$$

Znając wyraz wiodący, można go najpierw odjąć i użyć $d$ punktów. Przykładowo dla $r=3$ wystarczą cztery różne punkty orbity i dane $f,Ef$. To liczby wystarczające, bez twierdzenia o minimalności dla szczególnych klas jąder. Dwupunktowa formuła z rzędu drugiego zawodzi już przy $f(x)=x$, $x=1$, gdzie $\Delta_3(q)=-2q^3(1-q)$. Dla $\lambda=2$ średnia z wagami $2/3,1/3$ daje $21/4$ zamiast zera.

Dla rzeczywistych węzłów i $d\ge2$ żadna uniwersalna dodatnia średnia odtwarzająca wszystkie wielomiany do stopnia $d$ nie może korzystać z punktów innych niż $1$ z wagą dodatnią. Wystarczy użyć $(q-1)^2$. Sam wyznacznik gubi również informację o jądrze, na przykład zastąpienie $f$ przez $\zeta f$ z $\zeta^r=1$ zachowuje cały $\Delta_r$.

### 2.1. Średnia po pełnych orbitach bez węzła rzeczywistego

**Wniosek.** Można użyć równych dodatnich wag dla odpowiednio znormalizowanych wartości zespolonych. Wprowadźmy

$$
w=\frac{q-1}{q+1},\quad q(w)=\frac{1+w}{1-w},\quad
\Phi_r(w)=(1-w)^d\Delta_r(q(w)).
$$

Funkcja $\Phi_r$ jest wielomianem stopnia najwyżej $d$, a $q(-w)=1/q(w)$. Ustalmy $0<\rho<1$ i wielokrotność czterech $M>d$. Dla $w_j=\rho\exp((2j+1)\pi i/M)$, $0\le j<M$, wszystkie $q(w_j)$ mają dodatnią część rzeczywistą, bo wynosi ona $(1-\rho^2)/|1-w_j|^2$. Nie leżą ani na osi rzeczywistej, ani na okręgu jednostkowym, bo żaden $w_j$ nie jest rzeczywisty ani czysto urojony. Tworzą więc pełne czwórki przez sprzężenie i odwrócenie. Suma potęg $w_j^h$ znika dla $1\le h\le d$ jako suma geometryczna. W konsekwencji

$$
\Delta_r(1)=\frac1M\sum_{j=0}^{M-1}\Phi_r(w_j).
$$

Dla rzeczywistych danych prawa strona jest średnią części rzeczywistych. Wystarczy zatem kontrola sumy po czwórkach, nawet gdy część węzłów daje wkład ujemny. Czynnik $(1-w_j)^d$ zmienia fazę i jest istotny. Sama niezerowość wartości w węzłach niczego o znaku nie przesądza.

Dla $M=d$ podzielnego przez cztery pojawia się dokładnie jedna poprawka $\rho^d [w^d]\Phi_r=\rho^d(-1)^d\Delta_r(-1)$, którą trzeba **dodać** do średniej. Dla $r=3$ wystarcza zatem jedna czwórka i algebraiczny punkt $q=-1$ spoza prawej półpłaszczyzny. Przy większych $M$ wzór nie wymaga tego punktu. Tożsamości są punktowe przy ustalonym $x$. Nie wymagają przedłużenia całki ogonowej w parametrze zespolonym.

## 3. Dokładna kongruencja z poprawką (D4)

Niech $\mathcal L(P)=P(E)f(x)$ i niech $T(q)$ będzie dolną macierzą jednostkową na przekątnej, której wiersz $i$ zawiera współczynniki $p_i^q$ w bazie potęgowej. Wtedy

$$
T(q)H_r(0)T(q)^{\mathsf T}=H_r(q)+K_r(q),
$$

$$
(K_r(q))_{ij}=\sum_{k=1}^{\min(i,j)}
\binom ik\binom jk k! q^k m_{i+j-k}(q).
$$

Istotnie lewa strona ma elementy $\mathcal L(p_i^q p_j^q)$. Dla $q=1$ iloczyn dwóch silni opadających liczy uporządkowane wybory z częściowo wspólnymi elementami. Klasyfikacja według liczby $k$ wspólnych elementów daje współczynnik $\binom ik\binom jk k!$ przed $p_{i+j-k}^1$. Równość na wszystkich dodatnich liczbach całkowitych jest tożsamością wielomianową. Skalowanie zmiennej przez $q$ i ciągłość przy $q=0$ kończą dowód.

Ta sama macierz obsługuje całą sumę jąder, bo $H$ i $K$ są liniowe w $f$. Dla $U=T(1)T(q)^{-1}$ dostajemy

$$
H_r(1)=U[H_r(q)+K_r(q)]U^{\mathsf T}-K_r(1).
$$

Do wyliczenia $K_r(1)$ wystarczą momenty z $q$, gdyż wektor momentów do indeksu $2r-2$ transformuje się przez $T(1)T(q)^{-1}$ odpowiednio większego rozmiaru. Pominięcie poprawki jest błędem już dla $r=2$, gdzie $K_{11}=qm_1$.

**Test wystarczający.** Oznaczmy $M=UH_r(q)U^{\mathsf T}$, $P=UK_r(q)U^{\mathsf T}-K_r(1)$. Jeżeli $M$ jest odwracalna i $\|M^{-1}P\|<1$ w normie podmultiplikatywnej, to $M+sP$ jest odwracalna dla $0\le s\le1$ przez szereg geometryczny. Przy danych rzeczywistych zachowuje znak wyznacznika. Przy zespolonych dostajemy niezerowość. Nie ma tu jednostajnej oceny normy dla theta.

## 4. Toda i faktoryzacja Laxa (D5–D6)

**Twierdzenie 2.** Dla każdego $r\ge1$ zachodzi tożsamość bez dzielenia

$$
\Delta_r(E^2-qE)\Delta_r-(E\Delta_r)^2
+q^2r(r-1)\Delta_r^2=\Delta_{r+1}\Delta_{r-1}.
$$

**Dowód.** Dla $q\ne0$ połóżmy $\tau_n=\det(g_\lambda^{(i+j)})_{i,j<n}$, $\tau_0=1$. Różniczkowanie wierszy daje $\tau_n'$ z ostatnim indeksem wiersza podniesionym o jeden, gdyż pozostałe składniki mają powtórzenie. Różniczkowanie kolumn tej nowej macierzy podnosi analogicznie ostatni indeks kolumny. Tożsamość Desnanota i Jacobiego dla dwóch ostatnich wierszy i kolumn macierzy rozmiaru $n+1$ daje $\tau_n\tau_n''-(\tau_n')^2=\tau_{n+1}\tau_{n-1}$. Podstawienie $\tau_n=(qt)^{-n(n-1)}\Delta_n$ i $(qt)^2\partial_t^2=E^2-qE$ daje wzór. Obie strony są wielomianami w $q$, więc obejmują też $q=0$ i zera wyznaczników. ∎

**Konsekwencja przy zderzeniu z zerem.** Jeśli $\Delta_r=0$ oraz $\Delta_{r-1}\Delta_{r+1}\ne0$, zero jest proste w zmiennej $u$ przy ustalonym $q$. Dla rzeczywistych danych o tym samym ścisłym znaku obu sąsiadów takie zero jest niemożliwe. Warunek wymaga kontroli obu sąsiadów. W tej tożsamości $E$ nie różniczkuje po parametrze $q$.

Dla $q\ne0$ i niezerowych potrzebnych minorów wprowadźmy
$a_n=\tau_{n+1}\tau_{n-1}/\tau_n^2$ dla $n\ge1$, $a_0=0$,
$b_n=\partial_t\log(\tau_{n+1}/\tau_n)$. Logarytmy oznaczają lokalne pochodne logarytmiczne. Wtedy

$$
a_n'=a_n(b_n-b_{n-1})\quad(n\ge1),\qquad b_n'=a_{n+1}-a_n\quad(n\ge0).
$$

Pierwszy wzór wynika z różniczkowania ilorazu, drugi z Tody. Niech $J$ ma podprzekątną $a_n$, przekątną $b_n$ i nadprzekątną $1$. Bezpośrednie mnożenie daje $J'=[-J_-,J]$, gdzie minus dolny oznacza część ściśle dolną.

Związek z faktoryzacją wynika z formy dwuliniowej $\langle y^i,y^j\rangle=g_\lambda^{(i+j)}$. Eliminacja bez zamian wierszy daje moniczne wielomiany ortogonalne $P_n$ o wartościach formy $h_n=\langle P_n,P_n\rangle=\tau_{n+1}/\tau_n$ przez iloraz wyznaczników Grama. Macierz ich współczynników $S$ spełnia $S H S^{\mathsf T}=\operatorname{diag}(h_n)$ dla $H=(g_\lambda^{(i+j)})$. Mnożenie przez $y$ jest symetryczne dla tej formy, więc $yP_n=P_{n+1}+b_nP_n+a_nP_{n-1}$, gdzie współczynnik przy $P_{n-1}$ to $h_n/h_{n-1}$, a przy $P_n$ to $h_n'/h_n$, bo $P_n'$ względem $t$ ma stopień poniżej $n$. Dla $n=0$ opuszczamy ostatni składnik. Analogicznie różniczkowanie ortogonalności daje $S'=-J_- S$.

Jeśli wszystkie minory są niezerowe w punkcie $t_0$, formalnie w $v=t-t_0$ mamy rozkład

$$
e^{vJ(t_0)}=L(v)V(v),\qquad
L=S(t_0)S(t)^{-1},\quad V=L^{-1}e^{vJ(t_0)}.
$$

Rzeczywiście $L'=LJ_-$, a zmiana bazy mnożenia przez $y$ daje $J(t)=L^{-1}J(t_0)L$. Stąd $V'=(J-J_-)V$ i $V(0)=I$, więc $V$ jest górna. Wszystkie operacje są współczynnikowe, z wierszami o skończonym nośniku dla każdego ustalonego stopnia szeregu. Nie zakładamy zbieżności operatorowej. W skończonym obcięciu do $N$ wierszy ostatnie równanie dla $b_{N-1}'$ wymaga jeszcze $a_N$, którego nie wolno wyzerować bez dodatkowej hipotezy.

## 5. Usuwanie składników i granice detekcji (D7–D8)

Dla sumy $f(x)=\sum_j e^{s_jx}P_j(x)+R(x)$ o skończonej liczbie wyróżnionych różnych $s_j$ wybierzmy zbiór $I$ wykładników do usunięcia. Operator

$$
Q(D)=\prod_{j\in I}(D-s_j)^{1+\deg P_j},\qquad D=\partial_x,
$$

usuwa dokładnie te składniki, bo $Q(D)e^{sx}P=e^{sx}Q(D+s)P$. Dla zachowanych składników stopień zostaje, a współczynnik wiodący mnoży się przez $Q(s)\ne0$. Remisy części rzeczywistych są dozwolone. Przy znanej deformacji odzyskujemy $D^k=x^{-k}p_k^1(E)$ i korzystamy z §3. Dla reszty trzeba kontrolować wszystkie używane pochodne do stopnia $Q$.

Przykładowo, po usunięciu pełnych grup reszta rzeczywista może mieć dla $x\to+\infty$ postać

$$
e^{\sigma x}x^d\left(\sum_{j=1}^m c_j e^{i\omega_j x}+o(1)\right),
$$

gdzie $\sigma,d$ są rzeczywiste, suma $T$ jest rzeczywista, częstości rzeczywiste, różne i niezerowe, a współczynniki nie wszystkie zerowe. Wtedy zachodzą obydwa znaki dowolnie daleko. Średnie $T$ i $T^2$ po $[0,X]$ dążą odpowiednio do $0$ i $S=\sum|c_j|^2>0$ przez całkowanie wykładników. Gdyby na ogonie $T\ge-\epsilon$, średnia $|T|$ miałaby granicę górną najwyżej $2\epsilon$, a więc $S\le2\epsilon\sup|T|$. Dla dostatecznie małego $\epsilon$ to sprzeczność. Tak samo stosujemy argument do $-T$. Wyraz $o(1)$ nie usuwa otrzymanych dwóch ciągów znaków. Obecność stałej o dużej amplitudzie może zmienić wniosek.

**Twierdzenie 3.** Dla każdego $N\ge1$ istnieje rzeczywista suma z parą nierzeczywistych wykładników, której wszystkie zwykłe wyznaczniki Hankela pochodnych rzędów $1,\ldots,N$ są dodatnie na całej półosi $x\ge0$, a rząd $N+1$ zmienia znak dowolnie daleko.

**Dowód.** Ustalmy $0<a_1<\ldots<a_N<b$, $\omega>0$ i

$$
f_\epsilon(x)=\sum_{j=1}^N e^{-a_j x}
+\epsilon e^{(-b+i\omega)x}+\epsilon e^{(-b-i\omega)x}.
$$

Dla $r$-tego wyznacznika wzór Cauchy’ego–Bineta zastosowany do macierzy potęg wykładników $s_j$ i przekątnej $c_j e^{s_j x}$ daje sumę po podzbiorach $A$ rozmiaru $r$ wyrazów

$$
V(s_A)^2\prod_{j\in A} c_j e^{s_j x}.
$$

Tu $V$ oznacza Vandermonde’a, a kwadrat jest algebraiczny. Przy $r\le N$ wszystkie czysto rzeczywiste podzbiory dają wkład dodatni. Pierwsze $r$ wykładników daje $C_r e^{-(a_1+\cdots+a_r)x}$ z $C_r>0$. Pozostałe podzbiory zawierające przynajmniej jeden nierzeczywisty wykładnik wnoszą łącznie co do modułu najwyżej $\epsilon M_r e^{-(a_1+\cdots+a_r)x}$ dla $0<\epsilon\le1$, gdzie $M_r$ to suma $|V(s_A)|^2$ po tych podzbiorach. Wystarczy $\epsilon M_r<C_r$ jednocześnie dla tych skończenie wielu $r$.

Przy $r=N+1$ najwolniej gasną dwa wyrazy zawierające wszystkie rzeczywiste wykładniki i dokładnie jeden nierzeczywisty. Po wydzieleniu $\epsilon e^{-(\sum a_j+b)x}$ pozostaje $2\operatorname{Re}(C e^{i\omega x})+O(\epsilon e^{-(b-a_N)x})$, gdzie $C\ne0$ jest kwadratem odpowiedniego Vandermonde’a. Znak oscyluje. ∎

Przykład dotyczy klasy sum wykładniczych. Pokazuje, dlaczego kontrola ustalonej liczby rzędów, nawet na całej półosi, wymaga dodatkowego argumentu przy przejściu do dowolnego rzędu. Nie rozstrzyga zachowania właściwego jądra dualnego ani dodatniości $D(n,r)$.

## Zależności i zakres

Wszystkie wzory dotyczą zdefiniowanych tutaj macierzy. Używamy lokalnego rachunku holomorficznego, algebry wielomianów, tożsamości Desnanota i Jacobiego oraz wzoru Cauchy’ego–Bineta. Nie korzystamy z RH ani z hipotez o znakach theta. Pozostają do zbadania wspólne oszacowania poprawki z §3 dla konkretnego jądra i kontrola reszty w §5 przy rosnącej liczbie eliminowanych składników. Tezy o faktoryzacji mają zakres formalny lub lokalny wskazany w §4.

**Kontrola algebraiczna.** Polecenie `python check_lambda_III.py` (Python 3, SymPy 1.14) sprawdza na podanej w skrypcie sumie siedmiu potęg w punkcie $x=1$ dla $2\le r\le6$ stopnie, współczynniki wiodące, regułę średniej (w tym poprawkę dla $M=d$), kongruencję i Todę. Dla średniej stały współczynnik reszty modulo $w^M+3^{-M}$ daje dokładnie średnią po pierwiastkach tego wielomianu. Test Tody różniczkuje bezpośrednio wszystkie wiersze przy $q=0,1,1/2,1+i$. Obliczenia są dokładne i służą kontroli wzorów w wybranych przypadkach.
