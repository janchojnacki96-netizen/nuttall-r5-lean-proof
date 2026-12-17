# Alfa CVIII · znak przy małej sumie i dużej wariacji

17 grudnia 2026 · [Punkty 2, 5 i 8](STATUS.md#kolejnosc) · [Wybór fazy](ALFA_CVII.md) · [Próby skończone](check_alfa_cvii_cviii.py)

**Projekt twierdzenia.** Przy założeniach (107.1) oraz przesłankach analitycznych XCVII i LXXIX, w tym XX.2 i XXIII, mamy
$$
 \boxed{E_r\longrightarrow R_k(1/\Gamma).}
\tag{108.1}
$$
Obejmuje to dowolne znaki $d_n=\pm1$ bez warunku okresowości. Dla $k=1/4,\Gamma=3$ stała ma ten sam przedział $(0.26370551,0.26370552)$ z XCVIII. Jest to rozszerzenie dla konkretnej siatki $a_n=n^{1/\Gamma}$ i kosztu z (107.1). Wewnątrz dowodu używamy momentu bezwzględnego względem środka, gdyż iloraz sumy modułów do modułu sumy może być rzędu $\sqrt q/\log q$.

## 1. Stabilność sumy po zaokrągleniu

Górna granica wynika z (79.1) i $|d_n|\le1$. Można tam dla górnej osłony pozostawić wszystkie indeksy z kosztem $n$, bo szacujemy ich moduły. W dolnej granicy bierzemy przedział z (107.5), a w nim punkt największego modułu $S_N$. Ustalamy odpowiadające mu $q,\theta_*,C,N$, piszemy $T=\log q$, $M=|S_N|\ge\epsilon$ oraz $z_j=d_{N+j}e^{i\omega j}a_j(\omega)$ przy wybranej częstości. Mamy
$$
 \sum |z_j|\le C_1\sqrt N,\qquad
 \left|\sum j z_j\right|\le C_2\big(M+N^{3/4}\sqrt M+\sqrt N\big).
\tag{108.2}
$$
Pierwsza osłona wynika z (107.4), podobnie $\sup |S_N''|\le C_3 N^{3/2}$. Z punktu maksymalnego w co najmniej jedną stronę mamy odcinek długości $\lambda$. Wzór Taylora dla kroku $\min(\lambda,\sqrt{M/N^{3/2}})$ w tę stronę daje $|S_N'|\le C(M+N^{3/4}\sqrt M)$, także przy maksimum na końcu. Odejmujemy w pochodnej składniki z $a'_j$, o sumie modułów $O(\sqrt N)$. To dowodzi (108.2) bez założenia stacjonarności zespolonej sumy.

Bierzemy $\widehat q$ najbliższe całkowite oraz $\widehat p=\lfloor q(1-C/(kL))\rfloor$. Z wyboru $\delta$ w CVII §1 i $C>c-\eta+o(1)$ wynika $\widehat p\le r$. Pozwalamy na $|\theta-\theta_*|\le A_0 T^2/q$ dla dowolnej ustalonej stałej $A_0$. Wspólny mnożnik $R$ to iloraz nowych i starych modelowych wartości $A(N)e^{H(N)+i\psi(N)}$ w **niezmienionym** indeksie $N$, z użyciem jednej gałęzi fazy i bez $d_N$. Dla indeksu $N+j$ iloraz po podzieleniu przez $R$ wynosi
$$
 1+\lambda_1 j+O(T^K j^2/N^2),\qquad
 |\lambda_1|\le C T^K/N
\tag{108.3}
$$
z pewnym stałym $K$. Istotnie $\log q,C,\theta$ zmieniają się o $O(T^2/q)$. Logarytm ilorazu przed podzieleniem przez $R$ jako funkcja $u=j/N$ ma dwie pochodne ograniczone przez $O(T^K)$ przez różniczkowanie różnicy dwóch działań na zwartej karcie jak w (96.3). Zmienna $x=\log(N(1+u))/(\Gamma\log q)$ ma tu pochodne ograniczone, a $-N(1+u)$ kasuje się dokładnie. Po odjęciu wartości przy 0 logarytm jest $o(1)$ na $|j|\le J_N$ i można rozwinąć wykładnik, zwiększając $K$. Wszystko to dotyczy funkcji skalarnych przed użyciem macierzy.

Względny błąd od liniowego członu w (108.3) jest $O(T^K N^{-1/4})$ z (108.2) i $M\ge\epsilon$. Reszta kosztuje $O(T^K/\sqrt N)$ przez $\sum j^2|z_j|=O(N^{3/2})$. Poza oknem z CVII działa osłona XCVIII §1 z kosztem $e^{O(T)}$ od zmiany parametrów. Wobec tego nowa suma modeli wynosi
$$
 R\mathfrak m(1+o(1)),\quad
 \mathfrak m=A(N)e^{i\psi(N)}S_N(\omega),\quad
 |\mathfrak m|\asymp q^{-1/2}M .
\tag{108.4}
$$
Nie szacujemy członu liniowego sumą modułów.

## 2. Kontrola rzeczywistych miar bez straty potęg logarytmu

W (61.4) dla stałego wielomianu poprawiamy osłonę błędu pojedynczej masy do $O(\sqrt{T/q})$ względem jej modelu, jednostajnie w tym oknie. Dla zerowego $d_n$ oba wyrazy są 0. Istotnie w LIII §5 podstawiamy $t=\xi/\sqrt{q\varepsilon}$, $t'=\xi'/\sqrt q$, gdzie $t$ jest lokalną zmienną całkowania. Na oknie z odcięciem $\log^2 q$ reszta w wykładniku dąży jednostajnie do zera, a jej moduł jest co najwyżej
$$
 C\sqrt{T/q}(|\xi|^3+|\xi'|^3+|\xi||\xi'|^2).
$$
Zmiana gładkiego prefaktora po wyłączeniu wartości centralnej ma osłonę $C\sqrt{T/q}(|\xi|+|\xi'|)$, bo $x'/\varepsilon$ jest analityczną jednostką na tej karcie. Całkujemy te błędy z wagą $e^{-c'(\xi^2+(\xi')^2)}$. Rzeczywiste części obu krzywizn są jednostajnie dodatnie, ich moduły ograniczone. Oszacowanie przez największą wartość wielomianu w całym oknie straciłoby potrzebne logarytmy. Dalsza część ma ubytek $c'\log^4 q$ w wykładniku. Ponieważ $N\asymp q/T^2$, błąd względny po zsumowaniu jest najwyżej
$$
 C\sqrt{T/q}\sqrt N/M=O(T^{-1/2}).
$$

Stroimy $Z=K_*(w_0,w_0)R\mathfrak m$ jak w XCVI §2. Tutaj $w_0$ to siodło przy indeksie $N$ i końcowych parametrach, zmienne w czasie. Logarytm początkowego modułu wynosi $O(T)$ przez (108.4), bo zaokrąglenie zmienia działanie o $O(T)$ lub mniej. Przy ustalonych $\widehat q,\widehat p$ pochodne logarytmu modułu i argumentu mają ujemne znaki i moduły rzędu $q/T$ i $q$ z (81.2) i (77.2). Dla dostatecznie dużego $A_0$ osiągamy dwa czasy z $Z=\pm1+o(1)$. Przy nich $|R|q^{-1/2}=O(1/M)$. Nie różniczkujemy reszt ani sumy przy zmienionych parametrach.

Niech $\mu_+$ będzie całą miarą górnego skupienia w jednym z tych czasów. Jej masa wynosi $R\mathfrak m+o(1)$, a wariacja jest $O(\sqrt N/M)$. Mamy mocniejszą dla naszego celu osłonę
$$
 \int |w-w_0|\,d|\mu_+|(w)
 \le \frac C M\sum_j e^{-c'j^2/N}
        \left(q^{-1/2}+\frac{|j|}{NT}\right)
 =O(1/T).
\tag{108.5}
$$
Pierwszy wyraz pochodzi z pierwszego momentu Gaussa w $t'$ oraz $O(\varepsilon |t|)$ przesunięcia $w(x)$ w LIII §5. Drugi pochodzi z różnicy położeń siodeł, bo $|x(N+j)-x(N)|\le C|j|/(NT)$, a pochodna po $x$ jest ograniczona. Stosujemy (108.3) i jednostajne spadki kwadratowe. Analogicznie na dole przez sprzężenie.

## 3. Wyznacznik jako całka z funkcji analitycznej

Podajemy osobny argument, żeby nie mnożyć błędu (23.3) przez dużą wariację. Na dwóch stałych dyskach o środkach $w_0,\bar w_0$ i ich nieco większych otoczeniach mamy $|K_q|\le C$ przez (23.3) z odległością stałą od $K$. Dyski mieszczą całe zachowane skupienia. Dla holomorficznej funkcji $g$ jednej zmiennej na większym dysku mamy
$$
 \left|\int g\,d\mu_+-g(w_0)\mu_+(1)\right|
 \le C\|g\|_\infty/T
$$
przez (108.5) i osłonę pochodnej na mniejszym dysku. To samo dla drugiego skupienia. Zatem na sumie dysków funkcjonał całkowania jest ograniczony przez stałą, a od funkcjonału dwóch mas punktowych różni się w normie o $O(1/T)$.

W wyrazie rzędu $n$ szeregu z XX §4 wyznacznik jest holomorficzny osobno po każdym punkcie, także gdy ten sam punkt występuje w wierszu i kolumnie. Na iloczynie większych dysków jego supremum nie przekracza $n^{n/2}C^n$ przez Hadamarda. Stosujemy funkcjonał po jednej zmiennej, zachowując analityczność w pozostałych. Teleskopowanie zamiany na masy punktowe kosztuje po podzieleniu przez $n!$ najwyżej
$$
 \frac{n^{1+n/2}C_4^n}{T\,n!}.
$$
Suma jest $O(1/T)$ przez wzór Stirlinga. Dla punktów zewnętrznych wariacja jest mniejsza od dowolnej potęgi $1/q$. Na parach mieszanych i zewnętrznych osłona wynosi $O_{\log}(1)$ z (101.2). W każdym wyrazie rozwinięcia wyznacznika można obciążyć tym czynnikiem tylko wiersze lub kolumny zewnętrzne. Dokładniej dzielimy każdy taki wiersz i każdą taką kolumnę przez wspólną potęgę $T^D$ przed oszacowaniem Hadamarda. Dla $l$ punktów zewnętrznych koszt $T^{2Dl}$ pochłania ich wariacja do potęgi $l$. Po uwzględnieniu co najwyżej $2^n$ wyborów suma z $l\ge1$ jest $o(1)$. Nie potrzebujemy małej wariacji wewnątrz dysków.

Zostają dwie masy $O(1)$. Teraz wolno zastąpić cztery wartości jądra przez modelowe. Jak w (101.3) dostajemy $|1+Z|^2-\beta^2|Z|^2+o(1)$ z $\beta$ oddzielonym od zera. W jednym z czasów wrońskian jest ujemny, bo wyznacznik odniesienia jest rzeczywisty i nie zmienia znaku między nimi. Zatem $m_f(r)>2\widehat q$. Z $|\log(q/Q)|\le\delta/T_0$ mamy $\liminf E_r\ge c-3\eta-k\delta$. Wysyłamy $\eta$ do 0 z przyjętym ograniczeniem na $\delta$. To daje (108.1).

**Do audytu.** Niezależnego sprawdzenia wymagają zwłaszcza wspólne pasmo w (107.2), przejście od lokalnych granic do jednego okresu, jednolitość (108.3) i użycie analityczności w §3. [Skrypt](check_alfa_cvii_cviii.py) sprawdza rachunek skończony. Nie ustala efektywnego początku asymptotyki.
