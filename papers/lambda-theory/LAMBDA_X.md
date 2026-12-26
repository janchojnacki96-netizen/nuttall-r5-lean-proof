# Lambda X. Jak szybko musi rosnąć blok Tody przy czasie dążącym do zera?

26 grudnia 2026 · F9 i H6 · projekt dowodu do recenzji

[IV](LAMBDA_IV.md) · [VIII](LAMBDA_VIII.md) · [kontrola małych czasów dla ustalonego rzędu](AUDYT_VIII_IX.md)

**Najmocniejszy wniosek (§8).** Na drodze $k=\lfloor R/(2\log R)\rfloor$, $t=(\log R)^2/k$ wyznaczamy wykładnik wzrostu znormalizowanej straty. Dla formy (5) zbudowanej z wartości brzegowych jądra po całkowaniach mamy
$$
\lim_{R\to\infty}\frac{\log(1+\widetilde\epsilon)}{\log R}=8\sup_\rho|\Re\rho-1/2|.
$$
Dla F9 wystarczy oszacowanie straty przez każdą dodatnią potęgę $R$ od odpowiedniego miejsca. To kryterium, którego przesłanka pozostaje otwarta.

**Wynik.** Istnieje stała $b>0$, dla której przy $k\to\infty$ i $kt\le b$ macierz $M_k(t)$ jest dodatnio określona. Z drugiej strony przy $t\downarrow0$, $kt\to\infty$ już zanik odpowiednio unormowanej ujemnej części na jednej drodze jest równoważny RH. Gdyby RH była fałszywa, pierwszy niedodatni wyznacznik główny pojawiałby się dla małych $t$ na skali $1/t$, z dokładnością do stałych. Nie rozstrzygamy znaku na wszystkich skalach.

W §§4–5 sprowadzamy potrzebny test do **skończonej listy wartości brzegowych jednego jądra po całkowaniach**. Błąd przeniesienia całej formy jest wykładniczo mały. Otwarte pozostaje dolne ograniczenie dla formy skończonej. Rozróżniamy deficyt liczby całkowań od ujemnej części formy.

## 1. Dwie zmienne, jedno kryterium

Piszemy $p=4(\rho-1/2)^2$ jak w IV. Liczymy z krotnościami, biorąc każde zero $\rho$ dzeta o dodatniej rzędnej. Niech

$$
A(z)=F(-z^2)=\xi(1/2+iz/2)/\xi(1/2),\qquad
w=2\gamma-2i(\Re\rho-1/2),\quad p=-w^2 .
$$

Zera $A$ to $w,-w$ z $|\Im w|<1$. Niech $H(t)=\sum_p e^{tp}$ oraz $M_k(t)=[H^{(i+j)}(t)]_{0\le i,j<k}$. Dla rzeczywistego wielomianu $P$ stopnia poniżej $k$ kładziemy

$$
g(z)=e^{-tz^2/2}P(-z^2),\quad
B(g)=\sum_{\Re w>0}g(w)^2=\sum_p e^{tp}P(p)^2,\quad
\epsilon_k(t)=\max\left(0,-\inf_{g\ne0}\frac{B(g)}{\|g\|_{L^2(\mathbb R)}^2}\right).
$$

Infimum bierzemy w powyższej przestrzeni. Kwadrat jest algebraiczny, a suma jest rzeczywista przez sprzężenie. Norma w mianowniku odpowiada dodatniej macierzy

$$
C_{ij}(t)=(-1)^{i+j}\Gamma(i+j+1/2)t^{-i-j-1/2}.
$$

Zatem $\epsilon$ liczy stratę po kongruencji przez $C^{-1/2}$. Użycie zwykłej normy współczynników zmieniłoby treść testu.

**Twierdzenie 1.** Dla każdej drogi $t\downarrow0$, $kt\to\infty$ mamy
$$
\mathrm{RH}\quad\Longleftrightarrow\quad\liminf\epsilon_k(t)=0
\quad\Longleftrightarrow\quad\lim_{v\downarrow0}v I(1/v)=0 .
\tag{1}
$$

Ostatnia równoważność wynika z VIII (2). Przy RH wszystkie składniki są nieujemne. Udowodnimy odwrotny kierunek, włącznie z jednostajnym wykrywaniem ujemnej wartości.

## 2. Przeniesienie ujemnego świadka na dowolną drogę o rosnącym kt

Gdyby RH była fałszywa, IV (9) dla czasu 1 daje $g_0(z)=e^{-z^2/2}P_0(-z^2)$ z $B(g_0)<0$. Istnieje również świadek
$$
f(z)=\int_{-U}^U a(u)\cos(uz)\,du,\qquad B(f)<0,
$$
gdzie $a$ jest rzeczywista, parzysta, gładka o zwartym nośniku. Istotnie transformata Fouriera $g_0$ jest wielomianem razy gaussjan. Mnożymy ją przez gładkie parzyste odcięcie równe 1 do $U/2$ i zerowe od $U$, z normalizacją inwersji włączoną do $a$. Po dowolnej ustalonej liczbie całkowań przez części błąd na $|\Im z|\le1$ jest $o_U(1)(1+|\Re z|)^{-4}$ lub mniejszy, bo pochodne ogona z wagą $e^{|u|}$ znikają w $L^1$. Oszacowanie zliczania z VII daje zbieżność sum kwadratów. Ustalamy jedno dostatecznie duże $U$.

W cosinusie zostawiamy stopnie do $2k-2$ i mnożymy przez $e^{-tz^2/2}$, otrzymując dopuszczalne $g_k$. Dla $z=x+iy$, $|y|\le1$, wzór Taylora wzdłuż odcinka daje
$$
|g_k(z)-e^{-tz^2/2}f(z)|\le C_U e^{-tx^2/2}\frac{U^{2k}(x^2+1)^k}{(2k)!}
\le C'_U e^{-tx^2/4}\left(\frac{e U^2}{kt}\right)^k
$$
dla $t\le1$. Użyliśmy maksimum $s^k e^{-ts/4}$ i $(2k)!\ge(2k/e)^{2k}$. Kwadrat normy błędu na osi i suma kwadratów modułów na zerach dążą do zera. Wystarczy $\sum_w e^{-t(\Re w)^2/2}=O(t^{-2})$ przez zliczanie oraz $1/t\le k$ od pewnego miejsca. Przez zdominowanie $e^{-tz^2/2} f(z)\to f(z)$ w obu normach. W konsekwencji
$$
\frac{B(g_k)}{\|g_k\|_2^2}\longrightarrow\frac{B(f)}{\|f\|_2^2}<0 .
$$
To dowodzi (1). Nawet dla stałej $kt=C>2eU^2$ ten sam argument działa przy $k\to\infty$. Stała zależy od hipotetycznego świadka.

## 3. Dodatniość małego iloczynu bez RH

**Twierdzenie 2.** Istnieją $b,c>0$ i $k_0$ takie, że dla $k\ge k_0$, $0<t\le b/k$ mamy
$$
 B(g)\ge c\int_{\mathbb R}\log(e+|x|)|g(x)|^2\,dx.
\tag{2}
$$

**Kontur.** Oznaczmy $L=A'/A$, $W(x)=\log(e+|x|)$. Z twierdzenia o residuach i parzystości
$$
 B(g)=-\frac1{2\pi}\Im\int_{\mathbb R} L(x+2i)\,g(x+2i)^2\,dx .
\tag{3}
$$
Na prostokącie z wysokościami $\pm2$ górna krawędź biegnie w lewo, a każdą parę $\pm w$ liczymy dwa razy. Pionowe boki można wysłać do nieskończoności po odciętych $X\in[j,j+1]$ oddalonych od wszystkich $\Re w$ o co najmniej $c_0/\log j$, gdyż z VII w przedziale długości 3 jest $O(\log j)$ punktów. Z iloczynu IV mamy $L(z)=\sum_{\Re w>0}2z/(z^2-w^2)$. Na tych bokach wzrost jest co najwyżej wielomianowy przez podział przy $|w|=2|z|$ i sumowalność $|w|^{-2}$. Gaussjan zapewnia zanik dla każdego ustalonego $t,k$.

Na linii górnej obowiązuje
$$
|L(x+2i)|\le C W(x),\qquad -\Im L(x+2i)\ge c_1 W(x),\qquad c_1>0.
$$
Istotnie równanie funkcyjne daje $L(x+2i)=(-i/2)(\xi'/\xi)(3/2-ix/2)$. Szereg dla $\zeta'/\zeta$ zbiega tam bezwzględnie, a ze Stirlinga $-\Im L=\frac14\log|x|+O(1)$ przy nieskończoności. Na odcinku zwartym ścisłość daje iloczyn. Każdy z dwóch składników $1/(z-w)+1/(z+w)$ ma ujemną część urojoną. Wystarczy zatem, aby przesunięcie $g(x)\mapsto g(x+2i)$ miało dostatecznie mały błąd względny w $L^2(W\,dx)$, przez Cauchy’ego–Schwarza w (3).

**Kontrola przesunięcia.** Stosujemy unitarną transformatę Fouriera z wykładnikiem $-ixu$. Przesunięcie minus identyczność ma mnożnik $e^{-2u}-1$. Ustalmy gładkie odcięcie $\chi$, równe 1 na $[-1,1]$ i 0 poza $[-2,2]$. Dla $0<h<1$ część z czynnikiem $\chi(u/h)$ ma jądro splotowe ograniczone przez $C h^2(1+h|x|)^{-4}$, przez skalowanie i cztery całkowania przez części. Z $W(x+y)\le2W(x)W(y)$ i nierówności całkowej Minkowskiego wynika norma operatorowa co najwyżej $C h\sqrt{\log(e+1/h)}$. Wybieramy $h$ małe, następnie $b$ dostatecznie małe względem $h^2$.

Dla kompletności podajemy oszacowanie wysokiej części. Niech $\psi_j(u)=\pi^{-1/4}(2^j j!)^{-1/2}H_j^{\rm Herm}(u)e^{-u^2/2}$ z funkcją tworzącą $e^{2uz-z^2}$. Są to unormowane funkcje Hermite’a. Ortogonalność wynika z całkowania iloczynu dwóch funkcji tworzących z wagą $e^{-u^2}$. Transformata $g$ jest gaussjanem razy wielomian stopnia poniżej $2k$, więc jest kombinacją $t^{-1/4}\psi_j(u/\sqrt t)$ dla $j<2k$, o normie współczynników $\|g\|_2$. Oszacowanie Cauchy’ego na promieniu $\sqrt j$ i $j!\le j^j$ daje dla $j\ge1$
$$
|\psi_j(y)|\le C e^{-y^2/2+2|y|\sqrt j+j}.
$$
Dla $j=0$ używamy samego gaussjanu. Ponieważ $\psi'_j=\sqrt{2j}\psi_{j-1}-y\psi_j$, dla $|y|\ge 20\sqrt{2k}$ obie funkcje są ograniczone przez $C e^{-y^2/4}$. Przy $b\le h^2/800$ tak jest dla $|u|\ge h$. Dla
$V(u)=(1-\chi(u/h))(e^{-2u}-1)\widehat g(u)$
dostajemy
$$
|V(u)|+|V'(u)|\le C_h\sqrt k\,t^{-3/4}e^{2|u|-u^2/(4t)}\|g\|_2\quad(|u|\ge h).
$$
Stąd $\|V\|_2+\|V'\|_2=o(1)\|g\|_2$ jednostajnie przy $k\to\infty$, bo $k\le b/t$. Plancherel i $W(x)\le C(1+x^2)$ kończą dowód dla wysokiej części, a więc również (2).

**Wniosek.** Niech $k_*(t)$ oznacza pierwszy rozmiar, dla którego $\det M_k(t)\le0$, z wartością $\infty$ przy braku takiego rozmiaru. Kryterium Sylvestera, (2) i końcówka §2 dają przy fałszywej RH
$$
0<\liminf_{t\downarrow0}t k_*(t)\le\limsup_{t\downarrow0}t k_*(t)<\infty .
$$
Przy RH zawsze mamy $\infty$ przez nieskończenie wiele różnych rzeczywistych punktów. Nie wyznaczyliśmy stałej krytycznej.

## 4. Wejście z Deficytu I i tempa deficytu

Używamy **jądra Nuttalla** przy $\alpha=1$. Litera $R$ oznacza tu rząd w problemie całkowania. Przez $G_j=I^j\Theta$ oznaczamy kolejne całki ogonowe na osi rzeczywistej. Nie używamy asymptotyki dla $\alpha=1/2$. Odwołania do [Deficytu I](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8a5e821aca448afb6df0efe987ed2c0c1dc8505/papers/deficit-asymptotics/Dowod_deficytu.tex) i [Tempa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/4f68b1455c1f2d4760cdc8c66b77a19b42a832c0/papers/deficit-asymptotics/Tempo.tex) poniżej mają charakter warunkowy. Odróżniamy użycie skali od przeniesienia znaku.

Niech $m=m(R)$, $\Delta=2R-m$. Przy przesłance z I i $m/R\to2$ można dla dużych $R$ wziąć
$$
k=\lfloor R/(2\log R)\rfloor,\qquad 2k\le\Delta,\qquad m\sim2R .
$$
Przy pełnej przesłance tempa
$$
2R/\Delta=\log R-\log\log R-\log\pi+1+o(1)
$$
można wziąć $k=\lfloor\Delta/2\rfloor\sim R/\log R$. W obu przypadkach rozpatrujemy też całkowicie niezależną wersję z **dowolnym** $m\sim 2R$, $k\asymp R/\log R$. W tej wersji nie potrzebujemy żadnej hipotezy o deficycie.

Z [VI §1](LAMBDA_VI.md) i $G'_j=-G_{j-1}$ otrzymujemy wielomian
$$
A_m(z)=\sum_{0\le 2j<m}(-1)^j
 \frac{G_{2j+1}(0)}{G_1(0)}z^{2j}
=\frac{\sum_{0\le2j<m}(-1)^{j+m-2j-1}G_m^{(m-2j-1)}(0)z^{2j}}
 {(-1)^{m-1}G_m^{(m-1)}(0)} .
\tag{4}
$$
Jest to dokładnie obcięcie Taylora $A$. Przy $2k\le\Delta$ nawet po przesunięciu najwyższego indeksu pochodnej o $2k-2$ pozostajemy poniżej $2R-1$. To zgodność liczby pochodnych. Sama zgodność nie daje znaku formy.

**Twierdzenie 3.** Weźmy $a=\sigma k$ dla dostatecznie małej stałej $\sigma>0$ oraz
$$
t=\ell/k,\qquad \ell\to\infty,\qquad \ell=o(k).
$$
Przykładem jest $\ell=\log\log R$. Wprowadźmy formę zależną od skończonej listy z (4)
$$
B_{m,a}(g)=-\frac1{2\pi}\Im\int_{-a}^a
 \frac{A_m'(x+2i)}{A_m(x+2i)}g(x+2i)^2\,dx .
\tag{5}
$$
Dla pewnego $c_2>0$ i wszystkich dostatecznie dużych $R$ na całej przestrzeni z §1 zachodzi
$$
|B_{m,a}(g)-B(g)|\le e^{-c_2 k}\|g\|_2^2 .
\tag{6}
$$
Nie musimy wyznaczać zer obcięcia ani zakładać, że są rzeczywiste.

**Dowód.** Z całki theta i nieujemności $\Theta$ mamy $\max_{|z|\le u}|A(z)|\le A(iu)$, a ze wzoru Stirlinga i równania funkcyjnego $\log A(iu)=(u/4)\log u+O(u)$ przy $u\to\infty$. Na okręgu promienia $4a$ daje to logarytm co najwyżej $2a\log a$ dla dużych $a$. Wybieramy $\sigma$ tak, by $2a\log a\le m/4$ dla dużych $R$, co jest możliwe przez założenie o $k$. Na $|z|\le2a$ oszacowanie Cauchy’ego i suma geometryczna od wyrazu stopnia $m$ dają
$$
|A_m-A|+|A_m'-A'|\le C(1+m/a)e^{m/4}2^{-m}.
$$
Na górnej krawędzi $\xi$ obliczamy w $3/2-ix/2$. Odwrotność dzeta ma bezwzględnie zbieżny szereg, zatem $|A(x+2i)|\ge c e^{-C(1+a)}$ dla $|x|\le a$ przez Stirlinga i zwartość. Wobec $a=o(m)$ mamy na tym odcinku $A_m\ne0$ i $|A_m'/A_m-L|\le e^{-c_3m}$ dla pewnego $c_3>0$, korzystając z oszacowania na $L$ z §3.

Na linii przesuniętej $\|g(\cdot+2i)\|_2^2\le C e^{C\sqrt{\ell}}\|g\|_2^2$. Istotnie w transformacie Fouriera z §3 na $|u|\le20\sqrt{2kt}$ wystarcza mnożnik $e^{2|u|}$. Dalej używamy $C\sqrt{k}\,t^{-1/4}e^{-u^2/(4t)}\|g\|_2$ dla modułu transformaty, z którego po podniesieniu do kwadratu i całkowaniu z wagą $e^{4|u|}$ zostaje $O(k e^{-c k})\|g\|_2^2$. To kontroluje błąd na odcinku.

Poza nim stosujemy analogiczne oszacowanie Hermite’a bezpośrednio do $g$, z argumentem $y=\sqrt{t}(x+2i)$. W oszacowaniu Cauchy’ego zastępujemy $|y|$ modułem zespolonym, a w gaussjanie mamy $-t x^2/2+2t$. Dla $|x|\ge a$ zachodzi $\sqrt{t}|x|/\sqrt{k}\ge\sigma\sqrt\ell\to\infty$. Zatem
$$
 |g(x+2i)|\le C\sqrt k\, t^{1/4} e^{-tx^2/4}\|g\|_2 .
$$
W (3) całka z ogona w module jest co najwyżej $C k(1+t^{-1/2}) e^{-ta^2/4}\|g\|_2^2$ przez $W(x)\le C(1+|x|)$. Ponieważ $ta^2=\sigma^2 k\ell$, otrzymujemy (6).

## 5. Dokładne miejsce, w którym potrzebny jest znak Tody

Niech $h_{m,a}(t)$ będzie prawą stroną (5) dla $P=1$. Macierz tej formy jest dokładnie $[h_{m,a}^{(i+j)}(t)]_{i,j<k}$. Zróżniczkowanie odbywa się przy **stałych** $m,a$. Dla $j\le k$ definiujemy
$$
 \tau_j(t)=\det\left[\left(\frac d{dt}\right)^{u+v}
 \left(h_{m,a}(t)+\frac{\sqrt\pi}{k\sqrt t}\right)\right]_{u,v<j},\qquad \tau_0=1 .
$$
Dodany składnik daje dokładnie $C(t)/k$ z §1. Tożsamość Desnanota–Jacobiego dla bloku Hankela daje równanie Tody
$$
\tau_{j+1}\tau_{j-1}=\tau_j\tau_j''-(\tau_j')^2.
$$
Istotnie w pochodnej wystarczy zróżniczkować ostatni wiersz, a potem ostatnią kolumnę, bo pozostałe dają powtórzenia. Gdy $\tau_j>0$, prawa strona to $\tau_j^2(\log\tau_j)''$.

**Wniosek.** Na ustalonej drodze z §4 następujące stwierdzenia są równoważne.

1. $\lim_{v\downarrow0}v I(1/v)=0$.
2. Dla dowolnie dużych $R$ mamy $\tau_j(\ell/k)>0$ jednocześnie dla $1\le j\le k$.
3. Dla dowolnie dużych $R$ mamy $\tau_1>0$ i kolejne krzywizny $(\log\tau_j)''>0$ dla $1\le j<k$ w tym samym punkcie, sprawdzane kolejno od dołu.

Istotnie przy RH forma $B$ jest nieujemna, a $1/k>e^{-c_2k}$ od pewnego miejsca, więc (6) daje nawet 2 dla wszystkich dużych $R$. Odwrotnie z 2 i kryterium Sylvestera mamy $\epsilon_k(t)\le 1/k+e^{-c_2k}$ na podciągu. Stosujemy (1). Równoważność 2 i 3 wynika z Tody. Wolno też zastąpić $1/k$ przez dowolną dodatnią liczbę zależną od $k$ zanikającą wolniej niż błąd (6).

**Próba przez sprzeczność.** Przy jednej parze nierzeczywistej §2 wymusza na całej drodze od pewnego miejsca spadek poniżej stałej ujemnej w normie z §1. Przenosi się on przez (6) i przeżywa dodanie $C/k$. Znaki do poziomu $b/t$ mamy z §3 dla formy dokładnej i z (6) dla przybliżenia. Pierwszej utraty trzeba więc szukać powyżej $\lfloor bk/\ell\rfloor$. Przy błędnej RH nastąpi ona najpóźniej na poziomie $\lceil C k/\ell\rceil$ dla pewnego stałego $C$ przez §2. Przed tym poziomem sama tożsamość Tody nie daje dodatniej krzywizny na następnym. Dla $t=1/R$ i $k\asymp R/\log R$ test dokładny z §3 już działa, gdyż $kt\to0$. Aby uzyskać (1) przy $k\sim R/\log R$, można zamiast tego brać $t=\log\log R/k$. Czas nadal dąży do zera.

## 6. Kontrola logiczna na jądrze o wszystkich właściwych znakach

Sama regularność znakowa na półosi, nawet bez konieczności całkowania, nie wystarcza do dowodu o zerach transformaty kosinusowej. Weźmy $f(x)=e^{-e^x}$. Dla rosnących $x_i,y_j\ge0$ jądro $f(x_i+y_j)$ ma znak wyznacznika $(-1)^{r(r-1)/2}$ w każdym rzędzie. Wystarczy odwrócić kolejność kolumn, wtedy mamy $e^{u_i v_j}$ z rosnącymi $u_i=e^{x_i}$ i $v_j=-e^{y_{r+1-j}}$. Przesunięcie $v$ do dodatnich wartości mnoży wiersze przez dodatnie stałe. Dodatniość wynika z rozwinięcia wykładnika i Cauchy’ego–Bineta, bo uogólnione wyznaczniki Vandermonde’a są dodatnie przez wzór Schura. Wystarczy zachować wyrazy stopni od 0 do $r-1$ dla ścisłości.

Jednak $A_f(z)=\int_0^\infty f(x)\cos(zx)\,dx$ ma nieskończenie wiele nierzeczywistych zer. Jest parzysta i całkowita rzędu co najwyżej 1, gdyż $|A_f(z)|\le\int_1^\infty e^{-u}u^{|z|-1}du$ po podstawieniu $u=e^x$. Po dwóch całkowaniach przez części na osi i z lematu Riemanna–Lebesgue’a mamy $A_f(s)=-f'(0)/s^2+o(s^{-2})$ dla rzeczywistego $s\to+\infty$. Stąd rzeczywistych zer jest tylko skończenie wiele. Gdyby wszystkich zer było skończenie wiele, faktoryzacja Hadamarda dawałaby wielomian razy $e^{az+b}$. Parzystość wymusza $a=0$, a niezerowy wielomian nie zanika na półosi. Sprzeczność.

Ten przykład ma $f'(0)\ne0$, natomiast dla theta wszystkie nieparzyste pochodne w zerze znikają. Nie jest to kontrprzykład dla theta ani dla dokładnej asymptotyki tempa. Wyklucza wnioskowanie wyłącznie z właściwych znaków minorów przed transformacją. **Otwartym krokiem jest wykorzystanie dodatkowej struktury theta do wykazania warunku 2 lub 3 z §5.** W rezultacie nie uzyskaliśmy pełnego pokrycia DNR.

## 7. Wzmocnienie. Jak duży błąd wolno dopuścić?

**Twierdzenie 4.** Niech $d_*=\sup_{\Re w>0}|\Im w|=2\sup_\rho|\Re\rho-1/2|$. Dla każdej drogi $t\downarrow0$, $kt\to\infty$ zachodzi
$$
\boxed{\displaystyle
\liminf\frac{\log(1+\epsilon_k(t))}{\sqrt{kt}}
\ \ge\ \frac{2}{\sqrt e}\,d_* .}
\tag{7}
$$
Ten sam wynik obowiązuje dla $\widetilde\epsilon$ zdefiniowanego jak w §1 z $B_{m,a}$ zamiast $B$ na drodze z §4. Jest to dolne oszacowanie, nie identyfikacja granicy. Parametr $d_*$ mierzy odchylenia zer dzeta bez mnożenia przez wysokość. W VIII (2) mamy inną wielkość, lecz zerowanie obu jest równoważne.

**Izolacja.** Przy $d_*=0$ teza jest oczywista. W przeciwnym razie wybieramy dowolne nierzeczywiste $w_0$ z dodatnią częścią rzeczywistą i piszemy $d=|\Im w_0|>0$. Dla dowolnego dostatecznie małego $\eta>0$ połóżmy
$$
S(z)=\frac{\sin(\eta z)}{\eta z},\quad S(0)=1,\qquad
\lambda_0=d+\log|S(w_0)|>0.
$$
Przez $S(w_0)\to1$ mamy $\lambda_0\to d$ przy $\eta\downarrow0$. W pasie $|\Im z|\le1$ mamy $|S(z)|\le e^\eta/(\eta|z|)$ dla $z\ne0$. Wybieramy $M>|w_0|$ tak duże, by $e|S(w)|\le1/2$ dla $|w|>M$. Bierzemy rzeczywisty wielomian $P_*$ z pierwiastkami $-w^2$ dla wszystkich różnych punktów w $|w|\le M$, $\Re w>0$, poza $w_0,\bar w_0$. Lista jest skończona i domknięta na sprzężenie. Liczba wyeliminowanych punktów zależy od $\eta$ i świadka, ale nie od $k,t$.

Dla liczby całkowitej $N$ tworzymy
$$
g^*(z)=e^{-tz^2/2}P_N(-z^2)S(z)^N\cos(Nz),\qquad
P_N(X)=P_*(X)(a_N+b_N X).
$$
Wybieramy rzeczywiste $a_N,b_N$ tak, by $g^*(w_0)=i e^{N\lambda_0}$. Jest to możliwe z jednostajnie ograniczonymi współczynnikami dla dużych $N$, bo $1,-w_0^2$ są bazą rzeczywistą $\mathbb C$, $P_*(-w_0^2)\ne0$, a $|\cos(Nw_0)|e^{-Nd}\to1/2$. Czynniki gaussowskie w ustalonym punkcie dążą do 1. Krotność $m_0$ daje z pary dokładnie $-2m_0 e^{2N\lambda_0}$. Na pozostałym ogonie mamy
$$
|g^*(w)|\le C(1+|w|)^{2D}(e|S(w)|)^N,\qquad D=\deg P_*+1 .
$$
Po odłożeniu $2D+4$ czynników dla sumowalności dostajemy normę $\ell^2$ ogona $O(2^{-N})$ przez VII. Na rzeczywistej osi $\|g^*\|_2=O(1)$, ponieważ $|S|\le1$ i można odłożyć tyle samo czynników. Nie zakładamy żadnego odstępu między wysokościami odległych zer.

**Realizacja przez blok rozmiaru k.** Funkcja $S(z)^N\cos(Nz)$ jest średnią $\cos(uz)$ dla $u$ będącego sumą $N$ niezależnych jednostajnych zmiennych na $[-\eta,\eta]$ oraz niezależnego znaku razy $N$. Wynika to bezpośrednio z całki wykładniczej. W szczególności $|u|\le U=(1+\eta)N$. Niech
$$
N=\lfloor\kappa\sqrt{kt}\rfloor,\qquad 0<\kappa<\frac{1}{\sqrt e(1+\eta)},\qquad l=k-D.
$$
Obcinamy rozwinięcie każdego cosinusa pod średnią do stopnia $2l-2$. Po pomnożeniu przez $P_N(-z^2)$ i gaussjan uzyskujemy dopuszczalne $g_k$. Jak w §2, lecz teraz z zależnością od $U$, na $|\Im z|\le1$ błąd jest ograniczony przez
$$
C(1+|x|)^{2D}e^U e^{-tx^2/4}
\left(\frac{eU^2}{lt}\right)^l,\qquad x=\Re z .
$$
Nawias ma granicę $e(1+\eta)^2\kappa^2<1$. Mamy $U=o(k)$ oraz $1/t\le k$ od pewnego miejsca. Norma $L^2$ na osi i norma $\ell^2$ na zerach pozostałych czynników poza $e^U$ i potęgą nawiasu są co najwyżej wielomianowe w $k$ przez zliczanie. Obie normy błędu są więc $O(e^{-c k})$. Cauchy–Schwarz dla różnicy sum kwadratów z $\|g^*\|_{\ell^2}=O(e^{N\lambda_0})$ daje
$$
B(g_k)=-2m_0 e^{2N\lambda_0}+o(1),\qquad \|g_k\|_2\le C.
$$
Stąd lewa strona (7) jest co najmniej $2\kappa\lambda_0$. Najpierw dla ustalonego świadka i $\eta$ podnosimy $\kappa$ do jego kresu, potem przechodzimy z $\eta$ do zera, a na końcu bierzemy supremum po świadkach. Nie potrzebujemy kontroli stopnia $D$ jednostajnej względem tych wyborów. Z (6) mamy $|\epsilon_k-\widetilde\epsilon|\le e^{-c_2 k}$, więc oszacowanie obowiązuje także dla formy skończonej.

**Nowy cel znakowy.** W §5 przy sprawdzaniu równoważności 1–3 możemy zastąpić składnik $\sqrt\pi/(k\sqrt t)$ przez
$$
\boxed{\displaystyle e^{\ell^{1/4}}\sqrt{\pi/t}.}
$$
Podczas różniczkowania zamrażamy $\ell$, podstawiamy $t=\ell/k$ dopiero po utworzeniu macierzy. Przy RH zapas pochłania błąd (6). Przy fałszywej RH z (7) mamy na tej drodze stratę co najmniej $e^{c\sqrt\ell}$ dla pewnego $c>0$ i wszystkich dostatecznie dużych $R$. To więcej niż nowy zapas. Wystarczyłoby nawet wykazać na podciągu $\widetilde\epsilon\le C(1+\ell)^A$ dla dowolnych stałych $C,A>0$. Nie uzyskaliśmy takiego ograniczenia. Zastosowanie modułu na przesuniętym konturze z §4 wprost kosztuje czynnik wykładniczy w $\sqrt\ell$, a ponadto wagę logarytmiczną. Nie wolno zamienić tego kosztu na wielomian bez dowodu.

## 8. Dokładny wykładnik po zastosowaniu bazy Hermite’a

Można usunąć stratę w obcięciu Taylora z §7. Otrzymujemy wtedy pasujące oszacowania z obu stron na przykład na drodze $\ell=(\log R)^2$. Nie używamy w tej części Deficytu II jako twierdzenia o położeniu zer.

**Twierdzenie 5.** Jeśli $t\downarrow0$, $kt\to\infty$ i $\log\log(k+3)=o(\sqrt{kt})$, to
$$
\boxed{\displaystyle
\lim\frac{\log(1+\epsilon_k(t))}{\sqrt{kt}}=4d_*
=8\sup_\rho|\Re\rho-1/2| .}
\tag{8}
$$
Na drogach z §4 spełniających dodatkowy warunek można wstawić $\widetilde\epsilon$ w miejsce $\epsilon_k$. Bez dodatkowego warunku dowiedziemy nadal dolnej granicy $4d_*$ dla limes inferior. Nie utożsamiamy prawej strony (8) z wartością prawej strony VIII (2). Mają ten sam warunek zerowania.

### 8.1. Przesunięcie i próbkowanie

Niech $E_n$ będzie przestrzenią gaussjanu $e^{-tx^2/2}$ razy wielomiany stopnia co najwyżej $n$, w normie $L^2(\mathbb R)$, również dla współczynników zespolonych. Ortonormalna baza to $\phi_j(x)=t^{1/4}\psi_j(\sqrt t x)$ z §3. W tej bazie operator $D+tx$, gdzie $D=d/dx$, obniża indeks ze współczynnikiem $\sqrt{2tj}$. Stąd dla $f\in E_n$
$$
f(x+iy)=e^{ty^2/2-ityx}\,[e^{iy(D+tx)}f](x),
\qquad \|e^{iy(D+tx)}f\|_2\le e^{|y|\sqrt{2tn}}\|f\|_2 .
$$
Pierwszą równość widać przez przesunięcie samego wielomianu. Szereg operatorowy urywa się. Z rekurencji Hermite’a $x\phi_j=(\sqrt{j+1}\phi_{j+1}+\sqrt j\phi_{j-1})/\sqrt{2t}$ i analogicznego wzoru dla pochodnej mamy na $E_n$ ograniczenia $\|x f\|_2\le\sqrt{2(n+1)/t}\|f\|_2$ oraz $\|Df\|_2\le\sqrt{2t(n+1)}\|f\|_2$. Z wklęsłości logarytmu dla miary $|v|^2/\|v\|_2^2$ przy $v\in E_n$ otrzymujemy
$$
\|v\|_{L^2(W)}^2\le\log(e+\sqrt{2(n+1)/t})\|v\|_2^2 .
$$

Dla $|y|\le d_*$ sumujemy kwadraty $f(\Re w+iy)$ po dodatnich rzędnych z krotnościami. W przedziale jednostkowym $J$ jest $O(\log(e+\sup_{x\in J}|x|))$ takich punktów z VII. Na każdym takim przedziale $\sup_J |h|^2\le 2\int_J(|h|^2+|h'|^2)$ przez wybór punktu o module nieprzekraczającym średniej kwadratowej i całkowanie pochodnej. Stosujemy to do $f(\cdot+iy)$ i $Df(\cdot+iy)$. Aby wrócić do różnych wysokości urojonych, używamy dla każdego $x$
$$
\sup_{|y|\le d_*}|f(x+iy)|^2
\le 2|f(x)|^2+2d_*\int_{-d_*}^{d_*}|Df(x+is)|^2\,ds.
$$
Łącząc te oszacowania dla $f,Df,D^2 f$ i korzystając z $d_*\le1$, $t\le1$, dostajemy
$$
\sum_{\Re w>0}|f(w)|^2
\le C(1+t(n+2))^2\log(e+\sqrt{2(n+3)/t})\,
 e^{2d_*\sqrt{2t(n+2)}}\|f\|_2^2 .
\tag{9}
$$
Dla $n=2k-2$ wykładnik to $4d_*\sqrt{kt}$. Ponieważ $1/t\le k$ od pewnego miejsca, logarytm czynników przed wykładnikiem jest $O(1+\log(1+kt)+\log\log(k+3))$. To daje górną granicę w (8).

### 8.2. Przybliżenie fali aż do częstotliwości bliskiej dwukrotności pierwiastka z kt

Wracamy do izolacji z §7. Tym razem bierzemy **dowolne** $0<\kappa<2/(1+\eta)$ i $N=\lfloor\kappa\sqrt{kt}\rfloor$. Zamiast obcinać cosinus w potęgach, rozwijamy gaussjan razy falę w bazie z §8.1. Z funkcji tworzącej dla każdego rzeczywistego $u$ mamy
$$
 e^{-tz^2/2}e^{iuz}
 =(\pi/t)^{1/4} e^{-s/2}
 \sum_{j\ge0}\frac{(iu/\sqrt{2t})^j}{\sqrt{j!}}\phi_j(z),
\qquad s=u^2/(2t).
$$
To równość całkowitych funkcji zmiennej $z$. Dla cosinusa zostają tylko parzyste stopnie. Zachowujemy $j\le 2(k-D)-2$. Po uśrednieniu po $u$ z §7 i pomnożeniu przez $P_N(-z^2)$ wynik leży w przestrzeni z §1.

Jednostajnie dla $|u|\le(1+\eta)N$ mamy $s\le(1-\delta)2k$ z pewnym $\delta>0$. Dla pominiętych indeksów przy dużym $k$ mamy $s/j\le1-\delta/2$, zatem
$$
e^{-s}s^j/j!\le \exp\{j(1-s/j+\log(s/j))\}\le e^{-c_\delta j}.
$$
Dla $s=0$ pominięte współczynniki są zerowe. Z rekurencji mnożenia przez $x$ mamy $\|P_N(-x^2)\phi_j\|_2\le C_D(1+(j+2D+1)/t)^D$ przy jednostajnie ograniczonych współczynnikach z §7. Stosujemy (9) z $n=j+2D$ do tego samego iloczynu. Jego norma na zerach jest ograniczona przez wielomian w $j$ razy $e^{C\sqrt{j}}$, bo w ogonie $1/t\le k\le j$ i $t\le1$. Również $(\pi/t)^{1/4}$ ma wzrost co najwyżej wielomianowy. Sumowanie norm ogona daje więc $O(e^{-c' k})$ w obu normach, jednostajnie przed uśrednieniem. Nie zakładamy ortogonalności po przesunięciu ani ortogonalności na zerach.

Wniosek z końca §7 obowiązuje teraz dla $\kappa$ dowolnie bliskiego $2/(1+\eta)$. Przechodząc kolejno do kresu $\kappa$, z $\eta$ do zera, a potem do supremum po $w_0$, otrzymujemy dolną granicę $4d_*$. Razem z (9) kończy to dowód (8).

### 8.3. Jak odczytać wynik na konkretnej drodze

Można przyjąć $k=\lfloor R/(2\log R)\rfloor$, $m\sim2R$, $a=k/1000$ oraz $t=(\log R)^2/k$. Wówczas $t\downarrow0$ i $\sqrt{kt}=\log R$. Jeżeli oznaczymy $d=\sup_\rho|\Re\rho-1/2|$, to
$$
\boxed{1+\widetilde\epsilon=R^{8d+o(1)}.}
$$
Dla każdego $\alpha>0$ można badać znaki Tody w §5 z dodatkiem $R^\alpha\sqrt{\pi/t}$, zamrażając $R$ przy różniczkowaniu. Przy $\alpha>8d$ wszystkie wymagane znaki są dodatnie dla dostatecznie dużego $R$. Przy $\alpha<8d$ któryś z nich zawodzi dla każdego dostatecznie dużego $R$. Na granicy nie używamy żadnego wniosku. Zatem wystarczy dla dowolnie małych ustalonych $\alpha>0$ uzyskać te znaki dla nieograniczonego ciągu $R$, który może zależeć od $\alpha$.

Z samego pasa krytycznego w (9) mamy jedynie $d\le1/2$, czyli wykładnik co najwyżej 4. Nowa formuła pozwala zmierzyć potrzebną poprawę i przenosi ją na wyrażenie z pochodnych scałkowanego jądra. Nie dowodzi, że wykładnik wynosi zero.


## 9. Kontrola numeryczna


[Skrypt](check_lambda_X.py) wymaga Python 3, python-flint 0.9.0, mpmath 1.3.0 i tabeli początkowych przybliżeń z [G6](check_lambda_G6.py). Uruchomienie z katalogu tej noty poleceniem `python -B check_lambda_X.py` odtwarza test.

Dla $m=160$, $a=60$, $t=0.035$ porównano całki (5) z czynnikami $(-z^2)^j$, $0\le j\le12$, z sumą po pierwszych dwunastu zerach. Współczynniki (4) obliczono niezależnie przez szereg funkcji $\xi$ w środku, następnie użyto środków przedziałów. Największe względne różnice dla 12 i 24 węzłów Gaussa na każdym odcinku jednostkowym wyniosły odpowiednio około $3.45\cdot10^{-23}$ i $1.77\cdot10^{-35}$. Sprawdzono dodatniość pierwszych sześciu wyznaczników po dodaniu $C/6$ i równania Tody dla pięciu pierwszych poziomów przez osobne różniczkowanie kolumn. To kontrola numeryczna normalizacji. Ani obcięcie po dwunastu zerach, ani kwadratura nie są tu certyfikowane. Parametry tej próby nie wyznaczają progu asymptotycznego (6).

**Dodatkowa kontrola (8).** Ten sam skrypt sprawdza skalę na sztucznym modelu z jedną parą $w=2\pm0.6i$. W tym modelu $d_*=0.6$. Dowody (9) i izolacji działają dla skończonego alfabetu, więc przewidywana granica wynosi $2.4$. W bazie parzystych funkcji Hermite’a z §8.1 bierzemy wektor $v$ ich wartości w $2+0.6i$. Macierz to $2(\Re v(\Re v)^T-\Im v(\Im v)^T)$, więc jej ujemną wartość własną liczymy z macierzy rozmiaru dwa, bez obliczania wielkiego wyznacznika. Dla $t=(\log k)^2/k$ uzyskano

| $k$ | $\log(1+\epsilon_k)/\sqrt{kt}$ |
|---:|---:|
| 64 | 1,66418 |
| 256 | 1,86876 |
| 1 024 | 2,03316 |
| 4 096 | 2,09559 |
| 16 384 | 2,09815 |

Nawet w tym modelu ostatni wynik jest daleki od granicy. Skończone pomiary nie są podstawą do ekstrapolacji o rzeczywistych zerach.
