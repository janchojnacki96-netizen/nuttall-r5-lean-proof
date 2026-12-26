# Lambda XII b. Stała dodatnia waga z theta i nadmiar liczb pierwszych

26 grudnia 2026 · Λ.F9 i H6 · dowód do recenzji z jawnym wkładem zewnętrznym

[Suma o progu 1](LAMBDA_XII.md) · [Dzielenie transformaty theta](LAMBDA_XI.md) · [Rozdzielenie zależności](KONTROLA.md)

**Co tutaj robimy.** Dla dowolnej jednej hipotetycznej pary zer na prawo od prostej krytycznej konstruujemy dodatnią wagę na logarytmach liczb pierwszych. Waga ma stały kształt na wszystkich skalach. Przepuszcza dokładnie tę parę i usuwa inne zera z przesunięcia konturu. Nie trzeba wybierać zera skrajnego, rozdzielać remisów ani zwiększać czasu wraz z logarytmem skali. Dodatkowe uśrednienie na odcinku długości $\log q$ zapewnia wymaganą sumę przesunięć wagi.

**Zakres.** W §§1–4 wyprowadzamy przejście od theta do przedziałów dla ciała $\mathbb Q$. Warunek na przedziały i metoda losowego wyboru reprezentantów pochodzą z pracy [OpenAI, część o nadmiarze liczb pierwszych](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1533-L1706). W §5 korzystamy z dwóch zasadniczych zewnętrznych twierdzeń o tensorach. Nie przyjmujemy końcowego twierdzenia o położeniu zer ani zewnętrznego lematu o przejściu od zera do nadmiaru. Nie jest to dowód samą metodą Lambda. Własny argument analityczny i dopasowanie do zewnętrznych założeń nie zostały sformalizowane w Lean.

## 1. Dodatnia waga wybierająca jedną parę

Przypuśćmy, że $\rho=\beta+i\gamma$ jest zerem dzeta o krotności $d$ z $1/2<\beta<1$, $\gamma>0$. Wybranie takiego przedstawiciela w przypadku naruszenia RH wynika z symetrii oraz braku rzeczywistych zer w otwartym pasie. To ostatnie wynika z szeregu naprzemiennego dla funkcji eta.

Niech $w_0=-2i(\rho-1/2)$, $w(s)=-2i(s-1/2)$. Z [XI §§1–2](LAMBDA_XI.md) mamy znormalizowane dodatnie parzyste jądro $\theta$, funkcję $A(w(s))=\xi(s)/\xi(1/2)$ i funkcję $p=p_{w_0}$ z
$$
 \int_{\mathbb R}p(v)e^{izv}\,dv=\frac{A(z)}{(z-w_0)^d},
 \qquad |p(v)|\le C\theta(v).
$$
Druga nierówność wykorzystuje znikanie pierwszych $d$ odpowiednio modulowanych momentów i parzystość **całej** theta na obu ogonach. Ustalmy $0<\lambda<1/(2C)$ i rzeczywistą fazę $\varphi$. Połóżmy
$$
 f(v)=\theta(v)+\lambda\Re(e^{i\varphi}p(v)),\qquad
 Z=\int e^v f(v)\,dv,\qquad
 d\nu(y)=\frac{e^{y/2}f(y/2)}{2Z}\,dy .
 \tag{1}
$$
Ponieważ $\theta/2\le f\le 3\theta/2$, miara $\nu$ jest dodatnią miarą prawdopodobieństwa. Czynnik $e^v$ przenosi środek $s=1/2$ do normalizacji wag $\log p/p$ przy $s=1$.

Wybierzmy liczbę pierwszą $q$ i ustalmy $B=\log q$ oraz czas $t>0$, np. $t=1/50$. Używamy gaussjanu z [XII (1)](LAMBDA_XII.md). W zmiennej rzeczywistej tworzymy splot
$$
 W=\mathbf 1_{[0,B]}*K_t*\nu,\qquad
 \widehat W(s)=\int_{\mathbb R} W(y)e^{(s-1)y}\,dy.
$$
Wtedy $0\le W\le1$, $\int W=B$ i $\sum_{j\in\mathbb Z} W(y+jB)=1$ dla każdego $y$. Wynika to z podziału osi na odcinki długości $B$ po uśrednieniu miarą bez atomów. Zarówno gęstość $K_t*\nu$, jak i $W$ są ograniczone przez $C_1 e^{-c_1 y^2}$ dla pewnych dodatnich stałych. Wystarczy rozciąć splot przy $|v|=|y|/2$ w zmiennej miary $\nu$ i użyć ogonów z XI (3).

Bezpośrednio z (1) i z własności sprzężenia otrzymujemy
$$
\begin{aligned}
 \widehat W(s)
 &=\frac{q^{s-1}-1}{s-1}\,e^{t(s-1)^2}
     \frac{\xi(s)}{Z\xi(1/2)}\,R(s),\\
 R(s)&=1+\frac{\lambda}{2}\left(
   \frac{e^{i\varphi}}{(-2i)^d(s-\rho)^d}
  +\frac{e^{-i\varphi}}{(2i)^d(s-\bar\rho)^d}\right).
\end{aligned}
\tag{2}
$$
Wszystkie osobliwości w pierwszej linii są usuwalne. Istotna jest równość $e^{v}e^{2(s-1)v}=e^{iw(s)v}$. W szczególności $\widehat W(1)=B$, $\widehat W(\rho)\ne0$ i $\widehat W(\bar\rho)=\overline{\widehat W(\rho)}$. Rzeczywiście $\xi^{(d)}(\rho)\ne0$ i $|q^{\rho-1}|<1$. Wszystkie pozostałe zera $\xi$ pozostają zerami $\widehat W$. Zmiana $\varphi$ pozwala wybrać fazę $\widehat W(\rho)$, bo $Z$ jest zawsze rzeczywiste i dodatnie. Wystarczy ustalić ją tylko raz.

## 2. Rachunek arytmetyczny bez hipotezy o reszcie zer

Dla $x\to+\infty$ wykażemy
$$
\begin{aligned}
 \mathcal P(x)&=\sum_{p\ \mathrm{pierwsza}}\frac{p-1}{p^2}\log p\,W(\log p-x)\\
 &= B-2d\Re\left(\widehat W(\rho)e^{(\rho-1)x}\right)
      +O_W((1+x)^2 e^{-x/2}).
\end{aligned}
\tag{3}
$$
Wersja z samym $\log p/p$ ma identyczną prawą stronę. Słabsza waga $(p-1)\log p/p^2$ jest tą, której wymagają twierdzenia z §5.

**Wszystkie potęgi.** Przez inwersję Fouriera na prostej $\Re s=2$ i szereg Eulera mamy
$$
 \sum_{n\ge2}\frac{\Lambda_{\rm vM}(n)}n W(\log n-x)
 =\frac1{2\pi i}\int_{2-i\infty}^{2+i\infty}
       -\frac{\zeta'(s)}{\zeta(s)}\widehat W(s)e^{(s-1)x}\,ds .
$$
Szereg jest tam bezwzględnie zbieżny. Przesuwamy kontur na $\Re s=1/4$. Z (2) iloczyn pochodnej logarytmicznej z $\xi(s)$ upraszcza się do
$$
 -\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta'(s).
$$
Dlatego nawet na prostej zawierającej inne zera nie potrzeba dolnego oszacowania $|\zeta|$. W pasie przesunięcia, dla dużej części urojonej, $\zeta'$ rośnie co najwyżej wielomianowo. Można to otrzymać różniczkując $\zeta(s)=s/(s-1)-s\int_1^\infty\{y\}y^{-1-s}dy$ przy $\Re s>0$. Wraz z czynnikiem gaussowskim i wzorem Stirlinga zapewnia to zanik na poziomych odcinkach. Zostają tylko bieguny w $1,\rho,\bar\rho$ o residuach odpowiednio $B$, $-d\widehat W(\rho)e^{(\rho-1)x}$ oraz sprzężonym. Całka na nowej linii jest $O_W(e^{-3x/4})$.

**Usunięcie potęg i poprawka do wagi.** Na odcinku $j\le\log n<j+1$, $j\ge0$, jest co najwyżej $C(1+j)e^{j/2}$ potęg $n=p^k$ z $k\ge2$, nawet licząc wszystkie możliwe wykładniki i podstawy całkowite. Suma bez wagi $W$ z czynnikiem $\Lambda_{\rm vM}(n)/n$ jest zatem $O((1+j)^2e^{-j/2})$. Analogiczny koszt usunięcia $\log p/p^2$ dla pierwszych potęg to $O((1+j)e^{-j})$. Mnożymy przez $C e^{-c(j-x)^2}$ i sumujemy. To dowodzi (3). Żadna stała w błędzie nie zależy od $x$.

**Związek z progiem 1.** Dokładnie, przez nieujemność i parzystość $K_t$,
$$
 \sum_p\frac{\log p}{p}W(\log p-x)
 =\int_{\mathbb R}\int_0^B G_t(x+y+v)\,dv\,d\nu(y).
 \tag{4}
$$
Gdy człon oscylacyjny w (3) jest dodatni i ma przynajmniej połowę swojej amplitudy, suma przekracza $B$. Ponieważ $1-\beta<1/2$, takie przekroczenia mają większy rząd niż błąd. Nawet przy hipotetycznej kontroli $G_t\le1$ jedynie od pewnego miejsca wkład wyjątkowego lewego ogona do (4) byłby $O(e^{-c x^2})$. Istotnie $G_t$ jest ograniczona na każdej lewej półosi przez ciągłość i monotoniczność przy argumentach ujemnych. To daje drugi dowód implikacji 3 ⇒ 1 z XII.

Równanie (4) samo nie dostarcza górnego ograniczenia. Aby zastosować porównanie tensorowe, potrzebujemy jednej rodziny przedziałów działającej równocześnie dla wielu przesunięć.

## 3. Jednoczesny nadmiar na wielu przesunięciach

W dalszej części przyjmujemy całkowite parametry ze źródła [Primes/Scale.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean). Różnią się nieco od parametrów w wersji tekstowej. Nie mieszamy obu zestawów. Dla $\varepsilon=\beta-1/2>0$ wybieramy stałą całkowitą $J\ge100000$ tak duże, by $(2J+100)\varepsilon>60$. Dla każdego ustalonego pierwszego $q$, przy $j\to\infty$, bierzemy
$$
 b=q^j,\qquad m=b^J=q^{jJ},\qquad X=m^2 b^{100},\qquad D=b/m.
 \tag{5}
$$
Tutaj $D$ jest wymaganym przyrostem, osobnym od $D(n,r)$ i od funkcji z XI b (9).

Piszemy $x=\log X-r$, gdzie $r=\log s$, $|r|\le\log b$. Z pełnych składowych warunku
$$
 -\cos\big(\arg\widehat W(\rho)+\gamma(\log X-r)\big)\ge 1/2
$$
zawartych w tym przedziale tworzymy po eksponentacji zbiór $\mathcal H$. Długość logarytmiczna każdej wynosi $2\pi/(3\gamma)$, a liczba składowych to $\gamma\log b/\pi+O(1)$. Stąd dla pewnego stałego $c>0$ ich liczba należy do $[c\log m,c^{-1}\log m]$, a każda długość logarytmiczna jest co najmniej $c$. Parametr zależy od wybranej pary i od $J$, co jest dozwolone.

Dla każdego $s\in\mathcal H$ główny przyrost w (3) jest przynajmniej
$$
 d|\widehat W(\rho)|X^{-1/2+\varepsilon} b^{-1/2}.
$$
Po podzieleniu przez $D$ pozostaje stała razy $b^{(2J+100)\varepsilon-51.5}\to\infty$. Błąd w (3) podzielony przez $D$ jest $O((1+\log X)^2 b^{-50.5})$. Zatem jednostajnie na $\mathcal H$, dla dużych $j$,
$$
 \sum_p a_p W(\log(sp/X))\ge B+6D,\qquad
 a_p=\frac{p-1}{p^2}\log p .
 \tag{6}
$$
Faza, wybrana para, czas i funkcja $W$ są wspólne dla wszystkich tych skal.

## 4. Jedna rodzina przedziałów dla całego zbioru przesunięć

Podajemy argument przejścia od (6) do przedziałów. Wykorzystujemy pomysł losowania odcinków z [§3 pracy źródłowej](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2005-L2097). Dla zwykłych liczb pierwszych niezależność można tu uzasadnić wprost przez rozstaw modulo $\log q$.

**Obcięcie.** W gęstości $K_t*\nu$ zatrzymujemy $|y|\le(\log b)/3$ i normalizujemy do masy 1. Jej splot z $\mathbf 1_{[0,B]}$ oznaczamy $W_0$. Nadal zachodzi $\sum_k W_0(v+kB)=1$. Nośnik mieści się w $[-(\log b)/2,(\log b)/2]$ przy dużym $j$. Mamy wspólne ograniczenie stałych Lipschitza przez dwukrotność wspólnego ograniczenia gęstości. Dla pewnych $c_2,C_2>0$ zachodzi
$$
 |W_0(v)-W(v)|\le C_2 e^{-c_2(\log b)^2}e^{-c_2 v^2}.
$$
Istotnie w odrzuconym ogonie dzielimy wykładnik gaussowski na dwie połowy i używamy $|v-y|\le B$ w splocie. Zmiana czynnika normalizującego ma również rozmiar $O(e^{-c_2(\log b)^2})$. Grupując liczby całkowite według części całkowitej logarytmu jak w §2, w (6) tracimy co najwyżej $C(1+\log X)^2 e^{-c_2(\log b)^2}=o(D)$, bo $J$ jest już ustalone.

**Losowanie.** Dzielimy okrąg długości $B$ na $N=\lceil Bm^8\rceil$ równych odcinków długości $\eta=B/N$. Przesuwamy każdy punkt podziału niezależnie i jednostajnie o liczbę z $[-\eta/10,\eta/10]$. Na prostej powtarzamy punkty okresowo. Z każdej klasy powstałych odcinków wybieramy dokładnie jeden odcinek na prostej. Jeżeli jeden z jego możliwych środków to $z$, prawdopodobieństwo tego wyboru pod warunkiem ustalenia końców wynosi $W_0(z)$. Prawdopodobieństwa sumują się do 1. Dla każdej klasy używamy osobnej niezależnej zmiennej losowej, niezależnej też od przesunięć punktów podziału.

Po eksponentacji suma wybranych domkniętych odcinków tworzy $L$. Przed eksponentacją skracamy każdy odcinek z obu stron o $\tau=m^{-12}$, uzyskując w ten sposób rdzeń $L^\circ$. Pomocniczy rdzeń z dwukrotnym skróceniem oznaczamy $L^{(2)}$. Poniższe warunki zachodzą dla każdego wyboru odcinków z dodatnim prawdopodobieństwem warunkowym.

* $L\subset[1/b,b]$, gdyż wybrane środki należą do nośnika $W_0$, a długości odcinków nie przekraczają $1.2\eta$. Liczba odcinków jest mniejsza niż $m^{100}$ dla dużych $m$.
* Przedziały mają rozłączne wnętrza. Każdy punkt dodatniej półosi można przez pomnożenie przez potęgę $q$ przenieść do $L$. Długość logarytmiczna $L$ to $B$.
* Rdzeń $L^\circ$ ma długość logarytmiczną $B-2N\tau\ge B-m^{-3}$. Każdy jego punkt ma odległość od zewnętrza wnętrza $L$ co najmniej $\tau/b>m^{-100}$, przez dolne ograniczenie pochodnej eksponenty na odcinkach.

**Oczekiwanie.** Przy ustalonym $s\in\mathcal H$ liczymy
$$
 Y_s=\sum_p a_p\,\mathbf 1_{L^{(2)}}(sp/X).
$$
Dla $v=\log(sp/X)$ prawdopodobieństwo, że odległość od jakiegoś przesuniętego końca jest mniejsza niż $2\tau$, wynosi $O(\tau/\eta)$ przez ograniczoną gęstość przesunięć i stałą liczbę możliwych końców w pobliżu. Poza tym zdarzeniem prawdopodobieństwo warunkowe wyboru odcinka zawierającego $v$ różni się od $W_0(v)$ o $O(\eta)$. Wystarczy rozważać $X/b^2\le p\le Xb^2$. Dla tych liczb $\sum a_p\le C(1+\log X)^2$ przez porównanie z sumą po wszystkich liczbach całkowitych. Błąd $O((\eta+\tau/\eta)(1+\log X)^2)$ jest $o(D)$. Z (6) dostajemy $\mathbb EY_s\ge B+4D$.

**Niezależność przy ustalonym przesunięciu.** Różne pierwsze $p>p'$ w rozpatrywanym zakresie są większe niż $q$. Ich odległość na okręgu w logarytmach to $|\log p-\log(q^k p')|$ dla pewnego całkowitego $k\ge0$. Przy odległości mniejszej od $\log 2$ obie liczby są różnymi liczbami całkowitymi nie większymi niż $2Xb^2$. Odległość jest więc co najmniej $1/(2Xb^2)$, co zachodzi też dla większych odległości. Przez (5) jest to więcej niż $10\eta$ dla dużych $j$. Wskaźnik dla danego punktu zależy tylko od przesunięć końców i losowań odcinków w promieniu $3\eta$ od jego klasy na okręgu. Odpowiednie zbiory niezależnych zmiennych są rozłączne. Nie potrzebujemy niezależności pomiędzy różnymi $s$.

**Jednoczesny wybór.** Mamy $\sum a_p^2\le(\max a_p)\sum a_p\le C b^2(1+\log X)^3/X$ w tym zakresie. Dla niezależnych zmiennych o wartościach w $[0,a_p]$ nierówność Hoeffdinga daje
$$
 \Pr(Y_s<B+2D)
 \le\exp\left(-\frac{8D^2}{\sum a_p^2}\right)
 \le\exp\left(-\frac{c_3 b^{100}}{(1+\log X)^3}\right).
$$
Dla przypomnienia, druga pochodna logarytmu funkcji tworzącej momenty takiej zmiennej to wariancja w zmienionej mierze, co najwyżej $a_p^2/4$. Dwukrotne całkowanie dla zmiennej wycentrowanej, mnożenie dla niezależnych składników oraz minimalizacja wykładniczej nierówności Markowa dają pierwsze oszacowanie.

Bierzemy siatkę w każdej składowej $\log\mathcal H$ wraz z końcami, o kroku najwyżej $m^{-13}$ i łącznie $O((1+\log m)m^{13})$ punktach. Suma prawdopodobieństw niepowodzenia dąży do zera, gdyż $J$ jest stałe. Ustalamy realizację dobrą dla całej siatki. Każdy punkt policzony w $L^{(2)}$ przy sąsiednim węźle pozostaje w $L^\circ$ przy zmianie $\log s$ o co najwyżej $m^{-13}<\tau$. Wagi są dodatnie. Ostatecznie
$$
 \boxed{\displaystyle
 \forall s\in\mathcal H\qquad
 \sum_{p:\ sp/X\in L^\circ}\frac{p-1}{p^2}\log p
 \ge \log q+\frac b m.}
 \tag{7}
$$
Zbiory $L,L^\circ,\mathcal H$ mogą zależeć od skali. Dwa pierwsze są wspólne dla wszystkich $s$ w trzecim. Taka sama nierówność tylko dla jednego przesunięcia nie wystarczyłaby.

## 5. Dokładna zależność od dwóch twierdzeń zewnętrznych

W tej części pracujemy w wersji [openai/math, rewizja 25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis). [Opis w artykule](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2977-L3022) wyjaśnia rolę obu oszacowań. Do wnioskowania bierzemy poniższe sformułowania z kodu. Ich dowodów tensorowych tutaj nie odtwarzamy.

**Wspólny wniosek użyty w projekcie.** Przy $K=\mathbb Q$, ustalonym pierwszym $q\ge10^6$ i ustalonych parametrach skali nie mogą istnieć dowolnie duże regularne skale spełniające (7). Aby sprawdzić ten wniosek bez przyjmowania RH, rozpisujemy przesłanki i kolejność wyboru obiektów.

| Definicja zewnętrzna | Sprawdzenie w tym dowodzie |
|---|---|
| [Liczba pierwsza do zapisu cyfr](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Defs.lean) | Dla pierścienia liczb całkowitych $\mathbb Z$ bierzemy ideał $(q)$, generatory $q^i$, zwykłe redukcje i reprezentantów od 0 do $q^i-1$. Wystarczy stała 1 w oszacowaniach szerokości. |
| [Waga miejsca](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Frob.lean) i [waga lokalna](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Dirichlet.lean) | Jedno miejsce nad $p$ o wadze 1, grupa trywialna, działanie Frobeniusa jest identycznością. Otrzymujemy dokładnie $a_p$ z (6). |
| [Jakościowe założenie o pierwszych](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Chebotarev.lean) | Zwykłe twierdzenie o liczbach pierwszych przez sumowanie częściowe daje dla każdego ustalonego $0<c<d$ granicę $\sum_{cY\le p\le dY} a_p\to\log(d/c)$. Dla skończonej sumy przedziałów końce wspólne mają koszt zanikający. Istnienie pomocniczej liczby pierwszej między $e^{v^2}$ i $e^{2v^2}$ dla dużych $v$ daje już postulat Bertranda. |
| [Przedziały](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Band.lean) i [regularność](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean) | W (5) $m=b^J=q^{jJ}$. Oszacowania dla $\mathcal H$ są w §3, a liczba przedziałów, bufor, pokrycie i długość rdzenia w §4. Zwiększamy $j$ przy stałych $q,J,c$. |
| [Nadmiar](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Excess.lean) | Stopień rozszerzenia to 1. Warunek na wszystkie $s$ w zbiorze $\mathcal H$ to dokładnie (7). |

**Porównanie.** Korzystamy z dwóch zewnętrznych twierdzeń o tej samej wielkości liczbowej, nazwanej w kodzie gain. Jest to różnica dwóch ocen tensora po odjęciu kosztu wymaganych kopii, podzielona przez liczbę wyjść. Precyzyjne definicje konfiguracji i tej wielkości są w [Comparison/Gain.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean).

1. [ArithmeticBound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Statement.lean), [dowód](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Theorem.lean). Przy sprawdzonych wyżej założeniach istnieje para funkcjonałów $H_1,H_2$, dla której przy ustalonych parametrach skali i każdym ustalonym parametrze dopuszczalności $C$ istnieje stała $B_0$. Na wszystkich dostatecznie dużych skalach z (7) każda dopuszczalna konfiguracja ma wynik co najwyżej $B_0$.
2. [GainLowerBound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean), [dowód](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/UnboundedGain.lean). Dla ustalonego $q\ge10^6$, tych samych parametrów skali i tej samej pary funkcjonałów istnieje jeden parametr $C$, dla którego przy każdym ustalonym $R_0$ na wszystkich dostatecznie dużych regularnych skalach istnieje dopuszczalna konfiguracja z wynikiem co najmniej $R_0$. Ta konstrukcja nie wymaga nadmiaru liczb pierwszych.

Najpierw wybieramy funkcjonały z 1, potem $C$ z 2, następnie $B_0$ z 1 dla tego $C$ i wreszcie $R_0=B_0+1$ w 2. Bierzemy skalę z (7) większą od obu progów. Dla tej samej konfiguracji musiałoby zachodzić $B_0+1\le B_0$. To dowodzi wspólnego wniosku i wyklucza założoną w §1 parę.

**Co zostało zastąpione.** Schemat porównania pochodzi z [Comparison/CriticalLine.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/CriticalLine.lean). W miejsce zewnętrznego przejścia od zera do nadmiaru wstawiliśmy §§1–4 dla zwykłej dzeta. W szczególności nie wywołujemy twierdzenia o położeniu zer z końcowego pliku Main ani ogólnego PrimeTarget. Argument nie rozszerza się tu automatycznie na funkcje dzeta dowolnych ciał liczbowych.

## 6. Powrót do Lambdy, Tody i DNR

Z §§1–5, z użyciem dwóch wskazanych twierdzeń, wszystkie punkty $w$ w XI są rzeczywiste. Dostajemy następujące wnioski.

* [XII](LAMBDA_XII.md) daje $G_{1/50}(x)<1$ na całej osi. [XI b (9)](LAMBDA_XIb.md) daje $D(c)=0$ dla każdego $c\ge0$, włącznie z $c=0$. Również $\lim_{v\downarrow0}v I(1/v)=0$ przez [VIII (2)](LAMBDA_VIII.md).
* Dokładna forma $B(g)=\sum_{\Re w>0}g(w)^2$ jest dodatnio określona na każdym skończonym bloku, bo niezerowy wielomian nie może zniknąć w nieskończenie wielu różnych punktach $-w^2$. Jej strata jest zerowa. Dla obcięcia X (5), na drodze z XI §1, oszacowanie X (6) daje $\widetilde\epsilon\le e^{-c' k}$. Dla regularizacji o współczynniku większym od tego błędu wszystkie wymagane wyznaczniki Tody są dodatnie.
* Ścisły znak DNR wynika już bez przybliżeń i niezależnie od szacunków Hermite’a. Z [VI §1](LAMBDA_VI.md) mamy $F(s)=\prod_j(1+a_j s)$ z $a_j=1/w_j^2>0$, z krotnościami dla $\Re w_j>0$, i $\sum a_j<\infty$. W skończonym iloczynie macierz Toeplitza współczynników jest iloczynem macierzy z jedynkami na przekątnej i $a_j$ nad przekątną. Ich minory są nieujemne. W rozwinięciu Cauchy’ego–Bineta dla $D(n,r)/\beta_0^r$ przesuwamy cały zbiór $r$ indeksów o 1 w każdym z pierwszych $n$ czynników, potem pozostawiamy indeksy bez zmian. Gałąź ta daje $\prod_{j=1}^n a_j^r>0$ niezależnie od liczby dalszych czynników. Przejście do granicy zachowuje tę dolną granicę. Dla $n=0$ używamy iloczynu pustego.

W konsekwencji, przy podanej zależności zewnętrznej,
$$
 \boxed{D(n,r)>0\qquad (n\in\mathbb Z_{\ge0},\quad r\in\mathbb Z_{\ge1}).}
$$
Nie korzystamy z RH jako przesłanki tego rozumowania. Używamy jednak istotnej części zewnętrznego dowodu. Gdy wyłączamy obydwa twierdzenia tensorowe, uzyskujemy implikację od hipotetycznej pary do (7) i skończony zakres z XII, a brakuje samodzielnego wykluczenia (7). Nie powiększamy na tej podstawie liczby pełnych kolumn przypisanych wyłącznie metodzie z VII c.

## 7. Jawna dodatnia dolna granica

Zachowujemy dokładnie te same zależności zewnętrzne co w §§5–6. Niech $\gamma_1\le\gamma_2\le\ldots$ będą dodatnimi rzędnymi zer, z krotnościami. Mamy $\gamma_j\le 15j$ dla wszystkich $j$. Dla $j=1,\ldots,9$ wynika to z $400\gamma_j^2\le q_j+1$ z [G6 §2](LAMBDA_G6.md), sprawdzonego w [skrypcie](check_lambda_XII.py). Dla $j\ge10$ w [VII §3](LAMBDA_VII.md) bierzemy $T=15j$. Mamy
$$
 \frac{T}{2\pi}\log\frac{T}{2\pi e}>3j,\qquad
 0.1038\log T+0.2573\log\log T+9.4925
 <0.37(6+j/10)+9.5<2j.
$$
Wystarczy $2\pi<7$, $2\pi e<21$, $\log(150/21)>3/2$ i $\log(15j)\le\log 150+\log(j/10)<6+j/10$. Stąd $N(T)>j$. W normalizacji $\beta_0=\xi(1/2)/8$ z VI mamy zatem dla całych $n\ge0,r\ge1$
$$
 \boxed{\displaystyle
 D(n,r)\ \ge\ \left(\beta_0\prod_{j=1}^n\frac1{4\gamma_j^2}\right)^r
 \ \ge\ \left(\frac{\beta_0}{900^n(n!)^2}\right)^r>0.}
$$
Granica dolna zależy od obu indeksów i może być bardzo mała. Nie daje wspólnego dodatniego minimum na całej siatce. Jej ostatni krok korzysta ze zliczania zer. Pierwsza nierówność wymaga wcześniejszego wykluczenia wszystkich par nierzeczywistych.
