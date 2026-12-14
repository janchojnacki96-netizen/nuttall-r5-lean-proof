# Górna granica 2 dla jądra Sry i deformacji potęgowych

Etap 42 · 14 grudnia 2026 · Projekt dowodu do niezależnego audytu

## Twierdzenie i zakres

Niech
\[
 \Phi(u)=e^u\sum_{b\ge1} x_b(2x_b-3)e^{-x_b},\quad x_b=\pi b^2e^{4u},
 \qquad f_\alpha(t)=\Phi(t^\alpha),\qquad If(t)=\int_t^\infty f(x)\,dx .
\]
Przez \(m_\alpha(r)\) oznaczam najmniejszą liczbę całkowań dającą nieujemność wyznaczników \([I^m f_\alpha(x_i+y_j)]\) po pomnożeniu przez \(\sigma_p=(-1)^{p(p-1)/2}\), dla rozmiarów \(p\le r\) i rosnących nieujemnych węzłów obu rodzin. Dla każdego ustalonego \(0<\alpha<1\) oraz \(\varepsilon>0\) argument poniżej daje przy \(m=\lceil(2+\varepsilon)r\rceil\) i dostatecznie dużym r
\[
 D_p[I^m f_\alpha](t):=\sigma_p\det[(I^mf_\alpha)^{(i+j)}(t)]_{0\le i,j<p}>0
 \qquad (t\ge0,\ 1\le p\le r).
 \tag{1}
\]
W szczególności \(\limsup m_\alpha(r)/r\le2\). Dla \(\alpha=1/2\) po dołączeniu dolnej granicy z etapów 35–36 wynika
\[
 \boxed{\displaystyle\lim_{r\to\infty}\frac{m_{\rm Sra}(r)}r=2.}
\]
Nie używamy RH. Dolna granica jest osobnym argumentem. Nie wynika stąd nierówność \(m_{\rm Sra}(r)\le2r\) dla każdego r, znak poprawki do \(2r\) ani jej skala. Dowód wymaga jeszcze niezależnej kontroli. Nie był weryfikowany w Lean.

**Pomysł.** W zakresie przejściowym dzielimy dwustronną transformatę rzeczywistego jądra przez transformatę \(G(s)=\exp(-Ye^s)\). Logarytm ilorazu jest mały w skali r. Dolny koniec całkowania kodujemy przez potęgi odwrotności zmiennej zespolonej. Lax daje znaki wrońskianów funkcji wagowych. Dopiero potem całkujemy je z pochodnymi G. Do przeniesienia znaku z obciętej całki używamy osłony najmniejszej wartości osobliwej, jednostajnej względem wybranych obcięć.

**Korekta wcześniejszych not.** Jeżeli \(f_Y(h)=(Ye^h-3/2)e^{5h/4-Ye^h}\), to w zapisie z etapów 38–41 pełne jądro po usunięciu wspólnej stałej ma postać \(\sum_{b\ge1} b^{-1/2}f_Y(h+2\log b)\). W tych notach przy identyfikacji z właściwym jądrem pominięto \(b^{-1/2}\). Czynnik wynika z \(e^{(5/4)2\log b}=b^{5/2}\) wobec potrzebnego \(b^2\). Trzeba też wstawić go w sumach przesuniętych wag. Osłony sum po \(b\ge2\) przez sumy modułów pozostają ważne. Poniżej zaczynamy od oryginalnego szeregu.

## 1. Od znaku lokalnego do wszystkich węzłów

Funkcje o niezerowych kolejnych początkowych wrońskianach na przedziale tworzą układ Czebyszewa. Istotnie po podzieleniu przez pierwszą funkcję i zróżniczkowaniu pozostałych ilorazów wrońskian długości j jest starym długości j+1 podzielonym przez pierwszą funkcję do potęgi j+1. Twierdzenie Rolle’a i indukcja ograniczają liczbę różnych zer nietrywialnej kombinacji p funkcji przez p−1. Znak wyznacznika wartości wynika przez zlanie uporządkowanych węzłów i ciągłość. Stosujemy ten argument najpierw do kolejnych pochodnych w zmiennej y przy ustalonym x, następnie do przesunięć o ustalone kolejne \(y_j\) w zmiennej x. To daje z (1) żądane znaki. Wszystkie potrzebne pochodne istnieją także na brzegu po m całkowaniach, gdyż \(m>2r\).

Wystarczy rozpatrzyć dowolny ciąg \(r\to\infty\), dowolne \(t=t_r\ge0\) oraz \(p=p_r\le r\). Po przejściu do podciągu
\[
 Y/r\to\gamma\in[0,\infty],\qquad Y=y(t),\quad y(x)=\pi e^{4x^\alpha}.
\]
Rozpatrzymy trzy możliwości. Gdyby (1) zawodziło dla nieskończenie wielu r, taki podciąg z niedodatnim wyznacznikiem istniałby w jednym z tych przypadków.

## 2. Lemat o obciętej całce odwrotnej

Niech \(N\to\infty\), \(1\le k\le(1-\sigma)N/2\), gdzie \(0<\sigma<1/2\) jest stałe. Oznaczamy przez \([\cdot]_k\) blok wiodący rozmiaru k. Niech \(R_N(v)\) na każdym ustalonym zwartym prostokącie w \(\Re v>0\) ma dla dużych N holomorficzny logarytm rzeczywisty na osi, z normą supremum \(o(N)\). Wystarczy ta własność na jednym odpowiednio dużym prostokącie opisanym w dowodzie. Dla stałych \(d\) w ustalonym zwartym przedziale dodatniej półosi oraz dostatecznie dużych ustalonych T tworzymy macierz
\[
 H_{ij}=\frac{N!}{N^N}\int_{d-\mathrm i T}^{d+\mathrm i T}
 \frac{e^{Nv}R_N(v)}{v^{N+1}}\frac{(Nv)^{i+j}}{i!j!}\frac{dv}{2\pi\mathrm i},
 \qquad 0\le i,j< k .
 \tag{2}
\]
Wysokość T może się zmieniać w ustalonym zwartym zakresie powyżej progu. Piszemy
\[
 U_{la}=\mathrm i^a(-\mathrm i)^{l-a}\binom{N-a}{l-a}/\sqrt{\binom Nl}\quad(a\le l),\qquad U_{la}=0\quad(a>l).
\]
Wtedy dla dużych N
\[
 \det(UHU^{\mathsf T})>0,\qquad
 \|(UHU^{\mathsf T})^{-1}\|\le e^{o(N)} .
 \tag{3}
\]
Wniosek o normie rozumiemy jako górną osłonę z wykładnikiem podliniowym. Wszystkie osłony są jednostajne przy jednostajnym założeniu o logarytmie.

### 2.1. Rachunek na większym bloku

Niech \(J=J_N\) ma indeksy od 0 do N, przekątną \(N-2j\) i oba wpisy między j a j+1 równe \(-\mathrm i\sqrt{(j+1)(N-j)}\). Niech \(q=\lfloor(1/2-\sigma/4)N\rfloor\), \(B=[J]_q/N\). Mamy \(\|J\|\le2N\) i \(\Re B:=(B+B^*)/2\ge(\sigma/2)I\). Przez \(\mathcal T(R)\) oznaczamy lewą macierz \(UHU^{\mathsf T}\) jako funkcję liniową R. Wykażemy
\[
 \mathcal T(R_N)=[R_N(B)]_k+O(e^{-c_\sigma N}).
 \tag{4}
\]

Najpierw trzy rachunki pomocnicze.

1. Na całym pionie przy \(R=1\) z dodatkowym czynnikiem \(e^{N(x-1)v}\) dostajemy dla \(x>0\) macierz \([e^{(x-1)J}]_k\), a dla \(x\le0\) zero. Rzeczywiście odwrócenie potęgi \(v^{-a-1}\), \(a=N-i-j>0\), daje \((Nx)_+^a/a!\). Przed kongruencją są to współczynniki \((x+z+w)^N\). Podstawienie \(z\mapsto\mathrm iz/(1-\mathrm iz)\) z mnożeniem przez \((1-\mathrm iz)^N\) oraz analogiczna operacja dla w dają po normalizacji dwumianowej potęgę symetryczną macierzy
\[
 I+(x-1)D,\qquad D=\begin{pmatrix}1&-\mathrm i\\-\mathrm i&-1\end{pmatrix},\qquad D^2=0 .
\]
Pochodna reprezentacji daje J, co też dowodzi osłony normy. Dla \(0<x<1\), przy \(\nu=\sqrt{x/(2-x)}\), obustronne pomnożenie przez \(\operatorname{diag}(1,\nu)\) daje \(\nu\) razy macierz unitarną. Stąd
\[
 \|[e^{-uJ}]_k\|\le\nu^{N-2(k-1)}\le e^{-\sigma Nu},\qquad u=1-x\in(0,1).
 \tag{5}
\]

2. Na całym pionie dla \(R(v)=v^a\), \(0\le a\le \sigma N/4\), dostajemy \([(J/N)^a]_k=[B^a]_k\). Różniczkujemy pierwszy rachunek w \(x=1\), dzieląc przez \(N^a\). Całka pozostaje bezwzględnie zbieżna. Wyjście do indeksu q i powrót wymagają co najmniej \(2(q-k+1)>\sigma N/4\) kroków.

3. Na pionie \(\Re v=1\), bez R, norma gęstości po kongruencji dla \(|v|\ge1\) jest co najwyżej \(e^{C N}|v|^{-1-\sigma N}\). Wynika to z \(N^i/i!\le e^N\), \(\|U\|\le(N+1)2^N\) i \(2(k-1)\le(1-\sigma)N\). Na pasie łączącym d z 1 działa ta sama osłona z nową stałą C zależną od górnej granicy d.

Możemy więc przesunąć pion na 1 i skrócić go do \(|\Im v|\le T_0\) z błędem \(O(e^{-c N})\), wybierając \(T\ge T_0\) i \(T_0\) wystarczająco duże. Na poziomych łącznikach oraz odrzuconych częściach pionu wystarcza \(|R_N|\le e^{o(N)}\).

Stosujemy wzór Cauchy’ego dla \(R_N(v)\) po prostokącie z lewym bokiem \(\Re\zeta=a_0\in(0,\sigma/8)\) i pozostałymi bokami \(\Re\zeta=D_0\), \(\Im\zeta=\pm D_0\), gdzie \(D_0\gg T_0\). Obejmuje on widmo B. Wystarczy porównać dla każdego punktu brzegu całkę z \(1/(\zeta-v)\) z \([(\zeta I-B)^{-1}]_k\), z błędem wykładniczym.

**Lewy bok.** Przedłużamy pion do nieskończoności za cenę wykładniczą z rachunku 3. Z
\[
 (\zeta-v)^{-1}=-N\int_0^\infty e^{Nu(\zeta-v)}\,du
\]
i rachunku 1 otrzymujemy \(-N\int_0^1 e^{Nu\zeta}[e^{-uJ}]_k\,du\). Dla rezolwenty jest to \(-N\int_0^\infty e^{Nu\zeta}[e^{-NuB}]_k\,du\). Przy \(u\ge u_0>0\) obie części są wykładniczo małe z (5) i akretywności B. Przy \(0\le u\le u_0\) szeregi wykładnicze zgadzają się do stopnia \(\lfloor\sigma N/4\rfloor\). Dwa ogony ogranicza \(2\sum_{j>\sigma N/4}(2Nu_0)^j/j!\), co po pomnożeniu przez \(N e^{Nu_0a_0}\) nadal zanika wykładniczo przy dostatecznie małym \(u_0\).

**Pozostałe boki.** Na skróconym pionie rozwijamy \((\zeta-v)^{-1}\) w potęgach \(v/\zeta\) do stopnia \(\lfloor\sigma N/4\rfloor\). Moduł reszty jest co najwyżej \(2D_0^{-1}(2T_0/D_0)^{\lfloor\sigma N/4\rfloor+1}\). Wybieramy \(D_0\) tak duże, by pokonać \(e^{CN}\) z rachunku 3. Każdy zachowany jednomian przenosimy na cały pion, gdzie stosujemy rachunek 2. W ogonie wciąż mamy potęgę co najmniej \(1+3\sigma N/4\) w mianowniku. Wybór \(T_0\) od początku uwzględnia tę słabszą potęgę. Dla B kończymy szeregiem Neumanna, bo \(\|B\|\le2\). Całkowanie po brzegu z kosztem \(e^{o(N)}\) dowodzi (4).

### 2.2. Lax dla małego logarytmu

Podaję szczegóły adaptacji D4–D6 etapu 35, aby wskazać dokładnie potrzebną jednostajność. Niech \(A=\log R_N\). Wystarcza normowa osłona \(o(N)\) na ustalonym dysku w prawej półpłaszczyźnie. Zmieniamy bazę przez diagonalną E o \(E_0=1\), \(E_{j+1}/E_j=\sqrt{1+N\delta/(j+1)}\), przy ustalonym małym \(\delta>0\). Współczynniki \(X=E^{-1}BE\) przy \(x=j/N\), w kolejności środek, góra, dół, to
\[
 1-2x,\quad -\mathrm i\sqrt{(x+1/N+\delta)(1-x)},\quad
 -\mathrm i x\sqrt{(1-x+1/N)/(x+\delta)} .
 \tag{6}
\]
Mamy \(\log\operatorname{cond}(E)\le(N/2)\int_0^1\log(1+\delta/u)du\le C N\delta\log(e/\delta)\).

Ustalmy \(I_0=[0,(k-1)/N]\), \(H_0=\lfloor c_1\delta N\rfloor\), gdzie \(0<c_1\ll c_2\ll1\). Rozpatrujemy również lokalne macierze (6) o wierszach \(-H_0\le j\le H_0\) ze współrzędną \(x=x_0+s+j/N\), \(x_0\in I_0, |s|\le c_2\delta\). Są holomorficzne w s. Przy nieujemnej rzeczywistej współrzędnej zmiana względem symetrycznych urojonych wpisów jest \(O(\sqrt\delta)\), a przy ujemnej obie boczne przekątne są \(O(\sqrt\delta)\). Przesunięcie s kosztuje tyle samo przez osłonę pochodnej \(O(\delta^{-1/2})\). Stąd dla wszystkich tych macierzy i X część hermitowska jest co najmniej \(\sigma I/4\), a norma co najwyżej 4, po zmniejszeniu \(\delta\). Wybieramy stałe \(R_*>1\), \(0<\kappa<\kappa'<1\) tak, by \(\|I-X/R_*\|\le\kappa\) także lokalnie, rozwijając kwadrat normy. Wystarcza dysk \(|z-R_*|\le R_*\kappa'\) dla A.

Przechowujemy współczynniki \(a_{l,j}(x)\) długości \(0\le l\le H_0\) i przesunięcia \(|j|\le l\). W iloczynie
\[
 (a_{l,j}b_{n,h})(x)=a_{l,j}(x)b_{n,h}(x+j/N)
\]
dodajemy długości i przesunięcia oraz odrzucamy długości ponad \(H_0\). Jest to mnożenie łączne. Dla \(\rho>H_0/N\) norma
\[
 \|a\|_{\nu,\rho}=\sum_{l,j,d} e^{\nu l}
 \frac{\sup_{x_0\in I_0}|a_{l,j}^{(d)}(x_0)|}{d!}(\rho-l/N)^d
\]
jest submultiplikatywna. W rozwinięciu Taylora przesunięcie drugiego czynnika mieści się w utracie promienia \(l/N\). Derywacje \(\mathcal D\) i \(\partial\) to mnożenie przez długość i różniczkowanie po x. Pochodne normy po promieniach dają normy tych derywacji. Odjęcie iloczynu bez przesunięcia oraz scałkowanie pochodnej na odcinku przesunięcia dają
\[
 \|[a,b]\|\le N^{-1}(\|\mathcal Da\|\|\partial b\|+\|\partial a\|\|\mathcal Db\|).
\]
Niech Z ma długość 1 i współczynniki \(I-X/R_*\) z (6). Każdy współczynnik \(Z^l\) w \(x_0+s\) ma moduł najwyżej \(\kappa^l\), bo jest wpisem środkowego wiersza potęgi lokalnej macierzy. Dla \(\mathcal A=A(R_*(1-Z))\) przez Cauchy’ego dla A oraz s przy \(\rho_0=c_2\delta/2\), \(e^{\nu_0}\kappa<\kappa'\), \(\nu_0>0\), mamy
\[
 K:=1+\|\mathcal A\|+\|\mathcal D\mathcal A\|+\|\partial\mathcal A\|=o(N).
\]
Sumujemy tu szereg geometryczny z mnożnikiem \(O_\delta((l+1)^2)\).

Pisząc minus dla ściśle dolnych przesunięć i plus dla pozostałych, rozwiązujemy
\[
 \dot C=[C,C_-],\quad C(0)=\mathcal A,\qquad
 \dot L=LC_-,\quad \dot V=C_+V,\quad L(0)=V(0)=I.
\]
Wyraz długości zero w C jest stałym skalarem. Rekurencja po długościach daje rozwiązanie na \([0,1]\), także dla formalnych odwrotności. Przy \(E_1=\|C\|+\|\mathcal DC\|+\|\partial C\|\) dwie reguły Leibniza i osłona komutatora dają
\[
 D_t^+E_1\le 2E_1^2/N+(\nu'+2E_1/N)\partial_\nu E_1
                 +(\rho'+2E_1/N)\partial_\rho E_1 .
\]
Przy \(\nu'=\rho'=-4K/N\) mamy \(E_1\le K/(1-2Kt/N)\le2K\) przez ciągłość. Promienie pozostają większe od połowy początkowych. Czynniki L,V i ich odwrotności mają normę najwyżej \(e^{2K}\). Ponieważ \(LCL^{-1}=\mathcal A\), dostajemy \(LV=e^{t\mathcal A}\).

Ewaluujemy w wierszach \(x=i/N\), na bloku k. Każda droga schodząca poniżej 0 przechodzi przez zerowy dolny wpis (6) w 0. Droga długości do \(H_0\) z bloku k nie sięga q. W iloczynie LV indeks pośredni nie przekracza minimum indeksów końcowych, a w iloczynie trójkątnego czynnika z odwrotnością leży między nimi. Zatem wszystkie potrzebne krótkie drogi są zachowane. Pary o sumie długości ponad \(H_0\) mają łączną normę co najwyżej \(e^{4K-\nu_0 H_0/2}\), z osłony sum po wierszach i kolumnach. Z kolei \(e^{t\mathcal A}\) jest obcięciem szeregu skalarnego \(e^{t A(R_*(1-Z))}\), którego ogon po podstawieniu macierzy kosztuje \(e^{o(N)}O((\kappa/\kappa')^{H_0})\). Szereg Neumanna najpierw dla czynników, potem ich iloczynu z błędem, daje
\[
 \|[e^{t A(X)}]_k^{-1}\|\le e^{o(N)}\qquad(0\le t\le1).
\]
Wyznacznik jest rzeczywisty przez podobieństwo do sprzężenia za pomocą naprzemiennej przekątnej. Ma znak dodatni z ciągłości od t=0. Cofnięcie E kosztuje w normie odwrotności co najwyżej \(e^{CN\delta\log(e/\delta)}\). Ponieważ \(\delta\) może być dowolnie małe, przy kolejności najpierw \(N\to\infty\), potem \(\delta\downarrow0\), także w pierwotnej bazie mamy górną osłonę \(e^{o(N)}\). Teraz (4) zachowuje odwracalność i znak na odcinku do \(\mathcal T(R_N)\). To dowodzi (3).

## 3. Wspólne oszacowanie siodłowe

Dla punktu bazowego \(b_0>0\) piszemy
\[
 B_0=4b_0^\alpha,\qquad Y_0=\pi e^{B_0},\qquad k_0=4\alpha b_0^{\alpha-1},
\]
\[
 h=4x^\alpha-B_0,\qquad s=k_0(x-b_0)=g(h)=\alpha B_0((1+h/B_0)^{1/\alpha}-1).
\]
Dla \(h\ge-B_0\), po podzieleniu \(f_\alpha(x)\) przez \(2e^{B_0/4}Y_0^2\), dostajemy
\[
 F(s)=e^{9h/4-Y_0 e^h}\sum_{b\ge1} b^4
 (1-3/(2b^2Y_0 e^h)) e^{-(b^2-1)Y_0 e^h}.
 \tag{7}
\]
Uzupełniamy przez zero dla \(s<-\alpha B_0\). Nie potrzebujemy gładkości w punkcie uzupełnienia. Dla \(G(s)=e^{-Y_0 e^s}\) oraz F niech \(L_U(z)=\int_{\mathbb R}e^{zs}U(s)ds\), \(\Re z>0\). W przypadku F można też uciąć lewą stronę w \(h=-\Delta\), jeśli \(\Delta\le B_0\) i \(\Delta\to\infty\). Dla \(Y_0\to\infty\), na każdym ustalonym zwartym prostokącie w \(\Re w>0\), obie transformaty mają logarytmy rzeczywiste na osi i
\[
 \log L_U(Y_0 w)=Y_0(w\log w-w)+O(Y_0/B_0+\log Y_0).
 \tag{8}
\]

**Dowód.** Dla F faza to \(w g(h)-e^h\), amplituda to \(g'(h)e^{9h/4}\) razy suma (7). Na stałym prostokącie wewnątrz \(|\Im h|<\pi/2\) suma jest \(1+O(1/Y_0)\) przez bezwzględne sumowanie, a \(g(h)=h+O(1/B_0)\) także z ustalonymi pochodnymi na mniejszych prostokątach. Dla G wystarczy \(g(h)=h\) i amplituda 1. Siodło \(h_w=\log w+O(1/B_0)\) jest analityczne, przez kontrakcję \(h=\log w+(1/\alpha-1)\log(1+h/B_0)\). Przesuwamy odcinek \([-A,A]\) na wysokość siodła. Na osi ujemnej \(g(h)\le\alpha h\), bo \((1+h/B_0)^{1/\alpha}\le1+h/B_0\). Na osi dodatniej \(g(h)\le C_\alpha h(1+h)^{1/\alpha-1}\), a suma w (7) na obu częściach osi jest ograniczona z \(Y_0e^h\ge\pi\). Dla G lewy ogon sięga do nieskończoności i działa \(g(h)=h\). Ogony i oba pionowe łączniki są wykładniczo mniejsze od siodła przy dostatecznie dużym stałym A, bo na prawym łączniku \(\Re e^h\ge c e^A\), a na lewym dominuje \(-A\Re w\).

Na przesuniętym odcinku przy rzeczywistym przesunięciu u od siodła część rzeczywista różnicy faz wynosi \(-\Re w(e^u-1-u)+O_A(u^2/B_0)\), przez znikanie pierwszej pochodnej. Stosujemy rozwinięcie Taylora na \(|u|\le Y_0^{-2/5}\), z resztą w wykładniku \(O(Y_0 |u|^3)\). Poza tym oknem tłumienie wynosi co najmniej \(e^{-cY_0^{1/5}}\) względem siodła. Po wyłączeniu wykładnika w siodle i \(Y_0^{-1/2}\) pozostaje dla F \(\sqrt{2\pi}w^{7/4}+o(1)\), a dla G \(\sqrt{2\pi}w^{-1/2}+o(1)\). Oba prefaktory dopuszczają ograniczony logarytm. Wartość fazy w siodle daje (8).

## 4. Przypadek \(0<\gamma<\infty\). Przeniesienie krzywizny na wagi

Wybieramy \(b_0=t\), więc \(Y_0=Y\), i stosujemy F z (7) na całym przedłużeniu. Zakładamy \(cr\le Y\le Cr\) przy stałych \(0<c<C\). Współrzędna s jest afiniczna w x, a s=0 odpowiada x=t. Dodatnie skalowania zmiennej i funkcji zachowują znak (1). Z (8) dla
\[
 R(w)=\frac{L_F(rw)}{L_G(rw)}
 \quad\text{mamy}\quad
 \sup|\log R|=O(r/\log r)=o(r)
 \tag{9}
\]
na każdym ustalonym zwartym prostokącie w prawej półpłaszczyźnie. Stosujemy (8) w punkcie \(rw/Y\). W ten sposób korzystamy z całego szeregu i rzeczywistej zmiany argumentu.

### 4.1. Dokładna macierz i przybliżenie

Niech \(n=m-p\). Odwracamy wiersze po wyłączeniu czynników \((-1)^i\) i \((-1)^j\) z pochodnych. Odwrócenie ma znak \(\sigma_p\). Po dodatnim skalowaniu szukamy zwykłej dodatniości wyznacznika macierzy
\[
 A_{lj}=r^{l-j}\,I^{l+1-j}F(0)
 =\int_{1-\mathrm i\infty}^{1+\mathrm i\infty}
   L_F(rw) w^{j-l-1}\frac{dw}{2\pi\mathrm i},\qquad
 n\le l\le m-1,\quad 0\le j<p.
 \tag{10}
\]
Równość wynika z odwrotnej transformaty potęgi, która zwraca \((rs)_+^{l-j}/(l-j)!\). Mamy \(l-j\ge m-2p+1\ge\varepsilon r\). Całka jest bezwzględnie zbieżna i uzupełnienie na lewo od s=0 dokładnie znika z (10).

Na pionie \(\Re w=1\) mamy \(|L_F(rw)|\le L_F(r)\le e^{C_0r}\) z (8). Zatem dla dowolnego ustalonego \(A_0>0\) można obciąć pion do \(|\Im w|\le T\) z błędem normowym \(\le e^{-A_0r}\), wybierając dostatecznie dużą stałą T. Dla tej samej wysokości definiujemy rzeczywiste funkcje
\[
 B_l(s)=\int_{1-\mathrm iT}^{1+\mathrm iT}
    e^{rsw} R(w) w^{-l-1}\frac{dw}{2\pi\mathrm i}.
 \tag{11}
\]
Całka obcięta w (10) jest **dokładnie**
\[
 \int_{\mathbb R} B_l(s) P_j(y_s) G(s)\,ds,\qquad
 y_s=(Y/r)e^s,\qquad
 P_j(y_s)G(s)=(-r^{-1}\partial_s)^jG(s).
 \tag{12}
\]
Wynika to z zamiany całek i przeniesienia j pochodnych na wykładnik. Przy \(-\infty\) działa \(e^{rs}\), przy \(+\infty\) podwójny zanik wykładniczy. Mamy
\[
 P_0=1,\qquad P_{j+1}(y)=yP_j(y)-(y/r)P'_j(y).
\]
Są to wielomiany moniczne. Koszt zmiany między nimi a jednomianami w obu kierunkach wynosi co najwyżej \(e^{C_1r}\). W przód suma modułów współczynników rośnie na krok najwyżej \(1+j/r\le2\). Wstecz stosujemy \(yP_j=P_{j+1}+(j/r)P_j\) i tę samą granicę.

### 4.2. Znaki wag i osłona pochodnych

Ustalmy \(0<a<1<2<H\). Poniższe wnioski obowiązują dla każdego ustalonego T dostatecznie dużego w zależności od a,H i \(\varepsilon\). Dla każdego \(1\le k\le p\) kładziemy \(N=n+k-1\). Wówczas \(N\asymp r\) oraz \(N-2k=m-p-k-1\ge\varepsilon r-1\). Można wybrać wspólne \(\sigma>0\) jak w §2. W punkcie \(s\in[a,H]\) odwracamy kolejność k kolumn wrońskianu \(B_n,\ldots,B_N\). Mnożymy wiersz i przez \(s^i/i!\), kolumnę j przez \(\frac{(rs)^j}{j!}\), a całą macierz przez \(N!/(rs)^N\). Po podstawieniu \(v=rsw/N\) otrzymujemy dokładnie
\[
 \frac{N!}{(rs)^N}\frac{s^i}{i!}\frac{(rs)^j}{j!} B_{N-j}^{(i)}(s)
 =\frac{N!}{N^N}\int_{d-\mathrm idT}^{d+\mathrm idT}
 \frac{e^{Nv}R(v/d)}{v^{N+1}}\frac{(Nv)^{i+j}}{i!j!}\frac{dv}{2\pi\mathrm i},
 \qquad d=rs/N.
 \tag{13}
\]
Wielkość d leży w zwartym przedziale dodatniej półosi, a (9) obowiązuje jednostajnie po tym przeskalowaniu. Znak \((\det U)^2\) to \(\sigma_k\), więc odwrócenie kolumn i kongruencja kasują się w znaku. Z (3) wszystkie początkowe wrońskiany są dodatnie na \([a,H]\).

Potrzebujemy ilościowego wniosku tylko w punkcie 1. Dla \(k=p\) z (13) dostajemy
\[
 \left\|\left[\frac{B_l^{(i)}(1)}{i!}\right]_{0\le i<p,\ n\le l<m}^{-1}\right\|\le e^{C_2r}.
 \tag{14}
\]
Istotnie odwrotność macierzy sprzed kongruencji jest iloczynem \(U^{\mathsf T}\), odwrotności po kongruencji i U. Całkowity mnożnik kolumny w (13) przy s=1 jest \(N!r^{-N}r^j/j!\le(N/r)^N e^r\). Wraz z \(\|U\|\le(N+1)2^N\) daje to (14). Stała \(C_2\) jest niezależna od a,H,T. Próg r może od nich zależeć.

### 4.3. Najmniejsza wartość osobliwa po całkowaniu

Oznaczmy przez M macierz (12) po ograniczeniu s do \([a,H]\). Jej wyznacznik jest dodatni. Po rozwinięciu obu wyznaczników i użyciu symetrii całka po \(a<s_1<\ldots<s_p<H\) ma czynniki
\[
 \det[B_{n+j-1}(s_i)]_{1\le i,j\le p}\,,\qquad
 \prod_{i<j}(y_{s_j}-y_{s_i}),\qquad \prod_i G(s_i).
\]
Pierwszy jest dodatni z §1 i §4.2, drugi dzięki moniczności i rosnącej zmiennej. Wykażemy
\[
 s_{\min}(M)\ge e^{-C_3r}
 \tag{15}
\]
z \(C_3\) niezależną od a,H,T. Potrzebna jest osłona pojedynczej wartości osobliwej, gdyż sam iloczyn p takich wartości mógłby być zbyt mały.

Niech \(q(s)=\sum_{l=n}^{m-1}u_l B_l(s)\) dla rzeczywistego wektora jednostkowego u. Z (14) pewien współczynnik Taylora \(q^{(i)}(1)/i!\), \(0\le i<p\), ma moduł co najmniej \(e^{-C_4r}\). Wybieramy \(D=p+\lfloor\varepsilon r/2\rfloor\), zatem \(l-D\ge\varepsilon r/2\). Z (11), \(|w|\ge1\), (9) oraz \(r^D/D!\le e^r\) mamy
\[
 \sup_{1\le s\le2}|q^{(D)}(s)|/D!\le e^{C_5r}.
\]
Również tu można wybrać stałą niezależną od obcięć, gdyż T jest ustalone przed przejściem z r do nieskończoności.

Korzystamy z elementarnej interpolacji. Dla wielomianu stopnia \(<D\) na \([0,1]\) każdy współczynnik ma moduł najwyżej \(C_6^D\sup_E |P|\), o ile E ma miarę co najmniej 1/2. Wybieramy D punktów w E o odstępach \(\ge1/(4D)\), kolejno usuwając otoczenia tego promienia. Po uporządkowaniu mianowniki Lagrange’a są co najmniej \((4D)^{1-D} j!(D-1-j)!\), a liczniki mają sumę modułów współczynników \(\le2^{D-1}\). Sumowanie daje stwierdzenie.

Na \(s=1+\lambda x\), \(0\le x\le1\), \(0<\lambda<1\), wielomian Taylora q do stopnia D−1 ma pewien współczynnik co najmniej \(e^{-C_4r}\lambda^{p-1}\) w module. Reszta nie przekracza \(e^{C_5r}\lambda^D\). Wybieramy liczbę \(\lambda\) tak małą, by reszta była poniżej \(\tfrac14 C_6^{-D}e^{-C_4r}\lambda^{p-1}\), co umożliwia \(D-p\ge\varepsilon r/3\). Z interpolacji wynika, że na podzbiorze \([1,1+\lambda]\) miary co najmniej \(\lambda/2\) mamy \(|q|\ge e^{-C_7r}\) dla odpowiedniego \(C_7\).

Funkcja q ma najwyżej p−1 różnych zer w \([a,H]\). Bierzemy wielomian
\[
 P(y)=\pm\prod_{z}(y-y_z)/(1+y_z)
\]
po zerach wewnętrznych z, w których q zmienia znak. Wybieramy znak tak, aby \(q(s)P(y_s)\ge0\) w całym przedziale. Suma modułów współczynników P wynosi co najwyżej 1. Dla każdego \(v\ge0\) mamy
\[
 \int_1^{1+\lambda}\log^+\frac{1+v}{|y_s-v|}\,ds\le C_8 .
\]
Dla \(v\ge2Ce^2+2\) iloraz jest ograniczony. W pozostałym zakresie podstawiamy \(y_s\), którego pochodna jest ograniczona z dołu, i całkujemy osobliwość logarytmiczną na stałym przedziale. Nierówność Markowa dla sumy tych funkcji zostawia zbiór miary co najmniej \(\lambda/4\), gdzie jednocześnie \(|q|\ge e^{-C_7r}\) i \(|P(y_s)|\ge e^{-4C_8 r/\lambda}\). Tam \(G\ge e^{-Ce^2 r}\). W konsekwencji
\[
 u^{\mathsf T} M v_P=\int_a^H q(s)P(y_s)G(s)\,ds\ge e^{-C_9 r},
\]
gdzie \(v_P\) to wektor współczynników P w bazie \(P_j\). Z §4.1 jego norma jest najwyżej \(e^{C_1r}\). Dowodzi to (15), gdyż dla rzeczywistej macierzy wystarczy infimum po rzeczywistych wektorach jednostkowych.

### 4.4. Dobór obcięć bez błędnego koła

Najpierw ustalamy \(A_0>C_3+5\). Cel dla każdej z trzech reszt to \(e^{-A_0r}\) w normie, z zapasem na czynnik p.

* Dla \(s\ge H\) z (11) mamy \(|B_l(s)|\le e^{rs+o(r)}\). Ponadto \(|P_j(y_s)|\le 2^r\max(1,y_s)^r\). Czynnik \(G=e^{-Ye^s}\) ogranicza iloczyn przez \(\exp(r(C_{10}+2s-ce^s)+o(r))\). Wybieramy H duże.
* Dla \(s\le a\) przesuwamy pion w (11) do \(\Re w=L>1\). Na nowym pionie mamy osłonę \(e^{o(r)}e^{rLs}L^{-l-1}\), na obu poziomych łącznikach \(e^{o(r)}T^{-l-1}\exp(rL\max(s,0)+r\min(s,0))\). Tutaj \(G\le1\) oraz \(|P_j(y_s)|\le e^{C_{11}r}\) dla \(s\le1\). Wybieramy L tak duże, by \((1+\varepsilon)\log L>A_0+C_{11}+4\), następnie \(0<a<1/L\). Używamy \(l\ge n\ge(1+\varepsilon)r\). Całkowanie na ujemnej półosi jest dozwolone dzięki \(e^{rs}\) lub \(e^{rLs}\). Dla \(T\ge L\) obie osłony wystarczają.
* Na końcu zwiększamy T, by pokryć również §4.1 oraz wszystkie użycia (13) na \([a,H]\). Wszystkie prostokąty w (9) są teraz stałe. Dopiero teraz wybieramy dostatecznie duże r.

Wynika stąd \(\|A-M\|\le3e^{-A_0r}<s_{\min}(M)\). Cały odcinek macierzy rzeczywistych od M do A jest odwracalny. Zatem \(\det A>0\), co dowodzi (1) w pasie przejściowym.

## 5. Przypadek \(Y/r\to0\)

Niech \(N=m-1\). Wybieramy \(b_0>t\) z \(N=L Y_0\), gdzie \(u=b_0-t\), \(L=k_0u\), a pozostałe oznaczenia są z §3. Rozwiązanie istnieje i jest jedyne, ponieważ \((b_0-t)b_0^{\alpha-1}\) rośnie od zera do nieskończoności. Mamy
\[
 \alpha\Delta\le L\le\Delta,\qquad
 \Delta=4(b_0^\alpha-t^\alpha),\qquad Y/N=e^{-\Delta}/L.
\]
Nierówności wynikają z \(z^\alpha\ge z\) oraz stycznej w 1 dla \(z=t/b_0\). Stąd \(L\to\infty\), \(\Delta\to\infty\), \(Y_0\to\infty\), \(Y_0=o(N)\).

W zmiennej \(x'=(x-t)/u\) oznaczmy \(U_0(x')=f_\alpha(t+ux')\) dla \(x'\ge0\). Bierzemy
\[
 Z(v)=\int_0^\infty e^{Nv(x'-1)}U_0(x')\,dx',\qquad R_N(v)=Z(v)/Z(1).
\]
Mamy \(Nv(x'-1)=Y_0v g(h)\), zatem (8) z obcięciem w \(-\Delta\) daje \(\log R_N(v)=O(Y_0)=o(N)\) na potrzebnych prostokątach. Na pionie \(\Re v=1\) mamy globalnie \(|R_N|\le1\). W (2) przy \(d=1,k=p\) można więc odtworzyć pełny pion z błędem wykładniczym po kongruencji przez §2.1, rachunek 3. Z (3) znak zostaje dodatni. Z rachunku 1 przed kongruencją otrzymujemy na pełnym pionie dokładnie
\[
 \frac{N!}{i!j!\,Z(1)} I^{N+1-i-j}U_0(0).
\]
Ponieważ kongruencja wnosi \(\sigma_p\), otrzymujemy (1). Jest to wariant etapu 37 bez osobnej analizy przycięcia fizycznego.

## 6. Przypadek \(Y/r\to\infty\). Krótki dowód przez tożsamość Tody

Poniższy argument pozwala odtworzyć znaki na ogonie bez wcześniejszych oszacowań opartych na porządkowaniu operatorów. Dla dowolnego punktu \(b_0\ge t\) używamy F z §3 w otoczeniu zera. Wówczas \(Y_0\ge Y\). Funkcja \(h=g^{-1}(s)=B_0((1+s/(\alpha B_0))^\alpha-1)\) spełnia \(h=s+O(1/B_0)\) na stałym małym dysku, również z ustalonymi pochodnymi na mniejszym. W (7) suma jest \(1+O(1/Y_0)\) na tym dysku. Zatem
\[
 q_1(s)=\frac{-(\log F)''}{Y_0 e^s}-1
 \quad\text{ma normę supremum }O(1/B_0)
 \tag{16}
\]
na stałym mniejszym dysku, jednostajnie w \(b_0\ge t\).

Niech \(D_j=D_j[F]\), \(D_0=1\). Tożsamość Desnanota–Jacobiego dla macierzy pochodnych daje
\[
 D_{j+1}D_{j-1}=(D_j')^2-D_jD_j'' .
\]
Istotnie w pierwszej pochodnej przesuwa się wyłącznie ostatni wiersz, a w drugiej można przesunąć ostatnią kolumnę po pierwszym przesunięciu. Znaki \(\sigma_{j+1}\sigma_{j-1}=-\sigma_j^2\) odwracają kolejność składników. Przy \(a_j=-(\log D_j)''\) mamy \(D_{j+1}=a_jD_j^2/D_{j-1}\). Z formalnego iloczynu \(D_p=F^p\prod_{j<p}a_j^{p-j}\) wynika dla \(a_p=pY_0 e^s(1+q_p)\)
\[
 q_p=q_1-\frac{e^{-s}}{pY_0}\sum_{j=1}^{p-1}(p-j)(\log(1+q_j))''.
 \tag{17}
\]
Możemy zacząć od (17) jako definicji. Gdy wszystkie \(|q_j|<1/2\) na odpowiednich dyskach, wzór na \(D_p\) i identyfikacja \(a_p\) wynikają przez indukcję z tożsamości Tody. Pozwala to uniknąć założenia o niezerowości.

**Osłona rekurencji.** Wybieramy promień \(\rho>0\) tak mały, by (16) obowiązywało na \(|s|\le2\rho\). Niech \(\rho_j=\rho(1-\tfrac12\sqrt{j/r})\) dla \(1\le j\le r\) i
\[
 E_h=\sum_{d\ge0}\max_{1\le j\le h}\rho_j^d |[s^d]q_j| .
\]
Norma dla rodzin szeregów jest submultiplikatywna przez splot. Jeżeli \(E_h\le1/2\), odpowiednia norma rodziny \(\log(1+q_j)\) jest najwyżej \(2E_h\). Dla \(j<p\) mamy
\[
 \rho_p/\rho_j\le\exp(-(p-j)/(4\sqrt{pr})),\qquad
 \sum_{j<p}(p-j)(\rho_p/\rho_j)^d\le C pr/(d+1)^2 .
\]
Dla \(d=0\) używamy \(p^2\le pr\). Dla \(d\ge1\) sumujemy \(\sum_{l\ge1}l e^{-xl}=1/(4\sinh^2(x/2))\le x^{-2}\). Zatem po wzięciu współczynnika d w sumie z (17) mnożnik \((d+2)(d+1)\) od dwóch pochodnych jest skompensowany. Dokładniej przed mnożeniem przez \(e^{-s}\) otrzymujemy dla każdego \(p\le h+1\) osłonę współczynnika ważonego przez \(\rho_p^d\)
\[
 \frac{C r}{\rho^2 Y_0}
 \max_{j\le h}\rho_j^{d+2}\left|[s^{d+2}]\log(1+q_j)\right|.
\]
Po maksimum po p, sumowaniu i mnożeniu przez \(e^{-s}\) wynika
\[
 E_{h+1}\le C'/B_0+C''(r/Y_0) E_h .
\]
Przy \(Y/r\to\infty\) indukcja daje \(E_h\le2C'/B_0<1/2\) dla wszystkich \(h\le r\), także dla wszystkich punktów bazowych \(b_0\ge t\). Przy obliczaniu pochodnych w (17) mamy zapas promienia, bo dla j mniejszego od p zachodzi \(\rho_j>\rho_p\). Teraz \(a_j(0)>0\), więc surowe \(D_p[F](0)>0\) do rzędu r. Przechodzimy do pierwotnej zmiennej przez dodatnie skalowanie.

Na całym ogonie \([t,\infty)\) ścisłe znaki przechodzą przez każde całkowanie. W wyznaczniku dla If wiersze od drugiego to minus kolejne wiersze dla f. Pierwszy wiersz jest całką z wartości \((f(x),\ldots,f^{(p-1)}(x))\). Przeniesienie go na koniec kasuje znaki. Wyznacznik z ostatnim wierszem w \(x>t\) i poprzednimi wierszami pochodnych w t ma znak \(\sigma_p\) z §1, również dla zlanego węzła. Ścisłość w tym przypadku wynika z tej samej indukcji Rolle’a liczącej zera z krotnościami. Znak przy \(x\downarrow t\) ustala Taylor. Całkowanie daje (1) i kończy trzeci przypadek.

## 7. Wniosek i punkty audytu

Trzy przypadki wyczerpują każdy możliwy podciąg. Zatem dla każdego ustalonego \(\varepsilon>0\) i dostatecznie dużego r mamy \(m_\alpha(r)\le\lceil(2+\varepsilon)r\rceil\). Przejście z \(\varepsilon\) do zera daje górną granicę 2. Dolna granica dla Sry pochodzi z oddzielnego [projektu etapu 35](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/e38a247bb66b1da6cce35d969de06712a2608e21/papers/sra-linear-bound/Sra_theta_modul.md) i audytu etapu 36. Wniosku o dolnej granicy nie rozszerzam na wszystkie potęgi.

W niezależnym audycie priorytet mają trzy przejścia.

1. W (4) lewy bok wymaga pełnego pionu i obcięcia w \(u=1\). Pozostałe boki wymagają najpierw skończonego pionu. Zastosowanie pełnego szeregu geometrycznego na nieskończonym pionie nie byłoby uzasadnione.
2. W §2.2 trzeba zachować zapas indeksów do q oraz obowiązkowy zerowy krok z 0 do −1. Obcięcie do k przed wykonaniem potęg zmieniałoby wynik.
3. W (15) tylko próg r może zależeć od a,H,T. Osłona wyprowadzona na stałym podprzedziale i normalizacja produktów przez \(1+y_z\) dają stałą niezależną od trzech obcięć. Ta kolejność umożliwia przejście od (12) do (10).

**Kontrola algebraiczna.** Skrypt check42.py w arytmetyce dokładnej sprawdza 38 normalizacji dla jednomianów, 14 tożsamości z biegunem po lewej stronie pionu i 33 przypadki tożsamości Tody oraz sumowania w (17). W 11 próbach z kwadratem macierzy wykrywa zmianę po przedwczesnym obcięciu. Symbolicznie sprawdza też wagę \(b^{-1/2}\). Testy skończone nie zastępują kontroli oszacowań analitycznych.
