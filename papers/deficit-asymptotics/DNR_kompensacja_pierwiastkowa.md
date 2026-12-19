# Wyznaczniki Nuttalla D(n,r): kompensacja pierwiastkowa pełnej wagi theta

Nota Jana Chojnackiego, projekt Zrozumienie, 19 XII 2026.

**Status: dowód implikacji warunkowej do niezależnego audytu, nie twierdzenie już zweryfikowane w Lean.** Część algebraiczna jest samodzielna (z użyciem klasycznego wzoru Frobeniusa, reguły Littlewooda–Richardsona i twierdzenia Féraya–Śniadego). Część analityczna przejmuje i konkretyzuje jednostajne oszacowania konturowe części I–IV. W szczególności trzeba audytować wejścia A1–A3 w §2, w tym ważność oszacowań na wspólnym konturze poprawki dla malejącej amplitudy i rosnącej liczby współczynników. Nie zakładamy RH ani zweryfikowanej wysokości zer dzety. Nie twierdzimy jeszcze, że udowodniono pas rzędu n/log²n.

## 1. Wynik i wyjaśnienie

Niech
$$
\Phi(t)=\sum_{k\ge1}e^t X_k(t)(2X_k(t)-3)e^{-X_k(t)},\qquad X_k(t)=\pi k^2e^{4t},
$$
$\Psi_0=\Phi$, $\Psi_{m+1}(t)=\int_t^\infty\Psi_m(u)\,du$ i
$$
b_j=\begin{cases}\Psi_{j+1}(0)&j\ge0,\\
(-1)^{-j-1}\Phi^{(-j-1)}(0)&j<0.\end{cases}
$$
Parzystość theta daje $b_{2j}=\beta_j$ dla wszystkich całkowitych $j$, przy $\beta_j=0$ dla $j<0$. Badamy
$$
D(n,r)=\det[\beta_{n+j-i}]_{i,j=0}^{r-1}.
$$
Oznaczmy podpisany wrońskian
$$
P_{p,m}(t)=(-1)^{p(p-1)/2}\det[\Psi_m^{(i+j)}(t)]_{i,j=0}^{p-1}.
$$
Symbol $T_H(q)=q\lambda_H(q)$ oznacza gładki próg z części III–IV, określony przez zerowanie logarytmu amplitudy drugiego składnika w $t=0$.

**Twierdzenie (warunkowe).** Przy wejściach A1–A3 poniżej istnieją $c>0,n_0$, takie że dla całkowitych $n\ge n_0,r\ge1$,
$$
\boxed{\quad r\le T_H(n+1/2)+c\sqrt n\quad\Longrightarrow\quad D(n,r)>0.\quad}
$$
Nie wyznaczamy liczbowo $c$ ani $n_0$.

**Mechanizm w prostych słowach.** D(n,r) korzysta tylko z parzystych indeksów. Z większej macierzy pomocniczej usuwamy kilka nieparzystych kolumn; nie usuwamy żadnej kolumny potrzebnej do wyniku. Minory dalekie od progu są dodatnie na mocy poprzedniego deficytu. Minory bliskie progu stają się blokami z lukami, o większym poziomie całkowania referencyjnego. Ich znak można sprowadzić do małej macierzy współczynników monicznych wielomianów. Zamiast oddzielnie kompensować pierwszy składnik theta i później dodawać cały ogon, włączamy pełną wagę już w bezpiecznym bloku referencyjnym. Następnie dokładny rzut algebraiczny usuwa zależność wierszy do coraz wyższego rzędu. Pozostały wspólny blok ma strukturę schodkowej funkcji Schura; to daje oszacowanie dla g luk skali g²/q, a nie wcześniejszy koszt g⁴/q. Dla g=mała stała razy √q znak pozostaje dodatni.

## 2. Jawne wejścia analityczne i ich zakres

**A1 (próg i ścisły znak).** T_H jest gładka dla dużych rzeczywistych q, $T_H(q)/q\to1$, $T_H'(q)=1+\epsilon_0+O(\epsilon_0^2)$, $\epsilon_0\sim1/\log q$. Dla każdego dostatecznie dużego półcałkowitego q (tj. 2q całkowite) oraz $1\le p\le T_H(q)-1$ zachodzi $P_{p,2q}(0)>0$. Wystarczy wersja w zerze. Źródła: [Reszta.tex](Reszta.tex) §§2–4, zwłaszcza (6), (9); [Prog.tex](Prog.tex) §2 (poziomy nieparzyste).

**A2 (macierz pierwszego składnika).** Przy t=0, $q$ półcałkowitym i całkowitym p, rozważamy okno
$$
\eta\sqrt q\le T_H(q)-p\le L\sqrt q
$$
dla ustalonych $0<\eta<L$ i ograniczonego z góry L, np. L=4. Potrzebne są jednostajne oszacowania z [Tempo.tex](Tempo.tex) §3: po normalizacji $\mathcal U_1=EN$ poza soczewką; $E=I+\mathcal C(E_-\Delta)$, $\|E_--I\|_2+\|\Delta\|_2+\|\Delta\|_\infty=O_{\log}(q^{-1})$, gdzie $O_{\log}$ dopuszcza ustaloną potęgę log q. Kontur składa się z części w stałym zwartym zbiorze i pionowych ogonów. Na ogonach od ustalonej dużej wysokości skok ma majorantę $C(\log q)^C(1+|w|)^C e^{-c q\epsilon |w|}$ (po ewentualnym zwiększeniu wysokości i zmianie c). Macierz N jest analityczna przy nieskończoności, ma jednostajnie ograniczone współczynniki Laurenta przez $C^j$ i $[w^{-1}]N_{21}$ oddzielony od zera. Jej kolumna pierwsza jest $O_{\log}(1)$ na konturze poprawki. Ostatni warunek przy nieskończoności wynika z $N=D(\infty)^{\sigma_3}N_0D(w)^{-\sigma_3}$ i $[w^{-1}](N_0)_{21}=b/2$, gdzie b (wysokość końców łuku) dąży do 2, a D i odwrotność są ograniczone. Potrzebne stałe współczynnikowe C można wybrać niezależnie od eta; próg q może od eta zależeć.

**A3 (wspólny kontur pełnej poprawki).** Na drodze $\Gamma$ z [Tempo.tex](Tempo.tex) §6 i [Reszta.tex](Reszta.tex) §3 obowiązują w tym samym oknie oszacowania dla $fJ e^{q\varphi}$: na części zwartej jego moduł jest najwyżej $(\log q)^C\exp(-c_\eta\sqrt q/\log q)$; na pionowych ogonach od ustalonej dużej wysokości jest najwyżej $(\log q)^C(1+|w|)^C\exp(-c q\epsilon |w|)$. Cauchy'ego operator brzegowy na Gamma ma normę $O_{\log}(1)$, a deformacja oryginalnej prostej Mellina na Gamma zachowuje momenty i problem macierzowy. Wystarczy standardowa klasa rozwiązań małej normy z $R_--I\in L^2$ i reprezentacją Cauchy'ego. Nie przeprowadzamy tu niezależnego dowodu geometrii wszystkich połączeń konturu.

**Uzasadnienie związku A2–A3 z wcześniejszymi źródłami, do audytu.** W oknie o szerokości O(√q) zmiana lambda=p/q jest O(q^{-1/2})=o(epsilon^k) dla każdego ustalonego k. Dlatego pozostajemy w pasie (7) części III,
$$
-\tfrac23 B^2\epsilon^3-O(\epsilon^4)\le a\le2\epsilon^3,\qquad H\le1,
$$
z B=2 log 2, $\epsilon=\epsilon_0$. Na krzywej progu H=0, zaś $\partial_pH=(2B+o(1))\epsilon$ według (4) w części III. Zatem $H\le-c_\eta\sqrt q\,\epsilon$. Definicja H z (19) części II daje $q\Re S_*=H+O(\log q)$. W dwóch oknach siodłowych oszacowanie (13) i profil (12) w §6 części II, z ich rozszerzeniem z §3 części III, dają maksimum nie większe od $q\Re S_*$; na pozostałych zwartych fragmentach obowiązuje strata rzędu $q\epsilon^4$, a na dalekich ogonach liniowy zanik z (5) i §6. W ten sposób A3 ma konkretne źródło; samo oszacowanie ilorazu wyznaczników z (8) części III nie wystarcza do A3. W szczególności audyt musi sprawdzić, że oszacowania nie tracą jednostajności przy bardzo małej amplitudzie i że dotyczą literalnego konturu, nie tylko lokalnego siodła. Dla A2 ważne są osłony skoków, a nie wyłącznie punktowe (6).

W dalszym dowodzie nie potrzebujemy więcej własności analitycznych niż A1–A3, jawnej fazy z §2 części II i jej regularności przy nieskończoności. Jeżeli niezależny audyt źródeł nie potwierdzi któregoś wejścia, twierdzenie pozostaje implikacją pod tym wejściem.

## 3. Włączenie pełnej wagi i współczynniki do O(√q)

Z [Dowod_deficytu.tex](Dowod_deficytu.tex) §4, po skalowaniu $z=dw$, $d=4q\epsilon$, mamy dokładnie $\Psi_{2q}^{(j)}(0)=K_q(-d)^j\mu_j$, gdzie $K_q>0$ i $\mu_j$ są momentami pełnej wagi $F_1(1+J)$:
$$
F_1=f e^{-qV},\quad V=2\log w-w-\epsilon w(\log w-C),\quad
J=\sum_{k\ge2}k^{-1/2}e^{-2q\epsilon w\log k}.
$$
Niech $\mathcal L$ oznacza ten pełny funkcjonał. W bezpiecznym oknie A2 istnienie wielomianów monicznych stopni p i p−1 wynika z A1; znak ich bloku referencyjnego także pochodzi z A1. Dla odróżnienia od wrońskianów $P_{p,m}$, piszemy $p_j(w)$ dla monicznych wielomianów ortogonalnych. Ich normy są algebraiczne, bez sprzężenia.

Porównujemy problemy macierzowe pierwszej i pełnej wagi na tej samej Gamma. Przy przenoszeniu konturu pierwsza kolumna macierzy pierwszego składnika nie zmienia się (skok górnotrójkątny). Z użyciem tej samej fazy G i stałej ell iloraz znormalizowanych macierzy $R=\mathcal U_{\rm full}\mathcal U_1^{-1}$ ma dokładny skok
$$
R_+=R_-\bigl(I+ fJ e^{q\varphi}\mathcal U_{1,-}e_{12}\mathcal U_{1,-}^{-1}\bigr).
$$
Skok wynika z ilorazu dwóch górnotrójkątnych skoków; faza i stałe normalizacji są wspólne. Ponieważ det U_1=1, sprzężenie e12 zależy tylko od pierwszej kolumny (dla kolumny $(u,v)^T$ jest to macierz o wierszach $(-uv,u^2)$ i $(-v^2,uv)$). A2–A3 dają małą normę tego skoku w L² i L∞. Absorpcja w równaniu brzegowym Cauchy'ego daje $R=I+\mathcal C(R_-\Delta_R)$ i $\|R_--I\|_2=o(1)$. Na dodatnim promieniu przy nieskończoności mamy dokładnie $\mathcal U_{\rm full}=REN$.

**Ważne: używamy współczynników asymptotycznych, nie zakładamy zbieżności szeregu transformaty Cauchy'ego.** Dla ustalonego L0 i $j\le L_0\sqrt q$, na zwartej części konturu $|s|^j\le M^j$. Na ogonach, ponieważ $j/(q\epsilon)\to0$, czynnik $|s|^j$ jest pochłaniany przez połowę liniowego zaniku. Dokładniej dla $|s|\ge M>1$, $j\log(|s|/M)\le c q\epsilon(|s|-M)/2$ dla dużego q. Z A2–A3, Cauchy'ego–Schwarza dla części z $E_--I$ lub $R_--I$, wynika
$$
\int |s|^j\|E_-\Delta(s)\|\,|ds|\le C M^j O_{\log}(q^{-1}),\qquad
\int |s|^j\|R_-\Delta_R(s)\|\,|ds|\le C M^j o(1).
$$
Rozwijając jądro Cauchy'ego skończoną tożsamością geometryczną wzdłuż dodatniego promienia (dla dostatecznie dużego w, $|w/(s-w)|$ jest ograniczony), odczytujemy współczynniki tych macierzy. Współczynniki produktu REN mają zatem osłonę $C_1^j$ do $L_0\sqrt q$, a pierwszy współczynnik U21 pozostaje oddzielony od zera. W szczególności stałe tych osłon są niezależne od eta, po zwiększeniu progu q.

Niech $C_j(w)=\mathcal L_s(p_j(s)/(w-s))$, $h_{p-1}=\mathcal L(p_{p-1}^2)$. Ilorazy
$$
t(w)=p_{p-1}(w)/p_p(w),\qquad s(w)=C_p(w)/C_{p-1}(w)
$$
mają formalne rozwinięcia zaczynające się od $w^{-1}$. Z definicji U,
$$
t=-h_{p-1}e^{-q\ell}\mathcal U_{21}/\mathcal U_{11},\qquad
s=-e^{q\ell}h_{p-1}^{-1}\mathcal U_{12}/\mathcal U_{22}.
$$
Współczynnik $[w^{-1}]\mathcal U_{21}=-e^{q\ell}/h_{p-1}$ i jego odwrotność są ograniczone. Ponieważ $\mathcal U_{11},\mathcal U_{22}$ zaczynają się od 1, formalne dzielenie daje
$$
|[w^{-j}]t|+|[w^{-j}]s|\le C_2^j\quad(1\le j\le L_0\sqrt q). \tag{3.1}
$$
Wystarczy majorantowy szereg geometryczny; obcięte dzielenie nie wymaga holomorficzności transformaty w całym otoczeniu nieskończoności.

Jawna faza z części II ma rozwinięcie $G_\lambda=\lambda\log w+\sum_{j\ge1} c_j/w^j$, z $|c_j|\le C^j$ jednostajnie w otoczeniu parametrów granicznych oraz $c_1\to-1$. Z $\mathcal U_{11}=p_p e^{-qG_\lambda}$ wynika
$$
a_q=-[w^{p-1}]p_p(w)=-q c_1-[w^{-1}]\mathcal U_{11}\sim q>0.
$$
Wspólna funkcja tworząca
$$
F(z)=(-z/a_q)^p p_p(-a_q/z)=\exp(z+\sum_{j\ge2}t_jz^j)
$$
ma rzeczywiste współczynniki. Formalne logarytmowanie U11 i osłona c_j dają $|t_j|\le C^j q^{1-j}$ dla $j\le L_0\sqrt q$. Tylko te współczynniki będą używane.

## 4. Dokładny rzut i znak minora dopełniającego

Ta część obowiązuje dla dowolnego rzeczywistego funkcjonału momentowego z odwracalnymi M_p i M_{p-1}, bez analizy theta.

Niech $M_p=[\mu_{i+j}]_{0\le i,j<p}$, $\Pi_p$ będzie rzutem względem formy biliniowej $\mathcal L(AB)$ na wielomiany stopnia <p. Kładziemy
$$
Q_k(w)=(I-\Pi_p)(w^k p_p(w)),\quad k\ge0.
$$
Są moniczne stopnia p+k i ortogonalne do pierwszych p jednomianów. Nie potrzeba istnienia wielomianów ortogonalnych stopni p+1, … .

Jądro reprodukujące $K_p(w,z)$ ma wzór Christoffela–Darboux
$$
K_p(w,z)=\frac{p_p(w)p_{p-1}(z)-p_{p-1}(w)p_p(z)}{h_{p-1}(w-z)}.
$$
Z reprodukcji i ortogonalności, formalnie przy z=∞,
$$
\sum_{k\ge0}Q_k(w)z^{-k-1}
=\frac{p_p(w)}{z-w}-K_p(w,z)C_p(z).
$$
Istotnie różnica $K_p(w,u)-K_p(w,z)$ podzielona przez u−z ma stopień <p w u, więc jej całka z $p_p(u)$ jest zerowa. Ponadto z CD i całkowania wynika
$$
p_p(z)C_{p-1}(z)-p_{p-1}(z)C_p(z)=h_{p-1}.
$$
Po wstawieniu do generatora i odczytaniu współczynnika:
$$
Q_k(w)=p_p(w)[w^k A(w)]_+-p_{p-1}(w)[w^k A(w)s(w)]_+,\qquad A=(1-ts)^{-1}.
$$
Symbol + oznacza część wielomianową rozwinięcia. Ponieważ A−tAs=1, po podstawieniu $w=-a_q/z$ otrzymujemy dokładnie
$$
Q_k(w)=w^k p_p(w)(1+R_k(z)),\qquad [z^j]R_k=0\ (j\le k).
$$
Z (3.1) i formalnego mnożenia/dzielenia wynika $|[z^j]R_k|\le(C/q)^j$ dla $k<j\le L_0\sqrt q$. W szczególności brak wyrazów do rzędu k jest dokładnym kasowaniem, nie asymptotyką.

**Lemat o lukach.** Niech 1≤g≤p i niech S będzie podzbiorem 0,…,p+g−1 otrzymanym przez usunięcie
$$
H=\{p-g,p-g+2,\ldots,p+g-2\}.
$$
Niech $M_S=[\mu_{i+j}]_{0\le i<p,\,j\in S}$, z rosnącą kolejnością kolumn. W bazie $1,w,\ldots,w^{p-1},Q_0,\ldots,Q_{g-1}$ macierz zmiany C jest górnotrójkątna z jedynkami na przekątnej. Prostokątna macierz momentów pomnożona przez C jest $(M_p,0)$. Z tożsamości Jacobi'ego dla minorów dopełniających:
$$
\det M_S=\det M_p\,(-1)^N\det[[w^h]Q_k(w)]_{h\in H,\,0\le k<g},\quad N=g(g+1)/2.
$$
Znak to $(-1)^{\sum H+\sum_{k=0}^{g-1}(p+k)}=(-1)^N$. Odwracamy kolejność obu indeksów i transponujemy; znaki się znoszą. Stopień minus indeks współczynnika staje się 2j−i, 1≤i,j≤g. Po wyłączeniu czynników $(-a_q)^{2j-i}$ z wierszy i kolumn dostajemy
$$
\boxed{\det M_S=\det M_p\,a_q^N\det B,\qquad
B_{ij}=[z^{2j-i}]F(z)(1+R_{g-i}(z)).} \tag{4.1}
$$
W szczególności czynnik przed det B ma znak det M_p, a nie jego przeciwieństwo. Jest to istotne przy biliniowej ortogonalności.

## 5. Stabilność schodkowego bloku dla g ≤ gamma √q

Poniższy dowód dotyczy rzeczywistych szeregów formalnych z osłonami z §§3–4. Używamy współczynników tylko do 2g−1, więc wszystkie osłony są w wymaganym zakresie. Przyjmujemy $h_k=0$ dla k<0.

Najpierw usuwamy wspólną parzystą część fazy przez operacje na kolumnach: mnożenie F przez odwrotność czynnika $e^{\sum t_{2j}z^{2j}}$ jest górnotrójkątną konwolucją kolumn o przekątnej 1. Dotyczy to również iloczynów F(1+R_i), ponieważ operacja jest wspólna. Nie zmienia wyznacznika. Pozostaje $F=\exp(z+\sum_{j\ge3,\ j\ {\rm nieparz.}}t_j z^j)$; nieużywane wysokie t_j można ustawić na zero.

Niech $\lambda=(g,g-1,\ldots,1)$, N=|lambda|. Dla rosnących całkowitych indeksów $d_i\ge i$ piszemy
$$
J(d;F)=\det[h_{2j-d_i}]_{i,j=1}^g.
$$
Po odwróceniu obu indeksów i transpozycji jest to $s_{\lambda/\mu}(F)$ (Jacobi–Trudi), gdzie $\mu_j=d_{g+1-j}-(g+1-j)$. Jeżeli mu nie zawiera się w lambda, minor znika (jeśli $d_i>2i$, dolnym g−i+1 wierszom brakuje dopuszczalnych kolumn). Dla $K=\sum_i(d_i-i)$ rozmiar diagramu skośnego wynosi M=N−K.

**Jednostajna majoranta dla wszystkich diagramów skośnych.** Z reguły Littlewooda–Richardsona $s_{\lambda/\mu}=\sum_\nu c_{\mu\nu}^\lambda s_\nu$ z nieujemnymi współczynnikami; diagramy nu mają M pól i mieszczą się w lambda (symetria współczynników). Dlatego wystarczy kontrolować każdą taką zwykłą funkcję Schura względem jej wartości przy $F_0=e^z$. Twierdzenie Féraya–Śniadego (Ann. Math. 173 (2011), 887–906, [DOI](https://doi.org/10.4007/annals.2011.173.2.6)) daje
$$
|\chi^\nu(\pi)|/f^\nu\le [C\max(g,L)/M]^L,
$$
gdzie L jest długością permutacji względem transpozycji. Przypadek M=0 jest trywialny.

Wzór Frobeniusa ze specjalizacją sum potęgowych $p_1=1$, $p_j=jt_j$ daje
$$
\frac{s_\nu(F)}{s_\nu(F_0)}
=\sum_{\mathbf m}\frac{(M)_{K'}\chi^\nu(\pi_{\mathbf m})}{f^\nu}
\prod_{j\ge3,\ j\ {\rm nieparz.}}\frac{t_j^{m_j}}{m_j!},
$$
gdzie $l=\sum m_j$, $K'=\sum jm_j$, $L=K'-l$, $K'\le M$, $l\le L/2$. Wyraz zerowy wynosi 1. Dla ustalonych L,l suma modułów pozostałych wyrazów jest ograniczona przez
$$
(C\max(g,L)/q)^L\,M^l\,2^{C L}/l!.
$$
Tu $A^{K'}$ z osłony t_j pochłania stała do potęgi L, gdyż $K'\le3L/2$. Czynnik $2^{CL}/l!$ pochodzi z policzenia uporządkowanych kompozycji L na l składników j−1≥2 i podzielenia przez l!. Ponieważ $L\le M\le N$, suma po l jest najwyżej $C^L(N/L)^{L/2}$ (użyj monotoniczności $N^l/l!$ do $L/2$ i $k!\ge(k/e)^k$). Zachodzi
$$
\max(g,L)\sqrt{N/L}\le C N,
$$
gdyż $g^2\le2N$ oraz $L\le N$. Zatem suma dla długości L jest ≤$(CN/q)^L$. Występują tylko parzyste L≥2. Sumujemy szereg geometryczny i otrzymujemy jednostajnie
$$
\left|\frac{J(d;F)}{J(d;F_0)}-1\right|\le \frac{(CN/q)^2}{1-(CN/q)^2} \tag{5.1}
$$
dla niezerowych minorów modelowych, jeżeli CN/q<1. Niezależność od mu wynika z nieujemnych wag Littlewooda–Richardsona.

Niech $J_0=s_\lambda(F_0)=f^\lambda/N!>0$. Każdą standardową tablicę skośną lambda/mu można uzupełnić ustaloną standardową tablicą mu z etykietami 1,…,K i przesunąć etykiety reszty o K. To injekcja do tablic lambda. Dlatego
$$
0\le J(d;F_0)=f^{\lambda/\mu}/(N-K)!\le J_0N^K. \tag{5.2}
$$

Rozwijamy det B wieloliniowo w wierszach. Wiersz i przesunięty o $k_i>0$ ma współczynnik z $R_{g-i}$, więc $k_i\ge g-i+1$. Jeżeli $K=\sum k_i$, tylko ostatnie min(K,g) wierszy mogą być zmienione. Liczba konfiguracji jest co najwyżej $\binom{2K-1}{K}\le4^K$. Gdy nowe indeksy się powtarzają, składnik znika. W przeciwnym razie po sortowaniu $d_i\ge i$ i $\sum(d_i-i)=K$. Z (5.1)–(5.2) i osłon reszt:
$$
|\det B-J(\mathrm{id};F)|/J_0\le C\sum_{K\ge1}(CN/q)^K .
$$
Dla odpowiednio małego $g^2/q$ otrzymujemy
$$
\boxed{|\det B/J_0-1|\le C(g^2/q+g^4/q^2).} \tag{5.3}
$$
To domyka znak mieszanego bloku, gdy $g\le\gamma_0\sqrt q$ z odpowiednio małą stałą gamma_0. Wszystkie wyrazy są rzeczywiste; prawa strona może być mniejsza niż 1/2. Nie korzystaliśmy z dodatniości wyższych macierzy momentów.

## 6. Przejście do całego D(n,r)

Przypomnijmy elementarny lemat o minorach: jeśli dla macierzy o s kolumnach wszystkie minory na pierwszych h kolumnach i dowolnych h kolejnych wierszach są dodatnie (1≤h≤s), to dodatnie są wszystkie minory na s kolumnach i dowolnych s wierszach. Działa też wersja dla ostatnich h kolumn. Dowód indukcyjny: normalizujemy pierwszą kolumnę do jedynek przez dodatnie czynniki, odejmujemy sąsiednie wiersze i stosujemy indukcję do wektorów różnic. Różnice dla dowolnej podsekwencji wierszy są sumami różnic sąsiednich po rozłącznych uporządkowanych przedziałach; wieloliniowość daje sumę dodatnich minorów. Wersję ostatnich kolumn otrzymujemy odwróceniem obu porządków. Nie potrzeba założenia pełnej całkowitej dodatniości.

Weźmy $q_0=n+1/2$, $G=\lfloor\gamma\sqrt n\rfloor$ z małą ustaloną gamma>0 i
$$
r\le T_H(q_0)+G/16 .
$$
Rozważamy macierz $A=[b_{2n+j-i}]_{0\le i,j\le2r-2}$. Minor na parzystych wierszach i kolumnach to D(n,r). Najpierw stosujemy lemat dla ostatnich s parzystych kolumn $2(r-s),2(r-s)+2,\ldots,2r-2$ oraz s kolejnych wierszy zaczynających się w a0≤2r−1−s. Następnie transponujemy macierz na tych s wierszach i kolumnach od 2(r−s) do 2r−2, usuwając globalnie pierwsze G nieparzystych kolumn (jeśli mieszczą się w zakresie). Drugi lemat wymaga znaków na pierwszych h≤s wierszach i h kolejnych *zachowanych* kolumnach.

Niech b0 i c0 będą pierwszą i ostatnią z tych h kolumn, g=c0−b0+1−h liczbą usuniętych kolumn wewnątrz bloku. Wprowadźmy nieujemne całkowite
$$
u=r-s,\quad l=r-h,\quad v=s-h=l-u,\quad
\alpha=2r-1-s-a_0,\quad \delta=b_0-2u.
$$
Dla bloku bez luk, zaczynającego się w b0, poziom referencyjny wynosi
$$
m_0=2n+b_0-a_0+h=2n+1-v+\delta+\alpha,\quad q_b=m_0/2.
$$
Po uwzględnieniu luk rzeczywisty poziom bloku to $m=m_0+g$, $q=m/2$. Wszystkie poziomy potrzebne poniżej są półcałkowite po podzieleniu przez 2. Dla dużego n, q' w zakresie tych bloków leżą w [n/4,3n] (r≤3n/2 i rzeczywiste indeksy dają tę osłonę). Na tym przedziale A1 zapewnia $1\le T_H'\le5/4$.

**Przypadek bez dodatkowej pracy.** Jeśli $r\le T_H(q_0)-1$, to
$$
T_H(q_b)-h\ge T_H(q_0)-r+l-\tfrac58v+\tfrac12(\delta+\alpha)\ge1.
$$
Każdy mniejszy kolejny blok rozmiaru j≤h w całym przedziale kolumn [b0,c0], przy pierwszych j wierszach, ma poziom po podzieleniu przez 2 co najmniej $q_b-(h-j)/2$. Zatem jego zapas znaku ≥$T_H(q_b)-h+(1-5/8)(h-j)\ge1$. Z A1 i lematu na transponowanym pełnym przedziale wszystkie potrzebne gapped minory są dodatnie. Dalej zakładamy $T_H(q_0)-1<r\le T_H(q_0)+G/16$.

**Przypadek niekrytyczny.** Jeśli $l+\delta+\alpha\ge G/4$, to
$$
T_H(q_b)-h\ge-G/16+\tfrac38l+\tfrac58u+\tfrac12(\delta+\alpha)\ge G/32.
$$
Dla dużego n jest to >1. Tak samo jak wyżej uzupełniamy wszystkie luki do całego przedziału i stosujemy lemat. To ważne: nie używamy analizy blisko progu dla małych h lub dalekich bloków.

**Przypadek krytyczny.** Jeśli $l+\delta+\alpha<G/4$, to $b_0=2u+\delta<G/2$. Jest to parzysta kolumna, bo w tej strefie wszystkie nieparzyste zostały usunięte. h=r−l jest rzędu n, więc ostatnia kolumna wychodzi poza strefę usuwania. Dokładnie $g=G-b_0/2\ge3G/4$. Po odwróceniu kolumn, zbiór wykładników to
$$
S=\{0,\ldots,h-g-1\}\ \cup\ \{h-g+1,h-g+3,\ldots,h+g-1\}.
$$
Jest to właśnie układ z §4. Ponieważ $v<G/4$, $q-q_0=(-v+\delta+\alpha+g)/2\ge G/4$, $q/q_0\to1$. Z A1:
$$
T_H(q)-h\ge-G/16+l+\tfrac12(-v+\delta+\alpha+g)\ge5G/16.
$$
Górna granica zapasu to 2G dla dużego n, z $r>T_H(q_0)-1$, $l<G/4$ i $T_H'\le5/4$. Zatem przy p=h jesteśmy w oknie A2–A3, z eta dodatnią zależną od gamma, L≤4. Wybierając gamma małą tak, by $G\le\gamma_0\sqrt q$, możemy zastosować (5.3).

Pozostaje literalny znak bloku. Odwrócenie h kolumn daje wpisy $b_{m-1-i-j}$, i=0,…,h−1, j∈S, a następnie
$$
b_{m-1-i-j}=(-1)^{i+j}\Psi_m^{(i+j)}(0)=K_q d^{i+j}\mu_{i+j}.
$$
To działa również dla ujemnych indeksów b przez definicję. Czynniki K_q i d są dodatnie. Odwrócenie kolumn wnosi ten sam znak $(-1)^{h(h-1)/2}$ co podpisany wrońskian. Wzór (4.1), A1 i (5.3) dają zatem dodatniość tego literalnego bloku.

Oba zastosowania lematu kończą dowód: wszystkie wymagane bloki dodatnie, więc D(n,r)>0. Dla dużego n $G/16\ge \gamma\sqrt n/32$; można wziąć $c=\gamma/32$.

## 7. Granice wyniku i lista audytowa

- **Dokładne:** projekcja i generator, kasowanie niskich współczynników, znak minora dopełniającego, lemat schodkowy z charakterami, rachunek indeksów.
- **Analityczne wejścia do niezależnego audytu:** A1, A2 i A3, w tym mała norma skoku pełnej wagi na Gamma, ważność osłon ogonów i momentów przy nieskończoności do O(√q), niezerowy pierwszy współczynnik U21, jednostajność stałych. §3 pokazuje, jak z tych wejść wynika kontrola rosnącej liczby współczynników.
- **Nieudowodnione tutaj:** nowy pas rzędu n/log²n, dodatniość wszystkich D(n,r), jawny próg n0, formalizacja Lean.
- W (5.3) rzeczywisty koszt $g^2/q$ ogranicza metodę; nie wolno zastępować tego przez argument o małym symbolu bez uwzględniania jego zespolonych osobliwości.

Kontrola pomocnicza wykonana przy sporządzeniu tej noty w arytmetyce wymiernej: 192 tożsamości projekcji, 72 przypadki znaku minora dopełniającego wraz z normalizacją i 1274 przesunięte minory silniowe dla g=1,…,6. Testy wykorzystują przykładowe dodatnie miary dyskretne dla algebry, nie certyfikują konturu theta ani tezy asymptotycznej. Dowód matematyczny nie zależy od tych testów.

## Źródła i wersje

- [Deficyt I](Dowod_deficytu.tex), §§4–10; blob 0d481f13b4b1986a67c89aa8430321993928d4aa.
- [Deficyt II](Tempo.tex), §§2–8; blob 752ffa34480be4ba03a9492e15384b012b9b1bff.
- [Deficyt III](Reszta.tex), §§2–4; blob 5f41eaf2756d992ac2c759901a83e1f31e392b0c.
- [Deficyt IV](Prog.tex), §2; blob 64744a64fc37abbf543991f20dbbaf57a1060b03.
- V. Féray, P. Śniady, Asymptotics of characters of symmetric groups related to Stanley character formula, Annals of Mathematics 173 (2011), 887–906, https://annals.math.princeton.edu/2011/173-2/p06.
- I.G. Macdonald, Symmetric Functions and Hall Polynomials, 2nd ed., Oxford University Press, 1995 (Jacobi–Trudi, Frobenius, Littlewood–Richardson).

Nie zmieniamy istniejących twierdzeń, plików Lean ani stanu audytów Deficytu I–IV. Nota ma być niezależnym dodatkiem do dalszej weryfikacji.
