# Teoria alfa i wyznaczniki Nuttalla

**Plan publikacji o teorii alfa**  ·  Projekt Zrozumienie  ·  18 grudnia 2026

*Integration Orders for Hankel Determinants, Power-Deformed Theta Kernels and Nuttall’s Determinants*

> **Pytanie przewodnie.** Ile razy trzeba całkować funkcję, żeby wszystkie wyznaczniki do rzędu $r$ miały wymagane znaki? Od ścisłego wyniku $m_\Phi(5)=1$ przechodzimy do praw wzrostu, a następnie do mapy dodatniości $D(n,r)$.

## Kompozycja artykułu

1. **Kongruencja i przypadek $r=5$** · 8 stron. Od certyfikatu na półosi do uniwersalnej macierzy z odwrotnościami silni.
2. **Podstawy teorii alfa** · 7 stron. Momenty, wariancja, wrońskiany i Toda.
3. **Istnienie i dokładne minima** · 10 stron. Twierdzenia 1–4, skoki i progi.
4. **Prawa wzrostu i kontrprzykłady** · 6 stron. Zadane minima, prawo $2r-2$, wzrost ponadliniowy i brak granicy.
5. **Pełna theta dla każdego $\alpha>0$** · 8 stron. Twierdzenie 5, sześć zakresów, granica 2 oraz znak i skala deficytu.
6. **Inne funkcje i przejścia krytyczne** · 11 stron. Jedna waga, sumy, szeregi, obie poprawki i zmienny wykładnik.
7. **Statystyka przyrostów, oscylacje i stabilność wag** · 7 stron. Co zmienia się między kolejnymi rzędami i po zmianie współczynników?
8. **Algorytmy wyznaczania minimum** · 5 stron. Redukcja C6, jawny błąd i zaokrąglanie.
9. **Zastosowanie do Nuttalla** · 6 stron. Istnienie i $m_\Phi(r)\le2r$ dla każdego rzędu.
10. **Granica i deficyt Nuttalla** · 6 stron. Oba kierunki oszacowania.
11. **Stabilność minimum przy obcinaniu szeregu theta** · 9 stron. Dwie hipotezy, certyfikaty i warunkowy wynik o gęstości wyjątków.
12. **Obszar dodatniości $D(n,r)$** · 4 strony. Dolny trójkąt z przekątną i rozszerzenie z Deficytu I.

## Zakres i status

Planujemy **87 stron oraz dodatki**. Łączymy [PR #241](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/241) z pracami o pełnej thecie. Rozróżniamy formalizację w Lean, certyfikaty skończone i projekty dowodów do audytu. Rozdział 12 korzysta ze ścisłych znaków z rozdziału 9 niezależnie od asymptotyki.

## Projekt streszczenia

Badamy liczbę całkowań potrzebnych do uzyskania wymaganych znaków. W ogólnej klasie konstruujemy zadane minima. Dla pełnej thety przy $\alpha>0$ proponujemy klasyfikację deficytu. Porównujemy pełny szereg z parą składników i wyprowadzamy dodatniość $D(n,r)$ dla $n\ge r$.

---

# 1. Kongruencja i dowód dla rzędu 5

Zaczynamy od dwóch pytań. Dlaczego bez całkowania piąty rząd zawodzi? Jak jedno całkowanie wystarcza jednocześnie we wszystkich punktach półosi?

## 1.1. Wykluczenie poziomu zerowego

Niech $\Psi_0=\Phi$ będzie jądrem theta Riemanna i $\Psi_{m+1}(t)=\int_t^\infty\Psi_m(u)\,du$. Piszemy
$$
H_p(g;t)=[g^{(i+j)}(t)]_{i,j=0}^{p-1},\qquad W_p(g;t)=\det H_p(g;t).
$$
Znak wymagany dla $p=5$ jest nieujemny. W [§2 pracy o ograniczeniach liniowych](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/linear-bounds/PL/main.tex) obliczenie przedziałowe daje $W_5(\Phi;0)<0$. Przez ciągłość znak zawodzi też we wnętrzu. Dlatego $m_\Phi(5)\ge1$.

## 1.2. Jak nieskończoność przechodzi w zero

Na poziomie $\Psi_1$ wprowadzamy zmienną
$$
x=(\pi e^{4t})^{-1/2},\qquad 0<x\le 1/\sqrt\pi<145/256 .
$$
Gdy $t$ rośnie do nieskończoności, $x$ maleje do zera. W artykule narysować oba końce przedziału. Pokazać na macierzy rozmiaru 2, jak odjęcie wielokrotności wcześniejszego wiersza i odpowiadającej mu kolumny usuwa duże wspólne składniki.

## 1.3. Dlaczego znak pozostaje ten sam

Zapisać [kongruencję](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/ThetaNormalizationMatrixCongruence.lean) w skrócie $A_p=c\,L_p H_p(\Psi_1;t)L_p^{\mathsf T}$, gdzie $c>0$, a $L_p$ jest dolnotrójkątna z dodatnią przekątną. Wtedy
$$
\det A_p=c^p(\det L_p)^2 W_p(\Psi_1;t).
$$
Czynnik przed wrońskianem jest dodatni. To [dokładna tożsamość](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/ThetaNormalizationFinalSignTransfer.lean), która pozwala kontrolować wygodniejszą macierz.

## 1.4. Co dokładnie sprawdzono

Połączyć [przekształcenie analityczne](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/ThetaAllMixedFullTransform.lean) z [certyfikatami przedziałowymi](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/ThetaCompactReplayBulkComplete.lean). [Podział na 51 przedziałów](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/ThetaActualAnalyticCoefficientSignsFrom51Cells.lean) obejmuje również wartości $x$ dowolnie bliskie zera. Każdy certyfikat kontroluje cały przedział. Dla $\Psi_1$ wrońskiany rzędów 1–5 mają kolejno znaki $+,-,-,+,+$ dla każdego $t\ge0$. To treść [MainClaim](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/Statement.lean) w [W5.nuttall_r5](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/NuttallR5.lean). Kryterium z rozdziału 2 daje $m_\Phi(5)\le1$. Łącząc oba kierunki, dostajemy **$m_\Phi(5)=1$**. Samo twierdzenie Lean dotyczy znaków po jednym całkowaniu.

---

# 1.5. Uniwersalna macierz silniowa

## Co z dowodu dla rzędu 5 działa ogólnie

Zacząć od pytania, dlaczego po normalizacji znikają duże składniki poza przekątną. W [G02](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/README.md#g02) lokalną skalę wyznacza krzywizna logarytmu funkcji. Dla ustalonego $r\ge2$ założyć, że $f>0$ ma na ogonie ciągłe pochodne do rzędu $2r-2$. Niech $\ell=\log f$, $\ell''<0$ oraz $h=(-\ell'')^{-1/2}$ w punkcie $t$. Wprowadzić
$$
K_t(u,v)=\frac{f(t+h(u+v))}{f(t)}
\exp\!\left(-h\ell'(t)(u+v)+\frac{u^2+v^2}{2}\right).
$$
Współczynniki $A_{ij}=\partial_u^i\partial_v^j K_t(0,0)/(i!j!)$ dla $0\le i,j<r$ tworzą macierz $A_r$. Reguła Leibniza daje kongruencję z macierzą pochodnych przez macierz trójkątną o przekątnej $h^i/i!$. W szczególności
$$
\det A_r=\frac{h^{r(r-1)}}{f(t)^r\prod_{i=0}^{r-1}(i!)^2}W_r[f](t).
$$

## Dlaczego na przekątnej są odwrotności silni

Wyrazy liniowe w $\log K_t$ skracają się. Z wyrazów kwadratowych pozostaje $-uv$. Jeżeli dla $3\le j\le2r-2$ zachodzi
$$
\frac{\ell^{(j)}(t)}{(-\ell''(t))^{j/2}}\longrightarrow0
\qquad(t\to\infty),
$$
to potrzebne współczynniki dążą do współczynników $e^{-uv}$. Rozwinięcie $\sum_{j\ge0}(-1)^ju^jv^j/j!$ daje
$$
A_r(t)\longrightarrow
\operatorname{diag}\left(1,-1,\frac1{2!},\ldots,\frac{(-1)^{r-1}}{(r-1)!}\right).
$$

> **Wniosek do audytu.** Dla ustalonego rzędu podpisany wrońskian jest dodatni dostatecznie daleko na półosi. Kontrola całej półosi w przypadku $r=5$ wymaga dodatkowo certyfikatu z §1.4.

W dodatku podać oszacowanie normy po normalizacji i wskazać zależność progu od $r$. Wystarczy zbieżność skończonej listy współczynników.

---

# 2. Całkowanie, momenty i znak wyznacznika

## Od całek do momentów

Dla dodatniej funkcji o skończonych wymaganych momentach oznaczmy $g_0=f$ i $g_{m+1}(t)=\int_t^\infty g_m(x)\,dx$. Zmiana kolejności całkowania daje dla $m\ge1$
$$
g_m(t)=\frac{1}{(m-1)!}\int_0^\infty u^{m-1}f(t+u)\,du.
$$
Po podzieleniu przez $g_m(t)$ otrzymujemy rozkład prawdopodobieństwa. Wprowadzić zmienną $U>0$ o gęstości $u^{m-1}f(t+u)/((m-1)!\,g_m(t))$ i oznaczyć $Z=1/U$. Rozkład zależy od $m$ i $t$.

## Dokładny test dla rzędu 2

Przy $m\ge3$ wyprowadzić dwie tożsamości z [G03](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/README.md#g03)
$$
-\frac{g_m'}{g_m}=(m-1)\mathbb E Z,\qquad
\frac{g_m''}{g_m}=(m-1)(m-2)\mathbb E Z^2.
$$
Podstawienie do wyznacznika i rozpisanie drugiego momentu daje
$$
g_m g_m''-(g_m')^2<0
\quad\Longleftrightarrow\quad
\frac{\operatorname{Var}(Z)}{(\mathbb E Z)^2}<\frac1{m-2}.
$$
Dla znaku słabego zastąpić obie nierówności przez $\le$. Powtórzyć test w każdym wymaganym punkcie. Czytelnik widzi, że o znaku decyduje rozrzut odwrotności odległości od dolnej granicy całkowania w stosunku do jej średniej.

## Co się zmienia w wyższych rzędach

Dla $m\ge2r-1$ po usunięciu znaków z wierszy i kolumn wpisy znormalizowanej macierzy mają postać
$$
\frac{(m-1)!}{(m-1-i-j)!}\,\mathbb E[Z^{i+j}],\qquad 0\le i,j<r.
$$
Przy $m\le2r-2$ wracają wartości funkcji lub jej pochodnych. Wskazać tę granicę przed wprowadzeniem równania Tody. Sama kontrola wariancji rozstrzyga wyłącznie test drugiego rzędu.

---

# 2–3. Ogólne twierdzenie o istnieniu

Dla $f(t)=F(t^\alpha)$ niech $I f(t)=\int_t^\infty f(u)\,du$, $g_m=I^m f$ i $g_0=f$. Badamy najmniejsze $m\ge0$, przy którym dla każdego $1\le p\le r$ i wszystkich ściśle rosnących nieujemnych węzłów $x_i,y_j$ zachodzi
$$
(-1)^{p(p-1)/2}\det[g_m(x_i+y_j)]_{i,j=1}^p\ge0.
$$
To minimum oznaczamy $m_f(r)$. Jeśli żaden poziom nie działa, przyjmujemy $+\infty$. Symbol $\alpha$ zastępuje $k$ z notatek.

**Od węzłów do pochodnych.** Dla $T_{p,m}=(-1)^{p(p-1)/2}W_p(g_m;t)$ i funkcji ciągłej, analitycznej we wnętrzu, przy wykluczeniu wyznaczników tożsamościowo zerowych [LXVII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXVII.md) daje równoważność warunku na węzłach z testem $T_{p,m}>0$ dla $p<r$ i $T_{r,m}\ge0$ na $t>0$. Wyprowadzić równanie Tody $T_pT_p''-(T_p')^2=-T_{p-1}T_{p+1}$ przy ustalonym $m$ oraz tożsamości [CXLI](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXLI.md) i [CXCVI](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXCVI.md) łączące sąsiednie poziomy.

## Twierdzenie 1. Istnienie dla każdego $\alpha>0$

Niech $b>0$, $c\in\mathbb R$, a dodatnie wagi $a_j$ rosną ściśle. Rozważamy
$$
F(v)=e^{cv}\sum_{j=1}^{J}P_j(e^{bv})\exp(-a_j e^{bv}),\qquad F(v)>0\quad(v\ge0),
$$
gdzie $P_j$ są niezerowymi wielomianami rzeczywistymi. Dopuszczamy skończone $J\ge1$ i $J=\infty$. Dla szeregu zakładamy wspólną granicę stopni oraz stałe $C,D>0$ takie, że
$$
\#\{j:a_j\le X\}\le C(1+X)^D\quad(X\ge0),\qquad
|[Y^\ell]P_j(Y)|\le C(1+a_j)^D\quad(j\ge1,\ \ell\ge0).
$$

> **Teza do niezależnego audytu.** Dla każdej takiej funkcji $F$, każdego $\alpha>0$ i każdego całkowitego $r\ge1$ wystarcza skończona liczba całkowań. Dla $f_\alpha(t)=F(t^\alpha)$ mamy $\boxed{m_{f_\alpha}(r)<\infty}$. Liczba całkowań może zależeć od $F$, $\alpha$ i $r$.

## Jak wyprowadzić tezę z teorii alfa

[Lemat XXXIV.2](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXIV.md) dla sum skończonych i [XXXV §1](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXV.md) dla szeregów dają w projekcie dowodu przy każdym ustalonym $\alpha>0$ stałe $C_f,q_0$ takie, że dla całkowitych $q\ge q_0$ zachodzi
$$
 T_{p,2q}(t)>0\quad(t\ge0,\ 1\le p\le q-C_f q/\log q).
$$
Wybieramy $q\ge\max(q_0,2r,e^{2C_f},2)$. Wtedy $q-C_f q/\log q\ge q/2\ge r$. Kryterium z rozdziału 2 daje $m_{f_\alpha}(r)\le2q$. Kluczowe oszacowanie (34.2) wymaga audytu argumentów macierzowych i konturowych. Istnienie nie wymaga warunku (35.2) o niecałkowitej potędze przy zerze.

---

# 3. Zakres wniosków i dokładne minima

## Dwa uzasadnienia istnienia

**Dowód ogólny.** Oszacowanie (34.2) obejmuje wszystkie ustalone potęgi dodatnie, w tym całkowite i niecałkowite $\alpha>1$. Dla pełnej thety hipotezy dotyczące wag sprawdzamy w rozdziale 9. Nie zakładamy wspólnego progu $q_0$ dla wszystkich wykładników.

**Prostszy dowód w podklasie.** Dla $J<\infty$ i $0<\alpha\le1$ zachowujemy niezależny argument z [CLXXX](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CLXXX.md), [CC](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CC.md) i [CCI](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCI.md). Łączy on kontrolę ogona z koncentracją momentów na pozostałym odcinku. Dla ustalonego $r$ od pewnego poziomu wszystkie wymagane wyznaczniki pochodnych mają ścisły znak. Ten dowód omija oszacowania konturowe użyte w (34.2).

## Twierdzenie 2. Dowolny skok minimum

Dla każdego $r\ge2$ i $M\in\mathbb N_0$ istnieje wymierne $a>0$, dla którego
$$
f_{r,a}(t)=e^{-rt}(r-\tfrac32+ae^t)e^{-ae^t},\qquad
m_{f_{r,a}}(p)=0\ (p<r),\quad m_{f_{r,a}}(r)=M.
$$
Rząd wybieramy przed funkcją. Przy ustalonym $r$ zmienia się wyłącznie $a$. To wynik [CXCVII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXCVII.md) i główny przykład artykułu.

## Twierdzenie 3. Odległość między progami

W tej samej rodzinie $m_{f_{r,a}}(r)=M$ dokładnie dla $s_M\le a<s_{M-1}$, gdzie $s_{-1}=\infty$. Przy ustalonym $r$ kolejne progi maleją do zera, a $s_{M+1}/s_M\to e^{-2/3}$. Pełne oszacowanie z zaokrągleniem podaje [CCXXX](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXXX.md). Tu zmienia się waga przy ustalonym rzędzie.

## Twierdzenie 4. Przedział dla odpowiedzi

Dla **sum skończonych** z twierdzenia 1, przy $0<\alpha\le1$, wymiernych danych i założonej dodatniości, można obliczyć $L\le m_f(r)\le U$ z $U-L\le r-1$ dla $r\ge2$. To najwyżej $r$ kandydatów, nawet gdy minimum jest ogromne. Używamy wzmocnienia [CCIX](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCIX.md) po [CCII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCII.md).

> **Granica wniosku.** Istnienie minimum dla $\alpha>1$ nie zapewnia automatycznie algorytmu zwracającego przedział szerokości $r-1$. W publikacji tę gwarancję przypisujemy wyłącznie klasie z twierdzenia 4.

---

# 3. Jak pokazać działanie teorii



## Przykład 1. Jedna waga i wiele progów

Dla $r=2$ bierzemy rodzinę z twierdzenia 2. Dane z [CXCVIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXCVIII.md) i [CCXXXII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXXXII.md) dają następujące wartości.

| Waga $a$ | Minimum | Co sprawdza czytelnik |
|:---|:---:|:---|
| $1/4$ | 0 | Znaki zachodzą od początku. |
| $1/64$ | 4 | Trzeba wykluczyć poziom 3. |
| $1/5000$ | 10 | Rząd wciąż wynosi 2. |
| $1/979025$ | 17 | Prawa strona progu $s_{17}$. |
| $1/979026$ | 18 | Lewa strona tego samego progu. |
| $1/5000000$ | 20 | Osobny certyfikat poza limitem miliona. |

**Wykres progów.** Dla $a=1/d$, $d=1,\ldots,10^6$, skok z 17 na 18 zachodzi przy $d=979026$. Ostatni mianownik w każdym wierszu o prawym końcu $u/v$ to $\lfloor v/u\rfloor$.

**Dlaczego wystarcza 138 znaków?** Dla $r=2,3,4,5$ podajemy 71 wpisów rozstrzygających wszystkie dodatnie wymierne $a$ o mianowniku po skróceniu do $10^6$, przy dowolnym liczniku. W 67 przypadkach sprawdzamy znaki po obu stronach progu i wykluczamy dopuszczalny ułamek między nimi. Pozostają cztery ostatnie znaki. Dla każdej kolumny funkcja $f_{r,a}$ zależy od $r$.

## Przykład 2. Potęga ułamkowa i dwie wagi

Dla $\alpha=1/3$, $v=t^{1/3}$ i $f_c(t)=e^{cv}(e^{-e^v}+e^{-2e^v})$ z [CLXXXIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CLXXXIII.md) mamy $1{,}65956<c_*<1{,}65958$. Przy $c=1{,}65$ minimum rzędu 2 wynosi 1, a przy $c=1{,}66$ wynosi 0. Ten przykład sprawdza metodę poza rodziną z twierdzenia 2.

> **Kontrola obliczeń.** W wersji b14e321 sprawdzono trzy programy. Odtworzono 11 minimów, 71 wpisów i 138 znaków, oba wyniki 17 i 18 oraz przedział dla $c_*$. To kontrola konkretnych obliczeń. Dowody na całej półosi wymagają wskazanych lematów.

---

# 4. Jak szybko może rosnąć minimum

> **Główna konstrukcja G05.** W szerszej klasie funkcji można zadać z góry cały przebieg minimów na parach rzędów. To wyjaśnia, dlaczego klasyfikacja dla thety wymaga jej szczególnych własności.

## Jedna funkcja dla nieskończenie wielu rzędów

Odtworzyć §§4.2–4.6 z Regularizacja_G00-G08.pdf, wskazane w [mapie PR #241](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/STATUS.md). Są to projekty dowodów do niezależnego audytu. Przy $q=10^4$, $\lambda_i=q^{i-1}$ i $c_1=1$ wziąć
$$
f(t)=\sum_{i\ge1}(-1)^{i-1}c_i e^{-\lambda_i t},
\qquad c_{i+1}/c_i=q^{b_i-2(i-1)-1/2}.
$$
Przedstawić mechanizm dowodu. Całkowanie mnoży każdy składnik przez $\lambda_i^{-1}$. W rozwinięciu wyznacznika porównać wkład pierwszych indeksów z sumą pozostałych. Na poziomie poprzedzającym skok wskazać punkt o złym znaku.

**G05-E1.** Jeżeli $M_1=0$ i $M_{i+1}-M_i\in\{0,1,2\}$, wybór $b_i=M_i$ daje $m_f(r)=M_r$ dla każdego $r$. Dla $M_r=2r-2$ (G05-E1a w mapie PR) deficyt wynosi zawsze 2. W G05-E4 ten sam wynik zachodzi przy niezależnych zmianach ilorazów $q_i=\lambda_{i+1}/\lambda_i\ge10^4$ oraz $q_i^{-5/8}\le c_{i+1}/c_i\le q_i^{-3/8}$ z $\lambda_1=c_1=1$.

**G05-E2.** Ustalić dowolny niemalejący ciąg nieujemnych liczb całkowitych $A_n$, $A_0=0$. Dla $b_{2n-1}=-A_n-q^{4n}$ i $b_{2n}=A_n$ otrzymujemy funkcję całkowitą z $f(t)\sim e^{-t}$ oraz
$$
\boxed{m_f(r)=A_{\lfloor r/2\rfloor}.}
$$
Tutaj skoki mogą być dowolnie duże. W twierdzeniu 2 wybieraliśmy nową funkcję po ustaleniu rzędu. Teraz jedna funkcja realizuje wszystkie zadane pary.

---

# 4.1. Ten sam ogon, różne prawa wzrostu

W każdym przykładzie G05-E2 z Regularizacja_G00-G08.pdf wyraz główny ogona wynosi $e^{-t}$. Porównać wyniki przez podstawienie $n=\lfloor r/2\rfloor$ do $m_f(r)=A_n$. Wszystkie poniższe wnioski o konstrukcji zależą od audytu G05-E2.

## Od stałej do wzrostu kwadratowego

Dla $n\ge1$ przyjąć kolejno
$$
\begin{array}{ll}
 A_n=M & m_f(r)=M\quad (r\ge2),\\
 A_n=\lfloor\sqrt n\rfloor & m_f(r)\to\infty,\quad m_f(r)/r\to0,\\
 A_n=\lfloor2Cn\rfloor & m_f(r)/r\to C\quad (C>0),\\
 A_n=4n^2 & m_f(r)/r^2\to1 .
\end{array}
$$
Cztery granice z §6.1 są przykładami z węższych rodzin. W ogólnej konstrukcji możliwy jest każdy dodatni współczynnik liniowy.

## Jak uzyskać brak granicy

Wziąć $N_1=2$, $N_{j+1}=N_j^3$, $A_1=0$ i $A_n=N_j^2$ dla $N_j\le n<N_{j+1}$. Pokazać oba końce każdego odcinka stałości
$$
\frac{m_f(2N_j)}{2N_j}=\frac{N_j}{2}\to\infty,\qquad
\frac{m_f(2N_{j+1}-2)}{2N_{j+1}-2}
=\frac{N_j^2}{2(N_j^3-1)}\to0.
$$
Minimum jest skończone dla każdego rzędu. Dla porównania $e^{-t}+e^{-2t}$ ma ten sam główny wyraz ogona, lecz zawodzi już przy rzędzie 2 (§6.1).

## Gdy współczynnik graniczny wynosi 2

Zestawić deficyt stały 2 w G05-E4 z naprzemiennymi wartościami 0 i 2 dla $A_n=4n$. Wybór $A_n=4n\pm\lfloor\sqrt n\rfloor$ daje przy parzystym rzędzie deficyt $\mp\lfloor\sqrt n\rfloor$. Na tym tle wprowadzić skale $r/\log r$ i $r/(\log r\log\log r)$ z rozdziału 5.

---

# 5.1. Klasyfikacja dla pełnej thety

## Twierdzenie 5. Wspólna granica i znak deficytu

**Jeden z głównych wyników publikacji · projekt do niezależnego audytu.** Dla pełnego jądra theta Riemanna ustalamy $\alpha>0$ i piszemy
$$
m_\alpha(r)=m_{f_\alpha}(r),\qquad f_\alpha(t)=\Phi(t^\alpha),\qquad
\Delta_\alpha(r)=2r-m_\alpha(r).
$$
Przy założeniach analitycznych wskazanych w §5.2 proponowana klasyfikacja ma postać
$$
\boxed{\displaystyle\lim_{r\to\infty}\frac{m_\alpha(r)}{r}=2}
\qquad\text{dla każdego ustalonego }\alpha>0.
$$

> **Reguła znaku.** Dla dostatecznie dużych $r$ potrzeba mniej niż $2r$ całkowań dokładnie wtedy, gdy $2\alpha$ jest liczbą całkowitą. Dla wszystkich pozostałych dodatnich $\alpha$ potrzeba więcej niż $2r$ całkowań. Próg może zależeć od $\alpha$.

## Pierwszy niezerowy wyraz w sześciu zakresach

Niech $L=\log r$ i $W=\log\log r$. Dla każdego wiersza $\Delta_\alpha(r)$ podzielony przez wyrażenie z ostatniej kolumny dąży do 1.

| Nr | Wykładnik | Deficyt $\Delta_\alpha(r)$ |
|:---|:---|:---|
| 1 | $0<\alpha<1/2$ | $-\dfrac{2\mathcal C(\alpha)}{\alpha}\dfrac rL$ |
| 2 | $\alpha=1/2$ · Sra | $+(\sqrt{2}\,\pi-4)\dfrac r{LW}$ |
| 3 | $1/2<\alpha<1$ | $-\dfrac{2}{\alpha}\dfrac r{LW}$ |
| 4 | $\alpha=1$ · Nuttall | $+2\dfrac rL$ |
| 5 | $\alpha>1,\quad 2\alpha\in\mathbb Z$ | $+\dfrac{2+\pi(\alpha-1)}{\alpha}\dfrac rL$ |
| 6 | $\alpha>1,\quad 2\alpha\notin\mathbb Z$ | $-\dfrac{2}{\alpha}\dfrac r{LW}$ |

## Jak odczytać wynik

W obu skalach $|\Delta_\alpha(r)|$ rośnie do nieskończoności, lecz $|\Delta_\alpha(r)|/r$ dąży do zera. Dlatego ze wszystkich sześciu wzorów wynika ta sama granica. Przy dodatnim deficycie iloraz dochodzi do 2 od dołu, przy ujemnym od góry.

Na przykład dla $\alpha=3/4$ główny wyraz wynosi $-8r/(3LW)$, dla $\alpha=1$ wynosi $2r/L$, a dla $\alpha=5/4$ wynosi $-8r/(5LW)$. Wartość $\alpha=1$ wymaga własnego dowodu.

---

# 5.2. Jak uzasadnić klasyfikację

## Dlaczego pojawia się warunek na $2\alpha$

Z parzystości pełnej thety i nierówności $\Phi''(0)<0$ z [XXXV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXV.md) dostajemy przy $t\downarrow0$
$$
\Phi(t^\alpha)=\Phi(0)+\tfrac12\Phi''(0)t^{2\alpha}+O(t^{4\alpha}).
$$
Jeśli $2\alpha$ jest całkowite, wszystkie potęgi rozwinięcia są całkowite. W przeciwnym przypadku już pierwszy niestały wyraz ma potęgę niecałkowitą. Ta obserwacja wskazuje, który argument zastosować. Znak i wielkość poprawki wymagają osobnych oszacowań.

## Skąd pochodzą poszczególne wiersze

**1. Poniżej połowy.** Połączyć ograniczenie górne z [XLIV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XLIV.md) z argumentem dolnym [LII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LII.md)–[LIV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LIV.md). W dolnym oszacowaniu numer składnika theta rośnie wraz z rzędem. Współczynnik dodatni z (44.1) definiujemy wzorem
$$
\mathcal C(\alpha)=\max_{v>0}
\frac{2\cosh(v)\arctan(e^{-v})-\tfrac{\pi}{2}e^{-(1-\alpha)v}(\cosh v)^\alpha}{v}.
$$

**2. Połowa.** W [etapie 72 Sry](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0b2d7fbec7609c367e77b9ad69b953a3d91742ff/papers/sra-linear-bound/deficit-72/Sra_etap72.md) zachować przesunięcie $n=r-1$ i obie nierówności dla deficytu. Współczynnik $4(\pi/(2\sqrt2)-1)=\sqrt2\,\pi-4$ jest dodatni. Wypisać zależności od etapów 66–76 i 69–71.

**3 i 6. Potęga niecałkowita w rozwinięciu.** Zastosować (35.2) z indeksem 2, następnie [XXXVI](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXVI.md)–[XXXVIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXVIII.md). Wzór (38.1) dotyczy $m_\alpha(r)-2r$, więc przejście do deficytu odwraca znak.

**4. Jedność.** Rozdziały 9–10 podają argumenty dla pełnej thety. Po połączeniu Deficytu I i II otrzymujemy również dokładniejszy mianownik. [Zestawienie zależności](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/AUDYT_1_8.md) omawia oddzielnie przypadki Sry i Nuttalla.

**5. Całkowite $2\alpha$ powyżej jedności.** Zastosować [XXV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXV.md) do szeregu analitycznego przy zerze. Dla $3/2,5/2,\ldots$ porównać wynik z (21.2) w [XXI](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXI.md). Pierwsze dwa wielomiany mają dodatnie współczynniki wiodące.

**Zakres.** W każdym wierszu najpierw ustalamy $\alpha$, potem zwiększamy $r$. Tabela nie rozstrzyga ogólnego przypadku $\alpha=\alpha(r)$ i nie daje wspólnego progu na całej półosi.

---

# 6.1. Cztery granice poza pełną thetą

Twierdzenie 1 mówi, że dla ustalonego rzędu wystarczy skończenie wiele całkowań. Teraz pytamy, jak szybko rośnie ich minimalna liczba. Dla ustalonej funkcji oznaczmy
$$
C_f=\lim_{r\to\infty}\frac{m_f(r)}r,\qquad \Delta_f(r)=2r-m_f(r).
$$
Gdy $C_f<2$, od razu znamy główny wyraz deficytu. Mamy $\Delta_f(r)=(2-C_f)r+o(r)$. Gdy $C_f=2$, o znaku rozstrzyga dopiero poprawka.

## Jedna rodzina, trzy wartości

Dla $g_\alpha(t)=\exp(-\exp(t^\alpha))$ zebrać w jednym miejscu wyniki z [CCIV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCIV.md), [XXXII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXII.md) i [XXXIV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXIV.md).
$$
C_{g_\alpha}=
\begin{cases}
0 & \alpha=1,\\
1 & \alpha=2,3,4,\ldots,\\
2 & \alpha>0,\quad\alpha\notin\mathbb Z.
\end{cases}
$$
Przy $\alpha=1$ jawny wyznacznik daje dokładnie $m_{g_1}(r)=0$ dla każdego $r$. Dwa pozostałe wiersze to projekty dowodów asymptotycznych do audytu. Dla potęg niecałkowitych sprawdzić w szczególności argument macierzowy z [XX](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XX.md) i [XXIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXIII.md).

## Skąd bierze się granica $1/2$

Zostawić $\alpha=1$ i pomnożyć $g_1$ przez $e^t+1/2$. Dla $A=-d/dt$ otrzymujemy $f=(A+1/2)g_1$. W regule z [XLIX](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XLIX.md) pierwiastek $-1/2$ pozostaje po redukcji, więc $V=1/2$. Wzór (49.1) przewiduje
$$
m_f(r)=\frac r2-\frac{\log(2e)}4\frac r{\log r}
+O\!\left(\frac r{\log^2 r}\right).
$$
Omówić też przypadek $V=0$, w którym minimum od pewnego rzędu jest stałe. Cztery wartości $0,1/2,1,2$ dotyczą opisanych rodzin. Lista pozostaje otwarta dla innych funkcji.

## Dlaczego sama dodatniość nie wystarcza

Po $m$ całkowaniach funkcji $e^{-t}+e^{-2t}$ otrzymujemy $u=e^{-t}+2^{-m}e^{-2t}$. Ponieważ $uu''-(u')^2=2^{-m}e^{-3t}>0$, wymagany znak zawodzi już przy rzędzie 2. Ten przykład leży poza klasą twierdzenia 1.

---

# 6.2. Co zmienia drugi składnik

> **Główny przykład porównawczy.** Ustalić $\varepsilon\ge0$ i rozważyć $h_\varepsilon(t)=e^{-e^{t^2}}+\varepsilon e^{-2e^{t^2}}$. Dla $\varepsilon=0$ granica ilorazu wynosi 1. Dla każdego ustalonego $\varepsilon>0$ wynosi 2.

## Całkowite $\alpha\ge2$

Niech $J$ oznacza liczbę różnych wag $a_j$ z rozdziału 3, a $L=\log r$. Dla jednej wagi z dodatnim czynnikiem wielomianowym użyć [XXXII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXII.md) oraz [LXIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXIII.md)–[LXVI](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXVI.md). Dla co najmniej dwóch wag sprawdzić założenia [XXV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXV.md), w tym analityczność w zerze i dodatnie współczynniki wiodące dwóch pierwszych wielomianów. Porównać projekty wzorów
$$
m_f(r)=
\begin{cases}
r-\dfrac{1}{\alpha}\dfrac rL+o(r/L), & J=1,\\[5pt]
2r-\dfrac{2+\pi(\alpha-1)}{\alpha}\dfrac rL+o(r/L), & J\ge2.
\end{cases}
$$
Dla $h_\varepsilon$ oba wielomiany są stałe, a $\alpha=2$. Przy $\varepsilon=0$ oszczędzamy względem $2r$ około $r$ całkowań. Przy $\varepsilon>0$ oszczędność spada do około $(2+\pi)r/(2L)$. Wzory nie dają jednolitego oszacowania dla $\varepsilon$ malejącego wraz z $r$.

## Niecałkowite $\alpha>0$ i skończone sumy

W klasie [XXXIV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXIV.md) granica wynosi 2 niezależnie od $J$. Drugi składnik może zmienić skalę nadwyżki ponad $2r$. Zgodnie z (41.1) w [XLI](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XLI.md) przy $W=\log\log r$ i $\alpha_c=1-2/\pi\approx0{,}36338$ mamy
$$
m_f(r)-2r\sim
\begin{cases}
\dfrac{2}{\alpha}\dfrac{r}{LW}, & J=1\ \text{lub}\ \alpha\ge\alpha_c,\\[5pt]
\dfrac{\pi(1-\alpha)-2}{\alpha}\dfrac rL, & J\ge2,\ 0<\alpha<\alpha_c.
\end{cases}
$$
Próg należy do pierwszego wiersza. W obu zakresach deficyt jest ostatecznie ujemny. Dla $\alpha=1/2$ skończona suma wymaga około $4r/(LW)$ całkowań ponad $2r$, podczas gdy pełna theta pozwala zejść poniżej $2r$. Zestawić oba dowody po niezależnym audycie.

---

# 6.3. Jak ogon szeregu zmienia poprawkę

Przy $\alpha=3/2$ parzystość $\Phi$ sprawia, że pełna theta $\Phi(t^{3/2})$ jest analityczna w zerze. Suma jej dwóch pierwszych składników ma niezerowy wyraz z $t^{3/2}$, jak pokazuje [XXV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXV.md). Obcięcie szeregu usuwa więc własność potrzebną w dowodzie.

## Dwie poprawki do $2r$

W klasach, w których wyraz główny to $2r$, ustalić jedną konwencję
$$
E_r=\frac{\alpha\log r}{2r}\bigl(m_f(r)-2r\bigr).
$$
Zatem $E_r=-\alpha(\log r)\Delta_f(r)/(2r)$. Dodatni $E_r$ oznacza ujemny deficyt.

**A.** Dla $0<\alpha<1/2$ i odpowiednich szeregów z warunkiem (176.1) przedstawić warunkową zależność $E_r=M_{\rm bl}(r)+o(1)$ z [CCXVIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXVIII.md). Wytłumaczyć, jak składniki o przeciwnych znakach mogą się znosić w grupie. Pełna theta z [LIV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LIV.md) jest przykładem do porównania.

**B.** Gdy pierwsza poprawka zanika, pokazać, jak koszt odzyskania wkładu grupy zmienia wybór dominującego składnika. Podstawę stanowią [CXCII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXCII.md) i [CCXLIX](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXLIX.md). Dokładność $E_r=Q+o((\log\log r)^{-2})$ podać wyłącznie w klasie (249.1), z założeniami (91.5), $M_d,c\to0$ i zależnościami analitycznymi. Nie wyznacza ona na ogół jednego całkowitego minimum.

## Ta sama granica, różne poprawki

Dla $0<\alpha<1/2$ i $0<s<\sigma_\alpha$ rozważyć rodzinę
$$
f(t)=\sum_{j\ge1}(1+d_j)\exp(-j^s e^{t^\alpha}).
$$
Wprowadzić próg $\sigma_\alpha$ z [LXXVII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXXVII.md) i wartości krańcowe z [CCXXVI](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXXVI.md)–[CCXXVII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXXVII.md). Przy założeniach (227.1) dla każdej liczby $H$ z przedziału $[\mathcal M_\alpha(s),\mathcal C(\alpha)]$ można dobrać $d_j\ge0$ tak, że $E_r\to H$. Suma zmian może być dowolnie mała, a dowolny ustalony początek szeregu pozostaje bez zmian. Przy $d_j=0$ otrzymujemy lewy koniec przedziału.

Zestawić ten warunkowy wynik z konstrukcją z §3 w [CCXXIV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXXIV.md), gdzie $E_r$ oscyluje. W obu sytuacjach $m_f(r)/r\to2$.

**Przejście do zastosowania.** Wykładniki $\alpha=1/2$ i $\alpha=1$ dla pełnej thety odpowiadają przypadkom Sry i Nuttalla. [XXXV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXV.md) wyłącza je z asymptotyki (35.1). Oba przypadki obejmuje jednak twierdzenie 1 o istnieniu. W rozdziale 9 wracamy do $\alpha=1$.

---

# 6.4. Przejście przez wykładnik krytyczny

## Dwa konkurujące progi

W §6.2 wykładnik pozostawał stały. Teraz ustalić jedną dodatnią sumę skończoną $F$ z [XXXIV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXIV.md) z co najmniej dwiema wagami i dopuścić $f_\alpha(t)=F(t^\alpha)$ przy $\alpha=\alpha(r)$. W otoczeniu $\alpha_c=1-2/\pi$ projekt [XLVII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XLVII.md) daje jednostajnie
$$
m_{f_\alpha}(r)=\max\{X_b(r,\alpha),X_J(r,\alpha)\}+O_F(1).
$$
Próg $X_b$ opisuje wpływ zachowania funkcji przy zerze, a $X_J$ wpływ ostatniej wagi. Przytoczyć definicje z [XXXVIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXVIII.md) (38.4) i [XLI](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XLI.md) §4. Uzasadnić, dlaczego wystarcza większy z progów, także wtedy, gdy są blisko siebie.

## Gdzie zmienia się dominujący składnik

Niech $\alpha_\times(r)$ spełnia $X_b=X_J$. W modelu skalarnym przy dużym $r$ istnieje dokładnie jedno takie przecięcie w rozważanym otoczeniu. Ze wzoru (47.7), przy $W=\log\log r$, wynika
$$
\alpha_c-\alpha_\times(r)\sim\frac{2}{\pi W}.
$$
Zatem dla skończonego rzędu punkt przecięcia leży poniżej wartości granicznej. Progi pozostają odległe o ograniczoną liczbę całkowań w znacznie węższym zakresie
$$
|\alpha-\alpha_\times(r)|=O_F(\log r/r).
$$

> **Ważne rozróżnienie.** Równość dwóch ciągłych progów nie wyznacza dokładnego miejsca skoku całkowitego minimum. W rozdziale 8 opisujemy, jak dodatkowo sprawdzać znaki w tym zakresie.

W manuskrypcie zestawić na jednym wykresie oba progi, ich maksimum i całkowite poziomy. Dane podawać tylko po rozwiązaniu równań z (47.1). Wniosek jest projektem do audytu w klasie sum skończonych.

---

# 7.1. Co się zmienia po zwiększeniu rzędu

## Przyrosty dla jednej wagi

Niech $J_f(r)=m_f(r+1)-m_f(r)$. Wziąć $f(t)=e^{ct^\alpha}P(e^{bt^\alpha})\exp(-a e^{bt^\alpha})$ z klasy [XL](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XL.md).1, gdzie $a,b>0$, $P>0$ na $[1,\infty)$ i $\alpha\ge2$ jest całkowite. Częstość oznacza granicę udziału rzędów $1\le r\le R$ przy $R\to\infty$.

> **Projekt wyniku z [LXXII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXXII.md).** W obu przypadkach $m_f(r)/r\to1$. Dla wykładników parzystych w połowie rzędów minimum pozostaje takie samo, a w połowie wzrasta o dwa. Dla nieparzystych wzrost o jeden ma częstość 1.

$$
\begin{array}{l|ccc}
 & J_f=0 & J_f=1 & J_f=2\\ \hline
\alpha\ \text{parzyste} & 1/2 & 0 & 1/2\\
\alpha\ \text{nieparzyste} & 0 & 1 & 0
\end{array}
$$
W dowodzie powiązać zaokrąglenie progu z fazą z (72.1)–(72.4). Wskazać użycie [LXV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXV.md) i [LXX](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXX.md). Częstość zero dopuszcza nieskończenie wiele wyjątków.

## Jak na minimum wpływa amplituda

Dla dwóch pojedynczych wag ze wspólnymi $a,\alpha$ ustalić $\nu_i=c_i/b_i+\deg P_i$. Według [LXXIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXXIII.md) średnia po rzędach różnicy $m_{f_2}-m_{f_1}$ dąży do $\nu_2-\nu_1$. Przy $\nu_1=\nu_2$ minima są równe na zbiorze gęstości 1. Dla $f_1=e^{-e^{t^\alpha}}$ i $f_2=e^{t^\alpha}f_1$ pokazać różnice 0 i 2 z częstością po połowie przy parzystym wykładniku.

## Więcej niż jedna waga

Przy wspólnych $\alpha,a_1,a_2$ użyć [XXV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXV.md) (25.3)–(25.4). Zgodność różnicy stopni, parametru $\nu_1$ i ilorazu współczynników wiodących daje w tej klasie różnicę minimów najwyżej 2 od pewnego rzędu. Dla częstości powtórzeń w tej klasie przywołać [XLIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XLIII.md) i [XLVI](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XLVI.md) z założeniami H1–H3.

---

# 7.2. Kiedy poprawka ma granicę

Dla $0<\alpha<1/2$ i grup wag z (78.1)–(78.2) w [LXXVIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXXVIII.md) wrócić do $E_r=\alpha(\log r)(m_f(r)-2r)/(2r)$. Iloraz $m_f(r)/r$ może zbiegać do 2, choć $E_r$ stale oscyluje. W §4.1 oscylował już sam iloraz.

## Kryterium dla grup wag

W notacji [CXXXIV](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXXXIV.md)–[CXXXVII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXXXVII.md) niech $u_i$ będzie logarytmicznym położeniem grupy, a $D_i$ jej kosztem. Przenieść z notatek definicje funkcji $R_\alpha$ i jej maksymalizatora $\sigma_\alpha$. Wprowadzić
$$
\Gamma=\liminf_i\frac{\log(1+D_i)}{u_i},\quad
s_*=\min(\sigma_\alpha,1/\Gamma),\quad C_*=\max(0,R_\alpha(s_*)).
$$
Przyjąć $1/0=\infty$ i $1/\infty=0$. Projekt daje $\limsup E_r=C_*$. Jeżeli $C_*>B_\alpha=\max(0,\pi(1-\alpha)/2-1)$, przy warunkach liczności i izolacji (134.1)–(134.2) granica istnieje dokładnie wtedy, gdy pewien podciąg grup spełnia
$$
\frac{u_{i_{j+1}}}{u_{i_j}}\to1,\qquad
\limsup_j\frac{\log(1+D_{i_j})}{u_{i_j}}\le1/s_*.
$$
Potrzeba więc dostatecznie regularnie rozmieszczonych grup o odpowiednio małym koszcie. Dla $C_*=B_\alpha$ projekt daje zbieżność bez dwóch dodatkowych warunków, z zależnościami analitycznymi z [CXXXVII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXXXVII.md).

## Przykład z całym przedziałem granic częściowych

Przy $\alpha=1/4$ użyć trzeciego przykładu z [CXXXVIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXXXVIII.md). Warunkowo względem (139.1) z [CXXXIX](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXXXIX.md) otrzymujemy w [CXL](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXL.md)
$$
\liminf E_r=R_{1/4}(1/6)\approx0{,}2396935,\qquad
\limsup E_r=R_{1/4}(1/3)\approx0{,}2637055.
$$
Każda wartość pośrednia występuje jako granica podciągu. Wyjaśnić rolę indeksów $n_j=2^{2^j}$ i przejścia przy $r$ rzędu $n_j\log n_j$. Częstości w tym przykładzie liczymy z wagą $1/(r\log r)$, inaczej niż w §7.1.

---

# 8. Od przybliżenia do dokładnego minimum

## 8.1. Ile liczb całkowitych pozostaje

Twierdzenie 4 daje przedział szerokości co najwyżej $r-1$ w swojej klasie wymiernej. Osobną metodą z [CCL](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCL.md) jest wykorzystanie jawnego błędu poprawki. Dla $r>1$ i znanej osłony $|E_r-P|\le e$ przyjąć
$$
x=2r+\frac{2rP}{\alpha\log r},\qquad d_e=\frac{2re}{\alpha\log r}.
$$
Wtedy
$$
\lceil x-d_e\rceil\le m_f(r)\le\lfloor x+d_e\rfloor.
$$
Jeżeli $e<\alpha\log r/(4r)$, pozostaje jedna liczba całkowita. W dodatku zestawić zakres liczności z CCL §1 oraz błędy z §2 dla obu poprawek. Sam zapis asymptotyczny bez stałej i progu nie certyfikuje konkretnego rzędu.

## 8.2. Ile wyznaczników trzeba sprawdzić

W C6 schodzimy ze znanego $SR_r(g_{m+1})$ na poziom $m$. Przyjąć skończone dane z [CCXXXIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXXXIII.md), warunek $|X_J-X_b|\le K$ z [L](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_L.md) i $|m-X_J|\le A_0$. Po zaokrągleniu obu stałych w górę projekt [CCXXXVII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXXXVII.md) daje
$$
L_0=\max\{4A_0+26,3(K+A_0)+9\},\qquad D=8A_0+52.
$$
Od progu $r_0$ wyznaczanego przez (237.4) zastosować trzy kroki.

1. Dla $p<r-L_0$ wymagane znaki wynikają z oszacowania ogólnego.
2. Dla $r-L_0\le p<r$ zbadać pierwszy niezerowy wyraz wśród pochodnych rzędów 0–5 w zerze.
3. Dla $p=r$ po weryfikacji modelu sprawdzić $v=0,1$ oraz wykonać najwyżej cztery końcowe porównania w minimach wewnętrznych.

Dla $K=A_0=1$ mamy $L_0=30$, $D=60$. Okno kończy się w $D/h$ w skali C6. Konstrukcja progu wymaga audytu. Brak liczbowego $r_0$ dla przykładowego jądra. Lokalizacja minimów i dokładne równości z C4–C5 pozostają osobnymi zagadnieniami.

---

# 9. Zastosowanie do jądra Nuttalla

Wprowadzamy $f_\alpha(t)=\Phi(t^\alpha)$ oraz $m(r)=m_\Phi(r)$ przy $\alpha=1$. Chcemy pokazać, w którym miejscu wykorzystujemy teorię ogólną, a gdzie decyduje budowa pełnego szeregu theta.

## 9.1. Sprawdzenie założeń

W oznaczeniach rozdziału 2 piszemy
$$
\Phi(v)=e^v\sum_{j\ge1}P_j(e^{4v})e^{-a_j e^{4v}},
\qquad a_j=\pi j^2,\quad P_j(Y)=a_jY(2a_jY-3).
$$
Dla $v\ge0$ każdy składnik jest dodatni. Stopnie wynoszą 2, współczynniki rosną wielomianowo w $a_j$, a liczba wag do $X$ nie przekracza $\sqrt{X/\pi}$. Oszacowanie (35.3) kontroluje ogon szeregu i całkowalność momentów. W ten sposób sprawdzamy założenia twierdzenia 1 dla $J=\infty$.

## 9.2. Istnienie a klasyfikacja

Z twierdzenia 1 po podstawieniu $F=\Phi$ otrzymujemy w ramach tego samego argumentu
$$
  \forall\,\alpha>0\quad\forall\,r\in\mathbb N,\ r\ge1\qquad
  m_{\Phi(\,\cdot\,^\alpha)}(r)<\infty .
$$
Obejmuje to zarówno $\alpha=1/2$ i $\alpha=1$, jak i na przykład $\alpha=3/2$, $\alpha=2$ oraz $\alpha=\sqrt2$. W szczególności dla jądra Nuttalla, po przyjęciu $\alpha=1$, otrzymujemy $m(r)<\infty$ dla każdego ustalonego $r$.

Dla tej samej rodziny twierdzenie 5 opisuje wzrost minimum. W dowodzie istnienia wybieramy dostatecznie duże $q$. Oszacowanie (34.2) samo nie pozwala przyjąć $q=r$. Dlatego kolejny krok wykorzystuje strukturę pełnej thety.

## 9.3. Dlaczego wystarcza poziom $2r$

Do uzyskania $q=r$ potrzebujemy dodatkowego argumentu. W [twierdzeniu 4.1](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/linear-bounds/PL/main.tex) wykorzystać przesunięcia $a=\tfrac12\log j$ składników theta i tożsamość Andréiefa. Wydzielić przypadek krytyczny największego rozmiaru, a następnie wskazać, jak dopełnienie Schura i certyfikaty uzupełniają oszacowania analityczne. Wynik zapisać w pełnej postaci
$$
T_{p,2r}(t)>0\quad(1\le p\le r,\ t\ge0)
\quad\Longrightarrow\quad m(r)\le2r\qquad(r\ge1).
$$
To drugi, samodzielny dowód istnienia. Poziom $2r$ jest wystarczający. Dla $r=5$ już wiemy, że prawdziwe minimum wynosi 1. Ścisłe znaki w zerze zachowujemy do rozdziału 12.

---

# 10. Przypadek Nuttalla w twierdzeniu 5

**Uzasadnienie wiersza 4 i dokładniejsza poprawka.** Jak blisko $2r$ leży minimum w skali całego rzędu? Ile całkowań faktycznie można zaoszczędzić? W obu przypadkach pozostajemy przy pełnej thecie i stałym $\alpha=1$.

## 10.1. Skąd bierze się granica 2

Ograniczenie z rozdziału 9 daje tylko górną granicę ilorazu. Dla dolnej przedstawić argument z [projektu „Limit 2”, §1 i §13](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/limit-two/PL/main.tex). Zbyt niski poziom całkowania ogranicza dopuszczalną liczbę zer w układzie Czebyszewa. Analiza transformaty Mellina prowadzi w tym projekcie do większej liczby zmian znaku. Przy poprawności tych oszacowań od pewnego rzędu
$$
2-\frac{3}{\sqrt{\log\log r}}\le\frac{m(r)}r\le2
\quad\Longrightarrow\quad
\lim_{r\to\infty}\frac{m(r)}r=2.
$$
To droga do granicy niezależna od dokładnej stałej w rozwinięciu deficytu. W krótkiej wersji tekstu granicę można również wyprowadzić z §10.2.

## 10.2. Ile całkowań oszczędzamy

Niech $\Delta_r=2r-m(r)$ i $L_r=\log r-\log\log r-\log\pi$. Dla każdego ustalonego $\eta>0$ i dostatecznie dużych $r$ zestawić dwa oszacowania
$$
\underbrace{\frac{2r}{L_r+1+\eta}\le\Delta_r}_{\text{Deficyt I}}
\qquad\text{oraz}\qquad
\underbrace{\Delta_r\le\frac{2r}{L_r+1-\eta}}_{\text{Deficyt II}}.
$$
[Część I, §10, Wniosek 2](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/deficit-asymptotics/Dowod_deficytu.tex) dostarcza poziomu wystarczającego. [Część II, §1, wzór (1)](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/deficit-asymptotics/Tempo.tex) wyklucza zbyt niski poziom. Po przyjęciu obu argumentów
$$
\frac{2r}{\Delta_r}=\log r-\log\log r+1-\log\pi+o(1),
\qquad\Delta_r\sim\frac{2r}{\log r}.
$$

> **Interpretacja.** Liczba oszczędzonych całkowań rośnie bez ograniczenia, choć ich udział w $2r$ maleje do zera. To wyjaśnia, dlaczego dodatni deficyt i granica 2 są zgodne.

## 10.3. Status dowodów

Wyniki asymptotyczne przedstawić jako projekty do audytu. [Porównanie teorii alfa, §3](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/AUDYT_1_8.md) sprawdza zgodność współczynników. Przejście $\alpha\downarrow1$ w formule dla $\alpha>1$ nie dowodzi wyniku w punkcie 1. [PR #239](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/239) dotyczy osobnej formalizacji.

---

# 11.1. Stabilność minimum po obcięciu thety

Ile informacji o pełnej thecie dają dwa pierwsze składniki? Dla $\alpha=1$ porównujemy $\Phi_{12}=\Phi_1+\Phi_2$ z $\Phi=\sum_{j\ge1}\Phi_j$. Zachowujemy znak różnicy
$$
d(r)=m_\Phi(r)-m_{12}(r).
$$
Gdy $d(r)>0$, po dołączeniu ogona potrzeba więcej całkowań. Gdy $d(r)<0$, ogon pomaga.

## Od wspólnego deficytu do dwóch hipotez

Z Alfa_III_theta.pdf, rozdz. 1–9 i 12, odtworzyć dowód granicy 2 dla pary i porównać go z rozdziałem 10. Oba projekty dowodów prowadzą dla $f\in\{\Phi_{12},\Phi\}$ do wzoru
$$
\frac{2r}{2r-m_f(r)}=\log r-\log\log r+1-\log\pi+o(1).
$$
Błąd po odwróceniu wzoru może nadal przekraczać wiele całkowań. Aby porównać minima z dokładnością do jednej liczby całkowitej, trzeba zbadać znaki wyznaczników na sąsiednich poziomach.

- **Wersja słabsza.** Dla wszystkich dostatecznie dużych $r$ zachodzi $|d(r)|\le2$. Przedstawić argument z Alfa_IV.pdf wraz z założeniami analitycznymi części III. Próg początkowy pozostaje niejawny.
- **Silna hipoteza.** Dla wszystkich dostatecznie dużych $r$ zachodzi $|d(r)|\le1$. Otwarta pozostaje zarówno ta teza, jak i mocniejsza wersja dla każdego $r\ge1$.

## Co rozstrzygają certyfikaty

Z Alfa_VI.pdf przytoczyć wyniki arytmetyki przedziałowej dla oryginalnych parametrów, niezależne od asymptotyki.
$$
d(r)=\begin{cases}
+1 & 48\le r\le50,\\
-1 & 75\le r\le79,\\
0 & \text{dla pozostałych }r\text{ od 1 do 81}.
\end{cases}
$$
W 73 rzędach minima są równe. We wszystkich ośmiu pozostałych już trzy składniki dają minimum pełnej sumy. Pokazać oba kierunki zmiany i wyjaśnić, dlaczego skończona tabela nie wypełnia luki do niejawnego progu.

---

# 11.2. Jak często ogon zmienia minimum

> **Główny wynik warunkowy rozdziału.** Przy założeniach analitycznych części III i IV dla $\alpha=1$ odsetek rzędów, w których dwa składniki dają dokładnie to samo minimum co pełna theta, dąży do 100%.

## Dwa rodzaje wyjątków

Niech $N_1(R)$ liczy rzędy $r\le R$ z $d(r)\ne0$, a $N_2(R)$ rzędy z $|d(r)|=2$. Z Alfa_VI.pdf wyprowadzić dla każdego $\varepsilon>0$ i dostatecznie dużego $R$
$$
N_1(R)\le\exp\!\big((\log R)^{95/96}\big),\qquad
N_2(R)\le C_\varepsilon(\log R)^{13/7+\varepsilon}.
$$
Pierwsze oszacowanie daje $N_1(R)/R\to0$. Drugie, wraz z wersją słabszą, ogranicza liczbę naruszeń silnej hipotezy poza skończonym początkiem. Obie prawe strony rosną. Nawet przy gęstości wyjątków równej zeru może ich być nieskończenie wiele.

## Co pozostaje do rozstrzygnięcia

Pokazać redukcję z Alfa_IV.pdf. Dla dużych rzędów ewentualna różnica dwóch całkowań występuje parami kolejnych rzędów. Wypisać cztery warunki znaku w $t=0$ i wyjaśnić, jak blisko punktu o współrzędnych całkowitych musi przejść krzywa progów. Otwarte pozostaje wykluczenie takich wyjątków dla oryginalnych wag.

## Co zmienia wykładnik

Dla $d_\alpha=m_{\Phi,\alpha}-m_{12,\alpha}$ zestawić certyfikowane przykłady z Alfa_VII.pdf, Alfa_VIII.pdf, Alfa_IX.pdf i Alfa_X.pdf.
$$
\begin{array}{c|rrrr}
(\alpha,r)&(1/2,3)&(3/2,100)&(5/2,5)&(4,4)\\ \hline
m_{12,\alpha}&4&201&6&3\\
m_{\Phi,\alpha}&0&120&2&0\\
d_\alpha&-4&-81&-4&-3
\end{array}
$$
Przykłady obalają wspólne ograniczenie 2 dla wszystkich $\alpha,r$. Dla ustalonego całkowitego $\alpha\ge2$ omówić osobno warunkowe ograniczenie 2 od pewnego rzędu z [XXV, (25.4)](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXV.md). 

Dla $\alpha>1/2$, $2\alpha\notin\mathbb Z$ projekt [XXXVIII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XXXVIII.md) (38.9) daje $-d_\alpha(r)\sim\alpha\log r/\log\log r$. Nawet przy wspólnej granicy 2 różnica może więc rosnąć bez ograniczenia.

---

# Jak przygotować manuskrypt

## Kolejność składania materiału

1. **Rozdziały 1–2.** Zestawić ujemny świadek dla $\Phi$ z dodatnim podpisanym wyznacznikiem dla $I\Phi$. Przenieść pełną treść twierdzenia z Lean. Sprawdzić normalizację, zakres momentów i zgodność $SR_r$ z $RR_r$.
2. **Rozdziały 3–4.** Sprawdzić twierdzenia 1–4, obie drogi do istnienia i [eliminację](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CLXXXI.md). Przy G05 rozdzielić zmianę funkcji przy ustalonym rzędzie od konstrukcji jednej funkcji dla wszystkich rzędów.
3. **Rozdziały 5–6.** Dla każdego wiersza twierdzenia 5 sprawdzić oba kierunki oszacowania. Osobno uzasadnić przypadki Sry i Nuttalla. Przy progu krytycznym zaznaczyć, gdzie wolno zmieniać wykładnik wraz z rzędem.
4. **Rozdziały 7–8.** Rozdzielić gęstość naturalną i częstość ważoną. Zweryfikować zależności C6, próg (237.4) i stałe potrzebne do zaokrąglenia.
5. **Rozdziały 9–10.** Oddzielić istnienie dla ustalonego rzędu, ograniczenie $2r$ dla każdego rzędu i asymptotykę. Uzasadnić wiersz 4 twierdzenia 5.
6. **Rozdziały 11–12.** Odtworzyć certyfikaty dla rzędów 1–81 i oba oszacowania wyjątków. Sprawdzić indeksy w lemacie o minorach i zakres każdego koloru mapy.

## Dodatki i materiały odtwarzalne

**Dodatek I.** Macierz normalizacji i instrukcja odtworzenia certyfikatu dla rzędu 5. Szczegóły oszacowań momentów, kontroli ogona i położenia progów. Dla twierdzenia 5 oraz A i B osobna tabela z zakresem parametrów, przyjętymi oszacowaniami i wnioskiem. Jeśli nie da się wypisać kompletnych założeń danego wzoru, pozostawić go w notatkach roboczych.

**Dodatek II.** Pełna tabela z [CCXXXII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXXXII.md), świadectwa oraz instrukcja odtworzenia. Dołączyć źródła [testu dwóch wag](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/check_alfa_clxxx.py), [11 minimów](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/check_alfa_cxcvi.py) i [138 znaków](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/check_alfa_c_228_232.js). Wskazać, które kroki sprawdza kod, a które wynikają z dowodu.

## Granice publikacji

[C4 i C5](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/DYSKUSJA_C.md) zajmą jeden akapit dyskusji. Przy zerze na brzegu trzeba rozpoznać pierwszy niezerowy wyraz, a we wnętrzu odróżnić dotknięcie od zmiany znaku. Przygotowanie publikacji nie wymaga rozwiązania tych dwóch pytań. Wnioski o całym obszarze $D(n,r)$ i o RH pozostają poza zakresem.

**Kryterium gotowości.** Każdy kolor mapy musi mieć wskazany dowód. Czytelnik powinien móc przejść od kongruencji do dolnego trójkąta bez założenia granicy 2 ani przyjęcia Deficytu II.

---

# 12. Dolna część mapy $D(n,r)$

**Ostatnia teza artykułu.** Przy osi poziomej $n$ i pionowej $r$ uzyskujemy ścisłą dodatniość w całym dolnym trójkącie razem z przekątną, bez założenia RH.
$$
\boxed{n\ge r\ge1\quad\Longrightarrow\quad D(n,r)>0.}
$$

## 12.1. Od pochodnych do momentów

Dla $j\ge0$ kładziemy $\beta_j=\Psi_{2j+1}(0)=\int_0^\infty t^{2j}\Phi(t)\,dt/(2j)!$, a dla $j<0$ przyjmujemy $\beta_j=0$. Wtedy
$$
D(n,r)=\det[\beta_{n+j-i}]_{0\le i,j<r}.
$$
Wprowadzić ciąg $b_j=\Psi_{j+1}(0)$ dla $j\ge0$ i $b_{-j}=(-1)^{j-1}\Phi^{(j-1)}(0)$ dla $j\ge1$. Parzystość daje $b_{2j}=\beta_j$. W macierzy $[b_{2n+j-i}]_{0\le i,j\le2r-2}$ wybieramy parzyste wiersze i kolumny. Blok kolejnych $p$ wierszy i kolumn o wpisach $b_{\ell+j-i}$ ma przy $m=\ell+p\ge0$ wyznacznik $T_{p,m}(0)$. Aby to zobaczyć, odwracamy kolumny. Ich odwrócenie daje znak $(-1)^{p(p-1)/2}$, a czynniki $(-1)^i$ i $(-1)^j$ z różniczkowania znoszą się w wyznaczniku.

Dwukrotne użycie lematu o minorach z noty o przekątnej sprowadza znak, dla $r\le2n+1$, do warunku wystarczającego
$$
T_{p,m}(0)>0\qquad
(1\le p\le r,\quad 2n+1-r+p\le m\le 2n+2r-1).
$$
Gdy $n\ge r$, dolny koniec jest co najmniej $2p+1$. Ścisłe znaki na poziomie $2p$ z rozdziału 9 i ich dziedziczenie z [lematu 1.1](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/linear-bounds/PL/main.tex) wystarczają. Tak odzyskujemy twierdzenie 6.2. Sama nierówność dla minimum w słabej konwencji nie zastępuje kontroli znaku w zerze.

## Przykład zamykający argument

Dla $n=r=5$ test wymaga na poziomie $p=5$ znaków od $m=11$ do $19$. Mamy je od $m=10$ z twierdzenia ogólnego. Dla $1\le p<5$ dolny koniec $6+p$ także przekracza $2p$. Dostajemy $D(5,5)>0$.

Wynik $m_\Phi(5)=1$ z początku artykułu i dodatniość $D(5,5)$ dotyczą innych wyznaczników. Łączy je kontrola znaków dla tego samego jądra i różnych poziomów całkowania.

---

# 12.2. Mapa dodatniości i rola deficytu

**Jak czytać wykres.** W prawo rośnie indeks momentu $n$, w górę rozmiar macierzy $r$. Poniżej prostej $r=n$ oraz na niej wszystkie pary spełniają warunek z rozdziału 9 i lematu o minorach. Drugi wykres przedstawia rozszerzenie w skali asymptotycznej.

Tuż nad przekątną, dla $n=r-1$, w tym teście pozostaje tylko $T_{r,2r-1}(0)>0$. Używając ścisłych znaków z Deficytu I, nota rozszerza obszar dla każdego $\delta>0$ i dostatecznie dużych $n$ do
$$
r\le n+\left\lfloor\frac{n}{\log n-\log\log n-\log\pi+\delta}\right\rfloor .
$$
**Skąd bierze się pas?** Część I daje na poziomie $2q$ ścisłe znaki do rozmiaru $q+\lfloor q/L_\delta(q)\rfloor$, gdzie $L_\delta(x)=\log x-\log\log x-\log\pi+\delta$. Dla każdego $p\le r$ wybrać $q=n-\lfloor(r-p)/2\rfloor$. Wtedy $2q$ jest największym parzystym poziomem nieprzekraczającym $2n+1-r+p$. Rachunek z noty pokazuje, że taki $q$ wystarcza jednocześnie dla wszystkich potrzebnych rozmiarów.

Ten dodatkowy pas wymaga audytu przejścia do minorów i nie ma jawnego początku. W dokumentacji wykresu należy odróżnić go od dolnego trójkąta obowiązującego dla wszystkich rzędów.

**Podpis pod mapą.** Niebieski oznacza $n\ge r$. Turkusowy oznacza dodatkowy pas dla dużych indeksów. Drugi panel jest schematem bez skali liczbowej. Biel oznacza brak wniosku z tych dwóch argumentów. Inne metody mogą obejmować część białego obszaru.

> **Wniosek końcowy.** Oszczędność na liczbie całkowań ma konkretny skutek dla wyznaczników momentów. Przy dużym $n$ prowadzi do objęcia dodatkowych rzędów ponad przekątną w liczbie rzędu $n/\log n$.
