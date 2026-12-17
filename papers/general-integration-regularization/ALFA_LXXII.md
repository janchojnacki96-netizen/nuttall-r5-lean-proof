# Alfa LXXII · kiedy wystarcza sam rząd r i jak często powtarzają się minima

17 grudnia 2026 · [Punkty 1 i 7](STATUS.md#kolejnosc) · [Kandydaci](ALFA_LXXI.md) · [Porównanie wag](ALFA_LXXIII.md) · [Testy](check_alfa_lxx_lxxii.py)

**Projekt twierdzenia.** Przyjmujemy klasę XL.1 i wnioski LXV oraz LXX. Piszemy $m_0=m_0(r)$ dla progu z amplitudą (65.2) oraz
$$
 \tau_r=\mathcal T_*(r,q_0,0),\qquad S_r=\lceil m_0(r)\rceil .
$$
Dla zbioru rzędów o gęstości naturalnej 1 otrzymujemy
$$
 m_f(r)=
 \begin{cases}
 S_r,& k\text{ nieparzyste},\\
 S_r,& k\text{ parzyste i }(-1)^r\cos\tau_r<0,\\
 S_r-1,& k\text{ parzyste i }(-1)^r\cos\tau_r>0 .
 \end{cases}
\tag{72.1}
$$
Dla parzystych $k$ każda z dwóch możliwości ma częstość $1/2$. W szczególności liczby $m_f(r+1)-m_f(r)$ mają dla parzystych $k$ częstości $1/2$ dla 0 i $1/2$ dla 2. Dla nieparzystych $k$ wartość 1 ma częstość 1. To wyniki dla pojedynczej wagi. Statystyki theta z XLIII dotyczą innych parametrów i innego mechanizmu.

## 1. Reguła z wyłączonymi wąskimi pasami

Piszmy $B=B_0$, $\varepsilon=\varepsilon(q_0,0)$, $h=2+2\varepsilon-r/q_0$ oraz $\eta=5\log B/B$. Dla każdego dostatecznie dużego $r$ wystarczą
$$
 \operatorname{dist}(m_0,\mathbb Z)\ge\eta,
 \qquad |\cos\tau_r|\ge 1/B\quad\text{tylko przy parzystym }k.
\tag{72.2}
$$
Wtedy $U=S_r$, a przy nieparzystym $k$ obie strony (65.3) dają $S_r$.

Przy parzystym $k$ dla rozmiaru $p=r$ i poziomu $m=S_r-1$ oraz dla $p=r-1$, $m=S_r-2$ mamy z (70.4) $B^4\le R_z\le e^{2B}$. Zmiana fazy bez $\pi p$ od $(r,q_0,0)$ do obu par jest $O(\varepsilon)$ przez (65.4) i osłony w §2. W (70.5) kąt zmienia się o dalsze $O(\varepsilon B)=o(1/B)$ w całym oknie. Dla dodatniego początkowego znaku cosinusa z parzystością rozmiaru wszystkie trzy jawne składniki dają razem co najmniej 1. Dla ujemnego wybieramy $s=v\Re T_*=\log(R_z/(2B))$. Jest to punkt okna i wtedy
$$
 1+2\Re(Z e^{-v T_*})+\delta_*R_z^2 e^{-2s}
 \le 1-4+o(1)
$$
przez (71.2). Zatem przy ujemnym znaku dla $r$ mamy $m_f(r)>S_r-1$ za sprawą samego $p=r$. Przy dodatnim wszystkie rozmiary przechodzą na tym poziomie przez LXX §4, lecz $p=r-1$ wyklucza poziom $S_r-2$. Co więcej, w drugim przypadku na $S_r-2$ sam $p=r$ ma znak dodatni w całym oknie i poza nim, bo jego kąt też zmienił się tylko o $O(\varepsilon B)$, a w (70.5) nie trzeba ograniczenia $R_z\le e^{2B}$ dla dodatniego cosinusa. Tak więc w tej połowie rzędów badanie wyłącznie największego wrońskianu wskazałoby wystarczalność zbyt niskiego poziomu.

## 2. Dwie prędkości i ich niemal dokładne pokrywanie się

Do różniczkowania traktujemy $r$ jako rzeczywiste. Progi i fazy są funkcjami skalarnymi, bez czynnika $(-1)^r$. Wzdłuż (65.2) zachodzi
$$
 m_0'=1-\varepsilon+h/2+O(\varepsilon^2 B),\qquad
 \tau_r'=-\pi\varepsilon+O(\varepsilon^2 B^2)
       \quad(k\text{ parzyste w drugim wzorze}).
\tag{72.3}
$$
Podajemy dokładność większą od potrzebnej do (72.1), żeby rozdzielić dwie prawie zależne fazy.

Przy stałych $\lambda,\theta=0$ funkcja $F_*$ zależy od $\log q$ wyłącznie przez $\varepsilon=1/(kL)$, $q\,d\varepsilon/dq=O(\varepsilon^2)$. W zespolonym dysku zmiany $\varepsilon$ o $c h$ przy stałym $\lambda$ pozostaje $F_*=2i\phi+O(\varepsilon B)$ z LXV §1. Istotnie w (39.2) zmiana $2+2\varepsilon-\lambda$ ma moduł $\le 2c h$, obwód pozostaje stały w tym dysku. Rozwinięcie $H_L$ wraz z resztą $O(\varepsilon^2)$ w $V'$ jest holomorficzne w $1/L=k\varepsilon$ na tym obwodzie. Obowiązuje ta sama kontrakcja LVII §4 w skalach $\varepsilon B,h$, a w karcie przy $w_c$ rozwiązania obu równań siodeł są holomorficzne po podzieleniu drugiego przez $\varepsilon$. W tych zmianach nie kontynuujemy całek z wielkim parametrem $q$. Z Cauchy'ego
$$
 \partial_{\log q}F_*\big|_\lambda=O(\varepsilon^2 B^2).
$$
Na progu $\Re F_*=O((\log q)/q)$, a pochodne logarytmu $D_*$ kosztują tylko potęgę $1/\varepsilon$. Wobec $\Re F_{*,\lambda}\sim B$ różniczkowanie (65.2) daje
$$
 0=\Re F_{*,\lambda}\left(1-\lambda m_0'/2\right)
 + (m_0'/2)\Re(F_*+\partial_{\log q}F_*|_\lambda)+q^{-1+o(1)} .
$$
Pochodna $m_0'$ jest ograniczona z (65.5). Dostajemy $m_0'=2/\lambda+O(\varepsilon^2 B)$, czyli pierwszy wzór w (72.3).

Przy parzystym $k$ zachodzi $\Im F_*=-2\pi\varepsilon+O(\varepsilon^2)$. Aby to sprawdzić, bierzemy $w=2$ zamiast $w_*$ z błędem $O(\varepsilon^2)$ przez stacjonarność. Na osi $P$ jest rzeczywiste, $2\Im x_*=-2\pi\varepsilon+O(\varepsilon^2)$ i $\varepsilon\Im e^{z_*}=O(\varepsilon^2)$. Dla $\tau_r'$ mamy analogiczny do poprzedniego wzór z prawą stroną w części urojonej. Ponieważ $\Im F_{*,\lambda}=O(\varepsilon)$ z (65.4), otrzymujemy drugi wzór. Przy zmianie $m,p$ o $O(1)$ bez związku z krzywą również obie pochodne fazy są $O(\varepsilon)$, z tych samych wzorów.

## 3. Rozkład na okręgu i na torusie

Dla wszystkich $k$ ułamek $\{m_0(r)\}$ jest rozłożony jednostajnie, również osobno w obu klasach parzystości $r$. Przy parzystym $k$ na każdej z tych klas mamy nawet wspólny rozkład jednostajny
$$
 \left(\{m_0(r)\},\ \{\tau_r/(2\pi)\}\right)
             \quad\text{na }[0,1)^2 .
\tag{72.4}
$$
Uzasadniamy to dla $N\le r\le 2N$. Dla ustalonych całkowitych $j,l$ nie obu zerowych przyjmijmy
$X(r)=j(m_0(r)-r)+l\tau_r/(2\pi)$, dla nieparzystego $k$ tylko $l=0$. Z (72.3)
$$
 X'=-(j+l/2)\varepsilon+jh/2+O_{j,l}(\varepsilon^2 B^2).
$$
Jeśli $2j+l\ne0$, pochodna jest asymptotycznie stałą niezerową razy $1/\log N$. W razie dokładnego skasowania $j\ne0$ i pozostaje $j h/2$ z błędem względnym $o(1)$, bo $h\sim H_k\varepsilon/B$. Wówczas pochodna jest asymptotycznie stałą niezerową razy $1/(\log N\log\log N)$. Granice są jednostajne na bloku dzięki (65.2). Sam wyraz $-\varepsilon$ nie wystarczyłby do (72.4).

W obu przypadkach dla kroku 1 lub 2 kolejne przyrosty mają stały znak oraz moduł $d_N(1+o(1))$ jednostajnie, $d_N\to0$, $N d_N\to\infty$. Na każdym pełnym przejściu od liczby całkowitej do następnej średnia $e^{2\pi i X(r)}$ dąży do zera przez sumy Riemanna. Dwa niepełne przejścia zajmują $O(1/d_N)=o(N)$ punktów. To daje zanik średniej dla każdego niezerowego modu Fouriera. Przybliżenie funkcji ciągłych przez wielomiany trygonometryczne i oszacowanie prostokątów z obu stron daje (72.4). Sumowanie bloków dwójkowych daje gęstość naturalną. W szczególności pasy (72.2) wykluczają $o(N)$ rzędów do $N$, przez najpierw ustaloną szerokość pasów, potem jej zmniejszenie.

## 4. Powtórzenia i błąd zaokrąglenia

Po odrzuceniu zbioru gęstości zero (72.2) zachodzi jednocześnie dla $r$ i $r+1$. Z (72.3) $S_{r+1}=S_r+1$ tamże, a przy parzystym $k$ znak samego $\cos\tau_r$ się nie zmienia. Znak z $(-1)^r$ się odwraca. Zatem przy parzystym $k$ prawie wszędzie przyrosty 0 i 2 występują naprzemiennie. Dla każdego ustalonego okna długości $n$ odsetek okien łamiących tę regułę dąży do 0. Nie wykluczamy nieskończenie wielu wyjątków.

Z (72.1) i (72.4) dostajemy również rozkład graniczny
$$
 m_f(r)-m_0(r)\quad\Longrightarrow\quad
 \begin{cases}
  \operatorname{Unif}[-1,1], & k\text{ parzyste},\\
  \operatorname{Unif}[0,1], & k\text{ nieparzyste}.
 \end{cases}
\tag{72.5}
$$
Rozkład oznacza częstości dla $1\le r\le N$ przy $N\to\infty$, z dowolnym uzupełnieniem początkowych brakujących progów. Dla potęg parzystych są to dwie równe części, zależnie od właściwej parzystości świadka. [LXXIII](ALFA_LXXIII.md) stosuje tę samą fazę do porównania dwóch wag.
