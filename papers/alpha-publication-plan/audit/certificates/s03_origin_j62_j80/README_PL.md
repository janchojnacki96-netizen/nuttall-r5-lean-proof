# S03/R · pełna theta, α=3/2, m=120, r=100 · weryfikacja wyłącznie w t=0, j=62…80

## Status i zakres

Rzeczywiście wykonana arytmetyka przedziałowa i **osobny całkowitoliczbowy walidator** potwierdzają

\[
(-1)^{j(j-1)/2}\det H_j(0)>0,\qquad j=62,\ldots,80.
\]

Żaden wniosek nie dotyczy t>0, półosi, j>80, dolnego świadka m=119 ani dokładnego minimum. Nie używano Lean, Lake, CI ani edycji repo. Generator tworzy jedynie propozycję dolnotrójkątnej macierzy Q; prawdziwym kryterium odbioru są dokładne nierówności sprawdzone niezależnie w `verify_exact.py`.

## 1. Definicje i szczególne pochodne

\[
\Phi(u)=\sum_{n=1}^{\infty} e^u x_n(u)(2x_n(u)-3)e^{-x_n(u)},\quad x_n(u)=\pi n^2e^{4u},
\quad f(t)=\Phi(t^{3/2}),\quad g=I^{120}f.
\]

\[
H_{ab}(0)=(-1)^{a+b}g^{(a+b)}(0),\quad 0\le a,b<80.
\]

Niech \(J_q=\int_0^\infty s^{q-1}f(s)\,ds\), \(M_q=J_q/(q-1)!\). Wpisy Hankela zależą tylko od \(k=a+b\):

\[
H_k=\begin{cases}
J_{120-k}/(119-k)!,&0\le k<120,\\
(-1)^q f^{(q)}(0),&k=120+q,\quad 0\le q\le38.
\end{cases}
\]

**Nie** stosujemy wzoru momentowego przy k≥120. W szczególności k=120 daje \(f(0)=\Phi(0)\), a k>120 — pochodne, których poprzedni certyfikat nie potrzebował.

Dla \(\vartheta(u)=\sum_{n\in\mathbb Z} e^{-\pi n^2e^{4u}}\) funkcja \(F(u)=e^u\vartheta(u)\) jest parzysta (transformacja Jacobiego), a \(\Phi(u)=(F''(u)-F(u))/16\). Stąd \(\Phi(u)=\sum_{\ell\ge0}a_{2\ell}u^{2\ell}\) i \(f(t)=\sum_{\ell\ge0}a_{2\ell}t^{3\ell}\). Ściśle:

\[
f^{(q)}(0)=\begin{cases}(3\ell)!a_{2\ell},&q=3\ell,\\0,&3\nmid q.\end{cases}
\]

Wymaganych 39 pochodnych \(q=0,\dots,38\) dzieli się na **13 niezerowych, osłoniętych przedziałami** (q=0,3,…,36) i **26 dokładnych zer**. Współczynniki a używają *pełnej* theta, bez pominięcia n≥40.

## 2. Wyliczenie współczynników i ścisły ogon Cauchy'ego

Dla \(A=\pi n^2\):

\[
\Phi_n(u)=(2A^2e^{9u}-3Ae^{5u})e^{-Ae^{4u}}.
\]

Jeśli \(e^{-Ae^{4u}}=\sum_{k\ge0}c_k(A)u^k\), to

\[
c_0=e^{-A},\qquad (k+1)c_{k+1}=-4A\sum_{h=0}^k\frac{4^h}{h!}c_{k-h}.
\]

Dla k≤24 generator wykonuje te tożsamości w `mpmath.iv` 1.3.0 przy 450 cyfrach i sumuje n=1…39. Ogon n≥40 jest osłonięty niezależnie. Na \(|u|\le1/8\) mamy

\[
|e^u|<2,\quad |x_n(u)|<6n^2,\quad \Re x_n(u)>\tfrac32n^2
\]

z elementarnych nierówności \(3<\pi<22/7\), \(e^{1/2}<5/3\), \(\cos(1/2)>7/8\). Zatem

\[
|\Phi_n(u)|\le180n^4e^{-3n^2/2}.
\]

Dla n≥40, \(n^4\le e^{n^2/2}\), więc

\[
\sup_{|u|\le1/8}\bigg|\sum_{n\ge40}\Phi_n(u)\bigg|
\le180\sum_{n\ge40}e^{-n^2}<360e^{-1600}<2^{-2200}.
\]

Ostatnia nierówność wynika z \(e>8/3\) oraz z dokładnego rachunku
`360*2**2200*3**1600 < 8**1600` w `verify_analytic_bounds.py`.
Cauchy na okręgu promienia \(\rho=1/8\) daje dla \(0\le\ell\le12\)

\[
|\Delta a_{2\ell}|<2^{-2200}8^{2\ell},\qquad
|\Delta f^{(3\ell)}(0)|<(3\ell)! 2^{-2200}8^{2\ell}<2^{-1950}.
\]

Taką **obustronną**, analitycznie uzasadnioną resztę dopisano do każdej niezerowej pochodnej; miejsca z q niepodzielnym przez 3 pozostają dokładnym zerem na mocy parzystości, nie wynikiem pomiaru. Wszystkie przedziały są zaokrąglane na zewnątrz do dzielnika \(2^{1200}\) i zapisane w `certificate.json` jako *tekstowe liczby całkowite*.

`verify_derivatives_independent.py` wykonuje **inny** wzór symboliczny: za pomocą liczb Stirlinga i wielomianów Toucharda \(T_j\):

\[
[u^k]e^{-Ae^{4u}}=\frac{e^{-A}4^k}{k!}T_k(-A),
\]

z którego odtwarza wszystkie 13 niezerowych pochodnych przy 520 cyfrach i sprawdza **zawieranie** nowych inkluzji w danych generatora, a także 26 dokładnych zer.

## 3. Rodzina 120 momentów: pełna theta i niepomijane ogony

Dane `moments_1_120.json` są dokładnymi przedziałami \(J_1,\ldots,J_{120}\), wraz ze źródłowymi metadanymi. Ich ponowne, samodzielne obliczenie umożliwia `produce_moments_1_120.py` (kopia źródłowego generatora poprzedniego zamkniętego podetapu), niezależnie od nowego kodu pochodnych. `verify_regenerated_moments.py` porównuje *wszystkie 120* momentów i osobny \(\Phi(0)\) po ponownej generacji.

Źródło: Gauss–Legendre rzędu 160; węzły dowiedzione znakiem dokładnego całkowitoliczbowego wielomianu Legendre’a, wagi osłonięte przez `iv`. 16 paneli szerokości 1/128 pokrywa [0,1/8], 88 paneli szerokości 1/64 pokrywa [1/8,3/2]. Na węzłach stosuje się 15 początkowych składników pełnej theta i ogon \([0,2^{-1000}]\), nie obcięcie do pary. Dla całego integrandu (również q=1) błąd kwadratury na przedziałach przy zerze jest <2^-1500, a na pozostałych panelach <2^-860. Dla [3/2,∞) używana jest dodatnia osłona ogona <2^-1900. Całość tworzy przedziały \([L_q,U_q]/2^{1200}\). Pełny argument analityczny (osłony w dyskach, modularność przy zerze, spadek logarytmiczny na ogonie) znajduje się także w źródłowym kodzie i jest przepisany w `MOMENT_METHOD_PL.md`.

**Model ścisłości numerycznej:** założona poprawność zaokrąglania na zewnątrz w `mpmath.iv` 1.3.0 dla arytmetyki, π, `exp` i `sqrt`. Samo końcowe rozstrzygnięcie znaku nie używa tej biblioteki — jest wykonane na standardowych liczbach całkowitych; poprawność ich danych wejściowych wymaga wskazanych analitycznych osłon i kierunkowej arytmetyki.

## 4. Kongruencja i walidator całkowitoliczbowy

Dla \(D=\operatorname{diag}(2^{-8i})\), \(i=0,\ldots,79\), definiujemy

\[
A=2^{100}119!\,DHD.
\]

Każda pozycja \(A_{ab}\) ma ścisłą inkluzję po przeskalowaniu do \(2^{-2364}\mathbb Z\); pochodne wchodzą bez skracania przez silnie momentów. Kandydatka \(Q\), dolnotrójkątna z dodatnią przekątną, ma elementy w \(2^{-850}\mathbb Z\). Jest wyznaczana numerycznie (LDL) tylko jako propozycja.

Niezależny `verify_exact.py`, bez importowania `mpmath`, oblicza na liczbach całkowitych środki \(C_{ij}\) i promienie \(R_{ij}\) przedziałów dla \(S=QAQ^{\mathsf T}\), wszystkie z mianownikiem \(2^{2364+1700}=2^{4064}\). Dla każdego prefiksu j=62,…,80 i każdego i<j sprawdza dosłownie

\[
\delta_{i,j}=(-1)^i C_{ii}-R_{ii}-\sum_{k<j,k\ne i}(|C_{ik}|+R_{ik})>0.
\]

Wykonany test wykazał dla każdej rangi nawet \(\delta_{i,j}>0.9\cdot2^{4064}\). Dla całego j=80 strata marginesu ma certyfikowane oszacowanie \(<2^{-299}\) w stosunku do jednostki. Podpisana macierz \(\operatorname{diag}((-1)^i)S_j\) jest ściśle diagonalnie dominująca z dodatnią diagonalą, więc ma dodatni wyznacznik (homotopia do dodatniej diagonalnej). Ponieważ \(Q_j\) jest odwracalna, \(\operatorname{sgn}\det S_j=\operatorname{sgn}\det H_j\), a ze znaku diagonalnego \(\prod_{i<j}(-1)^i\) wynika żądany podpis \(\sigma_j=(-1)^{j(j-1)/2}\).

**Ważne:** żaden znak pilota LDL nie jest traktowany jako dowód. Dokładne nierówności w `verify_exact.py` stanowią samodzielny ostatni krok dowodu opartego na danych przedziałowych.

## 5. Reprodukcja

Szybkie sprawdzenie istniejących danych:

```bash
python verify_analytic_bounds.py
python verify_moment_bounds.py
python verify_derivatives_independent.py
python verify_exact.py
sha256sum -c SHA256SUMS
```

Wszystkie powyższe weryfikatory zostały uruchomione. Reprodukcja danych pochodnych i Q:

```bash
python -u produce.py | tee produce_recomputed.log
python verify_exact.py
```

Pełna reprodukcja od zera momentów, w tym 160 dokładnie osłoniętych węzłów i 104 paneli:

```bash
python -u produce_moments_1_120.py --out regenerated_moments_61.json | tee produce_moments_recomputed.log
python verify_regenerated_moments.py
```

Następnie skrypt `RUN.sh` uruchamia weryfikatory. Wyniki certyfikatu i sumy kontrolne są podpisane w osobnym pliku. Zmiana backendu może zmienić dokładne cyfry krańców, wtedy certyfikat trzeba ponownie sprawdzić, nie zakładać równości sum kontrolnych.

**Koniec zakresu:** j=80, t=0. Następny nierozpatrzony indeks: j=81.
