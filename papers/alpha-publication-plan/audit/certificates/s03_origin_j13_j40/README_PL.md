# S03/R — ścisły audyt w punkcie `t=0`, pełna theta, `α=3/2`, `r=100`, `m=120`, rzędy `j=13…40`

**Wynik wykonany 2026-12-19:** wszystkie 28 podpisanych wyznaczników zostały rozstrzygnięte dodatnio w `t=0` przez kierunkową arytmetykę przedziałową oraz niezależną arytmetykę całkowitoliczbową. Nie badano `j=41…100`, żadnego `t>0`, półosi ani pary.

## A. Dokładna definicja bez obcięcia theta

Niech

\[
 x_n(u)=\pi n^2e^{4u},\quad
 \Phi(u)=\sum_{n\ge1}e^u x_n(u)(2x_n(u)-3)e^{-x_n(u)},\quad f(s)=\Phi(s^{3/2}).
\]

Dla `q=42,…,120` bierzemy **pełne** momenty

\[
J_q=\int_0^\infty s^{q-1}f(s)\,ds,\qquad M_q=\frac{J_q}{(q-1)!}.
\]

Jeśli `g=I^120 f` i `Ih(t)=∫_t^∞h(s)ds`, to dla `0≤a,b≤39` zachodzi `a+b≤78<120`, a więc dokładnie

\[
H_{ab}=(-1)^{a+b}g^{(a+b)}(0)=M_{120-a-b}.
\]

Weryfikowane nierówności to

\[
(-1)^{j(j-1)/2}\det(H_{ab})_{a,b=0}^{j-1}>0\quad (13\le j\le40).
\]

Nie potrzeba pochodnych `f` ani symetrii Jacobiego, gdyż `a+b<120`.

## B. Konstrukcja 79 przedziałów momentów

`produce.py` wykonuje **od zera** obliczenia tej samej rodziny co wcześniejsze certyfikaty j=3…12: osłonięte węzły i wagi Gaussa–Legendre'a, obliczenia `mpmath.iv`, pełne ogony analityczne. Zwiększony rząd kwadratury to `112`, precyzja `iv.dps=310`, a liczba paneli `160`.

- **Węzły i wagi:** każdy z 112 węzłów `P_112` mieści się w osobnym dyadycznym przedziale długości `3·2^-650`; przeciwne znaki na końcach potwierdza rekurencja Legendre'a liczona dokładnymi całkowitymi liczbami. Odwrotność mianownika we wzorze na wagę jest przedziałowo dodatnia. Dokładne kwadratury Gaussa są dodatnie i mają sumę wag równą długości panelu.
- **Podział:** 9 powłok dyadycznych `[2^-k,2^(-k+1)]`, `k=12,…,4`, po 8 paneli każda (72 panele); oraz 88 paneli równej długości `1/64` na `[1/8,3/2]`. Łącznie 160 paneli pokrywa dokładnie `[2^-12,3/2]`. Dla każdego panelu promień analityczności `ρ=min(c/2,1/16)` i półdługość panelu `h` spełniają dokładnie `h/ρ≤1/8`.
- **Ogon theta:** suma po `1≤n≤15` jest wyliczona, natomiast `\sum_{n≥16}\Phi_n(s^{3/2})` jest dodana w kierunku `[0,2^-1000]` w **każdym** rzeczywistym węźle. Nie zastępujemy pełnej theta sumą dwóch składników.
- **Błąd Gaussa:** dla wszystkich `42≤q≤120` po zsumowaniu paneli oszacowanie bezwzględne jest `<2^-575`.
- **Dolny odcinek:** `0≤∫_0^(2^-12) s^(q-1)f(s)ds < 2^(-12q)/q`.
- **Górny ogon:** `0≤∫_(3/2)^∞ s^(q-1)f(s)ds<2^-1900`.

### Uzasadnienie analityczne osłon

**Ogon theta.** Dla `u≥0`, `a_n=πn²`, `x_n=a_ne^{4u}≥a_n>3`, funkcja `e^u x_n²e^{-x_n}` jest malejąca (pochodna jej logarytmu po `u` równa się `9−4x_n<0`). Stąd

\[
0<\Phi_n(u)<2\pi^2 n^4 e^{-\pi n^2}<20 n^4e^{-3.1n^2}.
\]

Dla `n≥16` mamy `n⁴≤e^(n²/10)` (funkcja `n²/10−4log n` rośnie dla `n≥16` i jest dodatnia w `n=16`), a więc `Φ_n(u)<20e^{-3n²}`. Ostatecznie

\[
0<\sum_{n\ge16}\Phi_n(u)<40e^{-768}<2^{-1000}.
\]

Ostatnia nierówność wynika z `e>8/3` i jest sprawdzona dokładnie w `verify_bounds.py` oraz `produce.py`.

**Dolny odcinek.** Z analogicznej osłony `0<Φ(u)<20\sum_{n≥1}n⁴e^{-πn²}`; dla `n≥2` wykorzystujemy `n⁴≤e^{n²}` i `π>3`, co daje `\sum_{n≥2}n⁴e^{-πn²}≤2e^{-8}<1/1000`. Dla `n=1` mamy `e^{-π}<1/22`. Ponieważ `20(1/22+1/1000)<1`, otrzymujemy `0<Φ(u)<1` dla `u≥0`.

**Błąd Gaussa.** Na dysku `|z-c|≤ρ` wybieramy gałąź holomorficzną `u=z^{3/2}`. Wszystkie dyski leżą w `Re z>0`, zatem `Re u>0`, a przez pionowy odcinek od `Re z` do `z` uzyskujemy `|Im u|≤15ρ/8≤15/128<1/8`. Zatem `Re x_n(u)>|x_n(u)|/2`, ponieważ `|4Im u|<1/2` i `cos(1/2)>1/2`. Ponadto `|u|<2`, a dla `y≥0` zachodzi `(2y²+3y)e^{-y/4}<64`. Dostajemy

\[
|\Phi(z^{3/2})|<8\cdot64\sum_{n≥1}e^{-3n²/4}<2^9.
\]

Gdyż `|z|<25/16` i `q≤120`, mamy `|z^{q-1}Φ(z^{3/2})|<2^90`. Ucinając szereg Taylora do stopnia `2·112−1=223` i używając dokładności kwadratury Gaussa dla wielomianów do tego stopnia, otrzymujemy błąd na całym `[2^-12,3/2]` mniejszy niż

\[
4\cdot2^{90}(1/8)^{224}=2^{-580}<2^{-575}.
\]

Powyższe uwzględnia błąd **całki i sumy kwadraturowej**, ze wspólnym ograniczeniem Cauchy'ego; nie zakłada znaku poszukiwanego wyznacznika.

**Górny ogon.** Dla `s≥3/2`, `u=s^{3/2}≥7/4` i `x_n≥3e^7n²>3000n²`. Dla każdego składnika pochodna logarytmu funkcji `s^{q-1}Φ_n(s^{3/2})` jest nie większa niż

\[
\frac{q-1}{s}+\frac32\sqrt{s}\left(5+\frac{8x_n}{2x_n-3}-4x_n\right)<-1.
\]

Ponadto `Φ((3/2)^{3/2})<16e^{-1500}` (z `2x²e^{-x/2}<1` dla `x≥3000` i sumy gaussowskiej). Dlatego ogon jest mniejszy od `2^74e^{-1500}<2^{-1900}`. Nierówności z liczbami wymiernymi i `e>8/3` są skontrolowane w `verify_bounds.py`.

**Inkluzje danych:** `J_q` dla wszystkich `q=42,…,120` leżą między końcami całkowitymi `l_q/2^1040` i `u_q/2^1040` zapisanymi w `certificate.json`. Poza dowiedzionymi nierównościami analitycznymi obliczenie przyjmuje poprawność kierunkowego zaokrąglania funkcji elementarnych backendu **`mpmath.iv` 1.3.0**, w tym pierwiastków, exp i π. Wszystkie późniejsze działania walidatora są dokładne i nie wymagają `mpmath`.

## C. Skalowanie i dokładna kongruencja

Dla `0≤i,j≤39` konstruujemy `A=2^100·119!·D H_40 D`, gdzie `D=diag(2^(-8i))`. Wówczas

\[
 A_{ij}=\frac{119!}{(119-i-j)!}\cdot 2^{100-8(i+j)}J_{120-i-j}.
\]

Na podstawie `certificate.json` dostajemy całkowite końce przedziałów `A_ij∈[L_{i+j},U_{i+j}]/2^1564`. Zaokrąglony środek `c_k=⌊(L_k+U_k)/2⌋` oraz promień `r_k=max(c_k−L_k,U_k−c_k)` pozostają dokładnymi liczbami całkowitymi.

Rozkład LDL macierzy środkowej jest tylko **niedowodowym generatorem** dolnotrójkątnej macierzy `Q` z licznikami całkowitymi i wspólnym mianownikiem `2^500`. Dodatnie elementy jej przekątnej są sprawdzane bez zaokrągleń. Weryfikator wylicza `S=Q A Q^T` i dla każdej pary `i,j` dokładną inkluzję

\[
2^{2564}S_{ij}\in[C_{ij}-R_{ij},C_{ij}+R_{ij}],
\]

\[
C_{ij}=\sum_{a\le i,b\le j}Q_{ia}Q_{jb}c_{a+b},\quad
R_{ij}=\sum_{a\le i,b\le j}|Q_{ia}Q_{jb}|r_{a+b}.
\]

Tutaj `Q_ia` oznacza **całkowity licznik**. `verify_exact.py` odtwarza te sumy od nowa i sprawdza **każdy** prefiks `j=1,…,40` osobno. Dla każdego wiersza prefiksu sprawdza dodatniość dokładnej dolnej granicy marginesu:

\[
\delta_{i,j}=(-1)^i C_{ii}-R_{ii}-\sum_{k<j,k\ne i}(|C_{ik}|+R_{ik})>0.
\]

W wykonanym logu dla wszystkich `j=13,…,40` minimum jest silniejsze niż `\delta_{i,j}/2^2564>9/10`. Dla całej macierzy rzędu 40 walidator uzyskał jeszcze mocniejsze **dokładne** ograniczenia: najmniejszy znormalizowany margines jest większy niż `1−2^-299`, największy promień elementu kongruencji jest mniejszy niż `2^-300`, a największa osłona pozadiagonalna mniejsza niż `2^-301`. W ten sposób przyjęta precyzja jest skontrolowana względem rzeczywistej reszty, nie wyłącznie względem przybliżonych pivotów. Ścisła dominacja diagonalna (również po ciągłym wyłączaniu pozycji pozadiagonalnych) dowodzi, że `sign(det S_j)=(-1)^{j(j−1)/2}`. Każde `Q_j` jest odwracalne, więc `det S_j = det(Q_j)^2 det(A_j)`; zaś `A_j` różni się od `H_j` wyłącznie dodatnim skalowaniem i dodatnią kongruencją diagonalną. To dowodzi deklaracji.

## D. Reprodukcja w czystym Pythonie

Rozpakuj archiwum, zainstaluj `mpmath==1.3.0`, uruchom w katalogu archiwum:

```bash
python -u produce.py > produce_recomputed.log 2>&1
python -u verify_bounds.py
python -u verify_exact.py
sha256sum -c SHA256SUMS
```

`produce.py` regeneruje `certificate.json` za pomocą obliczeń mpmath; `verify_exact.py` wymaga tylko standardowej biblioteki i weryfikuje dokładną kongruencję. `verify_bounds.py` sprawdza wymierne nierówności liczbowe w dowodzie. Archiwum zawiera też **logi z rzeczywistego wykonania**, wejściowe przedziały 79 momentów, samą macierz `Q`, skrypty i sumy SHA256. Po ponownym wygenerowaniu certyfikatu suma SHA256 danych może różnić się między wersjami backendu; walidacja **nie porównuje gotowego hasha z tezą**, tylko od początku liczy nierówności.

`SHA256SUMS` dokumentuje **dostarczony pakiet**, więc po samodzielnym ponownym wygenerowaniu `certificate.json` nie trzeba wymagać zgodności bitowej z dostarczonym plikiem — wymagane jest ponowne przejście `verify_exact.py`.

## E. Granica wyniku

**Potwierdzono dokładnie rzędy `j=13,…,40` przy `t=0`.** Rzędy `41,…,100`, dodatnie `t`, pokrycie `[0,1]`, półprosta i deklaracja minimum `m=120` nie są przedmiotem tego certyfikatu.
