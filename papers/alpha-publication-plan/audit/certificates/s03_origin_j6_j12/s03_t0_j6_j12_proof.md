# S03/R — certyfikat w punkcie t=0, α=3/2, r=100, m=120, rzędy j=6,...,12

## Zakres i twierdzenie

Tylko pełna theta (nie para), tylko `t=0`. Nie wyprowadzamy żadnego twierdzenia dla `j>12` ani dla `t>0`.

Niech

```
Φ(u) = Σ_{n=1}^∞ e^u x_n(u)(2 x_n(u)-3)e^{-x_n(u)},
x_n(u)=πn² exp(4u),  f(s)=Φ(s^(3/2)),  g=I^120 f,
J_q=∫_0^∞ s^(q-1) f(s) ds, M_q=J_q/(q-1)!.
```

Dla `0≤a,b≤11`, ponieważ `a+b≤22<120`, z reguły różniczkowania całkowania ogonowego mamy

```
(-1)^(a+b) g^(a+b)(0) = M_(120-a-b).
H_j = [M_(120-a-b)]_(0≤a,b<j).
σ_j=(-1)^(j(j-1)/2).
```

Wynik: `σ_j det(H_j)>0` dla `j=6,7,8,9,10,11,12`.

## Ścisłe osłony 23 momentów: ta sama rodzina co w certyfikacie j=3..5

Kod `s03_t0_j6_j12_rigorous.py` wykonuje **od podstaw** kwadraturę certyfikowaną dla `q=98..120`. Algorytm jest rozszerzeniem dokładnie tej samej rodziny co wcześniejsze `s03_t0_j3_j5_rigorous.py`: 72 panele, 48-punktowa kwadratura Gaussa–Legendre'a, węzły na przedziałach dyadycznych o mianowniku `2^190`, sumowane wyrazy `n=1..8` oraz dodatni przedział dla całego pominiętego ogona theta `n>=9`.

### Przedział główny [1/8,5/4]

Każdy z 48 węzłów `P_48` leży w osobnym dyadycznym przedziale, o ile wielomian Legendre'a ma przeciwne znaki na końcach. Znaki są liczone na dokładnych całkowitych liczbach rekurencją

`S_0=1, S_1=a, S_k=(2k−1)a S_{k−1}−(k−1)^2 2^380 S_{k−2}` dla `P_k(a/2^190)`.

Znajomość 48 prostych zer `P_48` w `(-1,1)` oraz rozłączność przedziałów zapewniają kompletność. Wagi `w_i=2/[(1−x_i²)(P'_48(x_i))²]` są obliczane z kierunkową arytmetyką przedziałową. Ich dodatniość i przedziałowe objęcie sumy 2 jest sprawdzone.

Dla każdego rzeczywistego węzła: `Φ(u)=Σ_{n=1}^8 Φ_n(u)+R_8(u)` z dodatnim `R_8(u)<2^-320`. Jest to ścisła osłona, a nie usunięcie ogona. Dla `n≥9`, funkcja `e^u x_n² e^{-x_n}` maleje dla `u≥0`; więc

```
0<Φ_n(u)<2π² n⁴ e^{-πn²}<20 n⁴ e^{-3n²}≤20 e^{-3n²+n}.
Σ_(n≥9) Φ_n(u)<40 exp(-234)<2^-320.
```

Ostatnia nierówność jest sprawdzona na liczbach całkowitych `40·2^320·3^234<8^234` z `e>8/3`.

### Błąd Gaussa

Każdy panel ma długość `1/64` i środek `c∈[1/8,5/4]`. Na dysku `|z-c|≤1/16` bierze się analityczną gałąź `z^(3/2)`. Zachodzi `Re z≥1/16`, `|z|≤21/16`, `|arg z|≤π/6`, `|z^(3/2)|<8/5`, `|Im z^(3/2)|<9/80` (ostatnia nierówność wynika z oszacowania pochodnej `3 sqrt(z)/2` na pionowym odcinku długości ≤1/16). Zatem `Re z^(3/2)>0`, `Re(πexp(4z^(3/2)))>|πexp(4z^(3/2))|/2`.

Z `exp(8/5)<5` i `(2y²+3y) exp(-y/4)<24` dla każdego `y≥0` otrzymujemy

```
|Φ(z^(3/2))| < 120 Σ_(n≥1) exp(-π n²/4) < 2^7,
|z^(q-1) Φ(z^(3/2))|<2^56,  98≤q≤120.
```

Rozwinięcie Taylora do stopnia 95 przy stosunku promieni `η=(1/128)/(1/16)=1/8`, wraz z dokładnością kwadratury Gaussa dla wielomianów do stopnia 95 i dodatniością wag, daje łącznie dla 72 paneli:

```
|E_Gauss| < 2·(9/8)·(8/7)·2^56·(1/8)^96 < 2^-230.
```

Ta ostatnia nierówność jest asercją na `fractions.Fraction` (bez zaokrąglania).

### Oba końce całki

Dla `s∈[0,1/8]` i `u=s^(3/2)≥0` mamy `0<Φ(u)<1`. Można użyć

```
Φ(u)≤2π² Σ_(n≥1) n⁴exp(-πn²)
    <20 (exp(-31/10)+2exp(-42/5))<1.
```

Stąd osobno dla każdego `q`: `0≤∫_0^(1/8) s^(q-1) Φ(s^(3/2)) ds <2^(-3q)/q`.

Dla `s≥5/4`, `x_n(s^(3/2))>600n²`; pochodna logarytmiczna `s^(q-1) Φ_n(s^(3/2))` jest mniejsza od `-1`, więc każda całka ogonowa jest mniejsza od wartości funkcji w `5/4`. Elementarne osłony `Φ((5/4)^(3/2))<16e^-300` i `(5/4)^(q-1)<2^40` dają

```
0≤∫_(5/4)^∞ s^(q-1) Φ(s^(3/2))ds<2^44 exp(-300)<2^-380.
```

Również tu końcowe stałe są sprawdzone arytmetyką wymierną w skrypcie; używana jest nierówność `e>8/3`.

Po dodaniu z właściwym kierunkiem wszystkich ogonów i błędu Gaussa powstają dokładne dyadyczne inkluzje `J_q ∈ [l_q,u_q]/2^384`, `q=98..120`. Końce przedziałów pochodzą z `mpmath.iv` 1.3.0 przy `iv.dps=135`; poprawne kierunkowe zaokrąglanie funkcji elementarnych przez ten backend jest jawnie wykorzystywanym założeniem obliczeniowym. Skrypt nie zakłada znaku poszukiwanych wyznaczników.

## Kongruencja i walidacja całkowitoliczbowa

Przyjmijmy `D=diag(2^(-8i))_(0≤i<12)`, a następnie dodatnio przeskalowaną macierz `A=2^100·119!·D H_12 D`. Dla `k=i+j`:

```
A_ij = [119!/(119-k)!] · 2^(100-8k) · J_(120-k).
```

Wszystkie jej elementy otrzymujemy z przedziałami `A_ij∈[L_k,U_k]/2^460`, gdzie

```
L_k = l_(120-k) · [119!/(119-k)!] · 2^(176-8k),
U_k = u_(120-k) · [119!/(119-k)!] · 2^(176-8k),
0≤k≤22.
```

Wszystkie wykładniki przesunięcia bitowego `176-8k` są nieujemne. Budujemy dokładny środek całkowity `C_k=floor((L_k+U_k)/2)` i promień `R_k=max(C_k-L_k, U_k-C_k)`.

Rozkład LDL macierzy środkowej jest używany **wyłącznie do zaprojektowania** dolnotrójkątnej macierzy `Q` z całkowitymi licznikami w jednostkach `2^-224`. To obliczenie zmiennoprzecinkowe nie jest elementem dowodu. Poprawność macierzy `Q` potwierdza dopiero dokładna arytmetyka liczników.

Każdy element `S=QAQ^T` ma ścisłą inkluzję

```
2^908 S_ij ∈ [c_ij-r_ij, c_ij+r_ij],
c_ij=Σ_(a≤i,b≤j) Q_ia Q_jb C_(a+b),
r_ij=Σ_(a≤i,b≤j) |Q_ia Q_jb| R_(a+b),
```

w której `Q_ia` oznacza **całkowity** licznik (bez dzielenia przez `2^224`). W obu sumach występują wyłącznie dodawanie i mnożenie całkowitych liczb Pythona.

Dla każdego `i=0..11` walidator oblicza dokładny margines

```
δ_i = (-1)^i c_ii − r_ii − Σ_(j≠i)(|c_ij|+r_ij),
```

i stwierdza bez zaokrągleń `10 δ_i > 9·2^908` — **dla wszystkich 12 wierszy**. Każda prefiksowa macierz `S_j`, `1≤j≤12`, jest więc ściśle diagonalnie dominująca, z dodatnimi lub ujemnymi przekątnymi w dokładnym wzorcu `(+,-,+,-,...)`.

Homotopia od jej przekątnej do pełnej macierzy przez mnożenie wyrazów pozadiagonalnych przez `λ∈[0,1]` zachowuje ścisłą dominację, więc nie może przejść przez zerowy wyznacznik. Tym samym

```
sign(det S_j) = ∏_(i=0)^(j-1) (-1)^i = (-1)^(j(j-1)/2).
```

Ponieważ `Q` jest dolnotrójkątna z dodatnią przekątną, `S_j=Q_j A_j Q_j^T`; więc `det(S_j)=det(Q_j)^2 det(A_j)`, a znak `det(A_j)` jest znakiem `det(H_j)` (przekształcenia przez dodatnie skalary i dodatnią diagonalną `D`). Dostajemy tezę dla `j=6..12`.

## Reprodukcja

Z plikami w jednym katalogu:

```bash
python -u s03_t0_j6_j12_rigorous.py | tee s03_t0_j6_j12_rigorous.log
python -u verify_s03_t0_j6_j12_exact.py | tee verify_s03_t0_j6_j12_exact.log
sha256sum -c s03_t0_j6_j12_SHA256SUMS
```

`verify_s03_t0_j6_j12_exact.py` ma jedynie zależności ze standardowej biblioteki Python. Wczytuje dokładne liczby całkowite z JSON i sprawdza kongruencję od początku, bez wykorzystywania obliczeń zmiennoprzecinkowych czy wyników autora macierzy `Q`. Nie weryfikuje natomiast ponownie całkowania — to wykonuje główny skrypt. Jest to jawny podział odpowiedzialności.

**Granica wyniku:** jedynie `j=6..12` przy `t=0`. Nie zaliczono `j≥13`, żadnego przedziału `t>0` ani górnej osłony na całej półosi.
