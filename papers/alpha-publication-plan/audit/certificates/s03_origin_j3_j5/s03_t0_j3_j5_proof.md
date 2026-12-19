# S03/R — certyfikat wąski: t=0, α=3/2, r=100, m=120, j=3,4,5

## Wynik

Zaliczone **tylko** trzy podpisane wyznaczniki `σ_j det(H_j)>0`, `j=3,4,5`, **tylko w `t=0`**. Poprzednie zaliczenia `j=1,2` nie są ponownie rozpatrywane. Nie ma twierdzenia o `j≥6` ani o `t>0`.

Niech

- `Φ(u)=Σ_{n≥1} e^u x_n(2x_n−3)e^(−x_n)`, `x_n=π n² exp(4u)`;
- `f(s)=Φ(s^(3/2))`, `g=I^120 f`;
- `J_q=∫_0^∞ s^(q−1) Φ(s^(3/2)) ds`, `M_q=J_q/(q−1)!`;
- `H_j=(M_{120−a−b})_{0≤a,b<j}` i `σ_j=(−1)^{j(j−1)/2}`.

Ponieważ `g^(k)(0)=(−1)^k M_{120−k}` dla `k<120`, ta macierz jest dokładnie macierzą podpisanych pochodnych w interesującym problemie. Dla `j≤5` potrzebne są jedynie `q=112,...,120`. Korzystamy z **pełnej theta**.

Weryfikacja całkowitoliczbowa wykazała (znormalizowane przez dodatni iloczyn elementów przekątnej):

| j | σ_j | Dolny ścisły margines | Przykładowy przedział dziesiętny ilorazu (wyświetlany w zaokrągleniu) |
|---|---:|---|---|
| 3 | −1 | `σ_3 det H_3 / ∏H_ii > 2^−21` | `≈6.60333189823672·10^−7` |
| 4 | +1 | `σ_4 det H_4 / ∏H_ii > 2^−40` | `≈1.3701877880514286·10^−12` |
| 5 | +1 | `σ_5 det H_5 / ∏H_ii > 2^−64` | `[8.36750447260193016215,8.36750447260193027518]·10^−20` |

Wartości dziesiętne mają wyłącznie funkcję prezentacyjną. Formalną przesłanką znaku są wyłącznie ścisłe nierówności sprawdzane na liczbach całkowitych.

## Schemat ścisłego całkowania

Przedziały całkowania dzielimy na `[0,1/8]`, `[1/8,5/4]`, `[5/4,∞)`.

### 1. Przedział główny `[1/8,5/4]`

Stosujemy 72 równe panele długości `Δ=1/64`; w każdym 48-punktową kwadraturę Gaussa–Legendre'a, dokładną dla wielomianów do stopnia 95.

Wszystkie 48 węzłów kwadratury w `[-1,1]` są zamknięte w rozłącznych przedziałach dyadycznych o mianowniku `2^190`. **Każdy z tych przedziałów zawiera pierwiastek** `P_48`, ponieważ znaki na obu końcach są przeciwne, co testuje całkowitoliczbowa rekurencja

`S_0=1, S_1=a, S_k=(2k−1)a S_{k−1}−(k−1)^2 2^380 S_{k−2}`,

przy `x=a/2^190`, gdzie `S_k=k! 2^(190k) P_k(x)`. Klasyczne twierdzenie o `P_48` (48 prostych rzeczywistych zer w `(-1,1)`) zapewnia, że są to wszystkie węzły. Przedział wag obejmuje dokładną wartość

`w_i=2/[(1−x_i²) (P_48'(x_i))²]`.

Dla każdego węzła obliczamy `Σ_{n=1}^8 Φ_n(u)` przedziałowo (135 cyfr `mpmath.iv`); ogon `n≥9` dodawany jest jako `[0,2^−320]`, nigdy nie ustawiony na zero. Podstawa dla tej osłony:

`0<Φ_n(u)≤2π² n⁴ exp(−π n²)` dla rzeczywistych `u≥0`, ponieważ `x^(9/4)e^(−x)` jest malejące dla `x≥π n²>9/4`. Dla `n≥9` mamy `n⁴≤exp(n)`, stąd

`Σ_{n≥9} Φ_n(u) < 40 exp(−234) < 2^−320`.

Druga nierówność wynika z `e>8/3` i jest zweryfikowana dokładnie jako nierówność całkowitoliczbowa w kodzie.

### 2. Błąd kwadratury Gaussa

Dla każdej rzeczywistej środkowej `c∈[1/8,5/4]` stosujemy dysk zespolony `|z−c|≤R=1/16`. Zachodzą `Re z≥1/16`, `|z|≤21/16`, `|Im z|≤1/16`; dla głównej gałęzi `u=z^(3/2)`:

`Re u≥0`, `|u|<8/5`, `|Im u|<9/80`, `cos(4 Im u)>1/2`.

Zatem `Re x_n≥|x_n|/2`, a

`|Φ_n(u)|≤5 (2y²+3y) exp(−y/2) < 120 exp(−π n²/4)` z `y=|x_n|`.

Nierówność `(2y²+3y) exp(−y/4)<24` wynika z osobnych maksimów funkcji `2y² exp(−y/4)` i `3y exp(−y/4)`; `exp(8/5)<5` i `exp(3/4)>2` są sprawdzone przez wymierne ograniczenia szeregu wykładniczego. Ponieważ `π>3`, otrzymujemy `Σ_{n≥1}exp(−π n²/4)<1`. Zatem `|Φ(u)|<2^7` i dla `112≤q≤120`:

`|z^(q−1) Φ(z^(3/2))|< 2^7 (21/16)^119 < 2^56 = B`.

Rozwinięcie Taylora do stopnia 95 na dysku `R` daje błąd na odcinku panelu nie większy niż

`B·η^96/(1−η)`, gdzie `η=(Δ/2)/R=1/8`.

Ponieważ wagi Gaussa są dodatnie i sumują się do długości panelu, błąd między całką a sumą Gaussa, zsumowany po wszystkich 72 panelach, jest **ściśle mniejszy** niż

`2·(9/8)·2^56·(1/8)^96/(1−1/8) < 2^−230`.

Ostatnia nierówność jest sprawdzona w kodzie w całości na `fractions.Fraction`.

### 3. Krańce całkowania

Dla rzeczywistego `u≥0` zachodzi `0<Φ(u)<1`. Można skorzystać z powyższej majoranty `2π²Σ n⁴e^(−πn²)` i z `31/10<π<22/7`. Mianowicie `n⁴≤e^(2n)` dla `n≥2`, więc

`Φ(u)<20[e^(−31/10)+2e^(−42/5)] <20(1/22+2/2000)<1`.

Przypadek `[0,1/8]` spełnia zatem, osobno dla każdego `q`,

`0≤∫_0^(1/8) s^(q−1) Φ(s^(3/2)) ds < 2^(−3q)/q`.

Dla `s≥5/4`, `x_n>600 n²` i pochodna logarytmiczna

`d/ds log(s^(q−1) Φ_n(s^(3/2))) = (q−1)/s + (3/2) sqrt(s)[5+8x_n/(2x_n−3)−4x_n] <−1`.

Stąd z całkowania osłony wykładniczej

`0≤∫_(5/4)^∞ s^(q−1) Φ(s^(3/2)) ds ≤(5/4)^(q−1) Φ((5/4)^(3/2)) <2^44 exp(−300) <2^−380`.

`e^(11/2)>200`, `e^2<8`, `(5/4)^119<2^40` oraz `e^300>2^424` (wystarcza `e>8/3`) są odtwarzalne z użyciem dokładnych ułamków i całkowitoliczbowych porównań z pliku programu.

Wszystkie powyższe błędy są dodawane **z właściwym kierunkiem** do przedziałów uzyskanych z Gaussa. Wynikowe `J_q` są inkluzjami matematycznymi dla pełnej theta, nie przybliżeniami pozbawionymi błędu.

## Końcowy dokładny rachunek znaku

Przedziały `mpmath.iv` dla `J_q` mają końce dyadyczne. Program odczytuje dokładne reprezentacje `mpf` obu końców i zaokrągla kierunkowo do wielokrotności `2^−384` na **całkowitych** liczbach Pythona. Dla `q=112,...,120` niech `l_q,u_q` będą takimi całkowitymi granicami `2^384 J_q`.

Definiujemy dodatnią wspólną skalę `D=2^384 ·119!` i przedziały całkowitoliczbowe dla elementów

`D H_(ab)∈[(119!/(q−1)!) l_q, (119!/(q−1)!) u_q]`, `q=120−a−b`.

Znak wyznacznika i ilorazu do przekątnej są niezmienione przez wspólną dodatnią skalę. Program wylicza **wszystkie** `j!` składników rozwinięcia Leibniza: dodatnie składniki mają osobne granice dolne/górne, ujemne odwrócone. Dostajemy dokładny przedział `[L_j,U_j]` dla `det(DH_j)`. Dla podpisu `σ_j` otrzymujemy `[SL_j,SU_j]`; analogicznie `[DL_j,DH_j]` dla dodatniego iloczynu przekątnej.

Ostateczne nierówności `SL_j>0` oraz `2^k SL_j>DH_j` dla `(j,k)=(3,21),(4,40),(5,64)` są wykonywane wyłącznie na całkowitych liczbach Pythona. Każda zwróciła `True`. W przeciwieństwie do zwykłego rozkładu LDL i testu numerycznego nie ma tutaj domniemanego znaku przy `j=5`.

## Wykonanie, zależności, identyfikowalność

Uruchomiono w tej sesji: Python 3.13.5, `mpmath` 1.3.0, `iv.dps=135`. Brak zależności od ZIP archiwalnych momentów i certyfikatów. Liczba paneli: 72; węzłów: 48 na panel; theta: wyrazy 1..8 **plus ścisły rzeczywisty nieskończony ogon**. Zależność od poprawności ukierunkowanego zaokrąglania funkcji elementarnych w `mpmath.iv` jest jawna.

```bash
python -u s03_t0_j3_j5_rigorous.py | tee s03_t0_j3_j5_rigorous.log
```

Najważniejsze dosłowne wiersze z rzeczywistego logu:

```text
ANALYTIC_CONSTANTS_CHECKED_EXACT_RATIONAL True
GAUSS_ORDER 48 CERTIFIED_ROOTS 48 EXACT_INTEGER_ROOT_SIGN_BRACKETS True
QUADRATURE_PANELS_DONE 72 / 72
RANK 3 SIGMA -1 SIGNED_DET_LOWER_POSITIVE True SIGNED_RATIO_GT_2^-21 True EXACT_INTEGER_DELTA_POSITIVE True
RANK 4 SIGMA 1 SIGNED_DET_LOWER_POSITIVE True SIGNED_RATIO_GT_2^-40 True EXACT_INTEGER_DELTA_POSITIVE True
RANK 5 SIGMA 1 SIGNED_DET_LOWER_POSITIVE True SIGNED_RATIO_GT_2^-64 True EXACT_INTEGER_DELTA_POSITIVE True
CERTIFIED_ONLY_ORIGIN_RANKS_3_4_5 True
```

**Granica podetapu:** żaden rząd od `j=6` wzwyż nie został w tej kontroli certyfikowany; nie analizowano `t>0`. Ścisła dodatniość dla wszystkich `j≤100` w `t=0` ani górna osłona na półosi nie wynika z niniejszego testu.
