# S03/R — pełna theta, α=3/2, m=120, r=100: pierwszy większy odcinek

**Wynik tego podetapu.** Przy przyjęciu ścisłych, kierunkowych inkluzji momentów i współczynników z poprzedniego audytu punktu 0, niniejszy niezależny rachunek perturbacyjny potwierdza

\[
\forall j\in\{1,\ldots,100\}\ \forall t\in[0,2^{-9}]:\qquad
(-1)^{j(j-1)/2}\det H_j(t)>0.\tag{1}
\]

Tutaj \(f(t)=\Phi(t^{3/2})\), \(g=I^{120}f\), \(H_{ab}(t)=(-1)^{a+b}g^{(a+b)}(t)\), a
\(\Phi(u)=\sum_{n\ge1}e^u x_n(2x_n-3)e^{-x_n}\), \(x_n=\pi n^2e^{4u}\).
Nie ma wniosku dla \(t>2^{-9}\), a w szczególności nie wykazano jeszcze górnej osłony \(m=120\) na półosi. Nie odtwarzano tu poprzednich świadków dolnych.

## 1. Źródła i autonomia rachunku

- `certificate.json`: zamrożony certyfikat \(t=0\), 120 dyadycznych przedziałów momentów, 79 pochodnych oraz **ta sama** dolnotrójkątna macierz \(Q\) ze współczynnikami w \(2^{-1200}\mathbb Z\). Dane nie są generowane ponownie podczas kontroli perturbacji.
- `moments_1_120.json`: niezależny zapis pełnych momentów \(J_q=\int_0^\infty s^{q-1}\Phi(s^{3/2})ds\), \(1\le q\le120\). Oba źródła mają zgodne wartości i SHA256. W pakiecie jest także kod wcześniejszej kwadratury i dokumentację jej błędów.
- `extend_derivatives.py` wyznacza nowe pochodne \(f^{(q)}(0)\) dla \(79\le q\le123\), z całkowitym ogonem theta; q=0..78 pozostają literalnie identyczne z poprzednim źródłem. Dalszy rachunek nie zna historycznych komórek `hundred10`.
- `coeff_congruence.cpp` (C++17/GMP) generuje dokładne normy współczynników Taylora \(p=0,\ldots,44\). `verify_coefficients_independent.py` rekonstruuje je **innym kodem, wyłącznie na liczbach całkowitych Pythona**, bez używania GMP. `verify_budget.py` sprawdza jeszcze całkowicie niezależnie od dekompozycji macierzowej ścisły ogon i porównanie wymierne.

**Źródłowe ograniczenie:** poprawność przedziałów `certificate.json` i `moments_1_120.json` zależy od analitycznych osłon błędu kwadratury i poprawnego kierunkowego zaokrąglania `mpmath.iv` 1.3.0 w poprzednim obliczeniu. W tym podetapie nie dowodzi się ponownie poprawności implementacji `mpmath.iv` ani nie przeprowadza ponownej 104-panelowej kwadratury. Natomiast wszystkie nowe testy kongruencji, reszty i znaku działają dokładnie na dyadykach i wymiernych.

## 2. Pochodne pełnej theta, w tym dokładne zera

Modularna tożsamość Jacobiego daje \(\Phi(u)=\Phi(-u)\), stąd
\[
\Phi(u)=\sum_{\ell\ge0}a_{2\ell}u^{2\ell},\qquad
f(t)=\sum_{\ell\ge0}a_{2\ell}t^{3\ell}.
\]
Dlatego \(f^{(q)}(0)=0\) **dokładnie** dla \(3\nmid q\), a dla \(q=3\ell\) jest równa \((3\ell)!a_{2\ell}\).

Dla \(A_n=\pi n^2\), \(\Phi_n(u)=(2A_n^2e^{9u}-3A_ne^{5u})\exp(-A_ne^{4u})\). Szeregi Taylora składników \(1\le n\le59\) liczono rekurencją
\[
 c_0=e^{-A_n},\quad (k+1)c_{k+1}=-4A_n\sum_{h=0}^k\frac{4^h}{h!}c_{k-h},\quad k\le81.
\]
Wszystkie wartości elementarne i operacje przetworzono w `mpmath.iv` (650 cyfr), z przedziałami obustronnymi. Nieskończony ogon \(n\ge60\) kontrolowano **bez jego pominięcia**. Dla \(|u|\le1/8\):
\[
|\Phi_n(u)|<180n^4e^{-3n^2/2},\quad
\sup_{|u|\le1/8}\left|\sum_{n\ge60}\Phi_n(u)\right|
<360e^{-3600}<2^{-5000}.
\]
Wskutek nierówności Cauchy'ego dla \(a_{2\ell}\), dla \(q=3\ell\le123\), \(2\ell\le82\),
\[
 |\Delta f^{(q)}(0)|\le q!8^{2\ell}2^{-5000}<2^{-3900}.
\]
Osłona jest mniejsza niż jedna jednostka siatki \(2^{-1200}\), dlatego każdy nowy niezerowy przedział rozszerzono o jednostkę w obie strony. Dokładne zera poza wielokrotnościami trzech nie są zastępowane małymi tolerancjami.

## 3. Kongruencja i skompensowany szereg Taylora

Utrzymujemy **niezmiennie** \(D=\operatorname{diag}(2^{-8i})_{i=0}^{99}\), \(c=2^{100}119!\) i źródłową \(Q\). Wprowadzamy \(S(t)=Q(cDH(t)D)Q^T\). Dla ciągu \(H_k(t)=(-1)^kg^{(k)}(t)\) zachodzi \(H'_k(t)=-H_{k+1}(t)\), czyli
\[
 S^{(p)}(0)=Q(cD[(-1)^pH_{a+b+p}(0)]_{a,b=0}^{99}D)Q^T.
\]
Dla \(a+b+p<120\) wpis pochodzi z momentu \(M_{120-a-b-p}=J_q/(q-1)!\). Dla pozostałych korzysta z \(f^{(a+b+p-120)}(0)\), w tym jego **dokładnych zer**. Najwyższy indeks to \(198+44=242\), czyli pochodna f rzędu 122.

Wspólny mianownik wynosi \(2^{5084}\). Po kongruencji do rzędu 44 każdą macierz przedziałową \(S^{(p)}(0)\) osłonięto przez dokładne całkowite środki \(C^{(p)}\) i promienie \(R^{(p)}\). Dla \(p=1,\ldots,44\) definiujemy
\[
 U_p=2^{-5084}\max_i\sum_j\bigl(|C^{(p)}_{ij}|+R^{(p)}_{ij}\bigr).
\]
Dla \(p=0\) minimalny **podpisany** margines diagonalny \(\delta_0\) po tej samej \(Q\) jest większy niż \(9/10\), w rzeczywistości bardzo bliski 1. Wyliczenie nie zakłada znaku żadnego wyznacznika: jest w pełni całkowitoliczbowe.

## 4. Reszta: kompensacja przed majorantą

Nie stosujemy ogromnej skalarnej osłony drugiej pochodnej z poprzedniego mikroskopijnego odcinka. Wyznaczamy oddzielnie wszystkie \(U_p\) do 44, **po** kongruencji. Pozostałe \(p\ge45\) można już kontrolować bez kompensacji, gdyż mała potęga \(h^p\) dominuje utratę od sumowania modułów.

Na dysku \(|z|\le1/4\) dokładna parzystość \(\Phi\) zapewnia holomorficzność \(f(z)\) i osłonę pełnej theta \(\sup |f(z)|<7600/9<2^{12}\). Zatem
\(|f^{(q)}(0)|\le 2^{12}q!4^q\). Ustawiamy
\[
 w_{ia}=|Q_{ia}|2^{-8a},\quad
 E_k=\sum_{a+b=k}\bigl(\max_i w_{ia}\bigr)\bigl(\sum_j w_{jb}\bigr).
\]
Dla \(m<120\) bierzemy \(B_m=\sup|M_{120-m}|\) z zapisanych ścisłych momentów, a dla \(m\ge120\): \(B_m=0\) jeśli \(3\nmid(m-120)\), w przeciwnym razie \(B_m=2^{12}(m-120)!4^{m-120}\). Wtedy
\[
 \max_i\sum_j\left|\frac{t^p}{p!}S^{(p)}_{ij}(0)\right|
 \le T_p(h)=c\frac{h^p}{p!}\sum_{k=0}^{198}E_kB_{k+p}.
\]
Sumę \(p=45,\ldots,119\) liczono **dokładnie wymiernie**. Od \(p=120\) pomijamy tylko czynnik parzystości, co daje większą majorantę, z ilorazem kolejnych wyrazów nieprzekraczającym
\[
 4h\frac{199}{121}<\frac1{64}\qquad(h=2^{-9}).
\]
Suma nieskończonego ogona jest wtedy mniejsza od \(64/63\) wyrazu przy p=120. Wynik pełnego testu (dokładne porównania liczb całkowitych i wymiernych):
\[
\begin{aligned}
E_{\mathrm{pol}}(2^{-9})&=\sum_{p=1}^{44}U_p(2^{-9})^p/p!\in(0.671469597006,\,0.671469597008),\\
E_{\mathrm{tail}}(2^{-9})&<2^{-22},\\
E_{\mathrm{total}}(2^{-9})&<0.671470,\\
\delta_0-E_{\mathrm{total}}(2^{-9})&>0.328530>0.
\end{aligned}
\]
Wartości dziesiętne są *wyłącznie czytelnymi osłonami*, nie wynikami niekontrolowanego zaokrąglenia.

## 5. Wniosek determinantowy i bariera konkretnego testu

Dla całej macierzy 100×100 podpisane marginesy diagonalnej dominacji zachowują wartość >0.328530 dla wszystkich \(0\le t\le2^{-9}\). Ponieważ \(Q\) jest dolnotrójkątna, jej prefiks \(Q_j\) przekształca dokładnie odpowiedni prefiks \(H_j\), a ograniczenie sumy pozadiagonalnej może się tylko poprawić. Dla \(J_j=\operatorname{diag}(1,-1,1,-1,\dots)\), \(J_jS_j(t)\) ma dodatnie wartości diagonalne i jest ściśle diagonalnie dominująca, zatem ma dodatni wyznacznik. Dodatnie skalowanie i odwracalna kongruencja nie zmieniają znaku, więc zachodzi (1).

Dla dwukrotnie dłuższego dyadycznego odcinka \(h=2^{-8}\) **sama suma modułów skompensowanych współczynników** \(p\le44\) jest już większa od marginesu bazowego. Jest to **bariera przyjętej normowej procedury ze stałą \(Q\)**, a nie dowód zmiany znaków lub braku dodatniości dla \(t>2^{-9}\).

## 6. Reprodukcja

Z folderu archiwum:

```bash
python verify_analytic.py
python extend_derivatives.py  # opcjonalna regeneracja nowych ścisłych przedziałów, mpmath.iv 1.3.0
python prepare_input.py
c++ -O3 -std=c++17 coeff_congruence.cpp -lgmpxx -lgmp -o coeff_congruence
./coeff_congruence origin_input.txt coeff_00_10.txt 0 10 2> coeff_00_10.log
./coeff_congruence origin_input.txt coeff_11_15.txt 11 15 2> coeff_11_15.log
./coeff_congruence origin_input.txt coeff_16_23.txt 16 23 2> coeff_16_23.log
./coeff_congruence origin_input.txt coeff_24_33.txt 24 33 2> coeff_24_33.log
./coeff_congruence origin_input.txt coeff_34_39.txt 34 39 2> coeff_34_39.log
./coeff_congruence origin_input.txt coeff_40_44.txt 40 44 2> coeff_40_44.log
python verify_budget.py
python verify_coefficients_independent.py 0 44  # wolniejszy, całkowicie niezależny od GMP
```

Wariant natychmiastowej kontroli *dostarczonych danych* to `python verify_analytic.py && python verify_budget.py`. Pakiet zawiera także rzeczywiście wykonane logi walidatora całkowitoliczbowego podzielone na dwie fazy (`0..33` i `34..44`), dane z poprzedniego etapu w stanie niezmienionym oraz pliki źródłowe. W ścisłych testach perturbacji nie stosuje się Work, Codex, Lean ani CI; repozytorium pozostaje nietknięte.
