# S03/R — niezależny ścisły pierwszy dodatni odcinek dla pełnej theta

**Zadanie:** α=3/2, r=100, m=120; tylko pierwszy odcinek [0,h] w rzeczywistej osi. **Nie** dowodzimy niczego na (h,∞), a wcześniejszych świadków t=0 nie odtwarzamy poprzez ponowne całkowanie. Zachowujemy dokładnie tę samą macierz Q z pakietu j=81–100.

## Wynik

Zakładając prawdziwość zapisanych kierunkowych przedziałów t=0 i wskazanych osłon analitycznych, uzyskano **ściśle**

\[
\forall 1\le j\le100\;\forall t\in[0,2^{-1375}]:\qquad
(-1)^{j(j-1)/2}\det H_j(t)>0.
\]

Tutaj \(g(t)=I^{120}[\Phi(t^{3/2})]\), \(H_{ab}(t)=(-1)^{a+b}g^{(a+b)}(t)\) dla \(0\le a,b<100\), \(Ih(t)=\int_t^\infty h(s)\,ds\) i

\[
\Phi(u)=\sum_{n\ge1}e^u x_n(u)(2x_n(u)-3)e^{-x_n(u)},\quad x_n(u)=\pi n^2e^{4u}.
\]

**Metoda**: ścisły margines macierzy podpisanej w t=0, dokładny przedział macierzy pierwszej pochodnej po tej samej kongruencji, jednorodna osłona kwadratowej reszty Taylora, automatyczny wybór największej dopuszczalnej potęgi dwójki w narzuconym budżecie „utrata mniej niż połowy marginesu”.

## 1. Dane wejściowe i ich pochodzenie

`certificate.json` (źródłowy certyfikat w t=0) przechowuje wszystkie przedziały 120 pełnych momentów i 79 pochodnych `f^(q)(0)` (q=0..78) oraz dolnotrójkątną Q z dokładnymi współczynnikami dyadycznymi 2^-1200. `moments_1_120.json` jest osobnym certyfikowanym źródłem momentów. Walidator sprawdza jego SHA256 zgodnie z wartością zapisaną w `certificate.json`. Przyjmowane przedziały \(J_q\) mają skalę 2^-1200. Dla q niepodzielnych przez 3 pochodne f^(q)(0) są zerami **dokładnymi**.

Nie powtarzano ani wielopanelowej kwadratury t=0, ani projektowania kongruencji. Nowy `verify_first_cell.py` od nowa i wyłącznie na liczbach całkowitych oblicza bazowy **margines wymagany w perturbacji** oraz ścisłą macierz pierwszej pochodnej po stałej Q. Jest to kontrola przesłanek dla dodatnich t, nie nowy audyt znaku t=0.

### Jawne założenie o źródłowej inkluzji

Przejście od `moments_1_120.json` i `certificate.json` do ścisłej wiedzy o funkcji zależy od trafności analitycznych granic błędu kwadratury, ogonów pełnej theta i od kierunkowego zaokrąglania `mpmath.iv` 1.3.0 użytego w poprzednim etapie. Nowa walidacja **nie** zamienia tych źródłowych założeń w bezwarunkowy dowód niezależny od implementacji arytmetyki przedziałowej. Wszystkie **nowe** kroki kontrolujące dodatni odcinek to dokładna arytmetyka liczb całkowitych i elementarne osłony analityczne.

## 2. Holomorficzność i osłona Cauchy'ego

Niech \(\vartheta(u)=\sum_{n\in\mathbb Z}\exp(-\pi n^2e^{4u})\) i \(F(u)=e^u\vartheta(u)\). Modularność Jacobiego daje \(F(u)=F(-u)\) w otoczeniu zera. Ponadto

\[
\Phi(u)=\frac{F''(u)-F(u)}{16}=\Phi(-u),
\quad f(z)=\Phi(z^{3/2})=\sum_{\ell\ge0}a_{2\ell}z^{3\ell}.
\]

Zatem f ma jednoznaczne holomorficzne przedłużenie na |z|≤1/4. Gdy |u|≤1/8, zachodzą \(|e^u|<2\), \(|x_n|<6n^2\), \(\Re x_n>\frac32 n^2\). Wynika to ze ścisłych wymiernych osłon \(\pi\in(3,22/7)\), \(e^{1/2}<5/3\), \(\cos(1/2)>7/8\) i \(e^{-1/2}>3/5\). Stąd

\[
|\Phi_n(u)|<180n^4e^{-3n^2/2}<180 n^4 4^{-n},\qquad
\sum_{n\ge1}\frac{n^4}{4^n}=\frac{380}{81},
\]

ponieważ \(e^{3/2}>4\) i n²≥n. W szczególności

\[
\boxed{\sup_{|z|\le1/4}|f(z)|<180\cdot\frac{380}{81}=\frac{7600}{9}<2^{12}.}
\]

Dane źródłowe, sprawdzane na dokładnych całkowitych liczbach, spełniają \(0<M_q=J_q/(q-1)!<1/8\), q=1..120. Ponieważ \(g^{(120)}=f\), holomorficzne przedłużenie g w dysku opisuje wzór

\[
 g(z)=\sum_{k=0}^{119}\frac{(-1)^kM_{120-k}}{k!}z^k
 +\frac1{119!}\int_0^z(z-w)^{119}f(w)\,dw.
\]

Dla |z|≤1/4:

\[
 |g(z)|\le\frac18e^{1/4}+\frac{2^{12}(1/4)^{120}}{120!}<1.
\]

Dla dowolnego \(0\le t\le h\le1/8\) koło \(|z-t|\le1/8\) leży w \(|z|\le1/4\), więc nierówność Cauchy'ego daje **jednostajnie**

\[
 |g^{(k)}(t)|<k!8^k\quad(0\le k\le200).
\]

## 3. Perturbacja po tej samej kongruencji

Niech \(D=\operatorname{diag}(2^{-8a})_{a=0}^{99}\), \(c=2^{100}119!\) i \(A(t)=c DH(t)D\); w całym zadaniu stosujemy niezmienne \(Q\) ze źródłowego certyfikatu, \(S(t)=QA(t)Q^T\). W \(t=0\) poprawione przedziałami ścisłe marginesy podpisanej dominacji diagonalnej spełniają

\[
 \delta_0=\min_{0\le i<100}\left((-1)^i S_{ii}(0)-\sum_{j\ne i}|S_{ij}(0)|\right)>1-2^{-282}>0{,}9.
\]

Nie stosujemy tylko ciągłości: obliczamy na liczbach całkowitych dla każdego k=0..198 przedział dla \(H_k'(0)=-H_{k+1}(0)\). Dla k=198 potrzebny \(H_{199}(0)=(-1)^{79}f^{(79)}(0)=0\), **dokładnie** z parzystości Phi, więc nie wymaga nowej osłony. W dokładnie tej samej Q liczymy skierowaną inkluzję \(S'(0)=QA'(0)Q^T\), otrzymując

\[
 U_1=\max_i\sum_j \sup|S'_{ij}(0)|<2^9.
\]

Dla k≤198 nierówność Cauchy'ego daje \(\sup_{0\le s\le h}|H_k''(s)|\le200!8^{200}\). Napiszmy

\[
 R_i=\sum_{a\le i}|Q_{ia}|2^{-8a}.
\]

Dla każdego i suma modułów wiersza reszty spełnia

\[
 \sum_j|S_{ij}(t)-S_{ij}(0)-t S'_{ij}(0)|
 \le \frac{c\,200!8^{200}}2\,t^2 R_i\sum_{j=0}^{99}R_j.
\]

Wybieramy ścisłą obwiednię

\[
 U_2=\frac{c\,200!8^{200}}2
 \left(\max_iR_i\right)\left(\sum_jR_j\right)<2^{2749}.
\]

R_i są dokładnymi wymiernymi wartościami wynikającymi ze źródłowych liczb całkowitych Q. Nie ma podmieniania Q ani punktowego sprawdzania znaku dla t>0.

## 4. Wybór h z faktycznego budżetu

Obliczone przez `verify_first_cell.py` dokładne wymierne \(\delta_0,U_1,U_2\) są zapisywane jako pary wielkich liczb całkowitych w `first_cell_budget.json`. Kod wybiera najmniejsze n≥3 spełniające

\[
 2\left(2^{-n}U_1+2^{-2n}U_2\right)<\delta_0,
\]

czyli największe dyadyczne h=2^-n≤1/8, przy którym strata jest mniejsza niż połowa początkowego marginesu. Wynik:

\[
 \boxed{h=2^{-1375}\approx1{,}2127\cdot10^{-414}}.
\]

**Dosłowne ścisłe asercje arytmetyczne:**

\[
 0<U_1h+U_2h^2<\frac{436293}{10^6},
 \qquad \delta_0-U_1h-U_2h^2>\frac{563707}{10^6}.
\]

`verify_budget_independent.py` sprawdza na dokładnych ułamkach i liczbach całkowitych (bez mpmath): hash wejść, przeliczenie wagi R_i i współczynnika U_2, obie nierówności oraz niepowodzenie tej samej **wystarczającej** nierówności dla 2h. Nie jest to dowód, że dla 2h wyznaczniki przestają być dodatnie.

## 5. Dlaczego otrzymujemy wszystkie j≤100

Dla każdego i suma modułów zaburzeń w i-tym wierszu jest ≤\(E(h)=U_1h+U_2h^2\), więc podpisany wiersz S(t) ma margines co najmniej \(\delta_0-E(h)>0\). Każdy początkowy blok \(S_j(t)\) ma jeszcze mniejszą sumę pozadiagonalną. Ponieważ Q jest dolnotrójkątna z niezerową przekątną, \(S_j=Q_j A_j Q_j^T\). Macierz \(\operatorname{diag}((-1)^i)S_j(t)\) jest ściśle diagonalnie dominująca z dodatnią przekątną, więc jej wyznacznik jest dodatni (homotopia z macierzą diagonalną). Mnożniki \((\det Q_j)^2\), \(c^j\) i \((\det D_j)^2\) są dodatnie. Ostatecznie \(\operatorname{sgn}\det H_j(t)=(-1)^{j(j-1)/2}\).

## 6. Reprodukcja

Zwykły Python 3 (standard library). Pliki `certificate.json` i `moments_1_120.json` są **dołączone**, nie pobierane z sieci. W katalogu po rozpakowaniu:

```bash
python -u verify_first_cell.py
python -u verify_budget_independent.py
python -u verify_origin_analytic_bounds.py
python -u verify_origin_moment_bounds.py
sha256sum -c SHA256SUMS
```

Pierwszy skrypt sam weryfikuje pełną macierz wejścia i pochodną pierwszego rzędu w stałej kongruencji oraz wylicza wynikające h. Drugi niezależnie weryfikuje budżet na liczbach wymiernych. Dodatkowe `verify_origin_exact.py`, `produce_origin.py`, `produce_moments_1_120.py` i `verify_origin_derivatives.py` są dołączone wyłącznie dla pełnej ścieżki od źródłowych danych i nie są konieczne do powtórzenia samej *nowej* perturbacji. Opcjonalnie: `python verify_origin_derivatives.py` (wymaga `mpmath==1.3.0`). Wykonanie `produce_origin.py` lub `produce_moments_1_120.py` wymaga `mpmath` i może zmienić pliki certyfikatu przy ponownym generowaniu; należy robić to w osobnej kopii katalogu. Nie wykonywano tych źródłowych generatorów w tym podetapie.

**Granica wyniku:** jedynie \(t\in[0,2^{-1375}]\). Nic nie jest tu dowiedzione dla dalszych t, aż do 1 ani na półosi. Nie korzystano z Work, Codex, Lean, CI, podzadań ani repozytorium.
