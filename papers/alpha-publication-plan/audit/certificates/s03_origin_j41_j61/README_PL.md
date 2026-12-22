# S03/R: pełna theta, α=3/2, m=120, r=100; znaki w t=0 dla j=41…61

## Zakres

Wyłącznie t=0 oraz rzędy 41≤j≤61. Składnik j=61 jest pierwszy, w którym w macierzy pojawia się indeks pochodnej k=120, a więc **f(0)=Φ(0)** zamiast momentu. Dane w `certificate.json` zawierają 120 przedziałów momentów oraz **osobny** przedział dla Φ(0). Nie twierdzimy niczego o t>0, półosi, o rzędach j>61 ani o dokładnym minimum m.

## Definicje

\[
 x_n(u)=\pi n^2e^{4u},\qquad
 \Phi(u)=\sum_{n\ge1}e^u x_n(u)(2x_n(u)-3)e^{-x_n(u)},
 \quad f(s)=\Phi(s^{3/2}).
\]

Niech \(Ih(t)=\int_t^\infty h(s)\,ds\), \(g=I^{120}f\). Wtedy dla \(k<120\) mamy \((-1)^kg^{(k)}(0)=M_{120-k}\), gdzie

\[
 J_q=\int_0^\infty s^{q-1}f(s)\,ds,\qquad M_q=J_q/(q-1)!,\qquad q=1,\ldots,120.
\]

Dla k=120 obowiązuje \((-1)^{120}g^{(120)}(0)=f(0)=\Phi(0)\). Macierz Hankela ma wpisy \(H_{ab}=M_{120-a-b}\) dla \(a+b\le119\), a \(H_{60,60}=\Phi(0)\). Jest to **jedyny** wpis z k=120 dla wymiaru 61. Znak wymagany przy rzędzie j wynosi \(\sigma_j=(-1)^{j(j-1)/2}\).

## Przedziały 120 momentów: podział i dowód osłon

`produce.py` wykonuje kwadraturę Gaussa–Legendre'a o stopniu N=160. Każdy z 160 węzłów \(P_{160}\) leży w osobnej dyadycznej otoczce z mianownikiem \(2^{780}\), co sprawdzają **dokładne całkowitoliczbowe znaki rekurencji Legendre'a**. Wagi są obliczone kierunkowo jako \(2/((1-x^2)[P'_N(x)]^2)\). Inkluzje i dodatniość wag sprawdza `mpmath.iv` 1.3.0 z precyzją 360 cyfr.

Całka jest obliczana na **104 stykających się panelach**: 16 równych paneli na \([0,1/8]\) (krok 1/128) oraz 88 paneli na \([1/8,3/2]\) (krok 1/64). Na każdym węźle obliczana jest pełna theta przez sumę n=1…15 i dodatnią analitycznie osłoniętą resztę **[0,2^-1000]**. Dla realnego u≥0 zachodzi

\[
 0<\Phi_n(u)<2\pi^2n^4e^{-\pi n^2}<20n^4e^{-3.1n^2};
\]

nierówność wynika z monotoniczności \(e^u x_n(u)^2e^{-x_n(u)}\). Dla n≥16 mamy \(n^4≤e^{n^2/10}\), zatem \(\sum_{n≥16}\Phi_n(u)<40e^{-768}<2^{-1000}\). Ta sama osłona dotyczy osobno obliczonej \(\Phi(0)\).

**Błąd Gaussa na panelach przy zerze.** Niech \(\Theta(u)=\sum_{n\in\mathbb Z} e^{-\pi n^2e^{4u}}\) i \(F(u)=e^u\Theta(u)\). Tożsamość modularna Jacobiego daje \(F(u)=F(-u)\), zaś z różniczkowania szeregu wynika dokładnie \(\Phi(u)=(F^{\prime\prime}(u)-F(u))/16\). Dlatego \(\Phi(u)=\Phi(-u)\) na wspólnym obszarze analityczności. Z tej parzystości otrzymujemy holomorficzność \(f(z)=\Phi(z^{3/2})\) w pobliżu zera jako funkcji \(z^3\), niezależną od wyboru pierwiastka kwadratowego. Na \(|z|≤1/4\) wszystkie zespolone argumenty u spełniają \(|u|≤1/8\). Mamy wtedy \(|x_n|<6n^2\), \(\Re x_n>n^2\), \(|e^u|<2\), a stąd \(|\Phi(u)|<180\sum n^4e^{-n^2}<2^{12}\). Ostatnia suma jest mniejsza niż 5: dla n=1,2,3 każdy składnik jest <1; dla n≥4, \(n^4≤e^{n^2/2}\), a \(\sum_{n≥4}e^{-n^2/2}<1\). Ponieważ dla każdego z pierwszych 16 paneli koło o promieniu 1/8 wokół środka mieści się w \(|z|≤1/4\), a stosunek połowy długości panelu do promienia wynosi 1/32, z twierdzenia Cauchy'ego i dokładności Gaussa na wielomianach stopnia ≤319 wynika łączny błąd kwadratury poniżej \(4\cdot2^{12}(1/32)^{320}<2^{-1500}\).

**Błąd Gaussa na dalszych 88 panelach.** Koła o promieniu 1/16 wokół środków mieszczą się w \(\Re z>0\), a stosunek połowy długości panelu do tego promienia to 1/8. Dla \(|z-c|≤1/16\), \(c∈[1/8,3/2]\), mamy \(|z|<25/16\), \(|z^{3/2}|<2\), \(|\Im z^{3/2}|≤15/128\), \(\Re(z^{3/2})>0\). Wynika \(\Re x_n>|x_n|/2\), a stąd \(|\Phi(z^{3/2})|<2^9\). Przy q≤120 mamy \(|z^{q-1}|<2^{80}\), więc \(|z^{q-1}f(z)|<2^{90}\) dla wszystkich q. Błąd Gaussa po zsumowaniu jest mniejszy niż \(4\cdot2^{90}(1/8)^{320}<2^{-860}\). **Jest to wspólna ścisła osłona każdej całki, obejmująca również q=1.**

**Ogon \([3/2,\infty)\).** Dla \(u=s^{3/2}\), \(s≥3/2\), mamy \(x_n>3000n^2\) oraz \(\Phi(u)<16e^{-1500}\) w początku ogona. Pochodna logarytmiczna \(s^{q-1}\Phi_n(s^{3/2})\), dla każdego q≤120, jest mniejsza niż −1: wynika z

\[
 \frac{q-1}{s}+\frac32\sqrt{s}\left(5+\frac{8x_n}{2x_n-3}-4x_n\right)<-1.
\]

Suma dodatnich składników dziedziczy nierówność różniczkową, zatem całka po \([3/2,\infty)\) jest mniejsza niż \((3/2)^{119}\,16e^{-1500}<2^{-1900}\). Liczbowe nierówności wystarczające do powyższych osłon sprawdza niezależny `verify_bounds.py` na `fractions.Fraction`; twierdzenie Cauchy'ego, tożsamość Jacobiego, dokładność kwadratur Gaussa i elementarne oszacowania pochodnej są argumentami matematycznymi podanymi tutaj.

**Założenie obliczeniowe:** kierunkowość przedziałów `mpmath.iv` 1.3.0 dla arytmetyki oraz funkcji π, sqrt i exp. Po dodaniu błędów Gaussa \(\pm2^{-860}\) i dodatniego ogona \([0,2^{-1900}]\) każdą całkę J_q obudowano liczbami całkowitymi \([l_q,u_q]/2^{1200}\). Osobno \(\Phi(0)∈[l_0,u_0]/2^{1200}\); **nie** jest momentem J_0.

## Dokładna kongruencja całkowitoliczbowa

Dla \(0≤i,j≤60\) k=i+j, niech

\[
 A=2^{100}119! DHD,\qquad D=\mathrm{diag}(2^{-8i}).
\]

Dla k≤119:

\[
 A_{ij}=2^{100-8k}\frac{119!}{(119-k)!}J_{120-k}.
\]

Dla k=120 (wyłącznie i=j=60):

\[
 A_{60,60}=2^{100-960}119!\Phi(0).
\]

Każdy wpis A ma dokładną inkluzję całkowitą \([L_k,U_k]/2^{2060}\), wyliczoną **osobno** z podanych przedziałów momentów lub f(0). Niezaokrąglony dodatni czynnik \(119!\) w drugim wzorze jest celowy. Wybrałem bazę dolnotrójkątną \(Q\) o współczynnikach w \(2^{-650}\mathbb{Z}\) przez numeryczny rozkład LDL macierzy środków; **wybór Q nie jest przesłanką dowodową**.

Weryfikator wylicza od początku dokładne całkowite środki i promienie kongruencji \(S=QAQ^T\):

\[
 C_{ij}=\sum_{a\le i,b\le j}Q^\#_{ia}Q^\#_{jb}\,c_{a+b},\quad
 R_{ij}=\sum_{a\le i,b\le j}|Q^\#_{ia}Q^\#_{jb}|\,r_{a+b},
\]

przy \(Q^\#=2^{650}Q\), \(c_k=\lfloor (L_k+U_k)/2\rfloor\), \(r_k=\max(c_k-L_k,U_k-c_k)\). Każdy wpis \(S_{ij}\) leży w \([C_{ij}-R_{ij},C_{ij}+R_{ij}]/2^{3360}\). Dla **każdego prefiksu j=41,…,61** weryfikowane są na całkowitych liczbach nierówności

\[
 \delta_{i,j}=(-1)^iC_{ii}-R_{ii}-\sum_{0≤k<j,k\ne i}(|C_{ik}|+R_{ik})>0\quad (i=0,\ldots,j-1).
\]

Gdy wszystkie zachodzą, macierz podpisana \(\operatorname{diag}((-1)^i)S_j\) jest ściśle diagonalnie dominująca ze ściśle dodatnią diagonalą. Interpolacja do macierzy diagonalnej zachowuje nieosobliwość, więc \(\operatorname{sgn}\det S_j=(-1)^{j(j-1)/2}\). Ponieważ każde Q_j jest trójkątne z niezerową przekątną, \(\det S_j=(\det Q_j)^2\det A_j\), a skala między A_j i H_j jest dodatnia, otrzymujemy wymagany znak podpisany. Dokładny walidator `verify_exact.py` korzysta wyłącznie ze standardowej biblioteki i nie uznaje wyników numerycznego LDL.

## Odzyskiwanie plików i granice wyniku

W archiwum: `produce.py`, `verify_exact.py`, `verify_bounds.py`, `certificate.json`, `produce.log`, `verify_exact.log`, `verify_bounds.log`, `requirements.txt`, `SHA256SUMS`, `README_PL.md`, `RUN.sh`, `prior_overlap.json` oraz `verify_overlap.py`. Ostatni skrypt porównuje przedziały 79 momentów q=42…120 z wcześniejszym pakietem (jedynie kontrola spójności). Do sprawdzenia zapisanych danych wystarcza `python verify_exact.py && python verify_bounds.py`. Do ich niezależnego wygenerowania: `python -u produce.py`, potem ponownie `python verify_exact.py` i `python verify_bounds.py`. Po ponownej generacji `certificate.json` jej suma kontrolna może się różnić, gdy zmieni się backend. Wtedy ważny jest nowy wynik exact verification, nie identyczny hash pliku. Wynik obowiązuje wyłącznie do pierwszego niepotwierdzonego j (gdy taki wystąpi).
