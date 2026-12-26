# Lambda G. Modele, mapy faz i certyfikat szeregu theta

26 grudnia 2026 · Λ.G1–G5, G7 · testy odtwarzalne

**Wynik dla pełnego jądra.** Przy $q=\pi e^{4x}$ i oznaczeniu $W_r(f)=(-1)^{\binom r2}\det[f^{(i+j)}(x)]_{i,j<r}$ mamy

$$
W_5(\Theta)(0)<0,\qquad
\exists x>0:\quad W_5(\Theta)(x)=0,\quad
3.558321479<\pi e^{4x}<3.558321480 .
$$

Istnienie zera wynika ze ściśle przeciwnych znaków na końcach. Liczba zer w tym przedziale pozostaje nieustalona. Ujemny znak przy zerze przechodzi na wnętrze przez ciągłość. Z koniecznego warunku przez zlewanie węzłów [I §7](LAMBDA_I.md) dostajemy $m_\Theta(r)\ge1$ dla $r\ge5$ przy $\alpha=1$. Jest to wynik dla $\Theta$ przed całkowaniem. [II](LAMBDA_II.md) rozważa także $\Psi_1$, a [VI](LAMBDA_VI.md) dotyczy innych wyznaczników $D(n,r)$.

**Odtworzenie.** Uruchomić [check_lambda_G.py](check_lambda_G.py) poleceniem `python check_lambda_G.py` bez opcji optymalizacji. Test wykonano w Pythonie 3.12.16 z SymPy 1.14. G1–G4 korzystają z rachunku dokładnego. W G5 i G7 wystarczają liczby całkowite i ułamki, z zewnętrznym zaokrąglaniem do wielokrotności $10^{-90}$. Wszystkie dane generuje kod. Osobny [certyfikat G6](LAMBDA_G6.md) sprawdza jądro dualne na pionie i wyznaczniki na okręgu z pełnym ogonem. Jego zależności od tablic zer dotyczą wyłącznie tamtego testu.

## 1. G1 i G4. Pojedyncza eksponenta oraz mapa faz

Na pokryciu z [I §§1–2](LAMBDA_I.md) bierzemy $f(x)=e^{-x}$, $\Re\lambda>0$, $x>0$ i $\log t=(\log x)/\lambda$. Różniczkujemy $g(t)=e^{-t^\lambda}$ po $t$, po czym podstawiamy punkt spirali. Dla $\lambda=1$ wszystkie całki ogonowe są równe $e^{-t}$. Macierz jest rangi jeden, co skrypt testuje dla rzędów 2–7. Dla pozostałych parametrów badamy $m=0$. Mamy

$$
t^j g^{(j)}(t)=e^{-x}d_j(x),\qquad d_0=1,\qquad
d_{j+1}=\lambda x(d'_j-d_j)-jd_j.
$$

Z wyznaczników dostajemy dla $p=x\lambda(\lambda-1)$

$$
W_r(g)(t)=e^{-rx}t^{-r(r-1)}P_r,\qquad
P_2=p,\qquad P_3=p^2(2p+\lambda-2).
$$

**Zera.** W prawej półpłaszczyźnie dla rzędu 2 jest tylko proste zero $1$. Dla rzędu 3 mamy podwójne zero $1$ i proste zero

$$
\lambda_+(x)=\frac{2x-1+\sqrt{(1-2x)^2+16x}}{4x}>1 .
$$

Drugi pierwiastek trójmianu jest ujemny. Punkt $\lambda=0$ leży poza dziedziną. Przy $t=1$ wybieramy $\log t=0$, więc $x=1$ i $\lambda_+=(1+\sqrt{17})/4$.

**Ćwiartki.** Dla $\lambda=a+ib$ poza zerami mapa faz ma postać

$$
\varphi_r=\arg P_r+\frac{r(r-1)b\log x}{a^2+b^2}\pmod{2\pi}.
$$

Obszar ćwiartki $j=1,\ldots,4$ opisuje $(j-1)\pi/2<\varphi_r<j\pi/2$ po redukcji do $[0,2\pi)$. Na brzegach jeden ze składników rzeczywistego i urojonego znika. Dla $t=1$ znaki rzędu 2 są znakami $A=a(a-1)-b^2$ i $B=b(2a-1)$. W rzędzie 3 otrzymujemy więc dokładne granice algebraiczne, wyznaczając zera

$$
(A^2-B^2)(2A+a-2)-2AB(2B+b),\qquad
(A^2-B^2)(2B+b)+2AB(2A+a-2).
$$

Poniższe liczności dotyczą 272 punktów o współrzędnych $a=k/4$, $b=l/4$, $1\le k\le16$, $-8\le l\le8$, dla $t=1$.

| Rząd | I | II | III | IV | Osie wraz z zerami |
|---:|---:|---:|---:|---:|---:|
| 2 | 75 | 45 | 45 | 75 | 32 |
| 3 | 48 | 80 | 80 | 48 | 16 |

Przy $\lambda=1+i$ dla rzędu 2 mamy ćwiartkę II w $t=1$. Na spirali dla $x=e^\pi$ czynnik $t^{-2}=-e^{-\pi}$ przenosi wynik do IV. Mapa przy stałym $x$ uwzględnia ruch punktu $t$. Nie wymaga zbieżności ogonów na pierwotnej półosi, która zawodzi przy $\Im\lambda\ne0$ według I §2.

## 2. G2 i G3. Bieguny i osłabiona oscylacja

Dla $n\in\{2,4,8\}$ bierzemy $F(s)=\prod_{j=1}^n(1+s/j)$. Rozkład na ułamki proste daje

$$
K(t)=ne^{-t}(1-e^{-t})^{n-1},\qquad H(t)=\sum_{j=1}^n e^{-jt}.
$$

Skrypt sprawdza residua, $F'(D)K=H$ oraz 68 wyznaczników przy $t=\log2,\log8$. Dla $1\le r\le n$ otrzymujemy $W_r(K)>0$ i $\det M_r(H)>0$. W rzędzie $n+1$ oba wyznaczniki znikają. Konwencje są zgodne z [IV §§3,5](LAMBDA_IV.md).

W pierwszym modelu oscylacyjnym wybieramy $K_\epsilon=e^{-t}+\epsilon t e^{-2t}\cos t$ z $\epsilon=10^{-120}$. Jego transformata ma bieguny podwójne $-2\pm i$ dzięki składnikowi $\epsilon((s+2)^2-1)/((s+2)^2+1)^2$. Jest to model wymierny z licznikiem. Filtr $(D+1)^2$ daje $2\epsilon e^{-2t}((t-1)\sin t-\cos t)$, więc znaki przy $t=k\pi$, $k\ge1$, są naprzemienne.

Osobno dla dokładnej odwrotności $1/F$ bierzemy $F=(s+1)^2((s+2)^2+1)^2/25$ jak w [teście IV](check_lambda_IV.py). Wtedy

$$
\frac4{25}K=(t-2)e^{-t}+e^{-2t}((t+1)\sin t+2\cos t).
$$

Przy $t\ge300$ moduł drugiego składnika względem pierwszego jest co najwyżej $2e^{-300}<10^{-120}$, co sprawdzamy przez jeden składnik szeregu wykładniczego. Ten sam filtr zastosowany do $4K/25$ daje $2e^{-2t}(\sin t-t\cos t)$. Zmiany znaku pozostają wykrywalne na ciągu $k\pi$ mimo tak małego wkładu. Użycie wzoru dokładnego omija odejmowanie niemal równych liczb.

## 3. G5 i G7. Przedziały dla pełnej theta

Stosujemy dosłownie szereg z I §1. Przy $x=\log(q/\pi)/4$ z główną gałęzią dla $\Re q>0$ mamy

$$
e^{q-x}\Theta^{(j)}(x)=
\sum_{n\ge1} P_j(n^2q)e^{-(n^2-1)q},\qquad
P_0(z)=2z^2-3z,\qquad
P_{j+1}(z)=P_j(z)+4z(P'_j(z)-P_j(z)).
$$

Tu $P_j$ są wielomianami pochodnych theta. W tabeli podajemy przedziały dla $10^{-k} e^{r(q-x)}W_r(\Theta)(x)$. Każda liczba całkowita $a$ oznacza przedział $[a,a+1]$. Dla rzeczywistych argumentów część urojona jest dokładnie zerowa i skala dodatnia. Ostatnie kolumny obejmują cały kwadrat $Q$ o środku $4+i$ i półboku $10^{-20}$. Opisują fazy po normalizacji.

| $r$ | $k$ | $q=\pi$ | $q=4$ | $\Re$, $q\in Q$ | $\Im$, $q\in Q$ |
|---:|---:|---:|---:|---:|---:|
| 1 | −3 | 10336 | 20002 | 17997 | 12998 |
| 2 | 0 | 8003 | 31620 | 7394 | 37094 |
| 3 | 6 | 739 | 6693 | −6168 | 5969 |
| 4 | 13 | 619 | 22660 | −33797 | −29973 |
| 5 | 22 | −2650 | 237811 | 378153 | −962695 |

Na dodatkowych końcach $q=3.558321479$ oraz $3.558321480$ skrypt stwierdza odpowiednio znak ujemny i dodatni w rzędzie 5. Wniosek opiera się wyłącznie na weryfikacji obu końców i ciągłości.

**Błąd obcięcia.** Wszędzie $\Re q\ge3$, $|q|\le5$. Dla $j\le8$ stopień $P_j$ jest najwyżej 10. W majorancie sumy modułów od $n=7$ iloraz kolejnych składników jest co najwyżej $(8/7)^{20}/20^{15}<1/2$, bo $e^3>20$. Zatem pominiętą część każdej pochodnej po normalizacji ogranicza

$$
2\cdot20^{-48}\sum_l |[z^l]P_j|\,245^l.
$$

**Błąd arytmetyki.** Wartość $\pi$ ograniczamy przez wzór Machina i sąsiednie sumy szeregu naprzemiennego dla obu arcusów tangens. Dla $e^{-q}$ używamy szeregu do stopnia 204 z resztą w module co najwyżej $2\cdot5^{205}/205!$ przez sumę geometryczną. Potęgi i wielomiany liczymy na prostokątach zespolonych. Dla rzeczywistych przedziałów bierzemy minimum i maksimum czterech iloczynów końców, zaokrąglając odpowiednio w dół i w górę. Podobnie dzielimy przez dodatnią liczbę całkowitą. Do obu współrzędnych dodajemy symetryczne ograniczenia błędów, z pominięciem wyłącznie identycznie zerowej części urojonej na osi. Po tych operacjach liczymy pełną sumę po permutacjach w wyznaczniku. Wszystkie przedziały w tabeli uwzględniają te błędy.
