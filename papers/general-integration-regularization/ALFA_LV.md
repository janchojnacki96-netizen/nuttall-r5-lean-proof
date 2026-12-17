# Alfa LV · certyfikaty dla kwadratu do rzędu 552

17 grudnia 2026 · [Punkty 1 i 8](STATUS.md) · [Metoda XLVIII](ALFA_XLVIII.md) · [Całki](moments_lv.cpp) · [Weryfikator](verify_alfa_lv.py)

Dla $f(t)=\exp(-\exp(t^2))$ potwierdzono w zerze poniższe znaki. Pierwszy wiersz powtarza XLVIII innym algorytmem. Dolne granice dziedziczą wszystkie większe rzędy.

| $p$ | $m$ | $T_{p,m}(0)$ | Dolna granica $m_f(p)$ |
|---:|---:|:---:|---:|
| 233 | 210 | $<0$ | 211 |
| 300 | 274 | $<0$ | 275 |
| 400 | 367 | $<0$ | 368 |
| 499 | 460 | $<0$ | 461 |
| 550 | 508 | $<0$ | 509 |
| 552 | 510 | $<0$ | 511 |

W szczególności $m_f(500)\ge461$. To wyniki skończone, niezależne od analizy w [LVI](ALFA_LVI.md). Sama dodatniość mniejszych rozmiarów w zerze nie rozstrzyga znaku na całej półosi.

## 1. Odtworzenie

Wymagane są Python 3, kompilator C++17 z OpenMP oraz biblioteki GMP i GMPXX. W pustym katalogu roboczym z oboma plikami wykonać kolejno

~~~bash
g++ -O3 -std=c++17 -fopenmp moments_lv.cpp -lgmpxx -lgmp -o moments_lv
./moments_lv > moments_lv.tmp
python3 verify_alfa_lv.py
~~~

Plik pośredni trzeba wygenerować z dołączonego źródła. Python sprawdza jego format i używa zawartych w nim przedziałów. Certyfikat obejmuje oba kroki łącznie.

Stosujemy XLVIII §§1–2 z $D=192$, momentami $(t/3)^p$ dla $0\le p<510$, $S_0=2^{6400}$ i 48 odcinkami do 3. W obliczeniu funkcji wykładniczej argument nie przekracza $2^{14}$, po podzieleniu przez tę liczbę wystarcza stopień 820 z dodatkową kopią ostatniego wyrazu i 14 podniesień do kwadratu. Dla $|u|=7$ mamy $|\Im t^2|\le2(102/32)(7/32)<\pi/2$. Przy $N=1530$ błąd wszystkich całek na $[0,3]$ z osobna jest co najwyżej $7/(2\cdot 7^N)$. Na ogonie od 3 wystarcza $1/S_0$ przez $e^9>5000$, $e^{5000}>S_0$ i pochodną logarytmu poniżej $-1$. Współczynnik w sumie dwumianowej to $\binom pk i^{p-k}$, aktualizowany przez dokładne dzielenie przy malejącym $k$.

Python przelicza całki na wpisy macierzy z XLVIII w jednostkach $1/S$, $S=2^{3200}$. Pochodne bierze z liczb Toucharda. Liczbę $e$ ogranicza przez sumę do stopnia 900 z błędem mniejszym od $1/900!$.

## 2. Kwadratowa liczba operacji w sprawdzeniu znaku

Dla macierzy Hankela $H$ z XLVIII piszmy $\langle x^i,x^j\rangle=H_{ij}$. Wybieramy dowolną moniczną rekurencję $P_{-1}=0$, $P_0=1$,
$$
P_{j+1}=(x-a_j/S)P_j-(b_j/S)P_{j-1}.
$$
Liczby całkowite $a_j,b_j$ proponuje arytmetyka środków przedziałów. Nie zakładamy ortogonalności ani dodatniości tej formy. Dla $k=0,\ldots,2p-2-j$ wyznaczamy liczby $u_{jk}$ przybliżające $S\langle P_j,x^k\rangle$ z błędem wspólnym $E_j$. Początek bierzemy z przedziałów. Dalej
$$
\begin{aligned}
u_{j+1,k}&=u_{j,k+1}-\left\lfloor(a_j u_{jk}+b_j u_{j-1,k})/S\right\rfloor,\\
E_{j+1}&=E_j+\left\lceil(|a_j|E_j+|b_j|E_{j-1})/S\right\rceil+1 .
\end{aligned}
$$
To indukcja z tożsamości $\langle xP,Q\rangle=\langle P,xQ\rangle$. Osłonę $L_j$ na $S$ razy sumę modułów współczynników $P_j$ liczymy tą samą rekurencją co $E_j$, bez ostatniej jedynki, z $L_0=S$. Przyjmujemy $L_{-1}=E_{-1}=0$.

Dla $R_j=\max_{k<j}|u_{jk}|+E_j$ (puste maksimum to 0) oraz $\sigma_j=(-1)^{j+\mathbf1_{j=p-1}}$ mamy przy $G_{ji}=S^2\langle P_j,P_i\rangle$
$$
\sigma_jG_{jj}\ge d_j=S(\sigma_j u_{jj}-E_j)-R_j L_j,\qquad
|G_{ji}|\le R_j L_i\quad(i<j).
$$
W pierwszej osłonie wyłączamy najwyższy jednomian, koszt pozostałych celowo przeszacowujemy. Program wymaga $d_j>0$ i dla $j>0$
$$
 (2pR_j)^2\max_{i<j}(L_i^2/d_i)<d_j .
$$
Po podzieleniu wierszy i kolumn przez $\sqrt{d_j}$ każda przekątna ma moduł co najmniej 1, wszystkie pozostałe wpisy poniżej $1/(2p)$. Ścisła dominacja i kongruencja jak w XLVIII §3 dają żądany znak. Program utrzymuje maksimum ilorazów przez porównywanie iloczynów krzyżowych. Weryfikacja po uzyskaniu momentów wymaga $O(p^2)$ operacji arytmetycznych i $O(p)$ liczb w pamięci, z osobnym kosztem rosnącej precyzji. Nie daje to osłony wymaganej precyzji dla dowolnego rzędu.
