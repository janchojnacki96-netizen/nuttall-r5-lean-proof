# Alfa CXLIV · profil bez luk ilorazowych

17 grudnia 2026 · A · [Profil](ALFA_CXXXIX.md) · [Dowód](ALFA_CXLV.md) · [Audyt](ALFA_CXLVI.md)

**Projekt twierdzenia.** Przyjmujemy dane (78.2), dodatniość XXXV i wejścia analityczne LXXIX. Piszemy $T=\log r$ i $b_i=kTD_i/(2r)$. Na każdym zwartym przedziale $J\subset(0,1)$ wymagamy
$$
 \sum_{u_i/T\in J,\ D_i\le 2r}N_i=o(r/T^2).\tag{144.1}
$$
Dla tych grup zakładamy odległość ich przedziału logarytmicznego od wag innych takich grup co najmniej $e^{-A_J T}$, z pewnym stałym $A_J>0$. Odstępy w grupie mogą być dowolnie małe. Wystarczą na przykład $\limsup_{U\to\infty}\log\mathcal N(U)/U\le1$ i (134.2) stosowane do wszystkich grup. Liczba konkurujących grup może rosnąć wykładniczo w $T$.

Na dowolnym ciągu z $M(r)\to c>B_k$ rozpatrujemy graniczne zbiory par $(u_i/T,b_i)$. Wystarczy zwarty przedział położeń wewnątrz $(0,1)$ obejmujący z zapasem wszystkie możliwe progi $\ge(c+B_k)/2$ w zerze, i $0\le b_i\le 2\pi$. Dla każdego podciągu wybieramy dalszy z granicą Hausdorffa $K$ tych skończonych zbiorów. Istnienie wynika też z diagonalnego wyboru zajętych pól kolejnych siatek dyadycznych. Końce przedziału dobieramy przed wyborem małych czasów, jak w CXXXIX §1. W tych czasach odrzucone punkty nie mogą konkurować przez (77.2) i $v_x R_k(x)\le\pi/2$.

**Warunek wyboru.** Dla każdego takiego $K$ przy dowolnie małym dodatnim $\theta_0$ (w sensie istnienia ciągu do zera) funkcja
$$
 (x,b)\mapsto B(x,b,\theta_0)
$$
ma na $K$ jeden maksymalizator. Wtedy
$$
 E_r=M(r)+o(1)\tag{144.2}
$$
na badanym ciągu. W szczególności przy $\liminf M>B_k$ i powyższym warunku dla wszystkich granic zbiorów otrzymujemy cały profil przez zwartość. Nie zakładamy stałej luki między zwycięzcą a resztą w $K$.

## 1. Kiedy można sprawdzić wybór

Jeśli rzut $K$ na oś położeń jest przeliczalny, zachowujemy tylko najniższy koszt dla każdego położenia. Każda para różnych progów ma co najwyżej przeliczalny zbiór remisów przez analityczność i argument z osobliwością w CXXXIX §1. Ich suma jest przeliczalna. Zwartość zapewnia osiąganie maksimum. Obejmuje to granice z nieskończoną liczbą skupień.

Inny przypadek to $K$ o dowolnym rzucie zwartym, gdzie w każdym położeniu najniższy koszt graniczny wynosi zero. Przy małym czasie $B(x,0,\theta)$ ma jedno maksimum i dwa ściśle monotoniczne ramiona na badanym przedziale, o ile obejmiemy nim również $\sigma_k$. Wynika to z LX, niezerowej pochodnej poza otoczeniem jedynego maksimum i ujemnej drugiej pochodnej w jego otoczeniu. Jeżeli punkt maksimum należy do rzutu, wygrywa sam. W przeciwnym razie konkurują najwyżej końce jednej luki w zwartym zbiorze. Luk jest przeliczalnie wiele, więc stosujemy ten sam argument o remisach.

## 2. Przykład bez luk ilorazowych

Weźmy $k=1/4$, $U_j=10^j$ i w każdym bloku wszystkie $u=\log n$ z $U_j\le\log n\le2U_j$. Wagi $a=n$ mają współczynniki $\pm e^{-n}$ przy pierwszej wadze 1 i współczynniku 1. Funkcja jest dodatnia przez sumowalność. Liczność do $U$ jest $\le e^U$, odstęp logarytmów $\gtrsim e^{-U}$, a koszt na każdej karcie zwartej ma $b_i\to0$. Kolejne położenia wewnątrz bloku mają ilorazy dążące do 1. Dla każdego dużego $T$ ostatni blok zaczynający się przed $\sigma_k T$ dostarcza położenia w skali $T$ między $\sigma_k/10-o(1)$ i $\sigma_k+o(1)$. Stąd $\liminf M>B_k$. Otrzymujemy (144.2). W szczególności na $r_j=\lfloor\exp(U_j/y)\rfloor$ dla ustalonego $y>0$ granicą jest
$$
 \max\left(B_k,\ \sup_{x\in(0,1)\cap\bigcup_{l\in\mathbb Z}[10^l y,2\cdot10^l y]}R_k(x)\right).
$$
Na każdym zwartym podprzedziale wystarczy zbieżność położeń bloków i zanik kosztu, końce nie podnoszą wyniku. Wybór $y=\sigma_k$ daje pełne maksimum, a $y=\sigma_k/3$ ścisłą stratę.

## 3. Wersja z gęstą podstawą

W CXXXIX można zachować gęstą listę $D$ w pierwotnej klasie i zastąpić warunek ilorazów na $L$ przez (144.1) oraz odstępy na $L$. Wymagamy wtedy izolacji wybranego podciągu $D$ również od $L$ jak w (134.2). Do wyboru w (139.2) wstawiamy zwarty zbiór graniczny z $L$ wraz z punktem $(s,0)$ i wymagamy jedyności jak wyżej. Gdy wygrywa $x_0>s$, grupy $D$ na małej karcie mają koszt ponad $2r$, więc stosujemy CXLV. Gdy wygrywa $(s,0)$, potrzebna jest modyfikacja opisana w CXLV §4. Wersja nie zastępuje starszego (139.1) przy braku izolacji między listami.
