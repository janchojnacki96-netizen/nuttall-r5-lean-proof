# Lambda XII. Czy suma po samych liczbach pierwszych przekracza 1?

26 grudnia 2026 · Λ.F9 i H6 · projekt dowodu do recenzji

[Punkt wyjścia](LAMBDA_XIb.md) · [Stała waga z theta i porównanie tensorowe](LAMBDA_XIIb.md) · [Certyfikat stałych](check_lambda_XII.py)

## 1. Jeden próg

Wszystkie logarytmy są naturalne. Rozważmy gęstość gaussowską oraz jej sumę po **samych liczbach pierwszych** z wagami $\log p/p$.
$$
 K_t(z)=\frac{e^{-z^2/(4t)}}{\sqrt{4\pi t}},\qquad
 G_t(x)=\sum_{p\ \mathrm{pierwsza}}\frac{\log p}{p}K_t(x-\log p).
 \tag{1}
$$
Suma jest skupiona wokół liczb pierwszych rozmiaru $e^x$. Dla ciągłej miary $dz$ w zmiennej $z=\log p$ całka z tego samego jądra na całej osi wynosi dokładnie 1.

**Twierdzenie 1.** Przy $t_0=1/50$ równoważne są następujące warunki.

1. Wszystkie nietrywialne zera dzeta leżą na prostej krytycznej.
2. Dla każdego rzeczywistego $x$ mamy $G_{t_0}(x)<1$.
3. Dla jednego ustalonego $t>0$ mamy $G_t(x)\le 1$ dla wszystkich dostatecznie dużych $x$.

Bez przyjmowania warunku 1 i bez twierdzeń tensorowych dowodzimy
$$
 \boxed{G_{1/50}(x)<1\qquad (x\le 3\cdot10^{23}).}
 \tag{2}
$$
Wykorzystujemy tu skończony wynik Platta i Trudgiana. [XII b](LAMBDA_XIIb.md) opisuje osobną drogę do wszystkich $x$ z użyciem dwóch zewnętrznych wyników tensorowych. Rozdzielamy te dwa zakresy zależności.

![Suma po pierwszych i przeskalowany zapas do progu](Lambda_XII_suma.png)

[Skrypt rysujący](plot_lambda_XII.py) pokazuje krótki odcinek osi. Poziom 0,10 w dolnym panelu wynika z (7).

## 2. Skąd bierze się próg

Używamy oznaczeń [XI b (1), (5)–(6)](LAMBDA_XIb.md). Piszemy
$$
 V_h(u)=\frac1{8\sqrt{\pi h}}\sum_{n\ge2}
       \frac{\Lambda_{\rm vM}(n)}{\sqrt n}
       e^{-(u-\frac12\log n)^2/(4h)},\qquad
 M_h(u)=\tfrac12 e^{u+h}.
$$
Tu $\Lambda_{\rm vM}(p^j)=\log p$ i poza potęgami liczb pierwszych funkcja wynosi zero. Niech $P_h$ oznacza część $V_h$ o wykładniku 1, $B_h$ część o wykładnikach parzystych, a $C_h$ część o nieparzystych wykładnikach co najmniej 3. Domknięcie kwadratu daje dwie dokładne równości
$$
 \frac{P_h(u)}{M_h(u)}=G_{4h}(2u+4h),\qquad
 B_h(u)=\tfrac12 e^{-u/2+h/4}V_{h/4}((u-h)/2).
 \tag{3}
$$
W drugiej sumie piszemy $p^{2j}=n^2$, gdzie $n=p^j$, więc zachowujemy wagę $\Lambda_{\rm vM}(n)$. Po podstawieniu $M_{h/4}$ w miejsce $V_{h/4}$ wynik wynosi dokładnie $1/4$.

**Reszta wzoru jawnego.** Dla $z\in\mathbb C$ kładziemy
$$
 \Psi(z)=\frac{\psi((1+iz)/4)+\psi((1-iz)/4)}2-\log\pi,
 \qquad \psi=\Gamma'/\Gamma.
$$
We wzorze XI b (6) można zastąpić cosinus w całce przez $e^{iuz}$ z parzystości $\Psi$ i gaussjanu. Przesuwamy prostą do $\Im z=3$. Mijamy jedynie biegun $z=i$ o residuum $2i$ dla $\Psi$. Po uwzględnieniu współczynnika $1/(8\pi)$ wkład to $-\frac12e^{h-u}$. Znosi drugą część $e^h\cosh u$. Dostajemy
$$
 V_h(u)=M_h(u)-S_h(u)+R_h(u),\qquad
 R_h(u)=\frac1{8\pi}\int_{\mathbb R+3i}
 \Psi(z)e^{-hz^2+iuz}\,dz -V_h(-u).
 \tag{4}
$$
Tutaj $S_h(u)=\sum_{\Re w>0} e^{-hw^2}\cos(uw)$ i $w=2\gamma-2i(\Re\rho-1/2)$ dla zer $\rho$ dzeta o rzędnej $\gamma$. Wszystkie sumy po zerach uwzględniają krotności.

Dla rzeczywistego $x$ zachodzi $|\Psi(x+3i)|\le 5+|x|$. Istotnie dla $a=1/2,1$ mamy
$$
 |\psi(a+iy)-\psi(a)|\le |y|\sum_{j\ge0}(j+a)^{-2}
$$
z [szeregu funkcji digamma](https://dlmf.nist.gov/5.7#E6). Sumy są mniejsze odpowiednio od 5 i 2. Używamy $|\psi(1/2)|<3$, $|\psi(1)|<1$ i [rekurencji](https://dlmf.nist.gov/5.5#E2) dla $-1/2+iy$. Wynika stąd oszacowanie modułu całki z prefaktorem przez
$$
 A_h e^{-3u+9h},\qquad A_h=\frac{5\sqrt{\pi/h}+1/h}{8\pi}.
$$
Przesunięcie jest dozwolone przez zanik gaussowski na pionach i wzrost logarytmiczny digammy. Dla $u\ge0$ nierówność $e^{-v^2/(4h)}\le e^{-3v+9h}$ i $\sum_{n\ge2}\log n/n^2<2$ dają
$$
 -\left(A_h+\frac{2}{8\sqrt{\pi h}}\right)e^{-3u+9h}
 \ \le R_h(u)\le A_h e^{-3u+9h}.
 \tag{5}
$$
Ograniczenie sumy po $n$ wynika z porównania z całką od 2 po wydzieleniu $n=2$. Można też przesunąć kontur dalej. Do progu znakowego wystarcza (5).

**Rozdzielenie potęg.** Dla każdego ustalonego $h>0$ gdy $u\to+\infty$ mamy
$$
 B_h(u)\longrightarrow \tfrac14,\qquad
 C_h(u)=O_h(e^{-u/4}),\qquad
 P_h(u)-M_h(u)=-\tfrac14-S_h(u)+o(1).
 \tag{6}
$$
W (3) wkład $S_{h/4}$ po pomnożeniu przez $e^{-u/2+h/4}$ zanika. Dla każdego ustalonego punktu wynika to z $|\Im w|<1$, a dla sumy z majoranty $C_h'\exp(-h\gamma^2)$ przy $u\ge h$. Nie wymagamy jednostajnego oddalenia wszystkich zer od brzegu pasa. Dla $C_h$ stosujemy $e^{-v^2/(4h)}\le e^{-v/4+h/16}$ i zbieżność $\sum_{p,j\ge3}(\log p)p^{-3j/8}$. Tu i dalej w tej sumie $p$ przebiega wszystkie liczby pierwsze, a $j$ wszystkie liczby całkowite od 3. Ten sam argument działa już dla wszystkich wykładników od 3, zatem granica $1/4$ pochodzi z samych kwadratów.

## 3. Dlaczego wystarcza jedna strona

Jeśli istnieje punkt $w=x_0-ib$ z $x_0,b>0$, to [XI b §2](LAMBDA_XIb.md) daje dla każdego dużego $u$ punkt $y$ z $|y-u|\le\frac14\log(2+u)$ i
$$
 -S_h(y)\ge c_{w,h}e^{bu}.
$$
Wynika to z dodatniości wagi theta, wyodrębnienia jednej pary w XI (4) i oszacowania ogona tej wagi. Z (6) dostajemy $P_h(y)>M_h(y)$ dla dowolnie dużych $y$, czyli naruszenie warunku 3 dla $h=t/4$. Symetria zer daje implikację 3 ⇒ 1. W [XII b](LAMBDA_XIIb.md) podajemy także bezpośredni argument na samej sumie $G_t$.

Dla 1 ⇒ 2 istotna jest wartość $t_0$. Wąska gęstość o dowolnie małym czasie może przekroczyć 1 już przy jednej małej liczbie pierwszej. Poniżej sprawdzamy wszystkie skale dla konkretnego czasu. Skoro $K_{t+s}=K_t*K_s$, to z 2 wynika nawet $G_t(x)<1$ dla każdego $t\ge t_0$ i każdego $x$. Kierunek 2 ⇒ 3 jest bezpośredni.

## 4. Duże argumenty i jawna granica bez hipotezy o wszystkich zerach

Niech $h=1/200$, $T=3\cdot10^{12}$, $3\le u\le T^2/60=1.5\cdot10^{23}$. Używamy [Platta i Trudgiana, tw. 1](https://arxiv.org/pdf/2004.09765#page=2) do $T$, [G6 §2](LAMBDA_G6.md) dla początkowych 200 zer oraz $N(t)\le t^2$ dla $t\ge300$ z [VII §3](LAMBDA_VII.md). [Skrypt](check_lambda_XII.py) sprawdza rachunek na ułamkach. W wersji przy założeniu 1 górny próg na $u$ znika.

Dla pierwszych 200 punktów sumy $e^{-4h\gamma^2}$ oraz $e^{-h\gamma^2}$ są odpowiednio mniejsze niż $0.0189$ i $0.56$. Używamy $400\gamma_j^2\ge q_j-1$ z G6 oraz $e^{-a}\le(1+a/512)^{-512}$, od jedenastego indeksu powtarzając ograniczenie z jedenastego. Dla dalszych punktów $\gamma>300$. W pierwszej sumie z cosinusem do $T$ wystarcza $e^{-\gamma^2/50}$, powyżej $T$ mamy
$$
 |e^{-hw^2}\cos(uw)|\le e^{h+u-\gamma^2/50}\le e^{h-\gamma^2/300}.
$$
W drugiej sumie po pomnożeniu przez $e^{-u/2+h/4}$ dla $\gamma>T$ używamy
$$
 e^{-u/2+h/4}\left|e^{-hw^2/4}\cos((u-h)w/2)\right|
 \le e^{-h\gamma^2}.
$$
Oszacowanie ogona w obu przypadkach jest mniejsze niż $10^{-100}$, przez podział na przedziały jednostkowe od 300 i $\sum_{n\ge300}(n+1)^2e^{-n^2/300}\le2\cdot301^2 e^{-300}$. Mamy zatem
$$
 |S_h(u)|<0.019,\qquad
 e^{-u/2+h/4}|S_{h/4}((u-h)/2)|
 \le 0.56 e^{-u/2+h/4}+10^{-100}.
$$
W (5) mamy $A_h<14$ i $A_{h/4}+2/(8\sqrt{\pi h/4})<47$. Z (3)–(5) i $C_h\ge0$ wynika
$$
\begin{aligned}
 P_h(u)-M_h(u)
 &\le -\tfrac14+0.019+14e^{-3u+9h}\\
 &\quad +0.28e^{-u/2+h/4}+\tfrac{47}2e^{-2u+4h}+10^{-90}\\
 &< -0.10 .
\end{aligned}
\tag{7}
$$
Ostatni krok wystarczy sprawdzić w $u=3$. Pod założeniem 1 wszystkie cosinusy w $S_h$ mają argument rzeczywisty i dokładnie ten sam dowód działa dla każdego $u\ge3$. Zwróćmy uwagę, że zapas $0.10$ dotyczy różnicy $P_h-M_h$, a po podzieleniu przez $M_h$ maleje wykładniczo.

## 5. Od ujemnej półosi do początku przedziału z §4

Dla $x\le0$ funkcja $G_{t_0}$ rośnie, bo każdy środek $\log p$ jest dodatni. Wystarczy skontrolować $0\le x\le6.04$. Ten przedział nachodzi na zakres $x=2u+4h\ge6.02$ z §4.

**Ogon.** Dla $p>4096$ mamy $y=\log p-x\ge12\log2-6.04>3\log 2$ i $y>2$. Stąd $e^{-y^2/(4t_0)}\le e^{-25y}\le 2^{-75}(4096/p)^{25}$. Korzystając z $\log p/p<1$ i $1/\sqrt{4\pi t_0}<2$, otrzymujemy wkład mniejszy niż $2\cdot 2^{-75}\cdot4096/24<10^{-16}$.

**Siatka.** Dla 564 liczb pierwszych do 4096 [certyfikat](check_lambda_XII.py) daje w 152 punktach $x_i=i/25$, $0\le i\le151$, wspólną górną granicę $0.97297336019761<0.99$ po zastąpieniu stałej normalizującej przez 2. Logarytmy obliczane są z dwustronną kontrolą szeregu dla funkcji odwrotnej do tangensa hiperbolicznego. W wykładniku używamy odległości od przedziału zawierającego logarytm, a poza nim górnej granicy logarytmu. Dla $r\ge0$ stosujemy $e^{-r}\le(1+r/4096)^{-4096}$ i dwanaście podniesień do kwadratu z zaokrągleniem w górę.

**Pomiędzy punktami.** Z nierówności Höldera funkcja $\log G_{t_0}(x)+x^2/(4t_0)$ jest wypukła, ponieważ po wyłączeniu gaussjanu dostajemy sumę dodatnich wykładniczych funkcji liniowych. Dla odstępu $d=1/25$ wynika
$$
 G_{t_0}(x)\le e^{d^2/(16t_0)}\max(G_{t_0}(x_i),G_{t_0}(x_{i+1}))
 \le \frac{200}{199}(0.99+10^{-16})<1 .
$$
To kończy dowód (2) i równoważności z §1. Żadne zaokrąglenie zmiennoprzecinkowe nie jest potrzebne w tej części.

## 6. Zależność od DNR

Warunek 1 daje $A(z)$ z samymi zerami rzeczywistymi. W [X](LAMBDA_X.md) forma dokładna jest wtedy nieujemna jako suma kwadratów. W [VI §1](LAMBDA_VI.md) iloczyn z dodatnimi parametrami i wzór Cauchy’ego–Bineta dają ścisły znak wszystkich $D(n,r)$. Wniosek (2) sam nie upoważnia do zastosowania tego kroku. W [XII b](LAMBDA_XIIb.md) analizujemy, jak wykluczyć przekroczenie progu bez założenia 1, z dokładnym wskazaniem zewnętrznego wkładu.
