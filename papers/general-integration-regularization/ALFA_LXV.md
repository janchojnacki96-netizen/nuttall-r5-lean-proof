# Alfa LXV · próg z amplitudą i skończona liczba kandydatów na minimum

17 grudnia 2026 · [Punkt 1](STATUS.md#kolejnosc) · [Kierunki](ALFA_LXIII.md) · [Masy](ALFA_LXIV.md) · [Kontrole](check_alfa_lxiii_lxv.py)

**Projekt twierdzenia do audytu.** Dla każdej pojedynczej wagi z (63.2) przyjmujemy analizę odniesienia z XX.2, XXIII, XXXIX–XL, XLV, LVI oraz oszacowania LXIII–LXIV. Używamy dokładnego potencjału z XXXI, a nie jego modelu granicznego. Wprowadzamy dla rzeczywistych $p,q$ skalarne funkcje
$$
 \mathcal L_*(p,q,\theta)=q\Re F_*-\tfrac12\log q+\log|D_*|,\qquad
 \mathcal T_*(p,q,\theta)=q\Im F_*+\arg D_* .
\tag{65.1}
$$
Gałąź argumentu jest lokalnie ciągła, $F_*$ nie zawiera $-i\pi\lambda$. Liczby całkowite będą wymagane przy użyciu (64.7). Niech $q_0=q_0(r)$ rozwiązuje lokalnie
$$
 \mathcal L_*(r,q_0,0)=0,\qquad hB/\varepsilon\to H_k,\qquad
 m_0=2q_0,\qquad B_0=\log(1/\varepsilon(q_0,0)).
\tag{65.2}
$$

Wówczas dla dostatecznie dużego $r$, przy $U_r=\lceil m_0+2/B_0\rceil$, proponujemy
$$
\begin{array}{ll}
 U_r-3\le m_f(r)\le U_r, & k\text{ parzyste},\\[2mm]
 \lceil m_0-C_k/B_0\rceil\le m_f(r)\le U_r, & k\text{ nieparzyste},
\end{array}
\qquad C_k=100+100\pi/\sin(\pi/k)\quad (k\text{ nieparzyste}).
\tag{65.3}
$$
Daje to odpowiednio najwyżej cztery lub dwa kolejne poziomy. W drugim przypadku poza odległością $C_k/B_0$ od liczb całkowitych pozostaje $\lceil m_0\rceil$. Nie podajemy efektywnego rzędu początkowego. W (59.1) użyto innego progu, bez logarytmu amplitudy.

## 1. Pochodne i istnienie progu

Przy $hB/\varepsilon\to H_k$, $\theta=o(\varepsilon)$, piszemy $a_\phi=2(1+\cos\phi)$. Dla pochodnych przy stałym $q$ stosujemy
$$
\begin{aligned}
 \Re F_{*,\lambda}&=B+\log B+\log(8\cos^2(\phi/2)/H_k)+o(1),\\
 \Im F_{*,\lambda}&=\phi+o(1),\qquad O(\varepsilon)\ \text{dla }\phi=0,\\
 \Re F_{*,\theta}&=-a_\phi+o(1),\\
 \Im F_{*,\theta}&=-2\sin\phi+o(1),\qquad
       2\pi\varepsilon+o(\varepsilon)\ \text{dla }\phi=0 .
\end{aligned}
\tag{65.4}
$$
Sprawdźmy rozszerzenie (57.4). Równania (39.2) i osłony reszt $O(\varepsilon^2 B)$ są takie same dla każdego ustalonego $k$. Przy zespolonych zmianach $\lambda$ o $c h$, $\theta$ o $c/B$ oraz $\log q$ o małą stałą pozostają ważne na obwodzie LVII §4. Istotnie $L_\theta=L/((1+L)(1-\theta))$, $L_{\log q}=L/(1+L)$ i zmiana $\varepsilon$ przy trzeciej zmianie jest $O(\varepsilon^2)$. Kontrakcja w skalach $\varepsilon B,h$ ma osłony pochodnych $O(1/B+\varepsilon B^2)$ tamże. Przeniesienie od dysku przy 2 do dysku przy $w_c$ odbywa się po stałym łuku bez cięcia, gdzie z (39.8) mamy $P'=2/w+O(\varepsilon)$ również dla małych zmian zespolonych. Stąd $P=2+2\log(w/2)+O(\varepsilon B)$ jak w LVII §4. Obwód dla $\log\mathcal D$ z LVIII §1 można wciąć przy całym tym łuku, bo graniczny promień $K$ dla $|\arg w|\le\pi/3$ jest oddzielony od 2.

Przy ustalonym potencjale różniczkowanie warunku brzegowego daje $\partial_\lambda G'=1/T$ z $T^2=(w-a)^2+b^2$, $T\sim w$ w nieskończoności. Po pomnożeniu przez $T$ oba brzegi są zgodne, osobliwości w końcach usuwalne i granica to 1. Stałą całkowania sprawdzamy w $A=a+ib$. Mamy $P(A)=-A-\varepsilon F_0(A)+i\pi\lambda$ w notacji LVII, a człon z ruchem $A$ kasuje się przez równość pochodnych w końcu. Zatem $\partial_\lambda P(A)=i\pi$ przy nieruchomym argumencie po wzięciu granicy. Dostajemy dokładnie
$$
 F_{*,\lambda}=2\log((w_*-a+T(w_*))/b).
$$
Przez $b^2\sim8h$, $w_*=2e^{i\phi}+O(\varepsilon)$ otrzymujemy pierwsze dwa wzory (65.4). W szczególności nie różniczkujemy asymptotyki (64.3).

Przy zmianie czasu zostaje $P_\theta(w_*)+w_*x_\theta(z_*)-\varepsilon_\theta e^{z_*}$. Pierwszy wyraz jest $O(\varepsilon B^2)$ przez Cauchy'ego, trzeci $O(\varepsilon)$. Drugi dąży do $-2(1+e^{i\phi})$. Przy $\phi=0$ pierwszy ma część urojoną $O(\varepsilon^2 B^2)$ przez rzeczywistość na osi i $\Im w_*=O(\varepsilon)$, trzeci $O(\varepsilon^2)$. W drugim $W+2/x=O(\varepsilon)$ z tą samą osłoną pochodnej i rzeczywistością na osi. Zastąpienie $W$ przez $-2/x$ kosztuje więc $O(\varepsilon^2)$ w części urojonej. Pozostaje
$$
 -2x_\theta/x=-2\left((1-\theta)^{-1}+(1+Y_\theta)/(\theta+Y)\right),
\quad Y=(1+z/L)^{1/k},\quad Y_\theta=O(\varepsilon^2).
$$
Ponieważ $\Im Y(z_*)=\pi\varepsilon+O(\varepsilon^2)$ otrzymujemy ostatni wzór.

Dla późniejszych błędów wystarczą pochodne $\log D_*$ po $\lambda,\theta,\log q$ ograniczone przez stałą potęgę $1/\varepsilon$. Dla czynnika Szegő wynika to z $\log\mathcal D=O(B)$ na powyższym obwodzie i osłon Cauchy'ego na zmniejszonych dyskach parametrów. Dla $g'$ stosujemy jawny iloraz z (20.3), $b\asymp\sqrt h$. Czynniki w $A_*$ mają ograniczone odwrotności, a pochodne co najwyżej wielomianowy koszt przez kartę siodła i (64.2). Przy różniczkowaniu kąta można użyć $\psi_*'=-\Im(x_*'/x_*)$ na danych rzeczywistych.

Przy ustalonym $\lambda,\theta$ pochodna $F_*$ po $\log q$ jest $O(\varepsilon B)$ jak w LIX §1. W dysku zmian $\log q$ z poprzedniego argumentu $F_*=2i\phi+O(\varepsilon B)$ przy $\theta=o(\varepsilon)$. Stąd przy $m=2q$ i stałym $p$
$$
 \partial_p\mathcal L_*=B+\log B+O(1),\quad
 \partial_m\mathcal L_*=-B-\log B+O(1),\quad
 \partial_\theta\mathcal L_*=-(a_\phi+o(1))q .
\tag{65.5}
$$
W środkowym wzorze użyliśmy $\lambda=2+O(\varepsilon)$ i czynnika $1/2$ przy różniczkowaniu $q$. Znak pozostaje ścisły również w małym stałym otoczeniu $H_k$ w zmiennej $hB/\varepsilon$. Przy $p=r$, $\theta=0$ dwa poziomy rzeczywiste
$$
 m=r-r/(k\log r)+(H_k\pm\delta)r/(2k\log r\,\log\log r)
$$
dają granice $H_k\pm\delta$ tej zmiennej. W całym przedziale $hB/\varepsilon$ rośnie po $q$, bo $q\,dh/dq=\lambda+O(\varepsilon^2)$ i $q\partial_q\log(B/\varepsilon)=O(\varepsilon)$. Z (64.3) mamy przeciwne znaki w (65.1). Daje to istnienie i jednoznaczność lokalną w (65.2). Wysyłając $\delta$ do zera, otrzymujemy rozwinięcie (63.2) dla $m_0$.

## 2. Granica górna

Bierzemy $m=U_r$. W $(r,q,0)$ mamy $\mathcal L_*\le-2+o(1)$ z (65.5). Ewentualny ciąg zer dla $p\le r$ redukujemy jak w [LIX §3](ALFA_LIX.md) i LXIII §2. W przypadku $h=o(\varepsilon)$ mamy $\lambda>2$, a $hB/\varepsilon$ rośnie przy zmniejszeniu $p$ oraz wzroście $\theta$, bo pochodna po $\log\varepsilon$ przy stałym $\lambda$ to $-h/\varepsilon+B(\lambda-2)/\varepsilon>0$. Stąd dolna granica $H_k$. Gdy granica wynosi $H_k$ i $\theta=o(\varepsilon)$, na całej drodze od $(r,0)$ do $(p,\theta)$, najpierw po rozmiarze i potem po czasie, nadal zachodzą oba te warunki. Z (65.5) dostajemy $\mathcal L_*\le-2+o(1)$, czyli $|Z|\le e^{-2}+o(1)$. Z (64.7) iloraz jest co najmniej $1-2e^{-2}+o(1)>0$. Pozostałe granice usuwa LXIII. Znak na ogonie i XXI §1 dają $m_f(r)\le U_r$.

## 3. Potęgi nieparzyste

Bierzemy $m=\lceil m_0-C_k/B_0\rceil-1$, $p=r$. Z (65.5) w zerze $\mathcal L_*\ge C_k-o(1)$ i $\mathcal L_*=O(B_0)$, bo odległość poziomu od $m_0$ wynosi co najwyżej $1+C_k/B_0$. Przesuwamy czas, aż $\mathcal L_*$ przebiegnie od $C_k/2$ do 0. Całość mieści się w $\theta=O(B_0/q)$. Na tym przedziale
$$
 \frac{d\mathcal T_*}{d\mathcal L_*}\ \longrightarrow\
 \frac{\sin\phi}{1+\cos\phi}>0
$$
przez (65.4), zatem zmiana argumentu przekracza $2\pi$ dla dużego $r$ przez wybór $C_k$. Istnieją dwa czasy, w których $Z$ jest dodatnie i ujemne rzeczywiste, przy $1\le |Z|\le\exp(C_k/2)$. Są to stałe przy ustalonym $k$. Z (64.7) granice znaków są przeciwne, gdyż $1-\beta^2=o(1)$. Macierz odniesienia pozostaje rzeczywista, ciągła i odwracalna między tymi czasami przez LVI §3 i LXIII §1, przy gładkim odcięciu promienia do $r_0$. Stąd jeden z podpisanych wrońskianów jest ujemny i $m_f(r)>m$ jak w LVIII §3.

## 4. Potęgi parzyste i trzy sąsiednie rozmiary

Nie trzeba czekać na obrót fazy o pełny okres. Dla $m=U_r-4$, $q=m/2$ ustalamy
$$
 s_0=\tfrac{\pi}{2}\varepsilon(q,0)B(q,0),\qquad R_0=16/s_0 .
$$
Dla rzeczywistych $r-2\le p\le r$ przy $\theta=0$ mamy
$$
 \mathcal L_*\ge B_0+\log B_0-O(1),\qquad
 \log R_0=B_0-\log B_0+O(1).
$$
Istotnie $m_0-m\ge3-2/B_0$, a utrata od zmiany rozmiaru jest najwyżej $2(B_0+\log B_0+O(1))$ z (65.5). Mamy też górną osłonę $O(B_0)$ dla $\mathcal L_*$. Możemy więc dobrać $\theta(p)>0$ rzędu co najwyżej $O(B_0/q)$ przez $\mathcal L_*=\log R_0$. Wzdłuż tej krzywej
$$
 \theta'(p)=(1+o(1))B_0/(4q),\qquad
 \frac{d}{dp}\mathcal T_*(p,q,\theta(p))=(1+o(1))s_0 .
\tag{65.6}
$$
Pierwszy wzór to (65.5). Drugi wynika z (65.4), bo $O(\varepsilon)=o(s_0)$, a wszystkie pochodne logarytmu amplitudy po tej krzywej kosztują $q^{-1+o(1)}$. Zachowaliśmy fazę $D_*$ w całości.

**Lemat o trzech rozmiarach.** Dla jednego z $p=r,r-1,r-2$ mamy $(-1)^p\cos\mathcal T_*\le-s_0/4$ dla dostatecznie dużego $r$. W przeciwnym razie, wzdłuż ciągu niepowodzeń, włączmy do środkowej fazy $\pi(r-1)$, otrzymując $y$. Mielibyśmy $\cos y>-s_0/4$ i $\cos(y\pm s_0(1+o(1)))<s_0/4$ na obu końcach. Zatem $\cos y=O(s_0)$ i $|\sin y|=1+o(1)$. Większy z obu końcowych cosinusów jest równy $\cos y+s_0(1+o(1))$, sprzeczność.

Dla tego całkowitego $p$ w pierwszym czasie $\Re Z\le-4$. Ponieważ $1-\beta^2=O(b^2\varepsilon^2)$, kwadratowy składnik w (64.7) kosztuje $O(b^2/B^2)=o(1)$ także dla $|Z|=R_0$. Iloraz jest ujemny. W drugim czasie powiększamy $\theta$ do $\mathcal L_*=-2$ i mamy dodatni iloraz. Na całym odcinku $q\Re F_*=O(\log q)$, $|Z|=q^{o(1)}$ w sensie osłony. Znów $m_f(r)>m$. To dowodzi (65.3), a wraz z §1 daje (63.2).

**Zakres i ryzyko.** Dla $k=2$ odzyskujemy współczynnik $2\log2$. Dla $k=3$ proponowany współczynnik wynosi $(3\log3+\pi/\sqrt3)/6$. Wartości w (65.3) wymagają oceny dokładnego progu z amplitudą i nie są certyfikatem żadnego małego rzędu. Krytyczne są zależności analityczne modelu macierzy, przeniesienie (56.2) na klasę XL.1, rozdzielenie (64.5) oraz bezwzględny błąd w (64.7) dla rosnącego modułu. [Testy](check_alfa_lxiii_lxv.py) nie sprawdzają tych założeń operatorowych.
