# Alfa LXXX · wybór jednego progu i uniknięcie zer amplitudy

17 grudnia 2026 · [Profil](ALFA_LXXVII.md) · [Grupy](ALFA_LXXVIII.md) · [Przejście do znaku](ALFA_LXXXI.md) · [Testy](check_alfa_lxxvii_lxxx.py)

**Cel.** Dopuszczamy koszty $D_n$ różniące się między grupami bez założenia monotoniczności. Na ciągu z $M(r)\to M_*>B_k$ wybierzemy czas i jeden rozmiar, dla którego wszystkie inne grupy mają duży ubytek w wykładniku. Trzeba jednocześnie uniknąć pierwiastków wielomianu wybranej grupy. Poniższe rozdzielenie progów jest argumentem skalarnym przy regularności działań z LII.

## 1. Warunki i rodzina progów

Przyjmujemy LXXVIII i warunek odstępów między środkami
$$
 \log^+\frac1{u_{n+1}-u_n}=o(u_n).
\tag{80.1}
$$
Na każdym przedziale $[c\log q,C'\log q]$, $0<c<C'<\infty$, liczba środków jest $q^{o(1)}$, a ich wzajemne odległości wynoszą co najmniej $q^{-o(1)}$. Wystarczy zsumować przedziały między kolejnymi środkami. Warunek nie dotyczy odległości wewnątrz grup. Wybieramy ciąg $q\sim r$ liczb całkowitych, a następnie mały **stały** przedział czasów $I=[\theta_1,2\theta_1]$ z $\theta_1>0$. Oznaczamy $x_n=u_n/\log q$, $b_n=k(\log q) D_n/(2q)$.

Przy $x$ w zwartym przedziale $K\subset(0,1)$, $0\le b\le b_{\max}$ oraz małych $\theta$ rozważmy rozwiązanie
$$
 G_q(x\log q/L,C,\theta)=b L/\log q,\qquad C=C_q(x,b,\theta),
\tag{80.2}
$$
gdzie $G_q$ jest z (79.2). Wystarczy prostokąt $K\times[0,b_{\max}]$ obejmujący wszystkich kandydatów w pobliżu maksimum. Funkcje $C_q$ zbiegają do $B(x,b,\theta)$ z (77.1) wraz z każdą ustaloną liczbą pochodnych. Wynika to z $G_C=-v<0$ i LII §2. W (80.2) poza dodatnim zakresem $C$ używamy wyłącznie lokalnych funkcji skalarnych na stałym obwodzie z XXXVI §2. Dla dowolnego ograniczonego $C$ są określone przy dostatecznie małym $1/L$ przez to samo twierdzenie o funkcji uwikłanej w pobliżu $s=\varepsilon=0$. Nie stosujemy tam osłon macierzowych.

Ustalmy $0<6\eta<M_*-B_k$. Wszystkie wartości $R_k(x_n)-b_n/v_{x_n}\ge M_*-3\eta$ leżą w takim prostokącie, z zapasem. Możemy objąć nim również możliwy zakres $I_0$ z LXXIX dla małych czasów i $C$ bliskich $M_*$. Zwiększamy $b_{\max}$ tak, by większe koszty miały zapas w (79.2) w tym zakresie. Przy dostatecznie małym $\theta_1$ maksimum (80.2) po indeksach prostokąta leży między $M_*-\eta$ i $M_*+\eta$ przez (77.5), $M(q)\to M_*$ i ciągłość jednostajną. Każdy maksymalizator musi mieć wartość początkową $\ge M_*-3\eta$. Zakładamy na tych ostatnich indeksach, równomiernie na ciągu,
$$
 w_n\le q^{-\xi}\quad\text{dla pewnego }\xi>1/2 .
\tag{80.3}
$$
Wystarczy osłona na jednym takim zbiorze dla pewnego dodatniego $\eta$, później można je zmniejszać. W szczególności dowolnie szybki zanik $w_n$ względem $e^{-u_n}$ w sensie $-\log w_n/u_n\to\infty$ wystarczy zawsze.

## 2. Rozdzielenie nawet przy zbiegu wielu kandydatów

Dla dwóch różnych parametrów $(x,b)$ i $(x',b')$ w prostokącie funkcje $B$ nie są identyczne na $I$. Jeśli $x=x'$, różnica to $-(b-b')/v$. Dla różnych $x$ większe z nich ma mniejsze $Z=(1-x)^{1/k}$. Gdy $\theta$ rośnie do tego $Z$, jego $v$ dąży do nieskończoności, $\alpha$ do zera, $B$ do $-\infty$, a druga funkcja pozostaje skończona. Korzystamy z tożsamości analitycznej funkcji rzeczywistych na wspólnym przedziale.

Również żadna niezerowa kombinacja $e_1 B_x+e_2 B_b$ ze stałymi współczynnikami nie znika tożsamościowo. Mamy $B_b=-1/v$. Przy $\theta\uparrow Z$ i $\tau=Z-\theta$ zachodzi
$$
 l\asymp\tau^{-1/2},\qquad v=\tfrac12\log(1/\tau)+O(1),
 \qquad B_x\sim \frac{P Z^d Z'(x)}{2h}\frac{l}{v\tau}.
$$
Istotnie $l=(1-y^2)^{-1/2}$, $1-y=\tau/h$, $l_x/l\sim -Z'(x)/(2\tau)$ i $v_x/v=O(1/(\tau v))$. Pochodna $\alpha_x$ jest $O(\tau^{-1/2})$. To daje niezerowy wyraz dominujący w $B_x$.

Przez zwartość istnieją $m\ge1$ i $c>0$ takie, że dla każdego $\theta\in I$ i różnych parametrów $z,z'$ w prostokącie
$$
 \max_{0\le j\le m}
 \left|\partial_\theta^j
 \frac{C_q(z,\theta)-C_q(z',\theta)}{\|z-z'\|}\right|\ge c
\tag{80.4}
$$
dla dużych $q$. Gdyby nie, wybieramy kolejno coraz więcej pochodnych z granicą zero i $q\to\infty$. Na podciągu przy różnych granicach parametrów dostajemy płaską różnicę funkcji $B$, a przy równych granicach płaską pochodną kierunkową przez całkę po odcinku i zbieżność kierunków. Obie możliwości wyklucza analityczność i poprzedni rachunek.

Pochodne ilorazu do rzędu $m+1$ są jednostajnie ograniczone przez całkę po odcinku. Dzielimy $I$ na stałą liczbę krótkich odcinków. Na każdym pewna pochodna rzędu $j\le m$ ma moduł $\ge c/2$. Zbiór, gdzie moduł ilorazu jest $\le t$ dla $0<t<c/2$, ma długość $O(t^{1/m})$. Dla $j=0$ jest pusty. Dla $j>0$ ze zbioru długości $a$ można wybrać $j+1$ punktów odległych od siebie o co najmniej $a/(3j)$ przez usuwanie przedziałów wokół wybranych punktów. Różnica dzielona ma moduł $O_j(t/a^j)$, a przez twierdzenie o wartości średniej co najmniej $c/(2j!)$. To daje tezę.

Z (80.1) odległość parametrów wynosi co najmniej $q^{-o(1)}$. Sumujemy powyższą osłonę po $q^{o(1)}$ parach. Po odrzuceniu zbioru czasów długości $o(1)$ wszystkie progi są od siebie odległe o więcej niż $q^{-1/4}$. Nie zakładamy losowości faz ani ograniczenia liczby konkurentów stałą.

## 3. Jednoczesna kontrola pierwiastków

Dla każdego kandydata z (80.3) stosujemy jeden wspólny wykładnik $a<1/2$ i $J=\lceil q^a\rceil$ z (78.6). Liczymy $z_n(\theta)=q\varepsilon e^{u_{*,n}}$ na **własnym** progu (80.2). Przez (52.4) i LII §2
$$
 |z_n|\asymp q/\log q,\qquad
 \frac{d}{d\theta}\log|z_n|=\frac{l^2}{1-\theta}+o(1)>c'>0 .
\tag{80.5}
$$
Istotnie główny wyraz to $2q l Z^d/(kLh)$ z $Z=(1-x_n)^{1/k}$ w granicznym wzorze. Przy stałym $x_n$ pochodna $\log(l/h)$ to $(1+\sinh^2 v)/h$. Zmiana $u_n/L$ wobec $x_n$ i jej pochodna mają rząd $O(\log\log q/\log q)$. Zależność od $C_q$ w $e^{u_*}$ zaczyna się w wyrazie rzędu $1/L$.

Niech $\zeta$ przebiega pierwiastki $Q_n$ z krotnościami. Kładziemy $d_\zeta=|z_n-\zeta|/\max(|z_n|,|\zeta|)$. Przez (80.5) zbiór $d_\zeta<t$ ma długość $O(t)$ dla $0<t<1/2$, przez samo porównanie modułów. Dla zera w początku $d_\zeta=1$. Dla wszystkich kandydatów naraz mamy co najwyżej $q^{a+o(1)}$ pierwiastków. Usuwamy czasy z jakimkolwiek $d_\zeta<q^{-2}$. Całka z $\min(1/d_\zeta,q^2)$ wynosi $O(\log q)$ przez całkowanie osłony zbiorów poziomicowych. Wybieramy $a<a'<1/2$. Niech $N_q$ oznacza liczbę kandydatów i $L_q^*=\sqrt{\log q\,(1+\log(N_q+1))}=o(\log q)$. Po dalszym usunięciu zbioru długości $o(1)$ mamy dla każdego kandydata
$$
 \sum_\zeta 1/d_\zeta\le q^{a'},\qquad
 \sum_\zeta\log(2/d_\zeta)\le J L_q^* .
\tag{80.6}
$$
Pierwsze oszacowanie wynika z nierówności Markowa dla sumy obciętych odwrotności po wszystkich grupach. Dla każdej grupy z $m_n>0$ pierwiastkami stosujemy wypukłość wykładnika
$$
 \exp\left(\frac1{2m_n}\sum_\zeta\log(2/d_\zeta)\right)
 \le\frac1{m_n}\sum_\zeta (2/d_\zeta)^{1/2}.
$$
Prawa strona ma ograniczoną całkę niezależnie od grupy. Suma długości wyjątków to najwyżej $O(N_q e^{-L_q^*/2})=o(1)$. Przy braku pierwiastków obie sumy są zerowe.

Wybieramy czas $\theta_*$ w pozostałym zbiorze, w środkowej połowie $I$. Przez rozkład na czynniki
$$
 |Q_n(z_n)|\ge
 \exp(-J L_q^*)\sum_{l=0}^J |b_{n,l}|\,|z_n|^l
 \ge \tfrac12 E_n^*\exp(-J L_q^*) .
\tag{80.7}
$$
Istotnie suma modułów jest co najwyżej modułem współczynnika wiodącego razy iloczyn $|z_n|+|\zeta|$. W szczególności błąd (78.6) jest pomijalny względem (80.7). Przy zmianie argumentu o względną wielkość $\rho$ iloraz modułów wielomianu względem środka jest co najwyżej $\exp(\rho q^{a'})$ przez pierwszy warunek (80.6), a sam iloraz zespolony różni się od 1 o co najwyżej $\exp(\rho q^{a'})-1$. To ostatnie wynika z rozwinięcia iloczynu. Te osłony są potrzebne przy całkowaniu, gdy sama wielkość amplitudy może być bardzo mała.

**Wynik.** W chwili $\theta_*$ jedyny najwyższy próg jest oddzielony o $q^{-1/4}$, a odpowiedni wielomian spełnia (80.7) i kontrolę zmian. [LXXXI](ALFA_LXXXI.md) przechodzi od tego wyboru do dwóch przeciwnych znaków rzeczywistych wyznaczników.
