# Alfa CIX · zmienna siatka i koszt bez granicy ilorazu

17 grudnia 2026 · [Punkty 2 i 5](STATUS.md#kolejnosc) · [Lokalne granice](ALFA_CVII.md) · [Znak](ALFA_CVIII.md) · [Test](check_alfa_cvii_cviii.py)

**Projekt rozszerzenia (108.1).** Niech $0<k<1/2$, $0<s<\sigma_k$ i $c=R_k(s)>0$. Niech $b,\ell$ będą rzeczywistymi funkcjami klasy $C^5$ na dostatecznie późnej półosi, przy czym
$$
 \begin{aligned}
 &b'(v)\to s,\qquad b^{(j)}(v)\to0\quad(2\le j\le5),\\
 &0<l_0\le\ell(v)\le l_1,\qquad \ell^{(j)}(v)\to0\quad(1\le j\le5).
 \end{aligned}
\tag{109.1}
$$
Rozważmy szereg
$$
 Y=e^{t^k},\quad
 f(t)=e^{-Y}+\sum_{n\ge n_0}d_n
       \exp\big(-n\ell(\log n)-e^{b(\log n)}Y\big).
\tag{109.2}
$$
Wybieramy $n_0$ tak, by $b$ było dodatnie i rosnące w użytym zakresie oraz $\sum_{n\ge n_0} e^{-nl_0}<1$. Przy $|d_n|\le1$ mamy wtedy dodatniość. Wystarczy jeden z warunków na mnożniki.

1. Warunek CVII, czyli $d_n$ zbliżają się do skończonego zbioru wartości, a bloki stałej długości zawierają wyraz oddzielony od zera.
2. Istnieją $\omega_b,\alpha\in\mathbb R$, całkowite $m\ge1$ i $a_0>0$ takie, że dla każdego dostatecznie dużego $N$
$$
 \Re\left(e^{i\alpha}\sum_{j=0}^{m-1} d_{N+j}e^{i(N+j)\omega_b}\right)
 \ge m a_0 .
\tag{109.3}
$$

Drugi warunek obejmuje np. dowolne $d_n\in[1/3,1]$ i $d_n=(-1)^n u_n$ dla zupełnie dowolnych $u_n\in[1/3,1]$. Dopuszcza również zmiany znaku wewnątrz bloków. Przy założeniach konturowych CVIII projekt daje
$$
 \boxed{E_r\to R_k(s).}
\tag{109.4}
$$
W szczególności przy dowolnych znakach $\pm1$ możemy wziąć $b(v)=sv+\sqrt v$, $\ell(v)=2+\sin(\log v)$. Wtedy $a_n/n^s\to\infty$ i koszt podzielony przez $n$ nie ma granicy. Wykładniki z (85.1) wynoszą $\tau=\Gamma=1/s$ dla tej siatki i tych modułów.

## 1. Rzeczywiste maksimum

Mamy $u_n=b(\log n)=s\log n+o(\log n)$, $u_{n+1}-u_n\sim s/n$. Na górze szacujemy przez wszystkie indeksy z kosztem $n\ell(\log n)$ jak w CVIII, więc (79.1) i LXXVII dają $\limsup E_r\le c$. Nie nakładamy dolnego ograniczenia na każdą niezerową wartość $|d_n|$.

Zostawmy $T=\log q$, $J=(T/L)G_q$, $P_0=\Im F_*$ z XCVII i argumenty jak w (97.3), lecz teraz $x(n)=b(\log n)/T$. Dla indeksu rzeczywistego piszemy
$$
 H(n)=2qJ(x(n),C,\theta)/(kT)-n\ell(\log n),\qquad
 \psi(n)=qP_0(x(n),C,\theta).
$$
Oznaczmy $v=\log n$, $d(v)=\ell(v)+\ell'(v)$, gdzie funkcja $d$ nie jest mnożnikiem $d_n$. Przy $N_*=qa/T^2$, $v_*=T-2\log T+\log a$ równania $H=H'=0$ to
$$
 J(x_*,C,\theta)=\frac{ka}{2T}\ell(v_*),\qquad
 a=\frac{2J_x(x_*,C,\theta)b'(v_*)}{k d(v_*)}.
\tag{109.5}
$$
Wybieramy $I$ jak w XCVII. W pierwszym równaniu pochodna po $C$ jest oddzielona od zera i wyznacza $C=C_b(\theta)+o(1)$ dla $a$ w dowolnym ustalonym zwartym podprzedziale dodatniej półosi, z $C_a=O(1/T)$. Po tej eliminacji prawa strona drugiego równania mieści się w stałym przedziale $[a_-,a_+]$ z $a_->0$, dobranym z zapasem przez $G_x>0$ i (109.1). Jej pochodna po $a$ jest $o(1)$, gdyż $x_{*,a}=O(1/T)$, $b''$ i $d'$ dążą do zera. Mamy jedno rozwiązanie na tym przedziale. Uzyskujemy
$$
 a=\frac{2s G_x(s,C_b,\theta)}{k\ell(T-2\log T)}+o(1).
$$
Wolno usunąć ograniczone $\log a$ w argumencie $\ell$ przez (109.1). Nie usuwamy wyrazu $-2\log T$ bez dodatkowych założeń o tempie zaniku pochodnej.

Przy $n$ z $x(n)$ blisko $s$ mamy
$$
 H'(n)=\frac{2q}{kT^2 n}J_x b'-d,\quad
 H''(n)=\frac{2q}{kT^2 n^2}
 \left(\frac{J_{xx}(b')^2}{T}+J_x(b''-b')\right)-\frac{d'}n.
\tag{109.6}
$$
Dla $n/N_*$ w dowolnym stałym zwartym przedziale dodatnim mamy $-H''\asymp1/N_*$. Poza dostatecznie szerokim takim przedziałem w karcie decyduje znak $H'$ z pierwszego wzoru, dodatni po lewej i ujemny po prawej. Zatem poza $[N_*/2,2N_*]$ jest co najmniej stała razy $N_*$ straty. Dla $x<s$ oddalonego od $s$ działa ścisły zapas z LXXXV §1 przy małych czasach, dla $x>s$ oddalonego od $s$ mamy $n\ge q^{1+\xi}$ z pewnym $\xi>0$. To sprawdza osłony poza oknem bez założenia globalnej wklęsłości $H$.

## 2. Zapas w pochodnej fazy

Dla $R$ z (97.5) dostajemy
$$
 \frac{\omega}{T}=\frac{P_{0,x} b'(v_*)}{a}
   =\frac{kP_{0,x}d(v_*)}{2J_x}
   =\ell(T-2\log T) R(\theta)+o(1),\qquad \omega=\psi'(N_*).
\tag{109.7}
$$
Ostatni błąd dąży do zera także po jednej pochodnej po $\theta$. Istotnie macierz równań z (109.5) po przeniesieniu prawej strony na lewo ma wyznacznik oddzielony od 0, jej wpisy są ograniczone, a pochodne cząstkowe po $T$ obu równań przy ustalonych $a,C,\theta$ to $o(1)$ przez $b(v)/v\to s$, (109.1) i karty XCVII. Mamy $a_T,C_T=o(1)$, $a_\theta=O(1)$, $C_\theta=C_b'+o(1)$ i ograniczone drugie pochodne. W szczególności $\partial_T\log N_*=1+o(1)$, $\partial_T\omega=o(T)$, a wszystkie drugie pochodne $\omega$ są $O(T)$. Przy stałym $N_*$ nadal
$$
 \frac1T\frac{d\omega}{d\theta}
 =\ell(T-2\log T)R'(\theta)+o(1)
$$
z modułem oddzielonym od zera. Słabsza osłona $\partial_T\omega=o(T)$ wystarcza też po zaokrągleniu środka w CVII §5, bo błąd kąta jest $o(T/N_*)=o(1)$. Dostajemy te same przedziały faz.

Po dwóch pochodnych po $\omega$ w (107.4) potrzebujemy osłon $O(1/N_*)$ dla pochodnych $H'',\psi''$ wzdłuż drogi stałego środka. Wynikają z (109.6) i analogicznego wzoru dla $\psi''$ z czynnikiem $q/(Tn^2)$ w miejscu $2q/(kT^2n^2)$, przy $d'=0$ w tym drugim wzorze. Punkty $N_*+tj$ są na tej drodze stałe, a $T,\theta$ mają pochodne pierwszego i drugiego rzędu $O(1/T)$ względem fazy. Dowód (107.4) działa więc także tutaj. W (108.3)–(108.5) wystarczy $|x(N+j)-x(N)|\le C|j|/(NT)$, ograniczone pochodne po $j/N$ i pełne skasowanie kosztu $n\ell(\log n)$ przy zmianie $q,p,\theta$. Każdy warunek wynika z (109.1) przy ustalonym $n$. Przy pierwszym warunku na $d_n$ kończymy dowodami CVII §§3–5 i CVIII.

## 3. Mnożniki z (109.3)

Wystarczy dla tych mnożników dowieść (107.5). Przy $q=Q$ z CVII wybieramy $\omega=\omega_b$ modulo $2\pi$ na środkowej połowie $I_1$ przez (109.7), potem korygujemy środek do liczby całkowitej jak w CVII §5. Gdyby (107.5) zawiodło, przechodzimy do podciągu ze zbieżnością wszystkich $d_{N+j}\to d_j^*$ oraz $e^{i(\alpha+N\omega_b)}\to z_0$. Jak w CVII §3 dystrybucja szeregu $\sum_j d_j^* e^{ij\omega}$ znika w otoczeniu $\omega_b$. Wobec tego ciąg
$$
 u_j=z_0 d_j^* e^{ij\omega_b}
$$
ma szereg Fouriera znikający w otoczeniu 0. Tak samo ciąg średnich $v_j=(u_j+\cdots+u_{j+m-1})/m$ przez przesunięcia indeksów. Mamy jednak $\Re v_j\ge a_0$ dla wszystkich $j$ przez (109.3). Wybierzmy gładką rzeczywistą nieujemną funkcję $\chi$ o małym nośniku wokół 0 i dodatniej całce. Jej okresowy splot z $\chi(-\cdot)$ jest wsparty w luce i ma współczynniki $|\widehat\chi(j)|^2$. Parowanie z szeregiem $v_j$ ma więc ściśle dodatnią część rzeczywistą, sprzeczność. Teraz CVIII daje (109.4).

**Zakres.** Wciąż kontrolujemy pochodne siatki i głównej części kosztu. Wynik nie obejmuje dowolnych lokalnych zmian $b'$ i $\ell'$ ani dowolnych modułów z niezależnymi, zmiennymi znakami. [Test](check_alfa_cvii_cviii.py) sprawdza różniczkowanie modelu (109.5)–(109.7) i skończone sumy z (109.3).
