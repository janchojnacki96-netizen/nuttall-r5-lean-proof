# Alfa CLXXVIII · cały przedział granic przy tych samych modułach

17 grudnia 2026 · A · [Początkowy przykład](ALFA_CLIX.md) · [Profil](ALFA_CLXXVII.md) · [Test](check_alfa_clxxviii.py)

Zachowujemy $k_c<k<1/2$, $\sigma=\sigma_k$, $r_j,T_j,A_j$ z CLIX i dowolne stałe $H>4$, $\alpha>0$. Zmieniamy $n_j$ na $\lfloor\alpha r_j/T_j^2\rfloor$, $h_j=r_j^{-H}$. Przy $Y=e^{t^k}$ badamy
$$
 f_\pm=e^{-Y}+\sum_j e^{-A_jY}
              \left(\frac{1\pm e^{-h_jY}}2\right)^{n_j}.
$$
Najpierw wyliczymy koszt bez założeń o konturach. Przy $r=r_j$ na każdym stałym zwartym przedziale wewnętrznym występuje najwyżej jeden blok generujący. Wszystkie jego węzły mieszczą się w jednym bloku CLXXVI. Rzeczywiście ich rozrzut jest $O(nh/(TA))=o(1/r)$, zaś wykluczenia przy wyborze najbliższych cięć mają łączną długość $O(1/r)$, bo nakładają się. Warunek (176.1) zachodzi przez $O(n\log T)=o(R)$, $R=r/T$.

Dla znaku plus moment zerowy wynosi 1. Dla minusa $\Lambda$ jest z dokładnością do znaku $2^{-n}\Delta_h^n$ w zmiennej $a$ przy $a=A$. Liczba węzłów wynosi $n+1$. Dla pierwszego momentu pochodna rzędu $n$ funkcji $\log a/T-\xi$ ma stały znak i moduł $(n-1)!/(Ta^n)$. Przez $n$ zastosowań podstawowego twierdzenia rachunku całkowego
$$
 L_-\ge 2^{-n}h^n(n-1)!/(T(A+nh)^n).
$$
Dla każdego $0\le l\le n$ potęga $(\log a/T-\xi)^l$ jest ograniczona przez 1 na okręgach o promieniu $A/2$ wokół punktów $[A,A+nh]$ przy dużych rzędach. Z osłony Cauchy'ego i tego samego wzoru całkowego
$$
 L_-\le 2^{-n} h^n n!(2/A)^n .
$$
Ponieważ $\log n=T-2\log T+O(1)$ i $nh/A=o(1)$, mamy
$$
 \frac{D_-}{R}\to\alpha(H+\sigma-1),\qquad D_+=0.\tag{178.1}
$$
Czynnik $-1$ w nawiasie pochodzi z silni. Sama szerokość nośnika albo suma modułów nie daje tego rachunku.

**Wniosek przy wejściach CLXXVII.** Dodatniość, wzrost i (35.2) sprawdzamy jak w CLIX, bo $n_j h_j=o(1)$. Pozostałe bloki mają położenia dążące do zera albo leżą poza zakresem. Zatem
$$
 E^+_{r_j}\to\mathcal C(k),\qquad
 E^-_{r_j}\to\max\left(0,\mathcal C(k)-
   \frac{k\alpha(H+\sigma-1)}{2v_\sigma}\right).\tag{178.2}
$$
Zmieniając $\alpha$ uzyskujemy wszystkie wartości poniżej $\mathcal C(k)$, w tym 0. Dla każdej wybranej wartości porównywana para ma dokładnie te same wagi i moduły.

## Jedna lista wag i modułów dla całego przedziału

Można ustalić także $\alpha$, listę i moduły **wspólnie dla wszystkich granic**. Wybierzmy
$$
 K=2v_\sigma\mathcal C(k)/k,\qquad \alpha(H+\sigma-1)>K .
$$
W miejscu jednego bloku przy $r_j$ umieszczamy $j+1$ rozłącznych kopii o początkach $A+2lnh$, $0\le l\le j$. Każdej dajemy mnożnik
$$
 (j+1)^{-1}\exp(-R K l/j).
$$
Indeksy rozpoczynamy od 1. Przy ustalonym $0\le t\le1$ wybieramy plus w kopii $l=\lfloor tj\rfloor$ i minus we wszystkich pozostałych. Po rozwinięciu na pojedyncze składniki zmieniają się wyłącznie znaki. Wszystkie funkcje są dodatnie. W osłonie pochodnej przy $Y=1$ w CLIX wystarczy zamienić $nh$ na $(2j+1)nh$ i użyć sumy mnożników $\le1$.

Nadal $(j+1)n\log T=o(R)$, gdyż $T_j$ rośnie co najmniej przez podnoszenie do kwadratu. Węzły na całej tej liście przy $r_j$ mają rozrzut $o(1/r)$, więc są w jednym bloku. Moment zerowy jest dokładnie mnożnikiem wybranej kopii plus. Wszystkie jej momenty mają moduł co najwyżej tej liczby. Górna osłona przez Cauchy'ego dla każdej kopii minus działa dla **wszystkich** $l'<(j+1)(n+1)$, bo moduł podstawy potęgi na okręgach nadal jest mniejszy od 1. Łącznie wkład tych kopii jest co najwyżej $\exp(-R(\alpha(H+\sigma-1)+o(1)))$. Stąd $D_B/R\to Kt$. Przy wejściach CLXXVII otrzymujemy na jednej ustalonej liście wag i modułów
$$
 \boxed{E_{r_j}(f_t)\longrightarrow (1-t)\mathcal C(k),\qquad 0\le t\le1.}\tag{178.3}
$$
Są to granice na wspólnym podciągu, a nie twierdzenie o zbieżności dla wszystkich rzędów.
