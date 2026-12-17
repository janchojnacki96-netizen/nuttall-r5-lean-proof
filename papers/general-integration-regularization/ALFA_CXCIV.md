# Alfa CXCIV · dokładny test znaku dla jednej wykładniczej

17 grudnia 2026 · C · [Model porównań](ALFA_CLXXXI.md) · [Zastosowania](ALFA_CXCV.md) · [Implementacja](check_alfa_cxciv.py)

**Twierdzenie algorytmiczne.** Dla $P\in\mathbb Q[X,Z]$, $b\in\mathbb Q\setminus\{0\}$, całkowitego $n\ge1$ i wymiernego $a\ge0$ można rozstrzygnąć obie nierówności
$$
 P(x,e^{b x^n})>0\quad(x>a),\qquad
 P(x,e^{b x^n})\ge0\quad(x>a).\tag{194.1}
$$
Algorytm obejmuje równości i nie wymaga porównywania wartości w dokładnie zadanych zerach transcendentalnych. Wykorzystuje [twierdzenie Lindemanna](https://encyclopediaofmath.org/wiki/Lindemann_theorem) o przestępności $e^\alpha$ dla niezerowego algebraicznego $\alpha$. Brak założenia o dodatkowej informacji na temat zer jest istotny w świetle [CLXXXII](ALFA_CLXXXII.md).

## 1. Krotności

Wielomian zerowy rozpoznajemy wprost. Dla pozostałych znamy znak na końcu półosi. Wybieramy potęgę $Z$ najwyższą przy $b>0$, najniższą przy $b<0$, a przy niej współczynnik najwyższej potęgi $X$. Kolejne wyrazy są asymptotycznie mniejsze. Rozkładamy $P$ nad $\mathbb Q$ na potęgi różnych czynników nierozkładalnych. Czynnik $Z$ jest zawsze dodatni. Zera czynników tylko od $X$ są algebraiczne i liczymy je metodą Sturma na otwartej półosi.

Niech $F$ będzie pozostałym czynnikiem. Jest pierwotny jako wielomian w $Z$. Dla każdego algebraicznego $x>0$ wielomian $F(x,Z)$ jest niezerowy przez brak wspólnego dzielnika współczynników i nie znika w $e^{b x^n}$ przez twierdzenie Lindemanna. Stąd zera leżą wyłącznie w przestępnych $x$. Nie mogą ich dzielić dwa różne czynniki, bo ich niezerowy rugownik względem $Z$ miałby przestępny pierwiastek.

Dla $\mathcal L=\partial_X+bnX^{n-1}Z\partial_Z$ mamy też $\gcd(F,\mathcal L F)=1$. W przeciwnym razie $\mathcal L F=H(X)F$ z porównania stopni po $Z$. Dla dwóch niezerowych współczynników $p_i,p_j$ przy różnych potęgach musiałoby być
$$
 p_i'/p_i-p_j'/p_j=(j-i)bn X^{n-1}.
$$
Lewa strona znika w nieskończoności, prawa nie. Jeden współczynnik dawałby już wykluczony przypadek. Ponownie stosujemy rugownik, więc każde zero $F(x,e^{b x^n})$ przy $x>0$ jest proste. Także nierozkładalne czynniki zależne wyłącznie od $X$ mają zera proste.

W rezultacie przy dodatnim znaku końcowym warunkiem nieujemności jest brak zer czynników o **nieparzystej** krotności. Dla ścisłości sprawdzamy wszystkie. Każde zero nieparzyste daje ujemny otwarty przedział po jednej stronie, a różne czynniki nie mogą się tam wzajemnie skasować.

## 2. Test istnienia zera czynnika

Po podzieleniu przez dominującą potęgę $e^{j b x^n}$ badamy
$$
 H(x)=\sum_{l\ge0} p_l(x)e^{-l |b| x^n},\qquad p_0\ne0 .
$$
Jeśli $c x^d$ jest wyrazem wiodącym $p_0$, $S_0$ sumą modułów pozostałych współczynników $p_0$, $S_1$ sumą modułów wszystkich współczynników z $l>0$, a $D$ największym stopniem, dla $x\ge R\ge1$ mamy
$$
 |H(x)/x^d-c|\le S_0/R+S_1 R^D e^{-|b|R^n}
 \quad\text{gdy}\quad n|b| R^n\ge D .
$$
Kolejne podwojenia $R>a$ i wymierne osłony wykładniczej dają prawą stronę mniejszą od $|c|$. Dla samego wyboru $R$ wystarczy odwrotność sumy Taylora do stopnia $D+2$ przy dodatnim argumencie.

Gdy $a=0$, obliczamy pierwszą niezerową pochodną $H^{(j)}(0)$ w arytmetyce wymiernej. Istnieje przez analityczność i niezerowy ogon. Na $[0,\epsilon]$ potwierdzamy jej stały ścisły znak przez zwężanie przedziału i zwiększanie dokładności. Stąd na $(0,\epsilon]$ brak zer, nawet gdy 0 jest zerem wysokiej krotności. Przy $a>0$ mamy już wartość niezerową na lewym końcu dla rozważanego czynnika.

Na pozostałym zwartym przedziale sprawdzamy, czy osłona $H$ wyklucza 0 lub czy wartości na końcach są przeciwnych znaków. W przeciwnym razie dzielimy przedział na połowy, podnosząc dokładność. Końce są wymierne dodatnie, więc ich znaki zawsze można ustalić. Przy braku zera minimum modułu jest dodatnie i wszystkie dostatecznie małe odcinki odpadają. Przy obecności zera prostego ostatecznie trafi ono między dwa końce o przeciwnych znakach. Potrzebne jest przeszukiwanie wszerz lub pełnymi poziomami. To dowodzi zakończenia bez dolnej osłony odległości od zera jako danej wejściowej.

**Realizacja.** Kod używa ułamków i sum Taylora. Dla $s\ge0$ po zsumowaniu do $m$, gdy $s/(m+2)<1$, pozostały dodatni ogon dla $e^s$ jest co najwyżej $(s^{m+1}/(m+1)!)/(1-s/(m+2))$. Odwracamy oba końce. Przy dużym $s$ można użyć 0 jako dolnej granicy dla $e^{-s}$ do czasu zwiększenia stopnia. Nie podajemy osłony złożoności. Wiele zmiennych wykładniczych lub dodatkowe całki z CLXXXI mogą wymagać innego testu.
