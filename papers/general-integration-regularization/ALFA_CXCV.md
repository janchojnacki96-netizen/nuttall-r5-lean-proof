# Alfa CXCV · wymierne dane i całki zachowujące postać wielomianową

17 grudnia 2026 · C · [Test znaku](ALFA_CXCIV.md) · [Kod](check_alfa_cxciv.py) · [Dowolne minimum](ALFA_CXCVI.md)

**Wniosek.** W poniższych dwóch klasach dla dowolnego ustalonego $r$ mamy algorytm rozstrzygający $m_f(r)=0$. Jeśli kolejne pierwotne przechodzą wskazany test współczynników aż do $m$, rozstrzygamy też $m_f(r)\le m$ i w wypadku odpowiedzi twierdzącej obliczamy dokładne minimum. Poziom 0 jest zawsze dostępny. Zakładamy dodatniość $f$ na półosi, wszystkie parametry i współczynniki są wymierne, wagi i $b_0$ dodatnie.

## 1. Jedna waga i dowolne wymierne k dodatnie

Piszemy $k=u/v$ z dodatnimi całkowitymi $u,v$, $t=x^v$, $Y=e^{b_0 x^u}$. Przyjmujemy
$$
 g=e^{c x^u-aY} P(x,Y).
$$
Na początku $P$ może zależeć tylko od $Y$, dopuszczamy również wielomiany w obu zmiennych. Po wyłączeniu wspólnego czynnika wykładniczego różniczkowanie po $t$ działa na $P$ jako
$$
 \frac{\mathcal A P}{v x^{v-1}},\quad
 \mathcal A P=P_x+u x^{u-1}\big(b_0 Y P_Y+(c-a b_0Y)P\big).
$$
Stosujemy tę regułę też do kolejnych ilorazów. Jedynymi mianownikami są dodatnie jednomiany w $x$. Zatem po ich usunięciu i wyjęciu dodatnich czynników z wierszy każdy podpisany wyznacznik ma znak z (194.1) na $x>0$. Wyznaczniki nie znikają tożsamościowo. Gdyby któryś znikał, przez analityczność na wnętrzu pochodne byłyby liniowo zależne nad stałymi. Istotnie przez eliminację w szeregach w jednym punkcie z liniowo niezależnych germów uzyskuje się bazę o różnych rzędach, a pierwszy wyraz wrońskianu zawiera niezerową Vandermonde'a tych rzędów. Równanie o stałych współczynnikach jest tu niemożliwe, bo cały wektor pochodnych maleje szybciej niż każda wykładnicza w $t$, a macierz cofająca rozwiązanie rośnie najwyżej wykładniczo. Używamy (67.1).

Pierwotna $Ig$ z wielomianem $Q$ przy tym samym czynniku wykładniczym istnieje wtedy i tylko wtedy, gdy
$$
 \mathcal A Q=-v x^{v-1} P.\tag{195.1}
$$
Granica w nieskończoności jest automatycznie zerowa. Dla niezerowego $Q$ lewa strona podnosi stopień po $Y$ dokładnie o jeden. Jeżeli najwyższy wyraz prawej strony to $p(x)Y^j$, potrzebny wyraz $Q$ to $-p(x)Y^{j-1}/(u x^{u-1}a b_0)$. Sprawdzamy wielomianowość, odejmujemy jego obraz i powtarzamy. Niezerowa reszta stopnia 0 po $Y$ lub niedozwolony mianownik kończy tę reprezentację. W kodzie to funkcje **primitive** i **single_weight**.

## 2. Wiele wag przy k równym 1

Dla $X=e^{b_0t}$ i wspólnego mianownika wag piszemy $a_j=l_j h$, $h>0$ wymierne, $l_j$ całkowite dodatnie. Funkcja ma postać $e^{ct}P(X,Z)$ z $Z=e^{-hX}$, gdzie $P=\sum P_j(X)Z^{l_j}$. Po wyłączeniu $e^{ct}$ różniczkujemy przez
$$
 c+b_0 X(\partial_X-hZ\partial_Z).
$$
Dostajemy (194.1) na $X>1$. Wykluczenie tożsamościowego zera jest jak w §1. Pierwotne sprawdzamy osobno dla każdego wykładnika przez (195.1), z $u=v=1$ i $Y=X$. W ten sposób traktujemy dowolne równości przy $m=0$ również dla kilku wag. Kod **many_weights** wykonuje test na danym poziomie. Nieskuteczność jednej reprezentacji pierwotnej nie rozstrzyga znaku na dalszych poziomach ani możliwości innej reprezentacji.

## 3. Dokładne przejście dla rzędu dwa

Dla $Y=e^t$, $f=Y(Y+1)e^{-aY}$, $a>0$, bez ograniczenia wymierności mamy
$$
 m_f(2)=\begin{cases}1,&0<a<1/4,\\0,&a\ge1/4.\end{cases}\tag{195.2}
$$
Rzeczywiście $(\log f)''=Y((Y+1)^{-2}-a)$, a $If=e^{-aY}(Y+1+1/a)/a$. Po zastąpieniu 1 przez $d=1+1/a$ w nawiasie przy $Y+d$ dodatni składnik krzywizny to $d/(Y+d)^2<1/d<a$. Zatem pierwszy poziom przechodzi zawsze. Przy $a=1/4$ styk jest wyłącznie w zerze, co nie wyklucza poziomu 0.

**Granica.** Nawet przy $k=1$ dla $P=1,c=0$ test (195.1) zatrzymuje się od razu. Nie wynika z tego brak całki. Przypadek ogólnych momentów i krytycznych wartości z CLXXXI pozostaje otwarty dla danych wymiernych.
