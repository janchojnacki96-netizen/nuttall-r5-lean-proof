# Alfa CXXVI · znak pełnego wyznacznika i koniec dowodu (121.2)

17 grudnia 2026 · [Teza](ALFA_CXXI.md) · [Dwa czasy](ALFA_CXXV.md) · [Wariacja i znak](ALFA_CVIII.md)

**Projekt zależny od analizy konturu.** Weryfikujemy przejście od lokalnego funkcjonału do wszystkich wyrazów rozwinięcia wyznacznika. W szczególności nie mnożymy błędu jądra przez całkowitą wariację na dwóch prostokątach.

## 1. Suma Fredholma

Pracujemy z jednym z dwóch czasów z CXXV, przy tych samych całkowitych $p',m'$. Z (37.1) i LXXIX §2 korzystamy z dokładnego rozkładu $M-M^\circ$ na parę części lokalnych i resztę. Wybieramy współśrodkowe dyski wokół $w_0,\bar w_0$ tak, by najmniejsze mieściły drogi, następne pozwalały stosować (125.4), a nieco większe leżały w kartach analityczności jądra. Odstępy są stałe. Z (125.4) i sprzężenia wynika w normie na ograniczonych funkcjach holomorficznych na sumie dysków
$$
 \mathcal L_{\rm loc}(g)=\mu_* g(w_0)+\bar\mu_*g(\bar w_0)+o(1)\|g\|_\infty,
 \qquad \mu_*=I_*J(w_0)=O(1).
 \tag{126.1}
$$
Na dopełnieniu mamy wariację $O(e^{-c_1 R})$ z CXXII §4. Dokładne znormalizowane jądro $K_{q'}$ jest ograniczone na iloczynach większych dysków. Dla par zewnętrznych albo mieszanych ma osłonę $O(T^D)$ z pewnym stałym $D$ przez (23.3) oraz LIII §1. Pozostaje holomorficzne w lokalnych zmiennych, także na przekątnej.

W wyrazie rzędu $j$ rozwinięcia z XX §4 przy $l$ punktach zewnętrznych dzielimy odpowiadające im wiersze i kolumny przez $T^D$. Z nierówności Hadamarda norma wyznacznika jako funkcji pozostałych zmiennych jest ograniczona przez $j^{j/2}C^j T^{2Dl}$. Stosujemy kolejno funkcjonały z (126.1), pozostawiając pozostałe zmienne w ich dyskach. Osobna holomorficzność zachowuje się po całkowaniu, gdyż dla ustalonego rzędu wszystkie miary są skończone. Sumowanie po $l\ge1$ i $j$ jest ograniczone przez
$$
 \sum_{j\ge1}\frac{j^{j/2}C_2^j}{j!}
   \big((1+T^{2D}e^{-c_1R})^j-1\big)=o(1).
$$
Dla $l=0$ teleskopujemy zmianę rzeczywistych funkcjonałów na dwie masy. Łączny błąd jest ograniczony przez $o(1)\sum_{j\ge1}j^{1+j/2} C_3^j/j!=o(1)$. Obie osłony są jednostajne w górnym ograniczeniu stopnia rzeczywistego wyznacznika. Zbieżność wynika ze wzoru Stirlinga.

Po zastąpieniu przez masy wszystkie wyrazy stopnia powyżej dwóch są zerowe przez powtórzenie wiersza. W czterech wartościach jądra zastępujemy dopiero teraz $K_{q'}$ przez $K_*$ z błędem $o(1)$ i bierzemy jego graniczne wartości jak w CXXV §1. To daje z (54.5)
$$
 \frac{\det M}{\det M^\circ}=|1+Z(y)|^2-\tanh^2(v_0)|Z(y)|^2+o(1).
 \tag{126.2}
$$

## 2. Dolna granica dla każdego dużego rzędu

Wybór (125.5) daje dwa przeciwne znaki z zapasem. Po drodze pomiędzy tymi czasami $M^\circ$ jest rzeczywista, ciągła i odwracalna przez XXXVI i XX.2 w zakresie LXXIX. Stosujemy **tę samą** definicję pełnej macierzy odniesienia od $X_c$ dla obu czasów i w środku. Zatem w jednym z czasów $T_{p',m'}[f]<0$. Mamy $p'\le r$ oraz $m'\ge2q$. Z XXI §1 i dziedziczenia znaku przy całkowaniu
$$
 m_f(r)>2q,\qquad
 \liminf E_r\ge c-3\eta .
$$
Dla każdego dostatecznie małego ustalonego $\eta>0$ konstrukcja działa dla wszystkich wystarczająco dużych $r$. Najpierw bierzemy granicę dolną, potem $\eta\downarrow0$. Wraz z górną granicą z CIX §1 daje to (121.2). Nie wolno zamieniać tych dwóch przejść, a błąd może zależeć od siatki i od funkcji z (121.1).

## 3. Zakres wniosku i punkty audytu

- Dowód obejmuje (109.1)–(109.2) z (121.1), w tym przypadek (116.1) bez (116.3). Nie wymaga arytmetycznej struktury zbioru wartości $d_n$. Przy $k=1/4$, $s=1/3$, $b(v)=v/3$, $\ell=1$ otrzymujemy tę samą stałą $R_{1/4}(1/3)$ co w XCVIII.
- W (117.1) chodzi o inną sumę, przy parametrach utrzymujących rzeczywiste maksimum na wysokości 0. Tutaj górny punkt pomocniczej rodziny ma wysokość rzędu $q/T^{3/2}$. W (123.6) dopuszczamy stratę $q/T^2$ w logarytmie. Następnie (124.1) obniża rozmiar do rzeczywistego maksimum o zadanym module. Żaden z tych kroków nie przywraca (107.5).
- Nadal wymagają audytu XX.2 i XXIII, osłony zewnętrzne LIII i LXXIX, zgodność (122.4) z rzeczywistym konturem, zespolona wersja (123.3)–(123.5), osłona wariacji w CXXIV §3 i zaokrąglenie (125.2). Lemat CXX jest od nich niezależny. Przy luce w tym nowym przejściu pozostaje wcześniejszy projekt (116.2) w jego zakresie.
- Nie wynika stąd teza dla wszystkich szeregów z $\tau/\Gamma=1$ bez warunków na siatkę. Niezależnym problemem jest tempo na podciągach zerowych w klasach XCIX przy braku (118.1).

[Próby CXX](check_alfa_cxx.py) · [Odzyskanie współczynnika](check_alfa_cxxiii.py) · [Krok całkowity i dwa znaki](check_alfa_cxxv.py)
