# Dowolne podzbiory składników theta. Klasyfikacja dla rzędu 39

**Projekt Zrozumienie · 13 grudnia 2026 · dowód wspomagany komputerowo do niezależnego audytu**

## Co się dzieje po usunięciu kilku składników?

Dla niepustego zbioru indeksów $S\subseteq\{1,2,\ldots\}$ piszemy $m_S(r)$ na oznaczenie minimalnej liczby całkowań ogonowych, po której suma składników o indeksach z $S$ jest regularna znakowo do rzędu $r$. Indeksy można usuwać w dowolnej kolejności. Zbiór $S$ może być nieskończony. Definicje i uzasadnienie znajdują się w §§1–5. Dodatek omawia asymptotykę oddzielnie.

**Wynik dla rzędu 39.** Jeżeli $a<b$ są dwoma najmniejszymi elementami $S$, to
\[
                        \boxed{m_S(39)=m_{\{a,b\}}(39).}                    \tag{1}
\]
Wszystkim dalszym składnikom można nawet nadać niezależne wagi z przedziału $[0,1]$. Wagi przy $a,b$ wynoszą 1. Poniższa tabela obejmuje wszystkie możliwości. Kreska oznacza, że $b$ nie jest większe od $a$. Ostatnia kolumna dotyczy jednego składnika.

\[
\begin{array}{c|rrrrrrrr|r}
    a\backslash b &2&3&4&5&6&7&8&\ge9&\text{sam }a\\ \hline
    1 &44&40&36&33&27&21&13&9&9\\
    2 &-&22&24&18&14&9&1&0&0\\
    3 &-&-&3&4&0&0&0&0&0
\end{array}
\]
Przy $a\ge4$ minimum wynosi 0 dla każdego doboru dalszych indeksów.

**Konsekwencja.** Usunięcie jednego składnika może zwiększyć minimum o dwa, nawet przy zachowaniu tego samego pierwszego składnika. Mamy
\[
 \begin{aligned}
 m_{\{2,3,4\}}(39)&=22,&\quad m_{\{2,4\}}(39)&=24,\\
 m_{\{3,4,5\}}(39)&=3,& m_{\{3,5\}}(39)&=4 .
 \end{aligned}
\]
Tak samo można w obu kolumnach dopisać dowolnie wybrane indeksy większe od ostatniego pokazanego. W pierwszym przykładzie usuwamy indeks 3, przez co zmienia się druga najmniejsza liczba ze zbioru. Silne porównanie przy zachowaniu tej samej pary pozostaje zgodne z tym przykładem.

**Przykład z kilkoma lukami.** Dla $S=\{2,4,7,10\}$ oraz $S'=\{2,4,5,8,11,14,\ldots\}$ dostajemy to samo minimum 24. Dla $T=\{3,5,8,11\}$ wynosi ono 4. Wystarczy odczytać z tabeli wiersz odpowiadający pierwszemu zachowanemu indeksowi i kolumnę odpowiadającą drugiemu.

**Wynik dla rzędu 133.** Jeżeli pierwszy indeks to 2 lub 3, to odpowiednio od drugiego indeksu 17 lub 16 otrzymujemy dokładnie wynik jednego składnika. W §2 wyznaczamy oba progi, podajemy wyniki dla kilku mniejszych luk i wskazujemy zakresy pozostające do zbadania. Ogólna silna hipoteza dla wszystkich rzędów pozostaje otwarta.

## 1. Definicja minimum i kryterium

Niech
\[
 X_j(t)=\pi j^2e^{4t},\qquad \phi_j(t)=e^t X_j(t)(2X_j(t)-3)e^{-X_j(t)},\qquad
 If(t)=\int_t^\infty f(v)\,dv,\qquad D=-\partial_t .
\]
Pracujemy z $G=\phi_a+\sum_{j>a}\lambda_j\phi_j$, gdzie $0\le\lambda_j\le1$ i $a\ge1$ jest całkowite. Gdy wyszczególniamy drugi indeks $b$, zakładamy $\lambda_b=1$ oraz $\lambda_j=0$ dla $a<j<b$. Dla samego zbioru $S$ przyjmujemy wagi 0 i 1. Zbieżność z każdą ustaloną liczbą pochodnych lub całek wynika z zaniku wykładniczego w $j^2e^{4t}$.

Piszemy $\sigma_p=(-1)^{p(p-1)/2}$. Minimum $m_G(r)$ liczymy po całkowitych $m\ge0$, z $I^0G=G$, wymagając
\[
      \sigma_p\det[I^mG(x_i+y_j)]_{i,j=1}^p\ge0
\]
dla wszystkich $1\le p\le r$ i dwóch ściśle rosnących list dodatnich argumentów. Minimum pustego zbioru to $+\infty$. Oznaczamy $M_l=I^lG$ przy $l\ge0$ oraz $M_{-l}=D^lG$ dla $l>0$. Badamy
\[
                 D_p^m(G;t)=\sigma_p\det[M_{m-i-j}(t)]_{0\le i,j<p}.        \tag{2}
\]
Nieujemność (2) dla $t\ge0$ jest konieczna przez zlanie obu list po podzieleniu przez dodatnie iloczyny Vandermonde'a i ciągłość. Ścisła dodatniość dla wszystkich $p\le r$, $t>0$ wystarcza. Przypominamy argument, bo weryfikacja obejmuje także wnętrze półosi.

Dla listy funkcji o niezerowych początkowych wrońskianach wyznaczniki wartości w ściśle rosnących węzłach mają te same znaki co odpowiednie wrońskiany. Po podzieleniu przez pierwszą funkcję i odjęciu sąsiednich wierszy dostajemy całki z pochodnych ilorazów na uporządkowanych przedziałach. Wrońskian pierwszych $j$ takich pochodnych jest wrońskianem pierwszych $j+1$ funkcji podzielonym przez pierwszą funkcję w potędze $j+1$. Indukcja daje niezerowość, zlanie ustala znak. Ta redukcja z twierdzeniem Rolle'a liczy też zera z krotnościami. Argument stosujemy najpierw do kolejnych zwykłych pochodnych, potem do przesunięć. Dwa czynniki znaku od użycia $D$ w (2) kasują się.

Całkowanie zachowuje wymagane znaki wyznaczników wartości przez zastąpienie kolumn różnicami z kolejną pierwotną kolumną i całkowanie po uporządkowanych przedziałach. Dlatego ujemny świadek na poziomie $m-1$ wyklucza też wszystkie niższe poziomy. Ścisłe znaki (2) na całym $[t_*,\infty)$ przechodzą na następną całkę na tym samym zakresie. W macierzy zwykłych pochodnych $If$ pierwszy wiersz jest całką listy $f,\ldots,f^{(p-1)}$, pozostałe są minus kolejnymi wierszami pochodnych tej listy rzędów 0 do $p-2$. Po przeniesieniu pierwszego wiersza na koniec znaki minus się kasują. Wyznacznik pod całką ma właściwy ścisły znak przez kryterium z krotnościami dla $p-1$ złączonych węzłów i ostatniego większego. Przy $p=1$ wystarczy dodatniość całki.

## 2. Drugi eksperyment i zakres wyników

Dla $r=133$ otrzymujemy następujące minima. W każdym wierszu po drugim zachowanym indeksie wolno przyjąć dowolne niezależne wagi z $[0,1]$.
\[
\begin{array}{c|rrrrr|r}
  a\backslash b &13&14&15&16&\ge17&\text{sam }a\\ \hline
  2 & ?&56&40&24&21&21\\
  3 &47&33&17&7&7&7
\end{array}
\]
Znak zapytania oznacza brak certyfikatu w tej pracy. Przy $a=2$ równość z pojedynczym składnikiem obowiązuje dla dowolnych wag już od indeksu 17 włącznie, przy $a=3$ od 16 włącznie. Ostrość wynika z poprzednich kolumn. Ta sama granica jest ostra dla tolerancji jednego całkowania. Niezależnie, §3 daje minimum 0 przy $a\ge7$ dla tego rzędu.

Przykładowo $m_{\{2,14,16,19,25,\ldots\}}(133)=56$ oraz $m_{\{3,13,16,18,25,\ldots\}}(133)=47$ dla dowolnej kontynuacji rosnącej listy. Zestawienie nie obejmuje bliskich par $2,3$ ani $3,4$ dla rzędu 133. Poprzednia nota **Nuttall_luka.md** daje próg 17 przy pierwszym indeksie 1 i rzędzie 133. Ten wcześniej otrzymany wynik nie jest przesłanką żadnej z nowych tabel.

### Co daje wspólne przesunięcie indeksów

Dla całkowitego $d\ge1$ mamy dokładnie
\[
     \phi_{dj}(t)=d^{-1/2}\phi_j(t+\tfrac12\log d),\qquad
                     m_{dS}(r)\le m_S(r).                                  \tag{3}
\]
Pierwsza równość wynika z podstawienia. Przesunięcie komutuje z całkowaniem ogonowym i można je dodać do jednej z dwóch list węzłów. Dodatnia stała nie zmienia znaku. To daje nierówność zarówno dla zbiorów, jak i dla wag przenoszonych wraz z indeksami. Dla $r=39$ przejście od $\{1,2\}$ do $\{2,4\}$, potem do $\{3,6\}$ daje odpowiednio 44, 24 i 0 według tabeli. Każdą z dwóch ostatnich par porównujemy w (3) z pierwszą. Samo pomnożenie wszystkich indeksów zachowuje ich ilorazy, a może znacząco zmienić minimum.


## 3. Nieskończona prawa część półosi i duży pierwszy indeks

Poniżej podajemy wersję argumentu z §7 poprzedniej noty uwzględniającą dowolny pierwszy indeks. Niech $X=X_a(t)$, $q=(j/a)^2$, $s=\log q$ i
\[
  u=\sqrt X(e^{4x}-1),\qquad v=-\sqrt X(e^{4y}-1).
\]
W $\phi_j(t+x+y)/2$ dzielimy przez wspólny rozdzielny czynnik
$e^{t+x+y}X(1+u/\sqrt X)(1-v/\sqrt X)e^{-X-\sqrt X(u-v)}$.
Pobieramy współczynniki $\sqrt{i!l!}[u^iv^l]$. Zmiany po obu stronach są trójkątne. Odwrócenie kierunku drugiej zmiennej daje dokładnie $\sigma_p$, więc dodatniość otrzymanego wyznacznika odpowiada dodatniości (2) na poziomie zero. Przez podstawienie otrzymujemy jądro $M(qB_q)$, gdzie
\[
 \begin{aligned}
 B_q&=\exp(-(q-1)X-(q-1)\sqrt X(u-v)+quv),\\
 M&=X-\tfrac32-u\partial_u+\sqrt X(u-\partial_u).
 \end{aligned}
\]
Macierz $B_1$ to identyczność. Przy $b_*=(q-1)\sqrt{X/q}$ mamy
\[
 B_q=e^{-X\sinh s}W_{b_*}(\sqrt q\,u,\sqrt q\,v),\qquad
 W_b(u,v)=\exp(-b^2/2-bu+bv+uv).
\]
Każdy skończony blok $W_b$ ma normę operatorową co najwyżej 1. Kolumny są współczynnikami obrazów $z^l/\sqrt{l!}$ pod izometrią $f(z)\mapsto e^{-b^2/2-bz}f(z+b)$ w normie z miarą $\pi^{-1}e^{-|z|^2}dA(z)$. Zmiana zmiennej daje izometrię. Całkowanie kątowe i radialne daje ortonormalność oraz odczyt współczynników, a nierówność Bessela daje granicę normy. Blok $qB_q$ o $p+1$ wierszach i $p$ kolumnach ma zatem normę co najwyżej $\exp((p+1/2)s-X\sinh s)\le q^{-(X-p-1/2)}$.

Przy $p\le r$ kładziemy $d=X-r-1/2>1/2$. W początkowym bloku $M_p$ część symetryczna jest diagonalna o wpisach $X-3/2-i\ge d$. Zatem $\det M_p>0$ przez połączenie z identycznością i $\|M_p^{-1}\|_2\le1/d$. W pierwszych $p$ wierszach jedynym dodatkowym wpisem jest $-\sqrt{Xp}$ w ostatnim wierszu w kolumnie o indeksie $p$. Po wyłączeniu $M_p$ z lewej zostaje identyczność plus zaburzenie o normie najwyżej
\[
 \sqrt{1+\frac{rX}{d^2}}\sum_{j>a}(j/a)^{-2d}
 \ \le\
 \sqrt{1+\frac{rX}{d^2}}\left(1+\frac1a\right)^{-2d}
                       \left(1+\frac{a+1}{2d-1}\right).                    \tag{4}
\]
Pierwszy czynnik ogranicza normę identyczności z dodatkową kolumną. Użyliśmy testu całkowego od $a+1$. Przy prawej stronie mniejszej od 1 wszystkie znaki są ścisłe przez odwracalność na odcinku prostym. Osłona maleje po $X$.

**Wniosek ogólny.** Dla $a\ge4$ wystarcza
\[
              r+\tfrac12+\tfrac{a+1}2\log(4a)\le\pi a^2                   \tag{5}
\]
do otrzymania $m_G(r)=0$ dla wszystkich dalszych wag. Rzeczywiście przy $t=0$ mamy $2d\ge(a+1)\log(4a)$, więc drugi czynnik w (4) jest najwyżej $1/(4a)$ przez $\log(1+1/a)\ge1/(a+1)$. Pierwszy czynnik jest najwyżej $1+2\pi a/\log 16$, ostatni co najwyżej $1+1/(\log 16-1/5)$. Iloczyn tych trzech granic jest mniejszy od 1 już przy $a=4$ i dalej maleje. Różnica $\pi a^2-(a+1)\log(4a)/2$ rośnie dla $a\ge4$ przez różniczkowanie. Warunek (5) zachodzi od $a=4$ dla $r=39$ oraz od $a=7$ dla $r=133$.

Dla $a\le3$ i $r=39$ wystarcza $X\ge50$, a dla $a=2,3$ i $r=133$ wystarcza $X\ge160$. W (4) można użyć $a=3$ jako najgorszego przypadku w obu zakresach. Dla pierwszego zakresu $d\ge10{,}5$ i osłona jest mniejsza od $0{,}014$, dla drugiego $d\ge26{,}5$ i jest mniejsza od $0{,}000003$. Zgodnie z §1 znaki na poziomie zero przenosimy na każdą kolejną całkę.

## 4. Jak weryfikujemy pełne przedziały argumentu i wag

### 4.1. Momenty i przesunięcia

Kod w archiwum opiera się na metodzie z not **Nuttall_prog_133.md** oraz **Nuttall_luka.md**. Podajemy potrzebne oszacowania, aby można było sprawdzić wynik bez tych not. Dla rzeczywistego $c\ge0$, $u\ge0$, zespolonego $|z|\le1/4$ i rzeczywistych wag w $[0,1]$ mamy
\[
            |G(c+u+z)|\le 10^9e^{-u},\qquad |I^lG(c+z)|\le10^9
               \quad(l\ge0).                                                \tag{6}
\]
Dla $y=|X_j(c+u+z)|\ge\pi j^2 e^{4u-1}>1$ mamy $\Re X_j\ge y/2$. Składnik ma moduł co najwyżej $5y^{9/4} e^{-y/2}\le1000 e^{-y/4}$. Sumujemy przez $y/4\ge\pi j^2/(4e)+u$. Dalsze całki bierzemy wzdłuż osi rzeczywistej. W $c=2$ dla $l>0$ mamy $0<M_l<10^{-3600}$ dla potrzebnego pierwszego składnika, bo przy $y=\pi e^{8+4u}$ zachodzi $2y^{9/4}e^{-y}\le e^{-0{,}95y}<10^{-3600}e^{-u}$.

Niech $E_N(v)=10^9(4v)^N/(1-4v)$. Wartości w $c+x$, $|x|\le1/32$, obliczamy ze splotu
\[
 M_k(c+x)=\sum_{l=0}^{N-1+k} M_{k-l}(c)\frac{(-x)^l}{l!}
                    +\mathcal R_k .
\]
Z (6) reszta szeregu jądra na dysku promienia $v<1/4$ jest ograniczona przez $E_N(v)$. Dla $k>0$ mamy $|\mathcal R_k|\le E_N(|x|)|x|^k/k!$ przez całkowanie na odcinku. Dla $k=-l\le0$ mamy $|\mathcal R_{-l}|\le E_N(|x|+1/32)32^l l!$ przez Cauchy'ego wokół $x$.

Program **blocks.py** wyznacza dane dla $\phi_1$ w punktach $i/32$, od 2 cofając się do 0, przy $N=1510$, do poziomu całek 185. Współczynniki Taylora w każdym punkcie wylicza bezpośrednio z funkcji elementarnych w arytmetyce szeregów Arb. Z dwóch generowanych zestawów używamy wyłącznie zestawu „s”. W **comp.py** używamy $M_l(\phi_j;t)=j^{-1/2}M_l(\phi_1;t+\tfrac12\log j)$. Wybór najbliższego środka jest kontrolowany przez odległość $\le1/64$. Wyznaczamy zatem niezależne kolumny momentów w punktach $i/32$. Do środka okna kontroli przesuwamy każdą kolumnę z $N=980$ dla $r=133$ lub $N=390$ dla $r=39$. W drugim przypadku przechowujemy 80 poziomów całek. W obu przypadkach kontrolujemy $|x|\le1/32$. Niewykorzystane dalsze składniki uwzględniamy osobno w §4.4.

### 4.2. Jeden środek i jedna zmienna waga

Przy ustalonych $m,t_0$ oznaczamy przez $\mathcal L(z^k)$ moment $M_{m-k}(t_0)$ dla środkowych wag skończonej sumy, a przez $\mathcal B$ momenty jednej perturbacji. Współczynnik tej perturbacji przebiega $[-1,1]$. Dla rozmiaru $p$ budujemy moniczne wielomiany ortogonalne dla $\mathcal L$ przez
\[
 \begin{aligned}
 &P_0=1,\quad P_{-1}=0,\quad f_i(k)=\mathcal L(z^kP_i),\quad h_i=f_i(i),\\
 &c_i=f_i(i+1)/h_i,\quad a_i=c_i-c_{i-1},\quad b_i=h_i/h_{i-1},\\
 &P_{i+1}=(z-a_i)P_i-b_iP_{i-1},\qquad c_{-1}=b_0=0 .
 \end{aligned}                                                              \tag{7}
\]
Iloraz dla $b_i$ dotyczy $i>0$. Test na kolejne potęgi do $i$ daje ortogonalność indukcyjnie. Przez przenoszenie $z$ między czynnikami w testach do $i-2$ wyrazy znikają, w dwóch ostatnich zerowanie wynika z definicji $b_i,a_i$. Oznaczamy $d_i=|h_i|^{-1/2}$ i przez $T$ dolnotrójkątną macierz współczynników $d_i P_i$. Przez kongruencję otrzymujemy dla środka macierz $J$ z wpisami $\operatorname{sgn} h_i$ na przekątnej. Wymagamy $(-1)^i h_i>0$ dla $i<p$. Przy świadku ujemnym odwracamy wymóg tylko na ostatniej pozycji.

Liczymy $f_{i+1}(k)=f_i(k+1)-a_if_i(k)-b_i f_{i-1}(k)$ i to samo z $\mathcal B$ zamiast $\mathcal L$. Zera przez ortogonalność wstawiamy tylko dla $\mathcal L$. Następnie powtarzamy rekurencję z dodatkowym czynnikiem $P_{p-1}$, dla którego $\mathcal L(z^k P_{p-1} P_i)=0$ przy $k+i<p-1$. Dla $B_{ij}=\mathcal B(P_iP_j)$ znamy pierwszą kolumnę i ostatni wiersz. Pozostałe wartości wyznacza symetria i tożsamość
\[
 B_{i,j+1}=B_{i+1,j}+(a_i-a_j)B_{ij}+b_i B_{i-1,j}-b_j B_{i,j-1},
                 \qquad j+1\le i<p-1 ,
\]
wynikająca z (7). Kładziemy $E_0=\max_i\sum_j d_id_j|B_{ij}|$.


### 4.3. Niezależne wagi i cały przedział argumentu

To klucz do dowolnych usunięć. Wybieramy $n$ zmiennych współczynników i zapisujemy skończoną sumę jako $G_0+\sum_{j=1}^n s_j H_j$, gdzie $G_0$ jest środkiem, $|s_j|\le1$, a $H_j$ to odpowiedni składnik razy połowa szerokości jego przedziału wagi. Przy dowolnych $\alpha_j>0$, $\sum\alpha_j=1$, mamy dokładnie
\[
           G_0+\sum_{j=1}^n s_jH_j=
                 \sum_{j=1}^n\alpha_j\left(G_0+s_jH_j/\alpha_j\right).      \tag{8}
\]
Wystarczy oszacować w tej samej bazie normy odchyleń od $J$ dla poszczególnych kierunków $H_j/\alpha_j$. Dla każdego z nich program bierze połowę różnicy i średnią dwóch końców. Wszystkie środki są matematycznie identyczne, zatem $T$ i $J$ są te same, nawet gdy różnią się szerokości przedziałów numerycznych. W (8) używamy liniowości macierzy momentów i wypukłości normy. Nie zakładamy wypukłości zbioru jąder regularnych znakowo.

Dla każdego kierunku rozwijamy po $x$ macierz $K(x)=T[M_{m-i-j}(t_0+x)]T^{\mathsf T}$ skończonej sumy. Współczynnik stały ma odchylenie od $J$ co najwyżej $E_0$ w normie maksymalnej sumy modułów w wierszu. Dla $1\le l<L$ liczymy
\[
 \begin{aligned}
 B_*&=\max_{i<p-1}(|a_i|+|b_i|d_i/d_{i-1}+d_i/d_{i+1}),\\
 q_l&=\frac{d_{p-1}}{l!}\sum_{j<p}d_j
       \big(|\mathcal L(z^lP_{p-1}P_j)|+|\mathcal B(z^lP_{p-1}P_j)|\big),\\
 S_0&=1+E_0,\qquad S_l=\max(q_l,B_* S_{l-1}/l).
 \end{aligned}
\]
Pomijamy wyraz z $b_0$. Współczynnik przy $x^l$ ma normę najwyżej $S_l$. Ostatni wiersz daje $q_l$, a w pozostałych różniczkowanie odpowiada mnożeniu przez $-z$, więc (7) daje granicę $B_* S_{l-1}/l$.

Niech $Z_j=8^{\max(j-m,0)}(\max(j-m,0))!$ oraz $C_*=\max_i\sum_j|T_{ij}|\sqrt{Z_{2j}}$. Na okręgu promienia $1/8$ wokół $t_0$ używamy (6) i dodatkowego promienia $1/8$ do różniczkowania. Daje to dla rzeczywistej skończonej sumy $|M_{m-i-j}|\le10^9 Z_{i+j}\le10^9\sqrt{Z_{2i}Z_{2j}}$ przez logarytmiczną wypukłość. Współczynniki $P_i$ ograniczamy przez (7) z sumami modułów. Dla każdego kierunku przy promieniu $h$ sprawdzamy
\[
 E_0+\sum_{l=1}^{L-1}S_l h^l+
       10^9 p C_*^2\,\frac{(8h)^L}{1-8h}+U(h)<0{,}9999 .                    \tag{9}
\]
Wyraz z $C_*$ jest osłoną reszty szeregu przez Cauchy'ego, a $U$ obejmuje nieskończony ogon z §4.4. Istotna jest kolejność rozumowania. Dla sztucznie powiększonych kierunków niektóre wagi mogą wyjść poza $[0,1]$. Stosujemy do nich tylko oszacowanie wielomianu Taylora do stopnia $L-1$. Po uśrednieniu (8) dodajemy wspólną osłonę reszty z (6) już dla rzeczywistych wag i osłonę ogona. Obie zależą od tego samego dokładnego $T$. Gdy $n=0$, wystarcza sam środek.

Odchylenie macierzy i wszystkich początkowych bloków od $J$ ma normę mniejszą od 1. Po pomnożeniu z lewej przez odpowiedni blok $J$ mamy odwracalność na odcinku od identyczności. Daje to pożądane znaki przez trójkątność $T$. Dla świadków dolnych w jednym punkcie stosujemy tylko $E_0+U(0)<1$ na poziomie o jeden mniejszym, z ostatnim znakiem odwróconym.

### 4.4. Wspólna granica na nieskończony ogon

Niech $K$ będzie pierwszym pominiętym indeksem, $y=\pi K^2 e^{4(t_0-h)}$, $\rho=3/50$ i
\[
          \sum_l w_lz^l=\left(\sum_j z^j\sum_i|T_{ij}|\right)^2.
\]
W programach **base.py**, **negativefar.py** oraz **extra_bound.py** stosujemy
\[
 U(h)=100 y^{9/4}\left(
   e^{-y e^{-4\rho}}\sum_{l>m}w_l(l-m)!\rho^{m-l}
   + e^{-y}\sum_{l\le m} w_l(4y-9)^{l-m}\right).                            \tag{10}
\]
Liczby $w_l$ sumują osłony współczynników wszystkich iloczynów w bazie $T$. Na dysku $|v|\le\rho$ mamy $\Re e^{4v}\ge e^{-4\rho}$. Na okręgu funkcja $e^{d\cos\alpha}\cos(d\sin\alpha)$ dla $d=4\rho<1$ maleje od 0 do $\pi$ w zmiennej $\alpha$, gdyż pochodna ma znak $-\sin(\alpha+d\sin\alpha)$. Wewnątrz działa zasada minimum. Cauchy daje granice na pochodne. Dla całek na osi rzeczywistej po przesunięciu o $u\ge0$ stosujemy $e^{4u}\ge1+4u$, więc przy argumencie $Y$ wykładnik po uwzględnieniu prefaktora jest najwyżej $-Y-(4Y-9)u$.

W obliczeniach $y>180$ i $K\le18$. Przyrost argumentu do następnego indeksu jest co najmniej $2y/K>20$. Funkcje $Y^{9/4} e^{-cY}$ dla $c=1$ oraz $c=e^{-4\rho}$ mają na tym zakresie pochodną logarytmu poniżej $-0{,}7$. Suma majorant przy kolejnych indeksach jest mniejsza niż dwukrotność pierwszej. Zapas 100 wystarcza, bo na okręgu prefaktor jest co najwyżej $5(e^{4\rho}Y)^{9/4}$. Dla rzeczywistego okna wystarczy jego część na półosi. Wszystkie użyte osłony maleją przy zwiększaniu $y$.

## 5. Dane certyfikatu i odtworzenie

### 5.1. Rząd 39

Dzielimy początkowy odcinek na bloki $[i/32,(i+1)/32]$. Przy $a=1,2,3$ liczba bloków wynosi odpowiednio 23, 12, 5. Po nich $X_a>50$, więc wystarcza §3. W kodzie wartość $k=0$ oznacza pierwszy składnik z dowolnymi wagami od progu $B_a$ włącznie, gdzie $(B_1,B_2,B_3)=(9,9,6)$. Obejmuje ona też sam pierwszy składnik. W pozostałych wierszach $k=b<B_a$ i pierwszy swobodny indeks to $b+1$. W każdym bloku zaczynamy osłonę (10) od większej z dwóch liczb, pierwszego swobodnego indeksu i najmniejszego $j\ge2$ spełniającego $\pi j^2 e^{i/8}>340$.

Dla swobodnych indeksów przed osłoną używamy (8) z $\alpha_j$ proporcjonalnymi do $4^{1-j}$ w kolejności rosnącej. Bierzemy $p=39,L=100$. W bloku $i=0$ dzielimy w trzech przypadkach przedział pierwszej swobodnej wagi na równe części. Dla $(a,k)=(3,0)$ dzielimy wagę 6 na cztery części, dla $(3,4)$ wagę 5 na sześć części, dla $(2,3)$ wagę 4 na cztery części. Pozostałe wagi mają zawsze pełny zakres. To daje 280 zwykłych pokryć i 14 pokryć po podziale.

Świadkowie dolni są w $t=0$ z dwoma wyjątkami. Dla $(a,b)=(1,6)$ używamy $t=24576/2^{22}=3/512$, a dla $(2,4)$ bierzemy $t=17408/2^{22}=17/4096$. Poniższe rozmiary $p$ dotyczą poziomu o jeden mniejszego od minimum. Kreski obejmują również przypadki minimum 0.

\[
\begin{array}{c|rrrrrrrr}
 a\backslash k&0&2&3&4&5&6&7&8\\ \hline
 1&37&39&38&38&39&39&38&38\\
 2&-&-&35&39&38&39&39&38\\
 3&-&-&-&35&38&-&-&-
\end{array}
\]
Największa osłona $E_0+U(0)$ w tych 16 testach jest mniejsza od $0{,}933$. Dotyczy przypadku $(2,4)$. Właśnie tu test tylko w $t=0$ nie dałby właściwego świadectwa dolnej granicy.

Dodatkową kontrolę wykonuje **direct.py** na surowych macierzach Hankela. Oblicza momenty przez jedno przesunięcie z zestawu „s” dla każdego składnika, a wyznaczniki liczy bezpośrednio w Arb. Dla $G=\phi_2+\phi_4$ na poziomie 23 wszystkie 39 podpisanych wyznaczników w zerze są dodatnie. Jednak
\[
  \begin{aligned}1{,}39\cdot10^{676}&<D_{39}^{23}(G;0)<1{,}40\cdot10^{676},\\
 -7{,}60\cdot10^{670}&<D_{39}^{23}(G;17/4096)<-7{,}58\cdot10^{670}.\end{aligned}
\]
W drugim punkcie wszystkie mniejsze rozmiary są dodatnie. Ten sam ujemny znak pozostaje dla $\{2,4,7,10\}$. Kontrola korzysta z tych samych wyjściowych danych o pierwszym składniku. Omija bazę wielomianową, podział wag i drugą translację.

### 5.2. Rząd 133

Dla $a=2,3$ bierzemy odpowiednio 21 i 14 bloków, po których $X_a>160$. Na każdym z nich najpierw sprawdzamy poziom pojedynczego składnika, odpowiednio 21 i 7, przy swobodnych wagach od najmniejszego $j>a$ z $\pi j^2 e^{i/8}>1000$. Używamy bezpośrednio (10). Ten indeks jest nierosnący po $i$. Dla zadanej rodziny z §2 wszystkie tak wystarczające bloki stanowią końcowy odcinek. Razem z §3 otrzymujemy na nim ścisłe znaki i przenosimy je przez całkowanie na poziom tabeli.

Na brakujących początkowych blokach stosujemy poziom tabeli i (10) od 17. Wcześniejsze swobodne wagi obsługuje (8) z równymi $\alpha_j=1/n$. Mamy $p=133,L=270$. Wartość $k=0$ oznacza swobodne wagi od 17 przy $a=2$ lub od 16 przy $a=3$. Świadków dolnych bierzemy zawsze w zerze, z $p=131$ dla $k=0$, $p=133$ dla $(3,13)$ i $p=132$ w pozostałych przypadkach. Wszystkie osiem osłon na tym poziomie jest mniejszych od $2\cdot10^{-13}$.

### 5.3. Co można odtworzyć

W każdym pliku **proof** wiersz podaje środek względem początku bloku oraz promień, w jednostkach $2^{-22}$. Weryfikator wylicza ponownie dopuszczalny promień, sprawdza pokrycie od lewego końca, brak luk i dojście do prawego końca. W szczególności nie wystarcza próbkowanie punktów. Przebieg **replay.sh** wykonuje od początku obliczenie momentów oraz testy znaków. W archiwum znajduje się instrukcja, pełny kod i dziennik **audit.log**.

\[
\begin{array}{c|r|r|r}
 r &\text{pliki pokrycia}&\text{okna}&\text{ujemni świadkowie}\\ \hline
 39&294&2183&16\\
 133&60&1261&8\\ \hline
 \text{łącznie}&354&3444&24
\end{array}
\]

Wynik jest dowodem wspomaganym komputerowo przy poprawności implementacji arytmetyki przedziałowej Arb i zgodności kodu z podanymi nierównościami. Wymaga niezależnego audytu. Nie wykonano formalizacji w Lean. Nie korzystamy z hipotezy Riemanna, z przypuszczeń o granicy deficytu ani z monotoniczności po usuwaniu składników.


## Dodatek. Stały pierwszy indeks i drugi rosnący z rzędem

Ten dodatek jest warunkowym rozszerzeniem projektu dowodu z **Nuttall_luka.md**. Numeracja z prefiksem L odnosi się do tamtej noty. Poniżej sprawdzamy, co zmienia się w argumentacji po przesunięciu początku. Żadna część §§1–5 nie zależy od tego dodatku.

Ustalmy dowolną liczbę całkowitą $a\ge1$. Niech $b=b(r)>a$ i
\[
  G_r=\phi_a+\phi_b+\sum_{j>b}\lambda_{j,r}\phi_j,\qquad
  c_r=\frac{\pi b^2}{r\log r}\longrightarrow c\in(0,\infty] .
\]
Przy poprawności argumentów analitycznych L§§1–6 otrzymujemy tę samą prognozę co dla $a=1$,
\[
 \frac{m_{G_r}(r)}r\longrightarrow
        \begin{cases}1-c&0<c<1/2,\\1/2&1/2\le c\le\infty.\end{cases}
\]
Dla $c\ne1/2$ te same argumenty dają ponadto różnicę minimów najwyżej 1 przy dowolnej zmianie wag po $b$, dla wszystkich dostatecznie dużych rzędów. Na granicy $c=1/2$ pozostaje tylko wniosek o ilorazie.

**Zmiana punktu początkowego.** Dopuszczając dodatnie rzeczywiste indeksy w definicji składnika, mamy
\[
 \phi_j(t)=a^{-1/2}\phi_{j/a}(v),\qquad v=t+\tfrac12\log a .
\]
W zmiennej $v$ pierwszy indeks jest równy 1. Kryterium wrońskianowe badamy od $v_0=\tfrac12\log a$, zatem zmienna $X=\pi e^{4v}$ zaczyna się w $X_0=\pi a^2$. W L§§2–4 wszystkie osłony jednostajne na $[\pi,2r]$ obowiązują na $[X_0,2r]$. W miejscach korzystających z konkretnego lewego końca w L§§3.2–3.4 potrzebne są stałość $X_0$, warunek $X_0\ge\pi$ i znak nieparzystych wielomianów na początku półosi. Pierwsze dwa zachodzą, a równoważność znaku i dopuszczalności poziomu otrzymujemy przez tę samą monotoniczność w $v$. Lewa część L(10) zawiera teraz $(X_0/r)^{i-m}$ zamiast $(\pi/r)^{i-m}$, co zmienia jej logarytm o $O_a(r)$. Dla prawej części dolną granicę nadal daje masa na $[3,4]$ w zmiennej $x$, gdy $r$ jest duże. W L(12) i w dalszym argumencie za minimum jednego składnika przyjmujemy $m_{\phi_a}(r)$.

**Odległe składniki.** Ich argumenty mają postać $Y_j=(j/a)^2X$. Zachodzi
\[
  Y_b(v_0)=\pi b^2,\qquad Y_{j+1}-Y_j=(2j+1)X/a^2\ge\pi(2j+1).
\]
Zachowuje to sumowanie w L(15), L(25) i L(28). Transformacja wielomianowa i tożsamość iloczynu L(18) są te same, bo pochodna $Y_j$ wynosi $4Y_j$. W L§6.2 oba argumenty $X_\pm$ stają się $a^2Y_\pm/b^2$, co zachowuje warunek $X_\pm>X_0$ oraz $\log(r/X_\pm)=\log r+O_a(1)$ dla $0<c<1/2$. W L§6.4 przedział porównania zmieniamy na $[X_0,4X_0]$. Gdy $X\ge2r$, wzór (4) tej noty wystarcza dla każdego ustalonego $a$ przy dużym $r$.

Skala drugiego indeksu zależy tu od $b$, a nie od samego odstępu $b-a$. Ustalenie $a$ jest istotne. Przypadek dwóch ustalonych indeksów, w szczególności $a=2,b=3$, nie spełnia założenia $c>0$.

