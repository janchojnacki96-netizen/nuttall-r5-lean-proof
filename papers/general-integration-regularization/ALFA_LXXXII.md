# Alfa LXXXII · kiedy istnieje współczynnik i co się dzieje przy lukach

17 grudnia 2026 · [Punkty 2, 4 i 5](STATUS.md#kolejnosc) · [Wzór profilu](ALFA_LXXVII.md) · [Przejście do minimum](ALFA_LXXXI.md) · [Testy](check_alfa_lxxxi_lxxxv.py)

**Projekt klasyfikacji w określonej klasie.** Przyjmujemy klasę LXXVIII, (80.1) oraz przesłanki analityczne LXXXI. Dla prostego wspólnego sformułowania przyjmujemy $-\log w_n/u_n\to+\infty$ z wartością $+\infty$ przy $w_n=0$. Można zamiast tego sprawdzać (80.3) jedynie przy odpowiednich maksimach. Nie trzeba sprawdzać tego warunku dla wyrazów pozostawionych pojedynczo. Oznaczenia $B_k,R_k,\mathcal M_k,M(r)$ pochodzą z LXXVII.

## 1. Profil i granica górna

Jeżeli $\liminf M(r)>B_k$ albo $B_k=0$ i zachodzi (35.2), to
$$
 \boxed{m_f(r)=2r+\frac{2r}{k\log r}\big(M(r)+o(1)\big).}
\tag{82.1}
$$
Istotnie na każdym podciągu wybieramy dalszy z granicą $M(r)$ i stosujemy LXXXI. Gdy $B_k=0$, a brakuje (35.2), wzór nadal działa na ciągach z dodatnią granicą profilu.

Niech
$$
 \Gamma=\liminf_n\frac{\log(1+D_n)}{u_n},\qquad
 s_*=\min(\sigma_k,1/\Gamma),\qquad C_*=\max(0,R_k(s_*)).
$$
Jeżeli $C_*>B_k$, nawet bez założenia (35.2) oraz bez warunku na $\liminf M$ mamy
$$
 \limsup E_r=C_*.
\tag{82.2}
$$
Górna granica jest z LXXVII §3 i (79.1), dolna z LXXXI na ciągu osiągającym granicę górną profilu. Gdy $C_*=0$ i zachodzi (35.2), mamy $E_r\to0$ przez LXXXI §4. Brzeg $C_*=B_k>0$ pozostaje otwarty.

## 2. Warunek konieczny i wystarczający

Załóżmy $C_*>B_k$. Wówczas $E_r$ ma granicę dokładnie wtedy, gdy istnieje nieskończony podciąg środków $u_{n_j}$ taki, że
$$
 \boxed{\quad\frac{u_{n_{j+1}}}{u_{n_j}}\to1,\qquad
 \limsup_j\frac{\log(1+D_{n_j})}{u_{n_j}}\le \frac1{s_*}.\quad}
\tag{82.3}
$$
Wówczas granicą jest $C_*$. Przy $s_*=\sigma_k$ wolno korzystać z podciągu o koszcie większym od najniższego tempa $\Gamma$, o ile nie przekracza progu w (82.3).

**Dowód wystarczalności.** Dla $0<s<s_*$ wybieramy ostatni środek podciągu poniżej $s\log r$. Wtedy $u_n/\log r\to s$ i $D_n\le r^{s/s_*+o(1)}$, więc $\liminf M(r)\ge R_k(s)$. Wysyłamy $s\uparrow s_*$. Z LXXVII otrzymujemy $M(r)\to C_*>B_k$, co pozwala użyć (82.1).

**Dowód konieczności.** Granicą musi być (82.2). Przez (79.1) i LXXVII również $M(r)\to C_*$. Bierzemy indeks realizujący maksimum. Na dowolnym podciągu z $\sigma_{n,r}\to s$ mamy $s$ we wnętrzu, $b_{n,r}=O(1)$ i $\Gamma s\le1$. Ostatni warunek wynika z $\log(1+D_n)\le\log r+O(1)$ oraz definicji liminf. Jedynym maksymalizatorem $R_k$ na domkniętym zakresie dopuszczonym przez ten warunek jest $s_*$. Dlatego $s=s_*$ i $b_{n,r}\to0$. Wybieramy $r_j=\lfloor\exp(j/s_*)\rfloor$. Wybrane środki mają postać $j+o(j)$ i spełniają warunek kosztu. Wystarczy zachować kolejne ścisłe rekordy tych środków. Są nieograniczone, a nowy rekord podzielony przez poprzedni jest co najwyżej ilorazem bieżącej wartości i wartości z poprzedniego kroku, dążącym do 1. To dowodzi (82.3).

**Znaczenie.** Dostajemy kryterium wprost ze współczynników i położeń grup. Przy braku kasowania i $D_n$ wielomianowym w $u_n$ wystarcza zbadać luki. Przy dużym kasowaniu ważne są luki między środkami, które spełniają drugi warunek (82.3). Założenie (80.1) wyklucza m.in. potraktowanie wszystkich pojedynczych wag theta jako oddzielnych grup. Dla nich wciąż mamy [LII–LIV](ALFA_LIV.md) oraz [LXI](ALFA_LXI.md).

## 3. Dokładna dolna granica oscylacji

Załóżmy $\log(1+D_n)=o(u_n)$ i $1\le\Lambda=\limsup u_{n+1}/u_n<\infty$. Przy $k>k_c$ zakładamy też (35.2), jeżeli profil może dążyć do zera. Przedłużmy $R_k$ przez 0 na $[1,\infty)$. Wówczas
$$
 \limsup E_r=\mathcal C(k),\qquad
 \liminf E_r=
 \min_{\sigma_k/\Lambda\le x\le\sigma_k}
 \max\{B_k,R_k(x),R_k(\Lambda x)\}.
\tag{82.4}
$$
Przy $\Lambda=1$ obie wartości są równe. Dla $\Lambda>1$ pierwsza funkcja zmienna pod maksimum rośnie, druga nierosnąco przechodzi do zera. Można wykorzystać ich przecięcie albo poziom zerowy przy $k>k_c$.

Istotnie wybieramy $n$ tak, by $u_n\le\sigma_k\log r<u_{n+1}$. Niech $x=u_n/\log r$, $a=u_{n+1}/u_n$. Po pominięciu kosztów przez monotoniczność po obu stronach maksimum wystarczają dwa sąsiednie środki. Dla nich $b_{n,r}$ i $b_{n+1,r}$ dążą do zera jednostajnie, bo $u_{n+1}=O(\log r)$, a $x$ jest oddalone od 0. Zatem
$$
 M(r)=\max\{B_k,R_k(x),R_k(ax)\}+o(1).
$$
Gdy $k\le k_c$, już $R_k(x)$ leży z jednostajnym zapasem nad $B_k$ przez ograniczenie $\Lambda$. Można zastosować (82.1). Dla ustalonego $a$ minimum po $x\in[\sigma_k/a,\sigma_k]$ nie rośnie przy zwiększaniu $a$, przez powiększenie przedziału w lewo i monotoniczność prawego ramienia. Jest ciągłe przez ciągłość na przeskalowanym zwartym przedziale. Na podciągu z $a\to\Lambda>1$ każde wewnętrzne $x$ z (82.4) realizujemy przez $r=\lfloor\exp(u_n/x)\rfloor$. Brzegi uzyskujemy przez ciągłość. To kończy dowód. Na tym samym podciągu uzyskujemy każdą pośrednią wartość między granicą dolną a górną.

## 4. Przykład z LXII

Dla $a_1=1$, $u=2^j$ dla kolejnych dalszych wag i jednostkowych współczynników mamy $\Lambda=2$, $D_n=0$, (35.2) przez ujemną pochodną. Przy $k=1/4$ w (82.4) występuje jedyne przecięcie $R_k(x)=R_k(2x)$ przy $x\approx0.2925399904$. W normalizacji bez czynnika $k/2$ projekt daje
$$
 2.08033665<\liminf_r\frac{(m_f(r)-2r)\log r}{r}<2.08033666,\qquad
 2.14042129<\limsup_r\frac{(m_f(r)-2r)\log r}{r}<2.14042130 .
\tag{82.5}
$$
Same nawiasy dla problemu skalarnego sprawdza [weryfikator wymierny](verify_alfa_lxxxii.py). Dla $k=9/20$ mamy $\sigma_z>1/2$. Przy tym samym szeregu $x=1/2$ jest w przedziale (82.4), $R_k(x)<0$, $R_k(2x)=0$. Zatem dolna granica wynosi 0, chociaż górna jest dodatnia. Zerowa wartość na tej skali nie określa następnego wyrazu przy tych rzędach.

**Jak sprawdzić liczby.** Dla $k=n/m$ weryfikator zaczyna od pierwiastka stopnia $n$ z $1-\sigma$. Po podniesieniu do potęg $m$ i $m-n$ dostaje $Z,Z^{1-k}$. Oblicza $x=\sqrt{Z/(2-Z)}$, $v=-\log x$, $\alpha=2\arctan x$. Pierwiastki obejmuje między sąsiednimi liczbami siatki o kroku $10^{-46}$, a działania zaokrągla na zewnątrz. Do logarytmu redukuje argument potęgami 2 i używa szeregu odwrotnego tangensa hiperbolicznego. Dla arctan używa także tożsamości z $\pi/4$ i wzoru Machina. Po redukcji moduł argumentu obu szeregów wynosi najwyżej $1/2$, więc ogon po 100 wyrazach ma moduł $\le 2^{-200}$. Znak $vN'-N$ z LX sprawdzony na dwóch końcach ogranicza maksymalizator. Znak $R_k(x)-R_k(2x)$ przy rosnącym i malejącym ramieniu ogranicza przecięcie. Są to obliczenia skalarne, bez oceny reszty w (82.1).
