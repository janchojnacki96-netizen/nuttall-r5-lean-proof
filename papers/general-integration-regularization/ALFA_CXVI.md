# Alfa CXVI · częstość wyjątków i warunek pełnej granicy

17 grudnia 2026 · [Geometria faz](ALFA_CXV.md) · [Przejście do znaku](ALFA_CVIII.md) · [Ograniczenie metody](ALFA_CXVII.md) · [Test](check_alfa_cxv.py)

**Projekt twierdzenia.** Przyjmujemy dane CXV, przesłanki analityczne CVIII i warunek
$$
 \forall\,b>1\qquad \liminf_{X\to\infty}
      X^{-1}\sum_{X<n\le bX}d_n^2>0 .\tag{116.1}
$$
Obejmuje to wszystkie niezależnie wybrane znaki i moduły $0<d_*\le |d_n|\le1$. Dopuszcza również zera i nieograniczone długości bloków zer. Dla $E_r=k(m_f(r)-2r)\log r/(2r)$, $c=R_k(s)$ i każdego ustalonego $\epsilon>0$ mamy
$$
 \boxed{\#\{r\in[R,2R]:|E_r-c|>\epsilon\}
       =O_\epsilon(R/\log R),\qquad \limsup E_r=c .}\tag{116.2}
$$
Dokładniej wyjątki w tym zakresie mieszczą się w ograniczonej zależnie od $\epsilon$ liczbie przedziałów długości $O_\epsilon(R/\log R)$. W szczególności mamy zbieżność według gęstości naturalnej. W §3 dajemy wystarczający warunek na granicę po wszystkich rzędach, niezależny od dwóch warunków z CIX.

## 1. Co wymusza zły rząd

Górna granica $\limsup E_r\le c$ wynika jak w CIX §1 z kosztu $n\ell(\log n)$ bez mnożników. Wybierzmy $0<6\eta<\min(c-B_k,\epsilon)$ i stałe z CVII §1 oraz CXV. Dla każdego $r$ niech $Q_r=r+(c-3\eta)r/(k\log r)$, $T_r=\log Q_r$. Niech $S(r)$ będzie supremum modułu sumy (107.3) po dopuszczalnych przedziałach z (107.5), w wersji (109.5)–(109.7). Dla ustalonego $r$ informacje dotyczą całej rodziny przedziałów wokół par początkowych przy $Q_r$.

Na dowolnym ciągu z $E_r<c-\epsilon$ zachodzi $S(r)\to0$. W przeciwnym razie na podciągu dostajemy (107.5) z ustaloną dolną granicą. Z dowodu CVIII i CIX §2 po zaokrągleniu mamy $m_f(r)>2\widehat q$, skąd $\liminf E_r\ge c-3\eta-k\delta>c-\epsilon$ przy $0<\delta<\eta/(4k)$. Użycie (108.2)–(108.5) wymaga jedynie ograniczenia $|d_n|\le1$ i tej dolnej granicy na wybranym podciągu.

## 2. Dowód (116.2)

Rozważamy mały przedział $|T_r-T_0|\le h$ z CXV. Gdyby na ciągu $T_0\to\infty$ dało się znaleźć $m$ złych rzędów oddzielonych w $T_r$ o $1/T_0$, stosujemy (115.4) dla $T_i=T_{r_i}$. Dla każdego $n$ z $u_n\in J$ i każdego $i$ istnieje początkowy czas przy $q=Q_{r_i}$ z dokładnym środkiem $N_*=n$ i częstością $\Omega_i(u_n)$. Wspólny promień $\lambda>0$ wokół każdej z tych częstości pochodzi z CVII §1 i (109.7).

Przez (116.1) suma $d_n^2/n$ na tym zakresie $n$ ma stałą dodatnią dolną granicę, bo stosunek końców dąży do $\exp(|J|)>1$. Ustalamy $\epsilon'$ mniejsze od połowy tej granicy i dobieramy do niego **stałe** $m$ z wniosku CXV. Wobec $|d_n|\le1$ istnieje $N$ we wspólnym zakresie z $|d_N|\ge c_1>0$, dla którego $m$ faz tworzy sieć promienia $\lambda/2$. Wybieramy podciąg tak, by $d_{N+j}\to d_j^*$ dla wszystkich całkowitych $j$, a wszystkie wybrane fazy miały granice modulo $2\pi$. Z §1 każda suma na swoich przedziałach ma supremum dążące do zera. Przez (107.4) i dwa całkowania przez części jak w (107.6) ta sama dystrybucja
$$
 \sum_{j\in\mathbb Z}d_j^* e^{ij\omega}
$$
znika na każdym z $m$ otwartych łuków promienia $\lambda$ przy granicznych kątach. Łuki pokrywają okrąg. Przez gładki rozkład jedynki dystrybucja znika wszędzie, więc $d_0^*=0$, sprzecznie z wyborem $N$.

Maksymalny zbiór złych rzędów z takim rozdzieleniem ma zatem mniej niż $m$ elementów. Przedziały promienia $1/T_0$ wokół nich pokrywają wszystkie złe $T_r$ w tym zakresie. Odcinek odpowiadający $[R,2R]$ pokrywamy stałą liczbą przedziałów promienia $h$, a $dT_r/dr\sim1/r$. Daje to (116.2) wraz z lokalizacją. Sumowanie po przedziałach dwójkowych daje gęstość zero dla każdego ustalonego błędu. Dobry rząd istnieje w każdym dużym takim przedziale, co ustala granicę górną.

## 3. Kiedy wyjątki znikają

Wystarczy dla każdego stałego $j\ge0$ istnienie liczby $\gamma_j$, przy $\gamma_0>0$, takiej że
$$
 \sum_{n\le X} d_n d_{n+j}=\gamma_j X+o(X/\log X).
 \tag{116.3}
$$
Początkowe brakujące wyrazy wypełniamy zerami. Wtedy
$$
 \boxed{E_r\longrightarrow c.}\tag{116.4}
$$
Nie potrzebujemy rozkładu ani niezależności znaków. Również nie wymagamy zaniku $\gamma_j$ dla $j>0$.

Przypuśćmy, że istnieje ciąg złych $r$. Bierzemy $T_0=T_r$ i wspólny przedział $J$ z (115.2) przy $t=0$. Dla $N$ w tym zakresie niech $\omega_N=\Omega(T_r,\log N)$. Niech $\chi$ będzie nieujemną gładką funkcją o nośniku zwartym w $(-\lambda,\lambda)$ z całką 1 i $\chi_j=\int\chi(y)e^{ijy}dy$. Z (107.3)–(107.4) i §1 otrzymujemy jednostajnie w $N$
$$
 \sum_{j\in\mathbb Z}\chi_j d_{N+j}e^{ij\omega_N}=o(1).\tag{116.5}
$$
Istotnie całkujemy sumę w $\omega_N+y$ przeciw $\chi(y)$, na dowolnej ustalonej liczbie wyrazów usuwamy $a_j=1+o(1)$, a oba ogony są $O(1/J_0)$ po obcięciu do $|j|\le J_0$ przez dwa całkowania przez części. Następnie $J_0\to\infty$.

Mnożymy przez $d_N/N$ i sumujemy na $J$. Wyraz $j=0$ daje $\gamma_0|J|+o(1)>0$. Dla ustalonego $j\ne0$ zastąpienie $d_Nd_{N+j}$ przez $\gamma_{|j|}$ kosztuje $o(1)$ przez sumowanie przez części. Rzeczywiście funkcja $x^{-1}\exp(ij\Omega(T_r,\log x))$ ma na $x\asymp X=\exp(T_r)/T_r^2$ wariację $O_j(T_r/X)$ z (115.2). Dla $j<0$ wystarczy przesunięcie granic sum w (116.3). Po zastąpieniu dostajemy z błędem $o(1)$ stałą razy
$$
 \int_J e^{ij\Omega(T_r,y(u))}\,du=O_j(1/T_r)
$$
przez (115.2), $P'=R'/L_1'\ne0$ i całkowanie przez części. Ponieważ $\sum|\chi_j|<\infty$, wszystkie pozostałe wyrazy łącznie dają $o(1)$. Sprzeczność dowodzi (116.4).

**Przykład.** Dla $d_n=\cos(n\sqrt2\,\pi)$ iloczyn w (116.3) ma średnią $\cos(j\sqrt2\,\pi)/2$ z błędem sumy $O(1)$ przez szereg geometryczny. Zatem obowiązuje (116.4). W §2 nie ma potrzeby przyjmować żadnej granicy korelacji. Przy samym (116.1) metoda nie wyklucza nawet nieskończonego ciągu wyjątków. [CXVII](ALFA_CXVII.md) pokazuje konkretną przeszkodę.
