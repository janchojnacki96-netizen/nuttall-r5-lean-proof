# Alfa CXII · co zostaje po zderzeniu węzłów

17 grudnia 2026 · [Próg](ALFA_CX.md) · [Znak](ALFA_CXI.md) · [Jeden węzeł](ALFA_LI.md) · [Test](check_alfa_cx.py)

**Konsekwencje projektu CX.1.** Poniżej wystarczy znać zera wielomianu operatora $R$ jako grupy. Dwa zera może dzielić odległość mniejsza od każdej z góry zadanej funkcji dodatniej. Nie wolno wtedy bezwarunkowo brać maksimum z samych wartości w węzłach.

## 1. Rozbicie na grupy

Na dowolnym podciągu, na którym współczynniki mają granicę, grupujemy węzły według wspólnej granicy $u$. Niech $R_u$ będzie iloczynem odpowiednich czynników monicznych, $h_u=\deg R_u$, $D_{m,u}=\|[v^m/\Gamma(c+v)]_{R_u}\|$. Wtedy
$$
 D_m\asymp\max_u D_{m,u}.\tag{112.1}
$$
Redukcje wielomianu stopnia $<s$ modulo $R_u$ stanowią liniową mapę między przestrzeniami wymiaru $s$. Jej macierz zależy ciągle od współczynników i w granicy jest odwracalna przez względną pierwszość różnych $(v-u)^{h_u}$. To daje obie nierówności. Dla każdej grupy definiujemy $M_{r,u}$ jak w (110.1). Z (110.4), (110.6) i (112.1)
$$
 m_f(r)=\max_u M_{r,u}+O(1).
$$
Istotnie stały czynnik w teście pochłania jeden dodatkowy krok w $m$ w obu kierunkach porównania, z dolnym ograniczeniem przez zero.

- Dla $h_u=1$ węzeł $v_i$ daje dokładnie $D_{m,u}=|v_i|^m|1/\Gamma(c+v_i)|$. W otoczeniu prostego zera odwrotności gamma ostatni czynnik jest porównywalny z $|v_i-u|$. Przy kilku różnych biegunach i dowolnym ruchu jednoczesnym daje to maksimum z progów skalarnych LI, z błędem $O(1)$.
- Przy $u\ne0$, jeśli $c+u$ nie jest biegunem lub $h_u\ge2$, dla każdego ciągu $m\to\infty$ mamy
$$
 \log D_{m,u}=m\log|u|+o(m).\tag{112.2}
$$
Rzeczywiście reszta odwrotności gamma ma niezerową granicę, gdyż jej zera są proste. Na okręgu o promieniu $\delta<|u|/2$ wokół $u$ stosujemy (110.3) do $v^m$ oraz $v^{-m}$. Ten ostatni czynnik jest holomorficzny w użytym dysku i odwraca pierwszy w algebrze reszt. Dostajemy dolną osłonę $c_\delta(|u|-\delta)^m$ i górną $C_\delta(|u|+\delta)^m$. Następnie wysyłamy $\delta$ do zera.
- Przy $u=0$ niech $b_r$ będzie największym modułem w grupie. Gdy $b_r=0$, reszta znika dla $m\ge h_0$. Gdy $0<b_r\to0$, dla $\eta=\mathbf1_{c\in\{0,-1,\ldots\}}$ mamy
$$
 c_1 b_r^{m+\eta}\le D_{m,0}
 \le C_1\,2^m b_r^{m+\eta-h_0+1}.\tag{112.3}
$$
Od dołu wystarczy wartość w węźle o największym module. Od góry podstawiamy $v=b_r z$, dzielimy przez moniczny wielomian w $z$ o zerach w dysku jednostkowym i używamy okręgu promienia 2. Powrót do współczynników w $v$ kosztuje najwyżej $b_r^{1-h_0}$.

## 2. Granice i przykłady

Z (110.6) próg ustala się, sprawdzając po obu stronach $m=\lfloor t r\rfloor$ dla stałych $0<t<0.55$. Wtedy $\log F/(r\log r)\to1-2t$. Zatem przy istnieniu podanych parametrów udziały $M_{r,u}/r$ mają następujące granice. Dla całego układu bierzemy największą.

| Rodzaj grupy | Granica udziału |
|---|---|
| Niezerowe $u$ z (112.2) | $1/2$ |
| Pojedynczy węzeł przy niezerowym $u$ z $c+u$ biegunem i $-\log\lvert v_i-u\rvert/(r\log r)\to\gamma$ | $\max(0,(1-\gamma)/2)$ |
| Grupa przy $0$, $-\log b_r/\log r\to\rho$ | $1/(2+\rho)$ |

Wartość $+\infty$ parametru daje zero. W ostatnim przypadku wynika to z górnej osłony (112.3) dla każdego ustalonego $t>0$. Gdy istnieje grupa (112.2), wśród wszystkich takich grup największy moduł graniczny $V$ daje w ich maksimum
$$
 \frac r2+\frac14\log\frac{V}{\exp(1)a}\frac r{\log r}
       +o(r/\log r)
$$
przez Stirlinga jak w (49.1). Inne grupy mogą konkurować na tej skali, więc stosujemy to rozwinięcie do maksimum po wskazanych grupach.

**Ten sam biegun, inny wynik.** Przy $c=2,a=5$ i $\xi_r=\exp(-r^2)$ węzeł $-3+\xi_r$ sam daje ostatecznie zero przez (51.2). Para $-3\pm \xi_r$ daje udział $1/2$ przez (112.2). Rzeczywiście $P(x)=x^2+x+1-\xi_r^2$ dla pary, zatem spełnia założenia CX. W algebrze przy $\xi_r=0$ zostaje składnik liniowy od pochodnej $1/\Gamma$ w $-1$.

**Dwa konkurujące mechanizmy.** Niech $c=2,a=10$ i $R(v)=(v^2+r^{-2})(v+3-\exp(-\gamma r\log r))$ dla stałego $\gamma>0$. W granicy wielomian $P$ to $\mathcal A^2(x+1)$ dla $\mathcal A p=(x-2)p-xp'$, czyli $x^3-6x^2+4x+4$ po bezpośrednim zastosowaniu operatora. Dla $x\ge10$ graniczny wielomian i wszystkie dostatecznie późne są ściśle dodatnie. Otrzymujemy
$$
 \frac{m_f(r)}r\longrightarrow\max\{1/3,(1-\gamma)/2\}.
$$
Tu dwie sprzężone liczby dążą do zera, a trzecia do bieguna. Zamiana $\gamma$ między $1/6$ i $1/2$ na kolejnych rzędach daje dwie różne granice podciągów dla rodziny zmiennej z $r$. Nie jest to przykład jednej ustalonej funkcji.
