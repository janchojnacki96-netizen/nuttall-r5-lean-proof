# Alfa CXI · ujemny wyznacznik mimo kolizji i kasowania

17 grudnia 2026 · [Próg CX](ALFA_CX.md) · [Osłony całek](ALFA_XLII.md) · [Test](check_alfa_cx.py)

**Dolna granica w (110.2).** Wszystkie stałe są jednostajne na rodzinie z CX. Ustalamy $x=a$. Wybieramy rozmiar $j=m+d$ osobno dla każdego poziomu $m$. Gdy węzły biegną do zera, $r-j$ może być nieograniczone.

## 1. Wspólna kolumna także przy małym m

W całej tej części $d\to\infty$, $0\le m\le 10d/9$. Stosujemy XLII §3 z rzędem pomocniczym $j$, bo $m/j\le10/19<0.55$ i $d/j\ge9/19>0.4$. Dla $Z_b$ z XLIX §3, $D=d+c+b$, $N=m+1$ mamy
$$
 Z_b\asymp\Gamma(D)m! D^{-m},\qquad
 E\exp(v(Y_b-\log d))=1+O(d^{-1/4}).\tag{111.1}
$$
Druga osłona jest jednostajna na okręgu z (110.3). Z (42.6) mamy pierwszą, a także $z_i\in[\kappa d,Cd]$ poza zdarzeniem o wykładniczo małym prawdopodobieństwie. Na wyjątku wystarczą Cauchy–Schwarz, $z_i\ge a$ i osłona momentów z XLII §7.

Jeżeli $N\ge\sqrt d$, powtarzamy dowód (49.7) ze zmiennym $N$. Przy $x=0$ funkcja tworząca momenty $\sum\log(z_i/d)$ to $(d^{-t}\Gamma(D+t)/\Gamma(D))^N$. Dla $t=\pm c_0 d^{3/4}$ i małego dodatniego $c_0$ daje prawdopodobieństwo co najwyżej $2\exp(-c_1 N\sqrt d)$ dla odchylenia średniej o więcej niż $d^{-1/4}$. Przejście do $x=a$ kosztuje tylko $\exp(O(N))$, gdyż na $z_1\ge\kappa d$ mnożnik $\prod(1-a/z_i)^d$ jest co najmniej $\exp(-C N)$, a w zerze ten zbiór ma miarę dążącą do 1. Na typowym zbiorze odchylenie standardowe średniej z wagami sympleksu przy ustalonych punktach jest $O(N^{-1/2})$. Lipschitzowskość wykładnika na zwartym zakresie daje (111.1).

Dla $N<\sqrt d$ skalowanie $z_i-a$ w XLII §7 daje $E\sum z_i\le N(d+O(N))$. Rosnący mnożnik $\prod(1-a/z_i)_+^d$ i porządek z XLII §3 dają
$$
 E\sum_i z_i^{-1}\le(D/(D-1))^N-1=N/d+O(N^2/d^2).
$$
Z wypukłości kwadratu i $(\log y)^2\le y+1/y-2$ wynika
$$
 E|Y_b-\log d|^2
 \le E\frac1N\sum_i(z_i/d+d/z_i-2)=O(N/d).
$$
To wystarcza z tą samą kontrolą wykładnika, nawet dla $m=0$.

## 2. Znak po normalizacji

W (110.5) mnożymy w algebrze reszt przez $[(d/a)^{c+v}]_R$ oraz każdą kolumnę przez $(d/a)^b$. Jak w (49.8), z $a\tau/d=1+O(1/d)$ na typowej liście i (110.3), mamy
$$
 \widehat{\mathcal L}_b=(c+v)^{\overline b}+O(d^{-1}).
$$
Dla pustej listy teza wynika wprost, dla pozostałych stosujemy ogony z §1 z przesunięciem parametru o jeden. Na wyjątku $1\le a\tau/d\le1+a/d+m/d$. Niech
$$
\begin{aligned}
 W(d,m)&=[d^{2(c+v)}a^{-(c+v)}W_m]_R,\qquad
 U(d,m)=W(d,m)/\|W(d,m)\|,\\
 \Lambda(d,m)&=F(d,m)d^{2(s-1)}\|W(d,m)\|,\\
 C_b(d,m)&=\frac{a^{-b}Z_b}{m!\,\Gamma(d)d^{c+b}d^{-m}}\asymp1 .
\end{aligned}
$$
Wektora $U$ używamy wyłącznie przy niezerowej normie. Mnożnik w $W(d,m)$ i jego odwrotność mają normy co najwyżej wielomianowe w $d$ przez (110.3). Z (49.3) i (111.1) dokładnie po wyłączeniu czynników otrzymujemy
$$
 \widehat{\mathcal R}_b=(-1)^{m+d}\Lambda(d,m) C_b(d,m)d^{-2(s-1-b)}
       (U(d,m)+O(d^{-1/4})).\tag{111.2}
$$
Istotne jest zastosowanie (110.3) do iloczynu **już zredukowanego** $U$ i błędu w (111.1). Wtedy nie ma straty od małej normy. Potęgi w (111.2) wynikają z $(d/a)^{c+v+b}d^v d^{c+b}=d^{2(c+v)+2b}a^{-(c+v)-b}$.

Przy $\epsilon=1/40$ i dowolnym stałym $\eta>0$, jeśli
$$
 d^\epsilon\le\Lambda(d,m)\le d^{2+2\epsilon},\qquad
 |[v^{s-1}]U(d,m)|\ge\eta,\tag{111.3}
$$
znak wyznacznika jest znakiem $(-1)^{m+d}[v^{s-1}]U(d,m)$. Istotnie w bazie monicznych silni rosnących wymiana ostatniej kolumny daje dokładnie ten współczynnik przed mnożnikami. Same lewe kolumny dają $O(1)$, pojedyncza wcześniejsza prawa kosztuje $O(\Lambda d^{-2})$. Przy $l\ge2$ prawych kolumnach niezależność wymaga użycia błędu co najmniej $l-1$ razy. Koszt to
$$
 O\big(\Lambda^l d^{-l(l-1)-(l-1)/4}\big)=o(\Lambda).
$$
To dowodzi reguły znaku.

## 3. Wybór skali i poziomu

Wystarczy wykluczyć ciąg $r\to\infty$ z $M_r-m_f(r)\to+\infty$. Na nim $M_r\to\infty$. Wybieramy blok $s$ kolejnych liczb od $M_r-K$ do $M_r-K+s-1$ przy dużym stałym całkowitym $K>s$. Na całym bloku
$$
 \Lambda(r-m,m)\ge r^6
$$
dla dużych $r$. W rzeczy samej $F(r-M_r+1,M_r-1)D_{M_r-1}>1$. Cofając się o krok z (110.4) i (110.6) zyskujemy co najmniej $c_2 r^2$ na iloczynie $FD_m$. Odwrócenie mnożnika w $W(d,m)$ kosztuje ustaloną potęgę $r$. To ustala $K$ i zapewnia $W_m\ne0$.

Przy $\lceil0.9m\rceil\le d\le0.95m$ mamy $\log\Lambda\le-0.05m\log m+O(m)$ z (110.4). Przy zwiększeniu $d$ o jeden mnożnik $[(1+1/d)^{2(c+v)}]_R$ różni się od jedynki o $O(1/d)$, więc
$$
 \frac{\Lambda(d+1,m)}{\Lambda(d,m)}
 =\frac da\left(\frac d{d+1}\right)^m(1+O(1/d))\asymp d,
 \qquad U(d+1,m)=U(d,m)+O(1/d).\tag{111.4}
$$
Niech $d_m$ będzie pierwszą liczbą od $\lceil0.9m\rceil$ z $\Lambda(d_m,m)\ge d_m^\epsilon$. Z (111.4) mamy $\Lambda(d_m,m)\le C d_m^{1+\epsilon}$ i $d_m+1\le r-m$. Na obu rozmiarach zachodzą nierówności dla $\Lambda$ z (111.3).

**Dlaczego wystarczy $s$ poziomów?** Jeśli na podciągu wszystkie ostatnie współczynniki $U(d_m,m)$ dążyłyby do zera, przejdźmy dalej do granic wszystkich $s$ wektorów i $R$. Każdy wektor graniczny ma normę 1 i stopień co najwyżej $s-2$. Mnożenie przez $v$ daje więc w granicy zwykłe przesunięcie współczynników z zachowaniem normy. Dla każdej kolejnej pary w bloku
$$
 W(d_m,m+1)=[v W(d_m,m)]_R,\qquad
 \Lambda(d_m,m+1)=(1+o(1))\Lambda(d_m,m)/d_m.
$$
Punkt $d_m$ leży powyżej $0.9(m+1)$ dla dużych $m$. W tym punkcie iloraz $\Lambda(d_m,m+1)/d_m^\epsilon$ jest między $1/(2d_m)$ i stałą. Stąd $d_{m+1}=d_m+O(1)$ przez (111.4), stosując je też wstecz do przekroczenia progu. Graniczny wektor następny jest zatem poprzednim pomnożonym przez $v$. Po $s-1$ przesunięciach niezerowego wielomianu nie można nadal mieć stopnia $\le s-2$. Dla $s=1$ sprzeczność zachodzi od razu.

Na pewnym poziomie z bloku ostatni współczynnik ma więc moduł oddzielony od zera. Przy $d_m+1$ ma nadal ten sam znak, przez (111.4). Spośród $j=m+d_m,m+d_m+1$ wybieramy parzystość dającą znak ujemny. W punkcie $t=0$ otrzymujemy $T_{j,m}[f]<0$, zatem także w pobliżu po prawej. Z [XXI §1](ALFA_XXI.md) i zachowania znaku przez całkowanie $m_f(r)>m\ge M_r-K$, sprzecznie z wyborem ciągu. To kończy dowód (110.2).

Ta część korzysta z dokładnej redukcji XLIX i osłon rzeczywistych całek XLII. Analiza małych różnic z XL jest użyta tylko po stronie górnej w CX.
