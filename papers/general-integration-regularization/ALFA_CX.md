# Alfa CX · jeden próg dla kilku ruchomych węzłów

17 grudnia 2026 · [Punkty 3 i 5](STATUS.md#kolejnosc) · [Macierz XLIX](ALFA_XLIX.md) · [Dolna granica](ALFA_CXI.md) · [Przykłady](ALFA_CXII.md) · [Test](check_alfa_cx.py)

**Twierdzenie CX.1, projekt do audytu.** Niech $a>0$, $c\in\mathbb R$ i stopień $s\ge1$ będą ustalone. Dla $x=ae^t$ i $g=\exp(ct-x)$ rozważamy $f=P(x)g$. W każdym rzędzie $r$ wolno wybrać inne $P$ z dowolnej ustalonej zwartej rodziny $\mathcal K$ rzeczywistych wielomianów monicznych stopnia $s$, ściśle dodatnich na $[a,\infty)$. Właściwym wielomianem do dzielenia jest
$$
 R(v)=\sum_{b=0}^s [x^b]P(x)\,(c+v)^{\overline b},\qquad f=R(-\partial_t)g.
$$
Nie zakładamy nic o rozstawie, krotnościach, argumentach ani modułach jego zer.

Dla funkcji całkowitej $U$ niech $[U]_R$ będzie resztą stopnia $<s$ zgodną z $U$ w zerach $R$ wraz z krotnościami. Bierzemy maksimum modułów współczynników w bazie $1,v,\ldots,v^{s-1}$. Definiujemy
$$
\begin{aligned}
 W_m&=[v^m/\Gamma(c+v)]_R,\quad D_m=\|W_m\|,\quad v^0=1,\\
 F(d,m)&=\Gamma(d)a^{-d}d^{-m},\\
 M_r&=\min\{m\in\mathbb Z:0\le m\le 0.55r,\ F(r-m,m)D_m\le1\}.
\end{aligned}\tag{110.1}
$$
Dla wszystkich dużych $r$ minimum w (110.1) istnieje i
$$
 \boxed{m_f(r)=M_r+O_{\mathcal K,a,c,s}(1).}\tag{110.2}
$$
Stała nie zależy od szybkości ruchu. Jest to oszacowanie do ograniczonej liczby całkowań. Przy kosztach ograniczonych samo (110.2) nie wyznacza dokładnego minimum. Dla jednego węzła obok bieguna dokładniejszą informację o parzystości daje [LI](ALFA_LI.md).

## 1. Przejście od wartości i pochodnych do współczynników

Wszystkie zera leżą we wspólnym dysku. Na większym okręgu $\mathcal C$ mamy
$$
 [U]_R(v)=\frac{1}{2\pi i}\int_{\mathcal C}
 U(z)\frac{R(z)-R(v)}{(z-v)R(z)}\,dz .\tag{110.3}
$$
Prawa strona jest wielomianem wymaganego stopnia. Po odjęciu od $U$ w dysku pozostaje iloczyn $R(v)$ i funkcji holomorficznej. Jednoznaczność daje (110.3) oraz regułę $[UV]_R=[[U]_R[V]_R]_R$. Norma reszty jest co najwyżej stałą razy supremum na okręgu, bo $|R(z)|$ jest tam oddzielone od zera. Mnożenie reszt jest jednostajnie ograniczone jako działanie dwuliniowe. W szczególności
$$
 W_{m+1}=[v W_m]_R,\qquad D_{m+1}\le B D_m,\qquad D_m\le B^{m+1}\tag{110.4}
$$
przy pewnym $B\ge2$. Nigdzie nie dzielimy przez małe odległości między węzłami.

Macierz przejścia od współczynników do wartości i pochodnych dzielonych przez silnie ma wyznacznik $V_c$ z (49.2), bo przesunięcie $v\mapsto c+v$ nie zmienia różnic. Zatem po podziale przez $V_c$ w (49.2) zostaje zwykły wyznacznik kolumn współczynników. Dla $j=m+d$, $d>0$, jego znak to znak
$$
 \det(\mathcal L+\mathcal R),\qquad
 \mathcal L_b=[L_b(c+v)]_R,\quad
 \mathcal R_b=[R_b(c+v)]_R,\quad 0\le b<s,\tag{110.5}
$$
gdzie $L_b,R_b$ są funkcjami z (49.3). Usunęliśmy jedynie dodatnie czynniki $x^{ds}\prod q_b$. Reszty mają rzeczywiste współczynniki. Mnożenie wszystkich kolumn w algebrze reszt przez $[\tau^{c+v}]_R$ dla $\tau>0$ ma wyznacznik $\tau^{\sum_i h_i(c+v_i)}>0$, co widać w trójkątnych blokach pochodnych. W szczególności zachowuje znak.

## 2. Górna granica

Z (110.4) i wzoru Stirlinga warunek (110.1) zachodzi już dla $m=\lfloor0.53r\rfloor$. Przy $d=r-m$ i $m\le0.55r$ mamy
$$
 \frac{F(d-1,m+1)}{F(d,m)}
 =\frac{a}{(d-1)^2}\left(\frac d{d-1}\right)^m\asymp r^{-2}.\tag{110.6}
$$
Stąd w $m=M_r+C$ dla stałej całkowitej $C$ dostajemy $F(r-m,m)D_m\le O_C(r^{-2C})$, również gdy reszta znika.

Dla $d\ge D_0$ stosujemy (49.5) po zmianie bazy z §1. Na każdej wspólnej liście w (49.5) mnożymy kolumny przez $\tau^b$ i w algebrze przez $[\tau^{c+v}]_R$. Przez (49.4) na całym okręgu i (110.3) otrzymujemy kolumny $(c+v)^{\overline b}+O(1/d)$ w normie współczynników. Ich część główna ma wyznacznik 1. Po cofnięciu operacji jak w (49.6), przy $1\le\tau\le1+r/a$, mamy
$$
 \det\mathcal L\ge r^{-C_1},\qquad \|\mathcal L_b\|\le r^{C_1}.
$$
Dla drugiej nierówności wystarcza (49.4) na okręgu dla każdej średniej z osobna. Wybór $D_0$ jest jednostajny.

W prawej kolumnie (49.3) najpierw zastępujemy $v^m/\Gamma(c+v)$ przez $W_m$. Na $\mathcal C$ średnia $\exp(vY_b)$ jest ograniczona przez stałą potęgę $r+x$ z osłony momentów w [XLII §7](ALFA_XLII.md) dla $c+b$ i $z_i\ge x\ge a$. Przez (42.6), (110.3) i zwiększenie $D_0$ dla pochłonięcia potęgi $x$ przez $(a/x)^d$ mamy
$$
 \|\mathcal R_b\|\le r^{C_2}D_m\,\Gamma(d+c+b)a^{-d}(d+c+b)^{-m}.\tag{110.7}
$$
Wybieramy $D_0+c>2B$. Logarytm części zależnej od $d$ jest wypukły. Przy $d=r-m$ prawa strona jest $O_C(r^{C_3-2C})$ przez (110.6) i porównanie gamma z przesunięciem stałym. Przy $d=D_0$ mamy $O(r^{C_2}2^{-m})$. Wystarcza to dla $m\ge C_4\log r$ z dowolnie dużym ustalonym $C_4$. Poniżej tego zakresu $F(r-m,m)\ge\exp(r\log r/2)$, więc samo $D_m$ jest wykładniczo małe z (110.6). Dobieramy $C_4,C$ tak, by każdy wyraz z co najmniej jedną prawą kolumną miał moduł $o(r^{-C_1})$. Wszystkie rozmiary z $d\ge D_0$ mają ścisły znak.

Dla $1\le j\le m+D_0$ korzystamy z argumentu [XLIX §3](ALFA_XLIX.md) i [LI §2](ALFA_LI.md) dla dużych $m$. Wspólny dodatni zapas na każdym zwartym przedziale $x\ge a$ wynika ze zwartości $\mathcal K$. Wspólny ogon oraz osłony w oknie z XLII §7 wynikają z moniczności i ograniczenia współczynników. Potencjał jest ten sam. Zwiększamy $C$ do wspólnego progu dla $m$. Tu pozostaje zależność od analizy w [XL](ALFA_XL.md). Z [XXI §1](ALFA_XXI.md) mamy $m_f(r)\le M_r+C$.

Dolna granica w [CXI](ALFA_CXI.md) wymaga osobnego argumentu. Wartość wybranego współczynnika $W_m$ może być zerowa mimo dużego $D_m$. Ponadto jeden krok w $m$ może zmniejszyć normę o dowolnie duży czynnik.
