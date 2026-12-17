# Alfa CCVIII · obie granice z pokrycia przedziałami

17 grudnia 2026 · [A7](PLAN_ABC_PO_CXCVIII.md) · [Stałe komórki](ALFA_CCVII.md) · [Poprzednie kryterium](ALFA_CXXXIV.md)

**Twierdzenie o profilu.** Dla nieskończonego szeregu XXXV z (207.1), $0<k<1/2$, bierzemy wyłącznie niepuste komórki z (207.2) oraz
$$
 g_i=\log(1+D_i),\quad \Gamma=\liminf_i g_i/u_i,\qquad
 s_*=\min(\sigma_k,1/\Gamma),\qquad C_*=\max(0,R_k(s_*)).
$$
Przez $1/0$ rozumiemy $\infty$, przez $1/\infty$ zero. Dla $B_k<y<\mathcal C(k)$ niech $[a_y,b_y]\Subset(0,1)$ będzie zbiorem $R_k\ge y$ z (77.3). Zbudujmy przedziały, pomijając puste,
$$
 I_i(y)=\left[\max\{u_i/b_y,g_i\},\ u_i/a_y\right].
$$
Wówczas
$$
 \begin{aligned}
 \limsup M_{\rm bl}&=C_*,\\
 \liminf M_{\rm bl}&=\sup\left(\{B_k\}\cup
 \left\{y:\exists T_0,\ [T_0,\infty)\subseteq\bigcup_i I_i(y)\right\}\right).
 \end{aligned}\tag{208.1}
$$
Granica istnieje zawsze przy $C_*=B_k$. Przy $C_*>B_k$ istnieje dokładnie wtedy, gdy jest rosnący podciąg komórek z
$$
 u_{i_{j+1}}/u_{i_j}\to1,\qquad
 \limsup_j g_{i_j}/u_{i_j}\le 1/s_* .\tag{208.2}
$$
Nie dodajemy do (207.1) żadnego założenia o odstępach między wagami. Rachunek jest asymptotyczny. Odczytanie skończonego początku dowolnej listy nie decyduje o jej granicy.

## 1. Przejście od kosztu do przedziału

Z (207.4) badamy $P(T)$ w $T=\log r$. Jeśli $P(T)\ge y>B_k$, pewna komórka ma $a_y T\le u_i\le b_y T$ oraz $D_i\le C_y e^T/T$, bo $v$ jest ograniczona na tym przedziale położeń. Dla dużego $T$ daje to $g_i\le T-\log T+O_y(1)$. Przy każdym $B_k<y'<y$ również wszystkie rzeczywiste czasy między $\log r$ i $\log(r+1)$ należą do $I_i(y')$ przez ścisłe rozszerzenie przedziału położeń.

Odwrotnie, jeśli przedziały na wysokości $y$ pokrywają półprostą, dla dużego $T$ pokrywają też $T'=T-\sqrt T$. Bierzemy odpowiadające $i$. Wówczas $u_i/T$ jest w odległości $O(T^{-1/2})$ od $[a_y,b_y]$ i $T D_i e^{-T}\le T e^{-\sqrt T}$. Stąd $P(T)\ge y-o(1)$. Przesunięcie czasu jest istotne, bo samo $g_i\le T$ nie daje zaniku kosztu. To dowodzi drugiej linii (208.1), również gdy kres to $B_k$ lub $\mathcal C(k)$.

## 2. Granica górna

Każdy podciąg osiągający granicę wyższą od $B_k$ ma po dalszym wyborze $u_i/T\to s\in(0,1)$ i $\Gamma\le1/s$ przez §1. Z (77.4) granica nie przekracza $C_*$. Jeśli $C_*>B_k$, wybieramy komórki realizujące $\Gamma$ i
$$
 T_i^0=\max(u_i/s_*,g_i)+\sqrt{u_i},\qquad r_i=\lceil e^{T_i^0}\rceil .
$$
Mamy $u_i/\log r_i\to s_*$ oraz $D_i\log r_i/r_i\to0$, co daje przeciwną nierówność. Gdy $C_*=B_k$ wystarcza sam brzeg.

## 3. Kryterium zbieżności

Przy $P(\log r)\to C_*>B_k$ każdy maksymalizator ma $u_i/T\to s_*$ przez jedyność maksimum na dopuszczalnym zakresie położeń, a $g_i/u_i\le 1/s_*+o(1)$. Dla $r=\lceil e^{j/s_*}\rceil$ dostajemy położenia $j+o(j)$. Bierzemy kolejne ścisłe rekordy. Jeśli rekord z indeksu $j$ jest następny po wcześniejszym, wcześniejsza wartość jest co najmniej wartością z $j-1$, czyli $j+o(j)$. To daje (208.2).

Załóżmy (208.2). Dla ustalonego $y<C_*$ powyżej $B_k$ wybieramy $a_y<s<s_*$. Dla każdego dużego $T$ bierzemy ostatni element podciągu z $u_i\le sT$. Wtedy $u_i/T\to s$ i $g_i/T\le s/s_*+o(1)<1$. Dostajemy pokrycie na wysokości $y$. Stąd (208.1) daje granicę $C_*$. Dopuszczamy równość w drugiej części (208.2).

## 4. Przykład bez granicy i przykład z granicą

Dla $a_1=1$, $P_j=1$, $c=0$, $b_0=1$, dalszych wag $a_{j+1}=\exp(w_j)$, $w_1=4$, $w_{j+1}=w_j^2$, koszty wynoszą zero, a $u_j=w_j+O(1/w_j)$. Przy $r_j=\lceil\exp(w_j/\sigma_k)\rceil$ profil dąży do $\mathcal C(k)$. Przy $r'_j=\lceil\exp(\sqrt{w_jw_{j+1}})\rceil$ położenia uwzględnionych wag dążą jednostajnie do zera, pozostałe są powyżej 1. Dostajemy $B_k$. Zastąpienie $w_j$ przez $j$ daje (208.2) i pełne maksimum w granicy. Tak samo działa $a_j=j$ ze współczynnikami 1, bo moment zerowy każdej niepustej komórki jest co najmniej 1, a odstęp kolejnych logarytmów wag dąży do zera.

**Przeniesienie na liczbę całkowań.** Przy wejściach (177.1) i (188.1), z [CCVI](ALFA_CCVI.md) przy zerze, każde z powyższych twierdzeń o granicach przenosi się na $E_r$. Istotnie z każdego ciągu wybieramy podciąg z granicą profilu w zwartym $[B_k,\mathcal C(k)]$, po czym stosujemy odpowiednią osłonę. Nawet przy dwóch różnych granicach częściowych $E_r$ pozostaje ograniczone i $m_f(r)/r\to2$. Ten ostatni wniosek jest projektem zależnym od A1 i A3.
