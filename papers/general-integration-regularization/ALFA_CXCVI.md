# Alfa CXCVI · propagacja jednej zmiany znaku w górę

17 grudnia 2026 · C · [Zejście](ALFA_CXLI.md) · [Realizacja](ALFA_CXCVII.md) · [Kontrola](check_alfa_cxcvi.py)

**Tożsamość w drugim kierunku.** Niech $g_{m+1}'=-g_m$, $A_p=T_{p,m}$, $B_p=T_{p,m+1}$ z (67.1), $A_0=B_0=1$. Dla każdego $p\ge1$ przy wystarczającej gładkości mamy
$$
 B_p'A_{p-1}-B_p A_{p-1}'=-A_p B_{p-1}.\tag{196.1}
$$
Największy rozmiar po obu stronach to $p$.

**Dowód.** Dla $b=g_{m+1}$ oznaczmy $D_j^s=\det[b^{(i+l+s)}]_{i,l=0}^{j-1}$. W macierzy z $p$ wierszami i kolumnami $C_l=(b^{(i+l)})_{0\le i<p}$ bierzemy $l=0,\ldots,p$. Pochodna wyznacznika kolejnych kolumn zmienia tylko ostatnią. Mamy
$$
 (D_p^0)'D_{p-1}^1-D_p^0(D_{p-1}^1)'=D_p^1 D_{p-1}^0 .
$$
Istotnie w iloczynach po lewej wspólne kolumny to $C_1,\ldots,C_{p-2}$. Uzupełniamy krótsze wyznaczniki ostatnim wektorem jednostkowym. Po przeniesieniu wspólnych kolumn na początek pozostaje relacja dla minorów rozmiaru dwa z kolumn $C_0,C_{p-1},C_p,e_p$. Równoważnie stosujemy ją w ilorazie przez wspólne kolumny, a przy ich zależności wszystko znika. Przeniesienie $C_0$ kosztuje ten sam znak po obu stronach. Dla $p=1$ sprawdzamy bezpośrednio. Wstawiamy $B_j=\epsilon_j D_j^0$, $A_j=(-1)^j\epsilon_j D_j^1$.

## 1. Kiedy znika stała całkowania

Przy $A_{p-1}>0$ oraz $B_p/A_{p-1}\to0$ w nieskończoności otrzymujemy
$$
 \frac{B_p(t)}{A_{p-1}(t)}
 =\int_t^\infty \frac{A_p(s) B_{p-1}(s)}{A_{p-1}(s)^2}\,ds .\tag{196.2}
$$
Wystarczy tu gładkość i granica, zbieżność wynika z (196.1). Dla dodatnich sum skończonych z CLXXX przy dowolnych ustalonych $m,p$ mamy potrzebną granicę. Dokładniej przez normalizację Gaussa z CLXXX, przy $d,\alpha,L$ z tej notatki
$$
 T_{j,m}\sim (L\alpha^{-m})^j d^{j(j-1)}\prod_{i=0}^{j-1}i! .
$$
Do otrzymania granicy wystarczy najpierw ustalić dowolnie duże odcięcie $Y_0$ w CLXXX, potem zwiększyć czas, na końcu wysłać $Y_0$ do nieskończoności. Zbieżność na dysku daje pochodne w zerze. Mnożnik wykładniczy liniowy w zmiennej lokalnej działa przez trójkątne zmiany w obu indeksach z przekątną 1. Wyznacznik dla $e^{-z^2/2}$ wynika też z wyłączenia tej funkcji z wrońskianu jej pochodnych. Pozostają wielomiany o współczynnikach wiodących $(-1)^j$. W ilorazie zostaje $L\alpha^{-m-p}d^{2p-2}(p-1)!\to0$. W CXCVII podajemy bezpośrednią kontrolę ogona dla wykorzystywanej rodziny.

## 2. Kryterium jednego brzegu

Załóżmy na rozważanej prostej lub półosi $A_j>0$ dla $j<r$, a także granice z §1 dla $p\le r$. Przez indukcję po $p$ w (196.2) otrzymujemy $B_j>0$ dla $j<r$. Jeśli $A_r$ jest ujemny na lewo od pewnego punktu i dodatni na prawo, wówczas $B_r$ jest ściśle dodatni od tego punktu w prawo. Na lewo iloraz $B_r/A_{r-1}$ jest ściśle rosnący z dodatnią pochodną. Zatem albo $B_r$ jest dodatni we wnętrzu, albo ma dokładnie jedną zmianę znaku z minusa na plus w punkcie położonym **ściśle wcześniej**. W tym drugim wypadku zero jest proste. Gdy $A_r$ jest nieujemny i dodatni na ogonie, $B_r$ jest ściśle dodatni wszędzie.

Jeżeli na poziomie 0 obowiązuje powyższy układ znaków i przy każdej iteracji są spełnione warunki §1, to na $[0,\infty)$ przy ciągłości w zerze i (67.1)
$$
 SR_r(g_m)\quad\Longleftrightarrow\quad T_{r,m}(0)\ge0.\tag{196.3}
$$
Na poziomie 0 w tym stwierdzeniu rozumiemy ściśle ujemny znak aż do lewego końca, gdy zmiana wypada we wnętrzu. Gdy pracujemy na całej prostej i dopiero potem ograniczamy dziedzinę, ten warunek jest automatyczny. Przy pracy na półosi dla $m\ge1$ wymagamy też $T_{j,m-1}(0)>0$ dla $j<r$, co daje indukcja z (196.2) przy tym samym założeniu początkowym. Nie ma wymogu ścisłego znaku ostatniego wyznacznika w zerze, jeśli na prawo jest dodatni.

Ogólniej liczba zmian znaku ostatniego wyznacznika przy tych założeniach o niższych rozmiarach nie rośnie. Jeżeli iloraz w (196.2) ma naprzemienne niezerowe wartości w $l+1$ punktach, całki na $l$ odcinkach między nimi i od ostatniego punktu do nieskończoności mają kolejno te same znaki co wartości na ich lewych końcach. Daje to $l+1$ uporządkowanych świadków dla $A_r$.

**Zakres.** W [CLXXXII](ALFA_CLXXXII.md) mogą pojawić się dwa przejścia przez zero. Tych wejść nie wolno objąć (196.3) bez sprawdzenia wzoru znaków. Sama dodatniość $f$ nie daje (196.3).
