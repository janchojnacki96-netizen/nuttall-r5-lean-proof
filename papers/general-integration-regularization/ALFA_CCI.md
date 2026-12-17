# Alfa CCI · osiągnięcie ścisłych znaków dla każdego ustalonego rzędu

17 grudnia 2026 · [C1 i C7](PLAN_ABC_PO_CXCVIII.md) · [Ogon](ALFA_CLXXX.md) · [Przejście](ALFA_CC.md) · [Efektywność](ALFA_CCII.md)

**Twierdzenie.** Dla skończonych dodatnich sum w sensie [CLXXX](ALFA_CLXXX.md), z dowolnymi znakami składników przy $f>0$ i $0<k\le1$, przy każdym ustalonym $r$ istnieje $m_0$, dla którego
$$
 T_{p,m}(t)>0\quad(1\le p\le r,\ m\ge m_0,\ t\ge0).\tag{201.1}
$$
Jest to dowód zakończenia poszukiwania z CLXXXI bez przyjmowania (34.2). Nie daje tempa dla $r\to\infty$. Używamy koncentracji z [CXCVII §4](ALFA_CXCVII.md) z dodatkową skalą zależną od $k$.

## 1. Jeden wspólny ogon

Z CLXXX bierzemy $t_0>0$ tylko dla poziomu 0 i wszystkich $p\le r$. Jeśli $A_j>0$ na $[t_0,\infty)$ dla tych rozmiarów, przez (196.2) i [CC §2](ALFA_CC.md) kolejno $B_1,\ldots,B_r$ są tam dodatnie. Indukcja po poziomach nie zwiększa $t_0$. Każde zastosowanie warunku w nieskończoności dotyczy ustalonej pary $p,m$.

## 2. Koncentracja jednostajna na pozostałym odcinku

Niech $0\le t\le t_0$, $n=m-1$, $B(x)=b_0 x^k$, $V(x)=a_1e^{B(x)}-\nu_1 B(x)$. Z dominacji pierwszego jednomianu $f(x)e^{V(x)}$ jest ograniczona na półosi i ma dodatnią granicę. Normalizujemy do prawdopodobieństwa wagę $w^n f(t+w)\,dw$ na $w>0$. Niech $u$ będzie dużym rozwiązaniem
$$
 u V'(t+u)=n,\qquad h=uB'(t+u).
$$
Istnieje jedno takie rozwiązanie od pewnego miejsca, bo $V',V''>0$ na ogonie. Jednostajnie $u\to\infty$, $B(t+u)\sim\log n$ i $h\sim k\log n$. Wynika to z $n=h(a_1 e^{B(t+u)}-\nu_1)$ i $h/B(t+u)=ku/(t+u)$.

W zmiennej $v=w/u$ różnica logarytmów części wykładniczej to
$$
 F(v)=n\log v-V(t+uv)+V(t+u).
$$
Mamy $F(1)=F'(1)=0$. Na $|v-1|\le1/h$ zachodzi $-F''(v)\asymp nh$, bo $B(t+uv)-B(t+u)=O(1)$, $B'$ jest porównywalna z wartością centralną i $B''/(B')^2=O(1/h)$. Zatem po wyłączeniu wspólnej wysokości całka w $v$ jest co najmniej $c/\sqrt{nh}$ przez przedział $|v-1|\le1/\sqrt{nh}$.

Dla każdego ustalonego całkowitego $j\ge1$ mamy
$$
 \sup_{0\le t\le t_0}\mathbb E|\sqrt n(1/v-1)|^j\longrightarrow0.\tag{201.2}
$$
Na powyższym oknie $1/h$ względny wkład wynosi $O_j(h^{-j/2})$ przez podstawienie $\sqrt{nh}(v-1)$. Na $[1/2,2]$ poza oknem koszt jest wykładniczo mały, bo $F$ jest wklęsła na tym przedziale i na końcach okna spada co najmniej o $cn/h$. Globalnie
$$
 F(v)\le n(\log v+1-v).
$$
Istotnie styczna do $V$ w $t+u$ leży pod wykresem na wypukłym ogonie, a na poprzedzającym go stałym odcinku jej największa wartość dąży do $-\infty$, gdyż $V(t+u)\sim n/h$ i $uV'(t+u)=n$. Dla $v<1/2$ stosujemy $\log v+1-v\le-c_1+(\log v)/10$ z $c_1>0$, co pochłania $v^{-j}$. Dla $v>2$ działa $\log v+1-v\le-c_2 v$. To kończy dowód (201.2).

## 3. Od momentów do wszystkich rozmiarów

Niech $d=\sqrt n/u$. Przy ustalonym $t$ zamrażamy $d$ i bierzemy pochodne w $z=0$ do stopnia $2r-2$ wyrażenia
$$
 e^{\sqrt n z}g_m(t+z/d)/g_m(t).
$$
W zerze półosi wystarczają pochodne prawostronne. Przy $n\ge2r-2$ współczynniki są dokładnie średnimi współczynników
$$
 e^{\sqrt n z}(1-z/(\sqrt n v))^n .
$$
Różniczkujemy jądro $(s-t)^n/n!$ w całce od $t$, bez różniczkowania $f$. Formalny logarytm ostatniego szeregu ma współczynnik liniowy $\sqrt n(1-1/v)$ i współczynniki $-n^{1-l/2}v^{-l}/l$ dla $l\ge2$. Przez (201.2) i wielomianowy wzór na współczynniki po potęgowaniu średnie zbiegają jednostajnie do współczynników $e^{-z^2/2}$. Potrzebne są tylko skończone rzędy momentów. Nie wymieniamy logarytmu ze średnią.

Po trójkątnym usunięciu czynnika liniowego jak w CC otrzymujemy jednostajnie na $[0,t_0]$
$$
 \frac{T_{p,m}(t)}{g_m(t)^p d^{p(p-1)}}\longrightarrow\prod_{i=0}^{p-1} i!>0 .
$$
Wybieramy wspólny próg dla skończonej listy rozmiarów i dołączamy §1. To dowodzi (201.1). W szczególności przeszukiwanie w modelu dokładnych porównań z CLXXXI kończy się. Dla danych wymiernych bez takiej operacji zob. CCII.
