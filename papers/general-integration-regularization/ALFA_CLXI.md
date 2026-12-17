# Alfa CLXI · w rodzinie XLVII ostatni rozmiar wymaga wnętrza

17 grudnia 2026 · C · [Ruch fazy](ALFA_CLX.md) · [Test zejścia](ALFA_CLIII.md) · [Kontrola](check_alfa_clxi.py)

**Projekt twierdzenia zależny od XLVII i L.** Dla jednej ustalonej sumy dwóch wag i każdego dostatecznie dużego $r$ istnieje przedział wykładników $k$ długości $\gtrsim\log r/r$ w pasie (50.1) oraz liczba całkowita $m$ wspólna dla tego przedziału, takie że
$$
 \begin{aligned}
 &m_{f_k}(r)=m+1,\qquad T_{p,m}(0)>0\quad(1\le p\le r),\\
 &T_{p,m}(t)>0\quad(1\le p<r,\ t>0),\qquad
 T_{r,m}(t_*)<0\quad\text{dla pewnego }t_*>0 .
 \end{aligned}\tag{161.1}
$$
Zatem w redukcji CLIII przy znanym $SR_r(g_{m+1})$ nie można usunąć ostatniego badania wnętrza nawet w tej rodzinie. Zmieniamy $k$ wraz z $r$. Nie jest to teza o jednym stałym wykładniku.

## 1. Dobór rodziny i przedziału

Niech $B=2\pi P k_c\cdot5/11$, $F(v)=\exp(-e^v)+\exp(-e^B e^v)$, $f_k(t)=F(t^k)$. Funkcja jest dodatnia i $F'(0)<0$. Używamy CLX na $[X_\times,X_\times+17]$. Weźmy 11 kolejnych liczb całkowitych od $\lceil X_\times\rceil+4$ do $\lceil X_\times\rceil+14$. Na jednej z nich, oznaczonej $m$, faza $\Theta_0-\pi$ modulo $2\pi$ należy do $[B/4,3B/4]$. Rzeczywiście długość tego łuku $B/2$ przekracza $2\pi/11$, więc pozostaje stały zapas na błąd siatki.

Przy $|X-m|\le1/100$ z (160.1) mamy dla odpowiedniego $\Omega\in\pi+2\pi\mathbb Z$
$$
 B/5\le\Theta_0-\Omega\le4B/5,\quad
 1/10\le\tau_0\le2/5,\quad
 3<m-X_b(r,k)<16 .
$$
Użyliśmy $1/(100Pk_c)<1/20$. Ostatnia różnica jest ograniczona, więc (50.1) zachodzi ze stałą niezależną od $r$. Przeciwobraz przedziału w $X$ ma wymaganą długość przez (160.1).

## 2. Poziom całkowity, brzeg i punkt ujemny

W (50.2) składnik $X_b(p_*,k)$ nie wygrywa przez (47.3) i odległość od progu. Mamy
$$
 m+0.19\le X+1-2\tau_0\le m+0.81 .
$$
Odległość fazy od nieparzystych wielokrotności $\pi$ jest oddzielona od zera. Błąd w (50.2) dąży do zera, więc minimum to $m+1$.

Na poziomie $m$ przy $p=r-l$ z ograniczonym $l$ mamy $Z_l=o(1)$ przez (47.3) i $m-X_b>3$. W zerze $|z|=1+O(e)$ i $\arg z=\Theta_0+O(e)$ przez (50.5). W (47.5) pierwszy wyraz jest dodatni z zapasem przez odległość fazy, drugi jest $o(1)$, a odniesienie ma dodatni znak. Dla $l>L_0$ działa ścisła osłona z L §3 i poza pasem (34.2). Dla $1\le l\le L_0$ na całej półosi można użyć L §§3–4. W warstwie przy zerze działa ten sam zapas fazy i $Z_l=o(1)$. Poza warstwą w każdym możliwym ujemnym teście pierwszy kwadrat $(m-X+2l+2y)^2$ jest co najmniej $1.99^2$, sprzecznie z lokalną formułą. To daje wszystkie ścisłe znaki niższych rozmiarów.

W rozmiarze $r$ z $\partial_y\Theta_J=-2B+O(e)$ i (50.5) wybieramy dokładne trafienie $\Theta_J=\Omega$ przy $y=\tau_0+O(e)>0$. Tu $y=qe\theta$, a więc $t_*=\theta T_0(\theta)>0$. To drugi zakres L §4, gdzie iloraz po podzieleniu przez $(Be)^2$ wynosi
$$
 (m-X+2y)^2-1+O(e)\le0.81^2-1+o(1)<0 .
$$
Ujemny test ma stały zapas w tej skali. To kończy dowód.

**Wniosek praktyczny.** Przy założeniach CXIV i schodzeniu od znanego górnego poziomu wystarczy badanie wnętrza dla jednego rozmiaru z CLIII. W najgorszym przypadku samo sprawdzenie znaków brzegowych wszystkich rozmiarów daje błędną decyzję. (161.1) nie wyklucza innego testu korzystającego np. z dodatkowych danych o fazie. Nie podaje efektywnego rzędu początkowego.
