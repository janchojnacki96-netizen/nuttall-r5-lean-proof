# Alfa CVI · kto wygrywa przy zgodności pierwszych poprawek

17 grudnia 2026 · [Punkty 2, 4 i 5](STATUS.md#kolejnosc) · [Dwa progi](ALFA_CV.md) · [Kontrola](check_alfa_cvi.py)

Ustalmy $k=k_c=1-2/\pi$, $Y=e^{t^k}$, $T=\log r$, $W=\log T$ i $h=\log W$. Rozważmy dodatnie szeregi
$$
 f(t)=e^{-Y}+\sum_{n\ge3}\exp(-D_n-e^nY),
 \qquad D_n=\exp\big(A n(\log n+B\log\log n+D)\big),
\tag{106.1}
$$
gdzie $A>0$, $B,D$ rzeczywiste. Tutaj $D$ jest stałą, $D_n$ kosztem. Mamy $\Gamma=\infty$ dla wszystkich tych funkcji. Obliczenie profilu poniżej jest niezależne od analizy wyznaczników. Wnioski o $E_r$ używają (105.1).

## 1. Pierwsze rozróżnienie

Niech $n_T$ będzie dużym rzeczywistym rozwiązaniem $A n(\log n+B\log\log n+D)=T$, $x_T=n_T/T$. Lewa strona jest od pewnego miejsca rosnąca i ma pochodną $\sim A\log n$. Zachodzi
$$
 x_T\sim 1/(AW),\qquad M(r)=R_k(x_T)+O(1/T).
\tag{106.2}
$$
Istotnie dla $n\ge n_T$ mamy $D_n\ge r$, więc $kT D_n/(2r)>P\ge vR_k$ i dodatni wynik jest wykluczony. Poniżej $n_T$ stosujemy rosnącą część $R_k$. Dla dolnej granicy bierzemy $n=\lfloor n_T\rfloor-j$ ze stałym całkowitym $j>4/A$. Wtedy $D_n/r\le T^{-3}$ dla dużych $T$, $v_{n/T}\asymp 1/W$, a przesunięcie argumentu $R_k$ wynosi $O(1/T)$. To daje (106.2) z błędem uwzględniającym całkowitość $n$.

Przy $P(1-k)=1$ i $y=1-(1-x)^{1/k}$ mamy
$$
 \arccos y-P(1-y)^{1-k}=\frac{k}{2}y^2+
 \frac{k(1+k)-1}{6}y^3+O(y^4).
$$
Czynnik $1/(\sqrt{1-y^2}\operatorname{arctanh}y)$ to $1/y+O(y)$. Po podstawieniu $y=x/k-(1-k)x^2/(2k^2)+O(x^3)$ dostajemy
$$
 R_k(x)=x/2+b_2x^2+O(x^3),\quad b_2=\frac{5k^2-k-2}{12k^2},
 \qquad
 \boxed{\lim_{r\to\infty}W E_r=\max(1,1/(2A)).}
\tag{106.3}
$$
W szczególności $A=1$ i $A=1/4$ dają odpowiednio stałe 1 i 2. Przy $A=1/2$ pierwsze wyrazy nie decydują o kolejności progów.

## 2. Rozstrzygnięcie przy $A=1/2$

Niech $a_T=2/x_T$, $c=D+\log2$, $c_J=1+\log k$. Równanie dla $a_T$ ma postać
$$
 a_T=L_n+B\log L_n+D,\qquad L_n=W+\log2-\log a_T .
$$
Z $a_T\sim W$ wynika najpierw $a_T=W+(B-1)h+c+O(h/W)$, a po ponownym podstawieniu
$$
 a_T=W+(B-1)h+c+\frac{(1-2B)h+B\log2-c}{W}
       +O(h^2/W^2).
$$
Ponieważ $R_k(2/a_T)=1/a_T+4b_2/a_T^2+O(a_T^{-3})$, otrzymujemy
$$
 \begin{aligned}
 1/M(r)&=W+(B-1)h+c-4b_2+(1-2B)h/W+O(1/W),\\
 1/J(r)&=W+h+c_J+h/W+O(1/W).
 \end{aligned}
\tag{106.4}
$$
W drugim wierszu korzystamy z (38.2) i (38.4), które dla $H=e/s$ w rozwiązaniu dają $H=\log(kL)+\log H+1+O(W/T)$, przy $e=1/(kL)$, $L=L(q_J,0)$. Zamiana $H$ na $1/J(r)$ kosztuje $O(W^2/T)$ przez $1/J(r)=H(L/T)(r/q_J)$. Podstawienie $H=W+h+c_J+O(h/W)$ po prawej daje podany wyraz $h/W$.

Wprowadźmy
$$
 D_* = 1+\log(k/2)+4b_2,\qquad
 -5.004875462<D_*<-5.004875461 .
$$
Z (106.4) wynika poniższa klasyfikacja dla dostatecznie dużego $r$. W tabeli mowa o większej poprawce w (105.1).

| Parametry przy $A=1/2$ | Większa poprawka | Wyraz rozstrzygający w $1/M-1/J$ |
|---|---|---|
| $B<2$ | wagi | $(B-2)h$ |
| $B>2$ | skok w zerze | $(B-2)h$ |
| $B=2,\ D<D_*$ | wagi | $D-D_*$ |
| $B=2,\ D>D_*$ | skok w zerze | $D-D_*$ |
| $B=2,\ D=D_*$ | wagi | $-4h/W$ |

W szczególności w ostatnim przypadku
$$
 \boxed{M(r)-J(r)\sim 4h/W^3,\qquad E_r-J(r)\sim 4h/W^3.}
\tag{106.5}
$$
Błąd $O(W/T)$ w (105.1) jest $o(h/W^3)$. Przy każdym z przypadków przewagi skoku różnica progów przekracza też $\Delta$ z CV §4 po przejściu do dokładnych działań przez (105.3). Zachowujemy wówczas (38.7). Bliskość stałych granicznych nie oznacza bliskości do jednego całkowania.

**Kontrola.** [Skrypt](check_alfa_cvi.py) sprawdza dokładnie współczynniki Taylora, zwrot różnicy przy $B=2$, oraz wymierne przedziały $b_2$ i $D_*$ z wykorzystaniem [arytmetyki LXXXII](verify_alfa_lxxxii.py). Dodatkowo rozwiązuje dwa uproszczone równania ciągłe dla $W=64,128,512,4096,10^6$. Sprawdza w ten sposób kierunek zbieżności w przykładzie. Nie oblicza rzeczywistego $m_f(r)$ dla tych rzędów.
