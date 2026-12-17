# Alfa CLVI · daleki pion dla wag bliskich końca

17 grudnia 2026 · B · [Dane](ALFA_XXXVI.md) · [Próg skoku](ALFA_XXXVIII.md) · [Poprzednie odcięcie](ALFA_CLII.md)

**Projekt lematu.** W obu klasach XCIX, $k_c\le k<1/2$, ustalmy $T=\log r$, $W=\log T$, $q_J=X_f(r)/2$, $s_J=1-r/q_J\sim1/(kTW)$. Dla stałego $a>2$ połóżmy
$$
 c(a)=\frac{2}{a}(\log a+1/a-1).
$$
Przy dowolnym ustalonym $0<\lambda<c(a)$ wolno przed deformacją odrzucić na osi wszystkie całe grupy z
$$
 Z_i=(1-u_i/T)_+^{1/k}\le\lambda s_J^2 .\tag{156.1}
$$
Nie ma warunku na $D_i$. Wariacja po normalizacji wynosi $O(\exp(-c q s_J))$ dla pewnego $c>0$. Zakres obejmuje $\theta\le\theta_c<1$, $p\le r+1$ w (36.1), $q=r+O(r/T)$, $q\ge q_J-O(1+r^{1-\delta}/T)$ dla dowolnego stałego $\delta>0$.

## 1. Przeniesienie momentów

Dla usuwanego ogona używamy osobnej prostej $\Re w=U=a/s_J$. W (36.1) całkujemy po niej **pełną transformatę ogona na dodatniej osi**, bez interpolacji. Dla każdego ustalonego rzędu transformata jest całkowita i ograniczona na zamkniętym pionowym pasie między obiema prostymi przez całkę z rzeczywistym $U$ i sumą modułów, skończoną przez XXXV. Przy zmianie drogi w każdym wpisie macierzy momentów na poziomych łącznikach zostaje najwyżej potęga $|w|^{2p-2-m}$ z wykładnikiem mniejszym od $-1$. Nie przekraczamy zera. Dopiero po tej zmianie normalizujemy jak w XX §4. Na nowym pionie (23.3) stosuje się z zapasem odległości od $K$, także w parach mieszanych.

## 2. Maksimum na nowej drodze

Przy $w=U(1+iv)$ z (36.3) jednostajnie w $v\in\mathbb R$ mamy
$$
 D_\theta(w)=2\varepsilon-2s\log U-s\log(1+v^2)
 -\frac{2s_J}{a(1+v^2)}+O(T^{-2}).
$$
Z (38.2) i (38.4) przy $p=r,q=q_J$ wynika
$$
 2e(q_J)=2s_J(\log(1/s_J)+1)+O(T^{-2}+T/r).
$$
Mamy $s\ge s_J-O(1/r+r^{-\delta}/T)$, stąd przy zastąpieniu $s$ przez $s_J$ w $-2s\log U$ strata jest $o(s_J)$. Dla $\theta=O(s_J^2)$ również $\varepsilon=e(q_J)+o(s_J)$ przez (36.1). Ponieważ $v^2/(1+v^2)\le\log(1+v^2)$, przy stałym $0<\eta<1-2/a$ otrzymujemy
$$
 D_\theta(w)+Ux\le -a c(a)s_J+a x/s_J
 -\eta s_J\log(1+v^2)+o(s_J).\tag{156.2}
$$
Część zależna od $v$ jest całkowalna po pomnożeniu wykładnika przez $q$ i eksponentowaniu. Koszt $U$ w elemencie długości jest wielomianowy w $T$.

## 3. Gdzie potrzebujemy tej osłony

Piszemy $Y=\exp(L(\theta+(1-\theta)x)^k)$, $x\ge0$. Przy $A_iY\le rT^4$ z (156.1) mamy
$$
 \theta+(1-\theta)x
 \le\left(\frac{T(\lambda s_J^2)^k+4W-\log a_1}{L}\right)^{1/k}
 \le(\lambda+o(1))s_J^2 .
$$
Istotne jest $T s_J^{2k}/W\to\infty$ przy ustalonym $k<1/2$. Obie zmienne $\theta,x$ są najwyżej równe lewej stronie, gdy jest ona mniejsza od 1. Teraz (156.2) daje wymagany zapas. Liczba wyrazów z $A_iY\le rT^4$, ich współczynniki i czynniki normalizacji kosztują $O(T)$ w logarytmie przez XXXV i ograniczoną szerokość grup.

Przy $A_iY>rT^4$, $Y\le r^2$ mamy $x=O(1)$ i koszt $qUx=O(rTW)$, który pochłania połowa zaniku. Pozostały zanik wystarcza do sumowania pierwotnych składników. Przy $Y>r^2$ używamy $x\le C(1+\log Y)^{1/k}$ i $qU(1+\log Y)^{1/k}=o(Y)$ jednostajnie na tym zakresie. Zamiana zmiennej na $\log Y$ kosztuje co najwyżej potęgę $1+\log Y$. W obu częściach wystarcza $D_\theta\le O(1/T)-s\log(1+v^2)$ z (36.3). To kończy oszacowanie.

**Stała tej konstrukcji.** Znak $c'(a)$ jest znakiem $2-\log a-2/a$, funkcji ściśle malejącej na $(2,\infty)$ i dodatniej w 2. Najlepszy pion w tej rodzinie odpowiada jedynemu zeru $a_0>2$. Oznaczamy $c_{\rm v}=c(a_0)$. Dla dalszego przykładu wystarcza $c(4)>3/10$. Nie twierdzimy, że $c_{\rm v}$ jest rzeczywistym progiem zmiany znaku.
