# Alfa CLVIII · granica dokładności pełnego profilu przy tanim ogonie

17 grudnia 2026 · B · [Twierdzenie z odcięciem](ALFA_CLVII.md) · [Test](check_alfa_clvi.py)

**Wniosek warunkowy.** Przy wejściach CLVII rozszerzenie (119.1) na wszystkie szeregi XCIX bez ograniczenia ogona jest fałszywe. W klasie CLVII można natomiast określić najgorszy błąd użycia pełnego profilu do pierwszego wyrazu. Piszemy $J=J(r)$ i
$$
 L_\lambda=1+\tfrac12\log(\lambda/2),\qquad \lambda_0=2\exp(-2).
$$
Mamy
$$
 -O(W/T)\le \max(M,J)-E_r
 \le \frac{\max(0,L_\lambda)+o(1)}{W^2}.\tag{158.1}
$$
Dla $\lambda<\lambda_0$ zachodzi (119.1). Dla $\lambda_0<\lambda<c_{\rm v}$ stała dodatnia w (158.1) jest osiągalna.

## 1. Porównanie dwóch odwrotności

Z (38.2), (38.4), $J=kTs_J/(1-s_J)$ i $L(q_J,0)=T+O(W)$ mamy
$$
 J^{-1}=\log(1/s_J)+1+o(1).
$$
Istotnie po podzieleniu równania maksimum przez $2s_J$ błąd jest $O(T^{-2}/s_J+T/(rs_J))=o(1)$, a zamiana $L$ na $T$ kosztuje $O(W^2/T)$. Dla $0<Z=(1-x)^{1/k}\le\lambda s_J^2$
$$
 v_x=\tfrac12\log((2-Z)/Z)\ge\log(1/s_J)+\tfrac12\log(2/\lambda)+o(1).
$$
Ponieważ $v_xR_k(x)\le1$ przy końcu przez CLII §3 i koszty są nieujemne, każdy taki kandydat jest najwyżej równy $J+(L_\lambda+o(1))/W^2$. Dla pozostałych usuniętych grup działa CLII §3 ze stałą ściśle mniejszą od 1 przy $1/W$. Łącząc z (157.1) dostajemy (158.1). Przy $L_\lambda<0$ maksimum z $J$ usuwa wszystkich tych kandydatów dokładnie.

## 2. Jeden ustalony szereg, nieskończenie wiele rzędów

Niech $u_1=4$, $u_{i+1}=u_i^2$ i jak w CXIX §3
$$
 f(t)=e^{-Y}+\sum_i e^{-\exp(u_i)Y},\qquad Y=\exp(t^k).
$$
Grupy są pojedyncze, $D_i=0$. Dla zadanej stałej $\lambda_0<\lambda<c_{\rm v}$ połóżmy
$$
 h_i=\lambda^k u_i^{1-2k}/(k\log u_i)^{2k},\qquad
 r_i=\lfloor\exp(u_i+h_i)\rfloor .
$$
Wówczas $h_i\to\infty$, $T=u_i+h_i+o(1)$ i $Z_i/s_J^2\to\lambda$. Do zastosowania CLVII wybieramy początkowo nieco większą stałą $\lambda'<c_{\rm v}$. Grupy wcześniejsze mają $M_d=O(T^{-1/2})$ lub zero. Późniejsze leżą poza profilem. Dla aktywnej grupy
$$
 v_{u_i/T} R_k(u_i/T)=1+O(Z_i^{1/2-k})=1+o(1/W)
$$
z (77.3), a nierówność dla $v_x$ z §1 staje się równością z błędem $o(1)$. Stąd
$$
 W^2(M(r_i)-E_{r_i})\longrightarrow L_\lambda>0,\qquad
 E_{r_i}=J(r_i)+O(T/r_i).\tag{158.2}
$$
Ostatni błąd wynika z (142.1) i $X_f(p_*)=X_f(r)+O(1)$. Jeżeli chcemy osiągnąć granicę przy dokładnym ograniczeniu $Z_i\le\lambda s_J^2$, zastępujemy $h_i$ przez $h_i(1-1/\sqrt{\log u_i})$. Z (105.1) względny błąd przy zastąpieniu $s_J$ przez $1/(k u_i\log u_i)$ wynosi $O(\log\log u_i/\log u_i)$, więc poprawka wystarcza i nie zmienia granicy.

W szczególności $\lambda=3/10$ daje dodatnią stałą $1+\tfrac12\log(3/20)$. Ponieważ $W^3/T\to0$, nie można tej różnicy włączyć do $O(W/T)$. To nie narusza (119.1) z jego pierwotnymi założeniami ani przybliżenia z błędem $o(1)$. Poza CLVII pozostaje otwarty zakres, w którym tani składnik nie mieści się na dalekim pionie i jego położenie zbliża się do końca.
