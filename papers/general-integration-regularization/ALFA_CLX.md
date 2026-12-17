# Alfa CLX · ruch fazy wzdłuż przecięcia progów

17 grudnia 2026 · C · [Przecięcie](ALFA_XLVII.md) · [Działanie](ALFA_XXV.md) · [Wniosek](ALFA_CLXI.md)

Przy założeniach skalarnych XLVII niech $P=\pi/2$, $B=\log(a_J/a_1)>0$, $k_c=1-1/P$, $k_\times$ jak w (47.7). Przy ustalonym $r$ piszemy $X=X_J(r,k)$, $q=X/2$, $e=1/(k L(q,0))$, $\Theta_0=\Theta_J(r,q,0)$ z ciągłą gałęzią. W każdym oknie $|k-k_\times|\le C\log r/r$ ze stałym $C$ zachodzi jednostajnie
$$
 \frac{dX}{dk}=-(2P+o(1))r e,\quad
 \frac{dX_b}{dX}=o(1),\qquad
 \frac{d\Theta_0}{dX}=-\frac{B}{P k_c}+o(1).\tag{160.1}
$$
Są to pochodne wzdłuż ruchomego progu. Pochodna po $m$ przy stałym $k$ z (50.5) jest inna.

**Dowód.** Dla $q$ ustalonego z XLVII §5 mamy $\delta_J=e(c_*+O(e))$ z osłonami pierwszych pochodnych po $k$ i $q\partial_q$ wewnątrz nawiasu, $c_*=P(k-k_c)=o(1)$. Z $a_1e^L=q/(kL)$ wynika $\partial_k e=-e L/(k(1+L))$ oraz $q\partial_q e=-e/(1+L)$. Różniczkowanie $r=q(1+\delta_J)$ daje
$$
 q'=-q\,\frac{\partial_k\delta_J}{1+\delta_J+q\partial_q\delta_J}
 =-(P+o(1))r e .
$$
Druga teza wynika z $\partial_k X_b=O(r e/\log\log r)$ z XLVII §5. Na gałęzi (25.5) mamy
$$
 \Theta_0=-2B q e+O(q e^2)+\arg\mathcal Z_J .
$$
Reszta po podzieleniu przez $qe^2$ ma ograniczoną pochodną wzdłuż gałęzi przez analityczność w $e,k,\delta_J/e$. Pochodna argumentu jest $O(1)$ przez niezerową jednostkę amplitudy po wyłączeniu rzeczywistych potęg jak w XLI §4. Zatem $d\Theta_0/dk=(2B/k_c+o(1))r e$, co daje ostatni wzór.

**Próbkowanie.** Niech $X_\times=X_J(r,k_\times)$. Dla każdego ustalonego $D>0$ można użyć $X$ jako współrzędnej na $[X_\times,X_\times+D]$ dla wszystkich dużych $r$. Wystarczy wybrać $C$ dostatecznie duże w (160.1). W tym przedziale $X_b=X_\times+o(1)$ i
$$
 \Theta_0(X)=\Theta_0(X_\times)
 -\frac{B}{Pk_c}(X-X_\times)+o(1)
$$
jednostajnie. Jeżeli $B/(2\pi P k_c)=p_0/n_0$ w postaci nieskracalnej, na $n_0$ kolejnych całkowitych wartościach $X$ otrzymujemy po obrocie pełną siatkę $n_0$ punktów okręgu z błędami $o(1)$. Nie ma założenia o rozkładzie faz przy zmianie $r$.
