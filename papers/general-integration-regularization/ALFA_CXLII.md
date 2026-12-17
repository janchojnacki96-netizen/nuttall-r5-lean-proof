# Alfa CXLII · jeden dokładny wyznacznik w pasie niepewności

17 grudnia 2026 · C · [Tożsamość](ALFA_CXLI.md) · [Dane](ALFA_XXXVIII.md)

**Projekt zależny od (38.5)–(38.7).** W klasie XXXVIII.1 (szeregi przy $k\ge1/2$ albo sumy skończone przy $k>1-2/\pi$, z (35.2) i pozostałymi hipotezami) połóżmy $p=p_*(r)$, $X=X_f(p)$, $\delta=r^{-1/20}$,
$$
 n=\lfloor X-\delta\rfloor+1,\qquad N=\lceil X+\delta\rceil .
$$
Dla dostatecznie dużego $r$ mamy $N=n$ lub $n+1$. W pierwszym przypadku minimum to $n$. W drugim
$$
 \boxed{m_f(r)=n+\mathbf1_{\{T_{p,n}(0)<0\}}.}\tag{142.1}
$$
W szczególności dokładne zero wybiera niższy poziom.

**Dowód.** Granice całkowite pochodzą z (38.7). W przypadku dwóch możliwości $|n-X|\le\delta$. Parametr $s$ z (36.1) ma w rozmiarach $p+O(1)$ i poziomach $n,n+1$ tę samą asymptotykę co w (38.5), bo $1/q=o(s)$. Wartości $\mathcal H(p,n/2)=o(1)$, $\mathcal H(p,(n+1)/2)\le-c\log\log r$ wynikają z (38.5), gdyż pochodna po $m$ to $-(1+o(1))\log\log r$. Przy przejściu do $p+1$ dodajemy $O(\log\log r)$, a przy zmniejszeniu rozmiaru o jeden odejmujemy co najmniej $c\log\log r$.

1. Na poziomie $n$ wszystkie rozmiary poniżej $p$ mają ścisły znak dodatni przez monotoniczność $\mathcal H$ w pasie (36.1), (38.6), zakres małych rozmiarów (34.2) i argument dla $\theta\ge1/2$ z XXXVIII §4. Ewentualny rozmiar $p+1\le r$ ma dodatni znak poprawki i $Z$ najwyżej wielomianowe w $\log q$. Zatem też jest ściśle dodatni.
2. Na poziomie $n+1$ mamy $T_{p,n+1}>0$ również w zerze, bo $Z=o(1)$. Dla $p+1$ mamy $(-1)^{p+1}\sigma=+1$ i $Z\le(\log q)^C$, więc $T_{p+1,n+1}>0$ przez (38.6) i ten sam argument na ogonie. Gdy $p=r$, stosujemy tamte osłony bezpośrednio do rozmiaru $r+1$. Nie wnioskujemy o tym znaku z samej górnej granicy minimum dla $r$.
3. Wszystkie potrzebne pochodne są ciągłe w zerze, gdyż $n-2p\to\infty$. Z (141.2) wynika ścisły wzrost ilorazu. Jeśli $T_{p,n}(0)\ge0$, wszystkie rozmiary do $r$ są ściśle dodatnie we wnętrzu. Jeśli jest ujemny, ciągłość daje ujemny znak także we wnętrzu. Stosujemy (67.1).

**Dane liczbowe do decyzji.** Dla $n>2p$ i $a_j=\int_0^\infty t^{j-1}f(t)\,dt/(j-1)!$ mamy dokładnie
$$
 T_{p,n}(0)=\epsilon_p\det[a_{n-i-j}]_{0\le i,j<p}.
$$
Znaki $(-1)^i,(-1)^j$ z różniczkowania znoszą się. Wystarczy $2p-1$ różnych momentów. Ten sam rachunek daje (142.1) w innych klasach, jeśli osobno potwierdzi się przedział i trzy znaki z dowodu. Nie utożsamiamy (38.7) z pasem dwóch konkurencyjnych progów CXIV. Nie znamy efektywnego początku ani uniwersalnej procedury rozpoznawania dokładnego zera z przybliżeń.
