# Alfa CL · znak wyznacznika przy dwóch parach siodeł

17 grudnia 2026 · A · [Model](ALFA_XVIII.md) · [Test](check_alfa_cl.py)

W punktach $w_j=2i\cosh v_j$ i sprzężonych, $v_j>0$ różnych, niech $Z_j$ oznacza górną masę razy przekątną granicznego jądra (20.3). Dzieląc jądro przez pierwiastki obu przekątnych przenosimy te przekątne do mas przez $\det(I+XY)=\det(I+YX)$. Dostajemy
$$
 D(Z)=\det(I+H\operatorname{diag}(Z,\bar Z)),\qquad
 H=\begin{pmatrix}A&B\\B&A\end{pmatrix},\qquad
 A_{ij}=\frac{2\sqrt{a_i a_j}}{a_i+a_j},\quad
 B_{ij}=\frac{2\sqrt{a_i a_j}}{1+a_i a_j},\quad a_i=\tanh(v_i/2).
$$
Istotnie $g(w_j)=\tfrac12\log a_j$, $g(\bar w_j)=-g(w_j)$, $ig'(w_j)=1/(4\sinh^2 v_j)$. Czynniki $\mathcal D$ skracają się. Początkowy minus w bloku mieszanym usuwamy przez zmianę znaku dolnych wierszy i kolumn. Dla jednego punktu $B_{11}=\tanh v_1$ jak w (126.2).

Niech $D_t=\operatorname{diag}(e^{tv_j})$, $u_j\ge0$, $S=\operatorname{diag}(\sqrt{u_j})$, $U_t=D_t S(A+B) S D_t$. Mamy
$$
 A-B=D_{-1}(A+B)D_{-1},\qquad
 (A+B)_{ij}=\frac{c_i c_j}{x_i+x_j},\quad
 x_i=\tanh v_i,\quad c_i=\frac{2\sqrt{a_i}(1+a_i)}{1+a_i^2}.
$$
Stąd $H$ jest dodatnio określona przez rozdzielenie na sumę i różnicę oraz reprezentację $1/(x_i+x_j)$ jako całki iloczynu wykładniczych na półosi. Co więcej $U_t-U_{t-2}$ jest dodatnią półokreśloną macierzą rzędu najwyżej jeden, gdyż
$$
 1-e^{-2v_i-2v_j}=\frac{2(x_i+x_j)}{(1+x_i)(1+x_j)} .
$$
Krok w tej tożsamości wynosi **dwa**. Dla kroku jeden nie zakładamy nawet półokreśloności różnicy.

**Ustawienie wysokości.** Normalizujemy $\lambda_1(U_{-1/2})=1$, gdzie $\lambda_1$ jest największą wartością własną. Wtedy dla $|t|\le1/4$
$$
 D((-e^{2tv_j}u_j)_j)=\det(I-U_t)\det(I-U_{t-1})<0 .\tag{150.1}
$$
Rzeczywiście $\lambda_1(U_b)\ge e^{2(b-a)\min v_j}\lambda_1(U_a)$ dla $b>a$ przez iloraz Rayleigha z wektorem przeskalowanym przez $D_{a-b}$. Zatem $\lambda_1(U_t)>1>\lambda_1(U_{t-1})$. Przez ograniczenie do podprzestrzeni prostopadłej do obrazu poprawki rzędu jeden mamy $\lambda_2(U_t)\le\lambda_1(U_{t-2})<1$, jeżeli wymiar wynosi co najmniej dwa. Wszystkie zapasy są jednostajne przy ustalonych $v_j$. Dopuszczamy zerowe masy. Zbiór znormalizowanych $u$ jest zwarty przez osłonę każdej przekątnej. Małe błędy faz i mas zachowują znak, bo wyznacznik jest rzeczywisty przez sprzężenie i zamianę bloków.

**Drugi znak bez zmiany rozmiaru.** Dla jednej lub dwóch par i dowolnych ograniczonych $Z_j$ średnia po $Y\in[-A,A]$ z
$$
 D((Z_j e^{-2iY\sinh(v_j)/h})_j)
$$
jest co najmniej $1-O(1/A)$. W rozwinięciu przez minory główne częstotliwości są kombinacjami $\sinh v_j$ ze współczynnikami w $\{-1,0,1\}$ z dokładnością do wspólnego czynnika. Ponieważ dwie dodatnie liczby są różne, wyraz stały wymaga wyboru każdej pary w całości lub jej pominięcia. Wszystkie takie minory są dodatnie, czynniki mas są kwadratami modułów, pusty wybór daje 1. Pozostałe całki dają wskazany błąd jednostajnie w fazach. W szczególności po wybraniu $n$ z CXLIX uzyskamy również znak dodatni przy **tym samym** $n$.
