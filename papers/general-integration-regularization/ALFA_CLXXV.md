# Alfa CLXXV · jeden wzór dla wszystkich konfiguracji dodatnich wag jednostkowych

17 grudnia 2026 · B · [Dane i remis](ALFA_CLXXI.md) · [Rosnąca skala](ALFA_CLXXIV.md) · [Kontrola](check_alfa_clxxv.py)

**Projekt twierdzenia.** Przy $k_c\le k<1/2$ i dla
$$
 f(t)=e^{-Y}+\sum_j e^{-\exp(u_j)Y},\qquad Y=e^{t^k},\quad
 0<u_1<u_2<\cdots,\quad \log(1+\#\{j:u_j\le x\})=o(x)
$$
korzystamy z oznaczeń CLXXI. Przypomnijmy $E_r=k(\log r)(m_f(r)-2r)/(2r)$, $M$ z (77.5), $J$ z (119.1), $\lambda_r=c^2/b^2$, $c^2$ największe $Z$ usuniętej grupy i $b=1-r/q_J$. Kładziemy $H_r=\max(M,J)$ oraz
$$
 Q_r=\begin{cases}
 \max\{M_d,J+\Psi_+(\lambda_r)/W^2\},&0\le\lambda_r<1/2,\\
 H_r,&\lambda_r\ge1/2.
 \end{cases}
$$
Wówczas przy wejściach CXIX, CI i CLXIII–CLXXIV
$$
 \boxed{E_r=Q_r+o(H_r^2),\qquad E_r/H_r\longrightarrow1.}\tag{175.1}
$$
Na ciągach $M\to0$ równoważny wzór na $Q_r$ z błędem $o(H_r^2)$ to
$$
 \max\{M_d,\,(J^{-1}-\Psi_+(\lambda_r))^{-1}\}.\tag{175.2}
$$
Nie wymaga wyboru między rosnącą i ograniczoną skalą. W części $\lambda_r=O(1)$ błąd w (175.2) jest nawet $o(W^{-2})$.

**Dowód.** Dla $M\to0$ mamy $c\to0$. Najlepszy kandydat z usuniętych grup występuje w pierwszej z nich, gdy $c>0$, przez $d>\sigma_k$ i koszt zerowy. Z (77.3), $\arccos(1-c^2)=\sqrt2 c+O(c^3)$, dostajemy
$$
 v=\log(\sqrt2/c)+O(c^2),\qquad
 vR_k(1-c^{2k})=1+O(c^{1-2k}).
$$
Gdy $\lambda_r\to\infty$, prawa strona (175.2) jest $\max(M_d,1/U)+o(U^{-2})$, ponieważ $J^{-1}-\Psi_+(\lambda_r)=U+o(1)$ przez (172.1). Taka sama jest wartość $H_r$ przez powyższe rozwinięcie i $J^{-1}-U\to\infty$. Stosujemy (174.1).

Przy $\lambda_r\to\lambda<\infty$ rozwijamy odwrotność w (175.2) przez $J\sim1/W$ i stosujemy (171.2). Dla dodatniej granicy $v=J^{-1}-L_\lambda+o(1)$ z CLVIII, więc przy $\lambda\ge1/2$ wzór dla $H_r$ zgadza się z (171.2), także przy przechodzeniu przez $1/2$. Przy $\lambda=0$ działa osłona CLVIII §1 z dowolnym stałym $\lambda'<2e^{-2}$. W każdym przypadku $Q_r/H_r\to1$. To dowodzi obu twierdzeń po wyborze podciągów.

Jeśli $M\to m_0>0$, wystarcza XCIII i XCIX. Ewentualna zmiana przy $\lambda_r<1/2$ dotyczy tylko kandydatów dążących do zera przez CLVIII §1. Zwartość domyka argument dla wszystkich rzędów. W tym ostatnim zakresie $o(H_r^2)$ znaczy jedynie $o(1)$.

**Granica wyniku.** Wzór nie daje błędu $O(W/T)$ bez dodatkowych warunków. W przykładzie CLVIII sama zamiana $Q_r$ na $H_r$ może kosztować stałą razy $W^{-2}$. Nie otrzymujemy też dokładnego zaokrąglenia w remisie. Pozostają dowolne współczynniki, znaki i większe liczności poza (91.5). W szczególności nie wolno przenieść tego wyniku automatycznie na szereg theta. Całość wymaga niezależnego audytu osłon konturowych, w tym XX.2, XXIII i błędu jądra (101.2).
