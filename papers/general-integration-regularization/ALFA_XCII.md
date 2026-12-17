# Alfa XCII · wybór czasu przy niemal całkowitym kasowaniu

17 grudnia 2026 · [Punkty 2 i 5](STATUS.md#kolejnosc) · [Lemat](ALFA_XCI.md) · [Znak](ALFA_XCIII.md)

**Cel.** Usunąć konieczność rozstrzygnięcia konkurencji pojedynczych wag odległych np. o $q^{-1}$ w logarytmie. Łączymy je dopiero po porównaniu rzeczywistych działań. Wszystkie użyte tu progi i siodła są funkcjami skalarnymi z LXXXIX. Oszacowania macierzowe wejdą w XCIII.

## 1. Dwie wielkości grup

Piszmy $T=\log q$, $x_i=u_i/T$ oraz $b'_i=kT D_i/(2q x_i)$. Na stałym prostokącie (89.3) mamy $q^{o(1)}$ grup. Są dwóch rodzajów.

- Grupy uzyskane przez cięcie przy odstępie $1/r$ z XCI, $r\sim q$. Łączna liczba ich wag jest $q^{o(1)}$. Odległość logarytmów z różnych takich grup wynosi co najmniej $1/r$.
- Ewentualne pozostałe grupy z LXXVIII spełniają (78.6) ze wspólnymi $a<1/2,\omega>0$. Ich środki są oddalone od wszystkich innych środków przynajmniej o $q^{-o(1)}$ w zmiennej $u$.

Stosujemy (89.6) z $e=1/20$, wybierając $\theta_0$ w środkowej połowie $[q^{-\delta},2q^{-\delta}]$ dla dostatecznie małego $\delta>0$. W szczególności $\delta<\min(1/40,e/(2m))$. W razie obecności drugiego rodzaju możemy jednocześnie wymagać (80.6) z drugą granicą $J\omega\log q/2$, jak w LXXXVI §2. Rzeczywiście (80.5) jest jednostajne również przy $x\downarrow0$ przez $t_*=\log(2l Z^d)+iP+O(1/L)$ w karcie (89.1). Wszystkie błędy są $C^1$, a pochodna $\log|q\varepsilon e^{t_*}|$ wzdłuż własnego progu ma granicę $l^2/h>0$. Zmniejszamy $\delta$ jak w LXXXVI. Jeśli zwycięża drugi rodzaj, luka w rzeczywistym wykładniku to co najmniej $q^{1-e-o(1)}$ z (89.3), co wystarcza do zastosowania (80.6)–(80.7).

Załóżmy, że wygrywa grupa pierwszego rodzaju, oznaczona $i=0$ (numer lokalny). Zachowujemy jej własny próg $C_0(\theta)$ z (89.3) przy rzeczywistym $p$. Niech $\mathcal I$ składa się z grup pierwszego rodzaju z $|u_i-u_0|\le q^{-7/8}$. Dla każdego $\theta$ w przedziale
$$
 I=[\theta_0-q^{-1/5},\theta_0+q^{-1/5}]
$$
zwycięzca pozostaje ten sam. Istotnie w dowodzie (89.6) usuwamy zbiór, gdzie luka jest mniejsza niż $q^{-e}$ razy **pełna odległość parametrów** $(x_i,b'_i)$, jak w (80.4). Pochodna tak unormowanej różnicy jest ograniczona. Przy $C=C_0(\theta)$ zatem
$$
 H_0=0,\qquad H_i=q\Re F_{*,i}-D_i\le0,\qquad
 H_i\le -q^{1/16}\quad(i\notin\mathcal I)
\tag{92.1}
$$
dla pierwszego rodzaju, bo $x_i\gtrsim 1/T$ i $1-7/8-e>1/16$. Drugi rodzaj zachowuje wcześniejszy silniejszy zapas. Przy rozpatrywaniu indeksów poza prostokątem zakładamy zapas z LXXXIX §2 lub zewnętrzne osłony z XC.

## 2. Połączenie na jednej drodze

We wspólnej podstawie $A_0$ połóżmy $a_i=e^{u_i-u_0}$,
$$
 B(z)=\sum_{i\in\mathcal I} e^{-(a_i-1)z} B_i(a_i z),
 \qquad z_*(\theta)=q\varepsilon e^{t_{*,0}(\theta)}.
$$
Niektóre nowe wykładniki są ujemne, ich moduł jest $O(q^{-7/8})$. Pełne wykładniki z jedynką nadal są dodatnie. Stacjonarność w obu zmiennych daje dokładnie
$$
 \partial_u F_*=-\varepsilon e^{t_*},\qquad
 q\Re(F_{*,i}-F_{*,0})=-\Re((a_i-1)z_*)+O(q^{-3/4}).
\tag{92.2}
$$
W pierwszym wzorze utrzymujemy $p,q,\theta$, czyli zmienna $u$ wchodzi explicite tylko w $-\varepsilon e^{z_u+u}$. Drugie pochodne są ograniczone także w (89.1). Z (91.4), (92.1)–(92.2) dostajemy dla $|z|\le Kq$
$$
 e^{D_0}|B(z)|\le \exp\big(q^{o(1)}+Cq^{-7/8}|z-z_*(\theta)|\big).
\tag{92.3}
$$
Poza tym dyskiem na dodatnim końcu rzeczywistej części zmiennej lokalnej stosujemy oryginalną sumę, jak w XC.

Co ważne, mamy również
$$
 e^{D_0} J(B,z_*(\theta))\ge \exp(-q^{o(1)}).
\tag{92.4}
$$
Wykładniki należące do grupy 0 są oddalone od innych o co najmniej $c/r$. Stosujemy (91.2), aby odzyskać dane $B_0$ z pochodnych $B$. Następnie (91.1) prowadzi od $z_*$ do 0 dla samej grupy 0, której szerokość jest $q^{-1+o(1)}$. Tam $J(B_0,0)\ge E(B_0)\ge e^{-D_0}$. Nie stosujemy odwrotnego przesunięcia do całej grupy o szerokości $q^{-7/8}$.

## 3. Od pochodnych do wartości na rzeczywistym przedziale

Niech $F(\theta)=e^{D_0}B(z_*(\theta))$. W stałym zespolonym otoczeniu $\theta_0$ przedłużamy rzeczywiście analityczne równania (89.3) przez zespolenie ich szeregów, bez brania części rzeczywistej po zespoleniu. Jednostajny promień wynika z analitycznych kart (89.1), LII oraz pochodnej po $C$ oddzielonej od zera po podzieleniu przez $x$. Z (80.5) i (89.1) funkcja $z_*/(q/T)$ ma ograniczoną normę oraz pochodną o module oddzielonym od zera. Ma lokalną odwrotność z jednostajnym promieniem przez ograniczenie drugiej pochodnej. Stąd z (92.4) dla pewnego $j<N=q^{o(1)}$
$$
 |[\omega^j]F(\theta_0+\omega)|\ge\exp(-q^{o(1)}).
$$
Rzeczywiście współczynniki złożenia z odwrotnością do rzędu $N-1$ kosztują co najwyżej $\exp(O(N\log q+N\log(N+1)))$ przez oszacowanie Cauchy'ego na małym dysku, regułę potęgową dla szeregów i silnie.

Na dysku $|\theta-\theta_0|\le q^{-1/6}$ mamy $|F|\le\exp(q^{o(1)})$ przez (92.3) w punkcie $\theta_0$, gdyż $q^{1/8-1/6}=o(1)$. W zmiennej $s=q^{1/5}(\theta-\theta_0)$ obcinamy rozwinięcie w 0 do stopnia $J=\lfloor q^{1/100}\rfloor$. Na $|s|\le2$ reszta jest $O(e^{-cJ\log q})$ przez stosunek promieni. Oznaczmy wielomian przez $P_J$. Co najmniej jeden jego współczynnik rzędu $j<N$ ma moduł $\ge e^{-q^{o(1)}}$ także po przeskalowaniu. Przez nierówność Markowa dla wielomianu na $[-1,1]$
$$
 \|P_J^{(j)}\|_\infty\le J^{2j}\|P_J\|_\infty.
$$
Dla współczynników zespolonych w każdym punkcie obracamy wartość pochodnej do osi rzeczywistej i bierzemy część rzeczywistą wielomianu. Zatem $\|P_J\|_\infty\ge e^{-q^{o(1)}}$. Wybieramy $s_*$ maksymalizujące moduł na rzeczywistym odcinku i $\theta_*=\theta_0+q^{-1/5}s_*$. Przez to samo oszacowanie dla wszystkich pochodnych
$$
 |F(\theta_*)|\ge e^{-q^{o(1)}},\qquad
 \left|\frac{B(z)}{B(z_*(\theta_*))}-1\right|\le O(q^{-1/11})
 \quad\text{przy}\quad
 \frac{|z-z_*(\theta_*)|}{q/T}\le q^{-1/3}.
\tag{92.5}
$$
Istotnie ruch w $s$ ma moduł $O(q^{1/5-1/3})$ przez lokalną odwrotność. Względna różnica wielomianu ma osłonę $\exp(O(J^2 q^{1/5-1/3}))-1$, a obie reszty są pomijalne. Ten krok działa także przy maksimum na końcu odcinka. Na mniejszym dysku mamy przez Cauchy'ego pochodną logarytmiczną w skali względnej $O(q^{1/3})$.

**Zakres.** W dowodzie nie ma osłony dolnej dla pojedynczej sumy wykładniczej w z góry zadanym czasie. Dobór czasu jest istotny. Koszt $N^2$ z (91.2) i liczba punktów w (89.6) są tutaj kontrolowane przez $q^{o(1)}$.
