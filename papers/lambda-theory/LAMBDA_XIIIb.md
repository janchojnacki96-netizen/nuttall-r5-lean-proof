# Lambda XIII b. Co naprawdę wynika ze znaków Deficytu I

26 grudnia 2026 · lemat do niezależnego audytu · [test Tody](LAMBDA_XIII.md) · [rachunki](check_lambda_XIII.py)

**Pytanie.** Czy ścisłe znaki wrońskianów z [Deficytu I, twierdzenie 1](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8a5e821aca448afb6df0efe987ed2c0c1dc8505/papers/deficit-asymptotics/Dowod_deficytu.tex), parzystość, analityczność, kongruencje trójkątne i tożsamości Tody same wymuszają dodatniość całego DNR?

**Odpowiedź jest przecząca.** Poniżej podajemy jądro, dla którego potrafimy wykazać nawet większy zakres ścisłych znaków na całej półosi, a mimo to $D(1,20)<0$. Twierdzenie dotyczy zakresu logicznego tych przesłanek. Jądro Riemanna ma dodatkowe własności, zwłaszcza arytmetyczną tożsamość z [XIII §4](LAMBDA_XIII.md). Model jej nie spełnia. W [XI c](LAMBDA_XIc.md) wymagano bliskości do theta i zachowania długiego początkowego odcinka zer. Tutaj wykazujemy znaki wszystkich wymaganych wrońskianów dla jednego ustalonego jądra.

## 1. Jądro i ujemna komórka

Niech $g(t)=\exp(-t^2/2)$, $D_t=d/dt$, $Ih(t)=\int_t^\infty h(u)\,du$. Bierzemy

$$
 f=g+cD_t^2g+dD_t^4g,\qquad c=\frac{504}{4225},\quad d=\frac{16}{4225}.
$$

Jądro jest parzyste, całkowite i dodatnie na osi, gdyż
$f/g=1+c(t^2-1)+d((t^2-3)^2-6)\ge 1-c-6d>0$.
Dla $m$ dostatecznie dużego udowodnimy jednocześnie dla $t\ge0$ i $1\le p\le 2m/3$, że

$$
 (-1)^{p(p-1)/2}\det[(I^mf)^{(i+j)}(t)]_{0\le i,j<p}>0.
 \tag{1}
$$

Przy $m=2q$ granica $4q/3$ obejmuje $q+\kappa q/\log q$ dla każdego ustalonego $0<\kappa<1$ i dużych $q$.

Definiujemy $\beta_j$ i $D(n,r)$ jak w [VI §1](LAMBDA_VI.md), z $f$ w miejscu $\Theta$. Całkowanie przez części daje

$$
 F(z)=\sum_{j\ge0}\frac{\beta_j}{\beta_0}z^j
 =e^{z/2}(1+cz+dz^2),\qquad
 \sum_{r\ge0}h_r z^r=\frac1{F(-z)},\qquad h_r=D(1,r)/\beta_0^r.
$$

Ostatnia równość wynika również przez rozwinięcie wyznacznika Hessenberga. Dla $h_{-1}=0,\ h_0=1$ mamy
$h_r=2^{-r}/r!+c h_{r-1}-d h_{r-2}$ dla $r\ge1$.
Dwadzieścia kroków na ułamkach daje $h_1,\dots,h_{19}>0$ oraz
$-6\cdot10^{-22}<h_{20}<-5\cdot10^{-22}$.
Skrypt sprawdza to także bezpośrednio przez wyznacznik.

Zera wielomianu w $F$ to $(1/2\pm4i)^2$. Zatem $1/F(-z)$ ma dwa sprzężone bieguny tego samego modułu. Dla tego jądra nadal zachodzi dokładne równanie
$D(n,r)^2-D(n,r-1)D(n,r+1)=D(n-1,r)D(n+1,r)$
dla $n,r\ge1$ przy $D(n,0)=1$. Wynika ono z tożsamości Desnanota i Jacobiego.

## 2. Baza z naprzemiennymi znakami dla gaussjanu

Ustalmy $t\ge0$. Na wielomianach zmiennej $x$ definiujemy funkcjonał

$$
 L_l(x^j)=(-D_t)^j I^lg(t),\qquad l\ge1,\quad j\ge0 .
$$

Wprowadzenie znaków odpowiada kongruencji diagonalnej. Wyznacznik rzędu $s$ macierzy momentów oznaczamy przez $\tau_s(l)$, a $\tau_0=1$. Dla $s\le l$ zachodzi

$$
 \tau_s(l)=(-1)^{s(s-1)/2}
 \left(\prod_{i=0}^{s-1}\frac1{(l-1-i)!}\right)
 Z_s(w_{l-s}),\quad
 w_\eta(u)=u^\eta e^{-(t+u)^2/2}\quad(u>0),
 \tag{2}
$$

gdzie $Z_s(w)=\det[\int_0^\infty u^{i+j}w(u)\,du]_{0\le i,j<s}>0$ i $Z_0=1$.
Istotnie, po $i$ różniczkowaniach całki ogonowej pozostaje pod całką czynnik $u^{l-1-i}/(l-1-i)!$. Kolejne $j$ różniczkowań wprowadzają moniczny wielomian Hermite’a stopnia $j$ w $t+u$. Odwracamy wiersze i trójkątnie zamieniamy wielomiany na potęgi $u$.

Niech $\pi_i$ będą monicznymi wielomianami ortogonalnymi dla formy $L_l(PQ)$, a $h_i^*=L_l(\pi_i^2)=\tau_{i+1}/\tau_i$.
Są dobrze określone w używanym zakresie na mocy (2). Oznaczamy

$$
 d_i=\frac{L_l(x\pi_i^2)}{h_i^*},\qquad
 e_i=-h_i^*/h_{i-1}^*>0\quad(i\ge1),\qquad e_0=0 .
$$

Z ortogonalności
$x\pi_i=\pi_{i+1}+d_i\pi_i-e_i\pi_{i-1}$
z pominięciem ostatniego składnika dla $i=0$.
Ponieważ $-D_t L_l(x^j)=L_l(x^{j+1})$, pochodna współczynników $\pi_i$ znika w iloczynie z $\pi_i$ przez ortogonalność. Stąd $d_i=-D_t\log|h_i^*|$. Jest to ta sama deformacja momentów, z której wynika równanie Tody dla kolejnych wyznaczników.

## 3. Jednostajna kontrola przekątnej

Piszemy $\eta=l-1-i$. Niech $P_i$ będzie monicznym wielomianem ortogonalnym dla **dodatniej** wagi $w=w_\eta$, a $N_i(w)=\int P_i^2 w$. Wtedy

$$
 d_i=t+a_i,\qquad
 a_i=-\frac{P_{i+1}(0)}{P_i(0)}=\frac{N_i(uw)}{N_i(w)}>0 .
 \tag{3}
$$

W liczniku ostatniego ilorazu norma dotyczy wielomianu monicznego dla zmienionej wagi. Uzasadnienie jest następujące. Rozwinięcie wyznacznika wzoru na moniczny wielomian ortogonalny przy $0$ daje $(-1)^iP_i(0)=Z_i(uw)/Z_i(w)$. Stąd druga równość w (3) przez iloraz kolejnych norm. W szczególności $P_i(0)\ne0$.
Z (2) moduł $h_i^*$ jest stałą niezależną od $t$ razy $N_i(w)/|P_i(0)|$.
Jeżeli $B_i=\int u P_i^2 w/N_i(w)$, to $-D_t\log N_i(w)=t+B_i$.
Różniczkując ortogonalność względem $t$ otrzymujemy
$D_tP_i=(N_i/N_{i-1})P_{i-1}$ dla $i\ge1$, bo $D_tw=-(t+u)w$. Rekurencja trójczłonowa przy zerze daje zatem
$D_t\log |P_i(0)|=a_i-B_i$. Dla $i=0$ obie strony tej ostatniej równości są zerem. To dowodzi (3).

Niech $\mathbb E$ oznacza średnią względem $P_i^2 w/N_i(w)$. Minimalność normy monicznego wielomianu oraz Cauchy–Schwarz dają

$$
 \frac1{\mathbb E(1/u)}\le a_i\le\mathbb E u .
$$

Dla dolnej granicy stosujemy nierówność do $\int P_i Q_i w=N_i(w)$, gdzie $Q_i$ jest moniczny dla $uw$, przenosząc $\sqrt u$ na $Q_i$. Dla $\eta>0$ całki pochodnych $P_i^2 w$ oraz $uP_i^2 w$ dają

$$
 \eta\mathbb E(1/u)=t+\mathbb E u,\qquad
 t\mathbb E u+\mathbb E(u^2)=\eta+1+2i=l+i .
$$

Wkład $uP_i'$ ma współczynnik wiodący $i$, a pozostałe wyrazy z pochodnymi znikają przez ortogonalność. Jeżeli $\eta\ge l/4$, to dla $t\le\sqrt l$ mamy $a_i\ge\sqrt l/(4(1+\sqrt2))$. Przy większym $t$ wystarcza $d_i\ge t$. Łącznie dla $U=t+\sqrt l$ otrzymujemy

$$
 U/20\le d_i\le 2U,\qquad t a_i\le 2l,\qquad a_i^2\le2l .
 \tag{4}
$$

Dla funkcjonału $L_l$ mamy jeszcze

$$
 L_l(x^2P)=tL_l(xP)+(l-1)L_l(P)-L_l(xP').
$$

Dla $P=1$ wynika to z całkowania przez części gaussjanu, a dla $P=x^j$ przez $j$ różniczkowań z operatorem $-D_t$. Wstawiając $\pi_i^2$ i używając rekurencji z §2 dostajemy
$e_i+e_{i+1}=d_i^2-td_i-l+1+2i\le6l$ w rozważanym zakresie. Dla dużego $l$ mamy tam $i+2\le l$, więc obie normy są dostępne.

## 4. Kongruencja trójkątna i cztery przesunięcia

Pracujemy na stopniach $0,\ldots,p-1$. W bazie $\pi_i/\sqrt{|h_i^*|}$ macierzą $L_l$ jest $J=\operatorname{diag}((-1)^i)$.
Macierzą $L_{l-1}(PQ)=L_l(xPQ)$ jest macierz trójdiagonalna z przekątną $(-1)^i d_i$ i wpisem $(-1)^i\sqrt{e_i}$ na pozycji $(i,i-1)$. Ma ona rozkład $CJC^{\mathsf T}$ z dolną macierzą dwudiagonalną

$$
 s_0=d_0,\qquad s_i=d_i+e_i/s_{i-1},\qquad
 C_{ii}=\sqrt{s_i},\quad C_{i,i-1}=-\sqrt{e_i/s_{i-1}} .
$$

Mnożenie bezpośrednio sprawdza obie przekątne. Z (4) mamy $U/20\le s_i\le122U$. Po wyłączeniu z lewej $\operatorname{diag}(\sqrt{s_i})$ pozostaje jednostkowa macierz dolna z jedną podprzekątną o modułach
$\sqrt{1-d_i/s_i}\le\sqrt{1-1/2440}<1$.
Szereg geometryczny daje więc w normie euklidesowej

$$
 \|C^{-1}\|_2\le K l^{-1/4}
 \tag{5}
$$

z absolutnym $K$, bez czynnika zależnego od rozmiaru. Macierz $C^{-1}$ zastosowana do kolumny wielomianów daje dokładnie bazę znormalizowaną dla $L_{l-1}$, przez trójkątność, dodatnią przekątną i jednoznaczność ortogonalizacji.

Dla $p\le 2m/3$ oraz $l=m,m-1,m-2,m-3$ mamy $l-p\ge l/4$ dla dużych $m$. W bazie znormalizowanej dla $L_{m-4}$ forma $L_{m-2}$ ma zatem normę co najwyżej $C_1/m$ (dwie zmiany bazy i ich transpozycje), a $L_m$ ma normę co najwyżej $C_2/m^2$ (cztery zmiany). Funkcjonał dla $I^mf$ jest dokładnie

$$
 L_m+cL_{m-2}+dL_{m-4},
$$

ponieważ całkowania i różniczkowania komutują na tych funkcjach. Jego macierz w ostatniej bazie ma postać $dJ+E$, gdzie
$\|E\|_2\le cC_1/m+C_2/m^2<d$ dla dużego $m$, jednostajnie w $p,t$. Na odcinku $dJ+\lambda E$, $0\le\lambda\le1$, żadna wartość własna nie przechodzi przez zero. Znak wyznacznika pozostaje więc taki jak w (1). Kongruencja zachowuje znak wyznacznika. To kończy dowód.

## 5. Granica tego wniosku

Te same oszacowania działają dla dowolnych stałych $c$ i $d>0$. Na przykład dla $B\ge4$ i $0<b<1$ można przyjąć
$c=2(B^2-b^2)/(B^2+b^2)^2$ i $d=1/(B^2+b^2)^2$.
Wtedy $1-c-6d>0$, a zera czynnika wielomianowego to $(b\pm iB)^2$. Można więc oddalić parę dowolnie wysoko i zmniejszyć odchylenie. Próg początkowy dla (1) może się zmienić.

Dowód pokazuje, że do przejścia od znaków do kontroli kongruencji z XIII trzeba wykorzystać dalszą własność jądra Riemanna. Nie wyklucza argumentu z ilościowych oszacowań Tempa ani argumentu korzystającego z szeregu po potęgach liczb pierwszych. W szczególności żaden z ujemnych wyznaczników tego modelu nie dotyczy oryginalnego DNR.
