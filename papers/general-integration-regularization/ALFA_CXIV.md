# Alfa CXIV · dokładne kryterium w pasie (50.4)

17 grudnia 2026 · [Pas przejścia](ALFA_L.md) · [Pochodne](ALFA_CXIII.md) · [Słaby znak](ALFA_LXVII.md) · [Test](check_alfa_cxiii.py)

**Twierdzenie CXIV.1, projekt zależny od (113.1).** W rodzinie XLVII.1 z $|X_J-X_b|\le K$ i przy dowolnym stałym $|m-X_J|\le A_0$ dla wszystkich dostatecznie dużych $r$ test $m_f(r)\le m$ sprowadza się do ograniczonej niezależnie od $r$ liczby rzeczywistych porównań wartości dokładnych wyznaczników. Współrzędne punktów określają równania monotoniczne. Dotyczy to także $\Delta=0$, remisów i całego obszaru niepewności (50.4). Wcześniejszy projekt (47.1) umieszcza minimum w takim oknie dla odpowiedniego $A_0$. Wybieramy pierwszy poziom, który przechodzi test.

Jest to kryterium matematyczne. Nie znamy efektywnego początkowego rzędu i nie twierdzimy, że porównanie liczby rzeczywistej z zerem przy dokładnym remisie zakończy się przy skończonej precyzji. Sama faza i dwie wysokości progów nadal nie rozstrzygają wszystkich przypadków.

## 1. Które punkty sprawdzić

Dla $p=r-l$, $0\le l\le L_0$, bierzemy $\mathcal F$ z CXIII. Ustalamy stałe $L_0,D$ dostatecznie duże zależnie od danych. W każdym rozmiarze uwzględniamy $v=0,1,D/e$. Piszemy
$$
 \phi(v)=\arg z-v\Im\zeta,\qquad
 \delta(v)=\operatorname{dist}(\phi(v),\pi+2\pi\mathbb Z).
$$

1. Na $[1,D/e]$ dokładamy końce każdej składowej $\delta(v)\le\pi/4$ i wewnętrzne zero $\mathcal F'$ w tej składowej, jeśli istnieje. Jest najwyżej jedno na składową.
2. Na $[0,1]$ przy $\delta(0)\le\pi/4$ dokładamy wszystkie wewnętrzne zera $\mathcal F'$. Jest ich najwyżej cztery. Przy $\delta(0)>\pi/4$ wystarczą końce.

Dla zbioru punktów $\mathcal V_p$ powstałego w ten sposób reguła brzmi
$$
 \boxed{m_f(r)\le m\quad\Longleftrightarrow\quad
 \begin{cases}
 \mathcal F(v)\ge0 & v\in\mathcal V_p,\ p=r\ \text{lub}\ v=0,\\
 \mathcal F(v)>0 & v\in\mathcal V_p,\ p<r,\ v>0
 \end{cases}
 \quad\text{dla każdego badanego }p.}\tag{114.1}
$$
Na wybranych punktach znak można liczyć bezpośrednio z $T_{p,m}(T_0v/q)$. Równania punktów krytycznych dotyczą **ilorazu** z (113.1).

**Uzasadnienie ograniczenia obszaru.** Dla $l>L_0$ i dla dużego $y=qe\theta$ stosujemy [L §3](ALFA_L.md), (47.4) i ścisły znak poza pasmem z XLVII §1. Istotnie $Z_l$ dla dużego $l$ spada poniżej $e^6$, przy dużym $y$ skok jest tłumiony przez (50.6) i dalsze osłony. W obu zakresach $|z|$ w ruchomym modelu jest $\le\exp(-10Be)$ po zwiększeniu stałych, co daje dodatni zapas rzędu $e^2$ w $Q$. Przy $t=T_0(0)D/(qe)$ mamy $\theta=t/T_0(\theta)$ oraz $y=D(1+o(1))$ z (36.1). Parametryzacja $t=\theta T_0(\theta)$ jest rosnąca. Wystarcza więc stałe $D$. Pozostała funkcja $I^mf$ jest analityczna wewnątrz półosi, ciągła w zerze, a żaden wyznacznik nie znika tożsamościowo przez ogon. To uzasadnia dokładnie wybór nierówności w (114.1) przez (67.1) i zachowanie $SR_r$ przy całkowaniu.

## 2. Po pierwszym odcinku

Niech $u=\Re\zeta=O(e^2)$, $w=\Im\zeta\sim2Be$. Dla $v\le D/e$ mamy $|z|\exp(-uv)=1+O(e)$. Na $v\ge1$ wyraz ze skokiem i jego pierwszych pięć pochodnych jest mniejsze od każdej ustalonej potęgi $e$ z (113.2). Poza $\delta\le\pi/4$ mamy $A_1\ge c_0>0$. Wewnątrz
$$
 A_1''(v)=-2|z|\exp(-uv)w^2\cos\phi(v)+O(e^3)\ge c_1e^2 .
$$
Istotnie mieszany wyraz kosztuje $O(|uw|)$, a druga pochodna kwadratu modułu $O(u^2)$. Zatem $\mathcal F''>0$ i $\mathcal F'$ ściśle rośnie. Łączna zmiana fazy wynosi co najwyżej $(2B+o(1))D$, więc liczba składowych jest ograniczona.

## 3. Przy zerze

W całym $[0,1]$ mamy $A_j^{(n)}=O(e^n)$ dla $1\le n\le5$. Gdy $\delta(0)>\pi/4$, obie funkcje $A_j$ są ograniczone od dołu przez stałą dodatnią dla dużych $r$, bo $\arg t_+^2=O(e)$. Dla $\lambda\ge0$ to wystarcza. Dla $\lambda<0$ odrzucamy od razu poziom przy $\mathcal F(0)<0$. Jeśli $\mathcal F(0)\ge0$, mamy $|\lambda|=O(1)$. Stąd
$$
 (\partial_v+\tau)\mathcal F=A_1'+\tau A_1+
      \lambda e^{-\tau v}A_2'+E'+\tau E>0.
$$
Zatem $e^{\tau v}\mathcal F$ ściśle rośnie.

Gdy $\delta(0)\le\pi/4$, obie fazy pozostają w odległości mniejszej niż $\pi/3$ od nieparzystej wielokrotności $\pi$. Jak w §2 obie drugie pochodne są $\asymp e^2$. Niech $\partial=\partial_v$ i
$$
\begin{aligned}
 \mathcal L&=\partial^2(\partial+\tau)^2,\quad
 U=\tau^2 A_1''+2\tau A_1'''+A_1'''',\\
 V&=\tau^2 A_2''-2\tau A_2'''+A_2'''',\\
 \mathcal L\mathcal F&=U+\lambda e^{-\tau v}V+\mathcal L E.
\end{aligned}\tag{114.2}
$$
Mamy $U,V\asymp\tau^2 e^2$, $|U'|+|V'|=O(\tau^2e^3)$, zaś $\mathcal L E$ i jego pochodna są $O((1+\tau)^2 q^{-\alpha})$. Dla $H=(U+\mathcal L E)/V$ wynika $H\ge c_2>0$, $H'=O(e)$. Dokładna funkcja
$$
 e^{\tau v}\mathcal L\mathcal F/V=e^{\tau v}H+\lambda
$$
jest ściśle rosnąca. Nie jest potrzebna małość $e^{\tau v}q^{-\alpha}$.

Zaczynamy od najwyżej jednego zera $\mathcal L\mathcal F$ przez monotoniczność. Kolejno cofamy dwa czynniki $\partial+\tau$ do $\mathcal F''$, a potem jedną pochodną do $\mathcal F'$. Jeśli znamy miejsca zerowe $(\partial+\tau)g$, pomiędzy nimi $e^{\tau v}g$ jest ściśle monotoniczna. Porównujemy końce, włączając osobno trafienia w znany punkt. Zwykła pochodna działa tak samo bez wykładnika. Z twierdzenia Rolle'a liczba różnych zer rośnie o najwyżej jeden w każdym kroku. Stąd najwyżej cztery zera $\mathcal F'$ i opisane w §1 porównania, także przy zerach wielokrotnych.

## 4. Kiedy można pominąć dokładne wyznaczniki

Dla każdego z badanych $p$ oznaczmy przez $b_p$ minimum modelu $A_1+\lambda e^{-\tau v}A_2$ na $[0,D/e]$. Oblicza się je tą samą procedurą z $E=0$. Gdy wszystkie $b_p>q^{-\alpha}$, poziom przechodzi, a gdy pewne $b_p<-q^{-\alpha}$, odpada. Jest to pas błędu dla wartości **nowego modelu**, z inną normalizacją niż w (50.4). W pozostałych przypadkach potrzebne jest (114.1). [Kontrola](check_alfa_cxiii.py) obejmuje tożsamości i przykłady skończone, bez osłon operatorowych.
