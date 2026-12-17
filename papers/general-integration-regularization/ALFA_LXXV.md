# Alfa LXXV · dwie dowolnie bliskie wagi wewnątrz oddzielonej pary

17 grudnia 2026 · [Punkt 2](STATUS.md#kolejnosc) · [Pojedynczy indeks](ALFA_LXI.md) · [Ograniczenie](ALFA_LXXVI.md) · [Testy](check_alfa_lxxv_lxxvi.py)

**Projekt rozszerzenia (61.2).** Przyjmujemy klasę szeregu z [LXI](ALFA_LXI.md), $0<k<1/2$ i oszacowania analityczne tam użyte. Mamy $u_j=\log(a_j/a_1)$, $E_r=k(\log r)(m_f(r)-2r)/(2r)$. Wybieramy rosnący ciąg początków rozłącznych par $j,i=j+1$ z $u_j\to\infty$. Zakładamy
$$
 \min_{\ell\notin\{j,i\}}|u_\ell-u_j|
 \ \ge\ \exp(-u_j/(2\sigma_k)-o(u_j)),\qquad
 P_j(Y)=A_j Y^n,\quad P_i(Y)=A_i Y^n,\quad
 |A_j|\ge e^{-M(1+u_j)} .
\tag{75.1}
$$
Stopień może zmieniać się między parami w granicach wspólnego ograniczenia. Oba współczynniki są rzeczywiste, niezerowe. Stawiamy jeden z dwóch warunków na każdą parę, z ustalonym $M>0$ powiększanym w razie potrzeby.

- Dla $A_i A_j>0$ **nie ma warunku na odstęp wewnątrz pary**.
- Dla $A_i A_j<0$ wystarczy $\delta=u_i-u_j\ge e^{-M(1+u_j)}$. Można też zamiast tego założyć $|A_j+A_i|\ge e^{-M(1+u_j)}$.

Wtedy $\limsup E_r=\mathcal C(k)$. Jeżeli ponadto kolejne początki wybranych par mają iloraz swoich $u_j$ dążący do 1, to
$$
 \lim E_r=\mathcal C(k).
\tag{75.2}
$$
Można przeplatać te początki z pojedynczymi indeksami spełniającymi (61.1). Twierdzenie nie obejmuje dowolnych wielomianów różnych dla obu wag, ani grup o nieograniczonej liczbie składników.

## 1. Przedział wyboru i dokładna różnica faz

Ustalamy $\theta_0>0$ jak w LXI §2, potem wybieramy $r,j$ z $u_j/\log r\to\sigma_0=\sigma(\theta_0)<\sigma_k$ dokładnie jak tam. Na krzywej $\theta=\theta_j(q)$ z prawdziwym maksimum dla $j$ stosujemy
$$
 Qe^{-1/(\log Q)^2}\le q\le Q,\qquad
 p=\lfloor p_0(q,\theta_j(q))\rfloor,\qquad m=2q .
$$
Do rzeczywistego wyznacznika użyjemy całkowitego $q$. Na całym przedziale $p\le r$, $r-p=O(r/\log^2 r+1)$. Indeksy spoza pary mają stratę z (61.6) jednostajnie w tym wyborze i w późniejszym oknie czasu $|\theta-\theta_j(q)|\le D L^2/q$. Gdy $\delta\ge Q^{-1/3}$, ta sama strata dla $i$ wynosi w wykładniku co najmniej $c q\varepsilon Q^{-2/3}/L^2$ na obszarze kontaktu, a dalej wystarczają LXI §1 i LIII. Pozostaje (61.4) dla $j$ i dowód jest jak w LXI. Dalej $0<\delta<Q^{-1/3}$.

Dla parametru wagi $u_j+s$, $0\le s\le\delta$, piszmy $F_s^*,u_s^*$ dla działania i zmiennej siodła w (52.4)–(52.6). Współrzędna lokalna $u$ dla każdej wagi zawiera jej własne przesunięcie $u_j+s$. Przy ustalonych $q,p,\theta$ mamy dokładnie
$$
 \partial_s F_s^*=-\varepsilon e^{u_s^*},\qquad
 W=q(F_\delta^*-F_0^*)=-q\varepsilon\int_0^\delta e^{u_s^*}\,ds .
\tag{75.3}
$$
Istotnie przy ustalonym $x$ tylko wykładnik $-\varepsilon e^u$ zmienia się w działaniu. Zmiany obu współrzędnych stacjonarnych nie wnoszą pochodnej. Równoważnie w (52.4) mamy $\partial_s x=-\partial_u x$.

Niech $L_Q=L(Q,\theta_j(Q))$, $\Lambda=Q\varepsilon(Q,\theta_j(Q))\delta$. Przy ciągłym $p_0$ wzdłuż krzywej i dla $0\le s\le\delta$ mamy
$$
 e^{u_s^*}=i\omega_0+o(1),\qquad
 \frac{d}{d\log q}e^{u_s^*}=O(1/L),\qquad \omega_0=2l_0 Z_0^{1-k}>0 .
$$
Tu $l_0,Z_0$ są wielkościami z LII przy granicznym maksimum dla $\theta_0$. Pierwszy wzór wynika z (52.6), drugi z gładkości po usunięciu $\varepsilon$ w równaniu siodła, $d\theta_j/d\log q=O(1/L)$ oraz $X_s=\widehat X+O(\delta/L)$ z taką samą kontrolą pochodnych różnicy. Zatem
$$
 \frac{d}{d\log q}\Im W=-(\omega_0+o(1))\Lambda .
\tag{75.4}
$$
Przejście do sąsiedniej liczby całkowitej $q$ kosztuje w fazie $O(\Lambda/Q)$. Zaokrąglenie $p_0$ kosztuje $O(\Lambda L/q)$ z (75.3), bo $C$ zmienia się o $O(L/q)$. Przy późniejszej zmianie czasu już dla ustalonych liczb całkowitych zmiana całego $W$ wynosi $O_D(\Lambda L^2/q)=o(1)$, przez (52.4) i (75.3).

## 2. Duża zmiana fazy na przedziale wyboru

Niech $\Lambda>L_Q^3$. Z (75.4) faza przebiega coraz więcej pełnych obrotów. Wybieramy $q$ w środkowej połowie przedziału, po zaokrągleniu tak, aby
$$
 \arg(A_i/A_j)+\Im W=0+o(1)\pmod{2\pi}.
$$
Stosujemy osobno dwie deformacje LIII. W (61.4) dla drugiej wagi wyłączamy $A_i$ przed szacowaniem błędu, więc nie potrzebujemy dolnej granicy tego współczynnika. Po wyłączeniu rzeczywistych współczynników iloraz $D_i/D_j$ z (61.4) wynosi $1+O(\delta)$, ponieważ wykładniki jednomianów są identyczne, przesunięcie $u_s^*$ jest $O(\delta/L)$, a pozostałe czynniki są gładkie i niezerowe. To samo zachodzi dla ilorazu wartości diagonalnych $K_*$. W całym późniejszym oknie sumujemy zatem dwie masy o zgodnych fazach z błędem względnym $o(1)$. Wystarczy użyć amplitudy $Z_j$ z LXI §4 pomnożonej przez stałą
$$
 H=1+(A_i/A_j)\exp W\big|_{\theta=\theta_j(q)}
$$
z zaokrąglonym $p$. Mamy $|H|\asymp 1+|A_i/A_j|e^{\Re W}$. Z maksymalności dla $j$ przed zaokrągleniem i $T_C=O(1)$ mamy $\Re W\le O(1)$ po zaokrągleniu. Stąd $|\log|H||=O(\log q)$. Wariacja obu miar jest ograniczona przez stałą razy moduł połączonej amplitudy. Ich środki w zmiennej $w$ mają odległość $O(\delta/L)=o(1)$, więc są w jednym malejącym dysku wewnątrz stałej karty przy siodle. Dla różnic wierszy w XVIII §3 wystarcza zbieżność średnicy do zera przy ograniczonej wariacji.

## 3. Mała zmiana fazy i wspólna deformacja

Niech $\Lambda\le L_Q^3$. Przed deformacją łączymy na tej samej zmiennej $x$ oba wyrazy. W zmiennej $u$ pierwszego z nich zamiast $A_j$ dostajemy dokładny czynnik
$$
 B(u)=A_j+A_i\exp(-\lambda e^u),\qquad
 \lambda=q\varepsilon(e^\delta-1)\sim\Lambda .
\tag{75.5}
$$
Wspólną drogę stosujemy w centralnej karcie dla $j$. Poza nią obie wagi mają ten sam ścisły zapas na częściach z LIII §§2–4 z dala od siodła. Rzeczywiście na drogach z $\Im u=P\pm d$ zmiana współczynnika $e^u$ to mnożnik $e^\delta$ dążący do 1. Na odcinku z dodatnim kosztem $\Re u$ jest ograniczona z góry, a na nieograniczonym końcu znak kosztu pozostaje ujemny. Oba argumenty $\Re u$ różnią się o $\delta$. W ograniczonej karcie koszt przejścia do wspólnej fazy to najwyżej $\exp(O(L_Q^3))$ poza oknem Gaussa, co pochłania $\exp(-c\log^4 q)$ z LIII §5.

Wybieramy $q$ tak, by $B(u_0^*)$ miało dolną osłonę $q^{-A}$ z pewną stałą $A$ i względną zmianę $o(1)$ w oknie Gaussa oraz w oknie czasu. Oto szczegóły.

1. Przy $\Lambda$ mniejszym od dostatecznie małej stałej mamy $|\Im(\lambda e^{u_0^*})|\asymp\Lambda$ oraz $|\Re(\lambda e^{u_0^*})|=O(\Lambda)$. Dla jednakowych znaków $|B|\gtrsim |A_j|+|A_i|$. Dla przeciwnych $|B|\gtrsim |A_i|\Lambda$ przez część urojoną. Wtedy również $|A_j+A_i|\le |B|+O(|A_i|\Lambda)\lesssim |B|$ i $|A_j|\Lambda\lesssim |B|$. Każdy z warunków wstępnych daje wymaganą dolną osłonę. Zmiana czynnika przy zmianie $u$ lub $\log\lambda$ o $\rho=o(1)$ kosztuje $O(|A_i|\Lambda\rho)$, co wystarcza nawet dla bardzo małego $\Lambda$.
2. Dla $\Lambda$ między tą stałą a $L_Q^3$ faza $\arg(A_i/A_j)-\lambda\Im e^{u_0^*}$ ma tę samą pochodną główną co (75.4), bez całkowania po $s$. Na środkowej połowie przedziału zmienia się o co najmniej $c\Lambda/L_Q^2$. Istnieje więc wybór w odległości co najmniej $c'/L_Q^2$ od $\pi+2\pi\mathbb Z$. Koszt obu zaokrągleń jest $o(L_Q^{-2})$. Przez geometrię sumy dwóch liczb zespolonych
$$
 |B(u_0^*)|\gtrsim L_Q^{-2}
 \left(|A_j|+|A_i|\exp(-\lambda\Re e^{u_0^*})\right).
\tag{75.6}
$$
W oknie Gaussa i przy późniejszej zmianie czasu mamy $\rho=O((q\varepsilon)^{-1/2}\log^2 q+L^2/q)$. Zmiana wykładnika kosztuje $O(L_Q^3\rho)=o(L_Q^{-2})$, stąd obiecana względna osłona. Ponadto $\lambda\Re e^{u_0^*}=O(1)$ w środku przy zaokrąglonym $p$, gdyż $T_X=0$ przed zaokrągleniem, więc przez (75.3) $\Re e^{u_0^*}=0$ przed zaokrągleniem, a potem $O(L/q)$.

W konsekwencji (61.4) stosujemy do jednej miary, zastępując $A_j$ przez $B(u_0^*)$ zamrożone przy początkowym czasie. Mamy kontrolę wariacji **po połączeniu**. Traktowanie dwóch dużych, przeciwnych miar osobno przy małym $\Lambda$ mogłoby tę kontrolę utracić.

## 4. Domknięcie argumentu

W obu przypadkach pozostaje $Z_j$ pomnożone przez stałą niezależną od późniejszej zmiany czasu, z logarytmem modułu $O(\log q)$. Wszystkie podane osłony działają dla każdego ustalonego $D$. Jak w LXI §4 dobieramy $D$, doprowadzamy moduł do 1, a następnie argument do 0 i do $\pi$ z błędem $o(1)$. Z (54.5) uzyskujemy dwa przeciwne znaki, więc $m_f(r)>2q$. Zmiana $q$ względem $Q$ o $O(Q/\log^2 Q)$ nie zmienia głównego współczynnika. Przejście $\theta_0\downarrow0$ i górna granica XLIV dają tezę.

[Przykład LXXVI](ALFA_LXXVI.md) pokazuje, dlaczego w drugim przypadku znaków sama wielkość obu współczynników z osobna nie wystarcza. Pozostaje do kontroli wspólna część XX.2, XXIII, LIII i LXI oraz jednostajność użytych deformacji na obu drogach.
