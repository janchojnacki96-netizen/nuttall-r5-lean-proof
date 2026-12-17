# Alfa LI · jeden ruchomy węzeł blisko niedodatniej liczby całkowitej

17 grudnia 2026 · [Punkty 3 i 5](STATUS.md) · [Stały wielomian](ALFA_XLIX.md) · [Testy](check_alfa_li.py)

**Projekt dowodu.** Używamy $x=ae^t$, $g(t)=\exp(ct-x)$, $A=-d/dt$ z XLII, przy stałych $a>0$, $c\in\mathbb R$. Rozważmy $s\ge1$ i różne nieujemne liczby całkowite $N_1,\ldots,N_s$. Tylko ostatni węzeł się porusza,

$$
\beta_i=-N_i\quad(i<s),\qquad \beta=-N_s+\xi,\qquad v=\beta-c,\qquad
f_\xi=(A-v)\prod_{i<s}(A+c+N_i)g.
$$

Przy $\xi=0$ mamy koszt zero w każdym rzędzie przez (42.8). W dostatecznie małym stałym otoczeniu zera cała rodzina jest dodatnia na półosi. Istotnie moniczny wielomian po wyłączeniu $g$ w punkcie $\xi=0$ jest ściśle dodatni, a na ogonie jego wiodący jednomian dominuje jednostajnie. Zmniejszamy otoczenie tak, by dla $0<|\xi|\le\xi_0$ węzły pozostawały rozdzielone, $\beta$ nie był biegunem gamma i $v\ne0$. Gdy $c=-N_s$, mamy dokładnie $v=\xi$.

## 1. Próg z parzystością

Dla $0\le m\le0.55r$ całkowitego wybieramy największy $j_*\le r$ spełniający

$$
(-1)^{j_*}\operatorname{sgn}\left(\frac{v^m}{\Gamma(\beta)\prod_{i<s}(\beta-\beta_i)}\right)=-1.
\tag{51.1}
$$

To zawsze $r$ lub $r-1$. Niech

$$
\begin{aligned}
H(j,m)&=d(\log(d/a)-1)+m\log(|v|/d),\qquad d=j-m,\\
F_r(m)&=H(j_*,m)+\log|\xi|+(2\beta+2s-5/2)\log r .
\end{aligned}
$$

**Twierdzenie LI.1.** Istnieją $\xi_0,K>0$ i $r_0$ zależne wyłącznie od ustalonych danych, takie że dla wszystkich $r\ge r_0$, $0<|\xi|\le\xi_0$ oraz powyższych $m$ zachodzi

$$
F_r(m)>K\ \Longrightarrow\ m_{f_\xi}(r)>m,\qquad
F_r(m)<-K\ \Longrightarrow\ m_{f_\xi}(r)\le m .
\tag{51.2}
$$

Definiujemy $\mu_\xi=0$, jeśli $H(r,0)+\log|\xi|\le0$. W przeciwnym razie $\mu_\xi$ jest jedynym rozwiązaniem $H(r,\mu_\xi)+\log|\xi|=0$ w $[0,0.55r]$. Wtedy

$$
\boxed{m_{f_\xi}(r)=\mu_\xi+O(1)}
\tag{51.3}
$$

z błędem jednostajnym również przy dowolnie szybkim zbliżaniu do bieguna z obu stron.

## 2. Dowód osłony

W [XLIX (49.2)–(49.6)](ALFA_XLIX.md) prawa macierz ma najwyżej jeden niezerowy wiersz, odpowiadający $\beta$. Węzły są proste i rzeczywiste. Wszystkie osłony lewej macierzy działają na ustalonym zwartym zbiorze, gdyż mianownik $V_c$ jest oddzielony od zera. Wybieramy $D_0$ duże jak w XLIX §3, wspólnie dla parametrów rodziny.

**Małe różnice $j\le m+D_0$.** Dla $m$ dostatecznie dużego używamy tego samego argumentu co w XLIX §3. W razie braku wspólnego progu wzięlibyśmy ciąg $m\to\infty$ z $\xi$ dążącym po podciągu do punktu domkniętego przedziału. Wielomiany mają wspólny stopień i współczynnik wiodący 1, jednolitą osłonę niższych współczynników i dodatnią dolną granicę na każdym zwartym przedziale $x\ge a$. Pozostałe parametry potencjału nie zależą od $\xi$. Daje to te same osłony w oknie i na zewnątrz w dowodzie XLII §7.

Dla ograniczonych $m$ mamy skończenie wiele takich par $(j,m)$. Przy $\xi=0$ wszystkie ich podpisane wrońskiany są ściśle dodatnie. Dla $m=0$ to dowód (42.8). Ścisłość po całkowaniu można sprawdzić wprost. Dla funkcji $h$ z dodatnimi podpisanymi wrońskianami wszystkich rozmiarów w pierwszym wierszu wyznacznika dla $Ih$ całkujemy wektor $(h,\ldots,h^{(j-1)})(u)$ od $t$ do nieskończoności. Pozostałe wiersze po wyłączeniu minusa mają kolejne pochodne tego wektora rzędów $0,\ldots,j-2$ w $t$. Przeniesienie pierwszego wiersza na koniec kasuje $j-1$ minusów. Dla $u>t$ znak jest ścisły przez wielokrotne dzielenie i różniczkowanie z XXI §1, z węzłem krotności $j-1$ w $t$ (zero z krotnością traci przy różniczkowaniu najwyżej jeden). Znak ustala granica $u\downarrow t$. Indukcja daje tezę. W rodzinie przy dużym $x$ mamy jednakową ścisłość przez argument Tody z XXXIV §1 dla tych skończenie wielu rozmiarów. Na pozostałym zwartym przedziale zmniejszamy $\xi_0$ przez ciągłość. To kończy przypadek ograniczonych $m$.

**Duże różnice.** Przy $d\ge0.4r$ oraz $a\le x\le2a$ stosujemy normalizację (49.8) z $x$ zamiast $a$. Mamy $\widehat L=L_0+O(1/r)$ jednostajnie, również dla $m=0$. Wystarczy typowe ograniczenie $\sum 1/z_i=O(1)$ z XLII §3. Przy $m=0$ lista jest pusta. Z (42.6) dla $c+b$ i tych samych ogonów otrzymujemy

$$
 Z_b\asymp\frac{\Gamma(d+c+b)m!}{(d+c+b)^m},
 \qquad E\exp(vY_b)\asymp r^v.
$$

Druga nierówność dla rzeczywistego ograniczonego $v$ wymaga tylko $z_i\asymp r$ poza wykładniczo małym wyjątkiem i osłony jego momentów, niezależnie od $m$. Przy $m=0$ dotyczy jednego punktu. Z (49.3), Stirlinga i $|1/\Gamma(\beta)|\asymp|\xi|$ dostajemy dla ostatniej kolumny

$$
 |\widehat R_{s-1}|\asymp
 (a/x)^d \exp H(j,m)\,|\xi|\, r^{2\beta+2s-5/2}.
\tag{51.4}
$$

Kolumna $b<s-1$ w tym samym wierszu ma osłonę $O(r^{-2(s-1-b)})$ razy (51.4). Dopełnienie algebraiczne ostatniej pozycji w $L_0$ podzielone przez $V_c$ wynosi $1/\prod_{i<s}(\beta-\beta_i)$. Pozostaje oddzielone od zera. Wobec dokładnej liniowości wyznacznika w tym wierszu, po podzieleniu przez dodatni wkład samego $\widehat L$ mamy $1$ plus poprawkę o znaku z (51.1) i module porównywalnym z (51.4).

Dla $x>2a$ przy $d\ge0.4r$ z osłon wielomianowych XLIX §3 i (49.6) wystarcza $r^{C'}2^{-d}\exp H(j,m)|\xi|$ dla modułu poprawki. Dokładniej stałą potęgę $x$ z momentu pochłaniamy przed podstawieniem $x=2a$ w $x^{-d+C''}$. Przy $F_r(m)<-K$ zależność od $j$ kosztuje co najwyżej jedną dodatkową potęgę $r$ dla $j>j_*$, gdyż $j-j_*\le1$ i $\partial_j H=\log(d/a)-m/d=\log r+O(1)$ w tej strefie. Na $[a,2a]$ tylko niekorzystne $j\le j_*$ mogą zepsuć znak. To dowodzi obu implikacji w strefie dużych różnic, używając $x=a,j=j_*$ dla ujemnego świadka.

Przy $D_0\le d\le0.4r$ moduł poprawki jest co najwyżej

$$
 r^{C'}|\xi|\,\Gamma(d+c+b)a^{-d}
 (|v|/(d+c+b))^m
$$

po wzięciu maksimum po $b$ i ewentualnym zwiększeniu $C'$. Pozostawiliśmy pełne $|\xi||v|^m$, bo węzeł jest prosty. Logarytm jest wypukły w $d$. Przy $0.4r$ wystarcza porównanie z $j_*-m\ge0.45r-1$ i (51.4), dające dodatkowo spadek $\exp(-c_0 r\log r)$ przy $F_r(m)<-K$. Przy $D_0$ wybieramy $D_0+c>2\sup |v|+1$. Dla $m\ge C''\log r$ to wystarcza po zwiększeniu $C''$. Dla mniejszych $m$ sam warunek $F_r(m)<-K$ wymusza $|\xi||v|^m\le\exp(-c_1 r\log r)$. Z XXI §1 wynika (51.2).

Dla rzeczywistego $m$ w podanym przedziale $\partial_m H(r,m)=-2\log(r-m)+\log(a|v|)+m/(r-m)\le-\log r$ od pewnego miejsca. Przy $0.55r$ wartość $H(r,m)+\log|\xi|$ jest ujemna. Zmiana $r$ na $j_*$ oraz logarytmiczna poprawka w $F_r$ kosztują $O(\log r)$ niezależnie od $\xi$. Zastosowanie (51.2) w stałej odległości od $\mu_\xi$, z dolną granicą zero przy małym $\mu_\xi$, daje (51.3).

## 3. Dwa różne przejścia

Załóżmy $\log|\xi|=-(\sigma+o(1))r\log r$ dla $\sigma>0$.

- **Jeżeli $c\ne-N_s$**, to $|v|$ jest oddzielone od zera. Po podzieleniu równania przez $r\log r$ dostajemy $m_{f_\xi}(r)/r\to\max(0,(1-\sigma)/2)$. Gdy $\sigma>1$, z (51.2) przy $m=0$ wynika ostatecznie dokładnie zero.
- **Jeżeli $c=-N_s$**, mamy $v=\xi$. Przy każdym stałym poziomie $m$ granica $F_r(m)/(r\log r)$ wynosi $1-(m+1)\sigma$. Gdy $1/\sigma$ nie jest całkowite, minimum od pewnego rzędu jest dokładnie $\lfloor1/\sigma\rfloor$. Gdy $1/\sigma=n$ jest całkowite, pozostają $n-1,n$ i stosujemy (51.2) do poziomu $n-1$.

Przykładowo dla $s=1,N_1=0$ i $\xi=r^{-2r/5}$ przy $c=1$ potrzebujemy asymptotycznie $0.3r$ całkowań, a przy $c=0$ ostatecznie dokładnie dwóch. Przy $\xi=0$ oba modele mają koszt zero. Dla wolniejszego zbliżania $|\xi|=r^{-\rho+o(1)}$, $\rho>0$, w pierwszym przypadku współczynnik pozostaje $1/2$, a w drugim zmienia się na $1/(2+\rho)$.

**Zakres.** Wniosek opiera się na XLIX §§1–3, XLII §7 i osłonach (42.6). Nie używa argumentu przeciw kasowaniu faz z XLIX §5. [Kontrole](check_alfa_li.py) dotyczą równania skalarnego i wyboru parzystości. Nie wyznaczają progu początkowego ani nie obejmują kilku poruszających się węzłów jednocześnie.
