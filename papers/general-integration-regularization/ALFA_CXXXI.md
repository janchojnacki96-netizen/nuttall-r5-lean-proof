# Alfa CXXXI · wspólna funkcja położenia dla całych grup

17 grudnia 2026 · [Teza](ALFA_CXXX.md) · [Współrzędne](ALFA_XXXVI.md) · [Miara](ALFA_CXXII.md) · [Test interpolacyjny](ALFA_CXXXII.md)

## 1. Karta i parametry

Zachowujemy $q,T,R$ z CXXI z $c_*$ w miejscu $c$ i przedział $I$ oraz $P,C_a,\lambda_a$ z CXXVII §1. Używamy teraz $a_1e^L=q\varepsilon$ i $T_0=(L/b_0)^{1/k}$ z (36.1). Litera $c$ w czynnikach $e^{ct^k}$ jest parametrem funkcji. Przyjmujemy $0\le\delta\le\delta_1$ dla małego stałego $\delta_1$. Wszystkie osłony w tej części są jednostajne w tym zakresie. Niech
$$
 x_i=u_i/T,\qquad \mathcal P(x,\theta)=q F_*(x,C_a(\theta),\theta).
$$
Przez $F_*$ nadal rozumiemy działanie obliczone przy $\sigma=xT/L$. Ograniczamy się do $|x_i-s|\le h$, gdzie $h>0$ jest małe i stałe. Położenia poszczególnych wag w grupie różnią się od $x_i$ o co najwyżej $\log(1+w_i)/T$. Bierzemy dysk $D$ w zmiennej $x$ o środku $s$ i promieniu $\rho>2h$ dostatecznie małym dla lokalnej analityczności. Promień dobieramy przed $h$. Dla $\theta=\theta_b+z/T$ na małym stałym zespolonym dysku w $z$ mamy przy rzeczywistym $x$ z karty
$$
 0<c_1\le \Re\mathcal P_x/R\le C_1,\qquad
 R^{-1}\partial_z\mathcal P_x=i\Phi_{x\theta}(x,\theta_b)+o(1).\tag{131.1}
$$
Pierwsza osłona wynika z (79.2), $G_x>0$ i zmniejszenia dysku w $z$. Druga jest ważna też na nieco większym dysku niż $D$, przez analityczność w LII i (95.1). W istocie $T\partial_z\lambda_a=O(1/T)$, a w granicy $\lambda=1$ działanie przy $1/L=0$ daje pochodną fazy z (95.1). Zmiana $a_1$ przesuwa $L$ o $O(1)$ i nie zmienia tych granic. W całym rzeczywistym $I$ obowiązuje pierwsza osłona.

## 2. Dokładna funkcja i pochodne

Niech $W(x,\theta)$ oznacza masę górnego **ruchomego** prostokąta (122.1) dla jednej wagi $a_1 e^{Tx}$ z wielomianem 1, z pełnym czynnikiem $e^{c(t+(T_0-t)y)^k}/N_0$ w (36.1). W zapisie CXXII używamy $u=L((\theta+(1-\theta)y)^k-1)+Tx$. Przy $n_1=\deg P_1$ mamy dokładnie
$$
 W(x,\theta)=e^{\mathcal P(x,\theta)}\,V(x,\theta),\qquad
 V=q^{-1/2}\frac{e^{-n_1 L-(c/b_0)Tx}}{c_1^{\rm lead}}\,
       A(x,\theta).\tag{131.2}
$$
Tutaj $c_1^{\rm lead}$ to wiodący współczynnik $P_1$. Na nieco większym dysku w $x$ oraz w stałym małym zespolonym otoczeniu $I$ czynnik $A$ i jego odwrotność są holomorficzne i jednostajnie ograniczone. W szczególności $V,1/V$ kosztują $e^{O(T)}$ i $\partial_z\log V=O(1)$.

Weryfikacja jest jak w CXXVIII §1. Parametryzujemy prostokąt przez **rzeczywiste** stałe zakresy $t_1,t_2$ przy zespolonych $x,\theta$. Po usunięciu działania centralnego pozostają składniki $R t_1^2$ i $q t_2^2$ z analitycznymi mnożnikami o ujemnych częściach rzeczywistych z zapasem. Pozwala na to mała stała karta w $x$ przy $\sigma=xT/L$ i ustalenie gałęzi we współrzędnej $u$. Czynnik z (79.3) po wyłączeniu prefaktora w (131.2) to $e^{(c/b_0)u}$. Zmienne $\sqrt R t_1,\sqrt q t_2$ i jakobian jak w CXXIII §2 dają po normalizacji niezerowy iloczyn dwóch całek Gaussa i analitycznej jednostki z jednostajnym błędem $o(1)$. Stosujemy ten argument do pojedynczej wagi. Nie korzystamy ze zbieżności szeregu w zespolonej zmiennej $x$.

Dla $p_{jd}=[Y^d]P_j(Y)$ definiujemy, z $h_j=a_j/A_i-1$ w grupie $i$,
$$
 \Lambda_i(H)=\sum_{j\in i}\sum_{d=0}^{d_0}\frac{p_{jd}}{A_i^d}
 (-1)^d\left.\partial_y^d H\left(x_i+\frac{\log(1+y)}T\right)\right|_{y=h_j},
 \qquad
 \Lambda=\sum_{|x_i-s|\le h}\Lambda_i .
 \tag{131.3}
$$
Teraz $y$ jest pomocniczym przyrostem względnym wagi. W szczególności $\Lambda_i$ na funkcji, która w tej współrzędnej jest $(-y)^l/l!$, ma wartość $b_{i,l}$ z (78.2). Dla ustalonej fizycznej drogi $(-1)^d\partial_y^d e^{-A_i(1+y)Y}=(A_iY)^d e^{-A_i(1+y)Y}$. Dlatego pomocnicza masa
$$
 I(\theta,a)=\Lambda(W(\cdot,\theta))
 \tag{131.4}
$$
odtwarza rzeczywiste wielomiany z dokładnością do błędów na bokach. Uzasadnienie tego błędu jest w CXXXIII §1. Równość (131.4) jest definicją całki pomocniczej, uwzględnia też pochodne ruchu boków.

## 3. Osłona w normie z pełnym kosztem

Dla $\|g\|_{\infty,D}\le1$ zachodzi na wybranych kartach
$$
 |\Lambda_i(Wg)|\le
 \exp\big(\Re\mathcal P(x_i,\theta)-D_i+o(R)\big).
 \tag{131.5}
$$
W istocie rozwijamy $H(x_i+\log(1+y)/T)$ dla $H=Wg$ w szereg Taylora w $y$ na okręgu promienia $r_i=e^{-\gamma u_i}$ z $0<\gamma<c_0$. Na okręgu zmiana $\mathcal P$ kosztuje $O(q r_i/T)=o(R)$, bo $\mathcal P_x=O(q)$. Czynnik $V$ kosztuje $e^{O(T)}$. Wartość $\Lambda_i$ na $y^l$ to $(-1)^l l!b_{i,l}$. Stosujemy (78.4) i sumujemy szereg geometryczny o ilorazie $4\max(w_i,e^{-u_i^2})/r_i=o(1)$. Koszt $O(N_i(1+\log(N_i+1)+u_i^2))=o(R)$ wynika z (78.2) i $s+h<1$. Szereg i pochodne są zbieżne we wszystkich $h_j$. To dowodzi (131.5) także dla silnego kasowania w grupie.

Przy $a=1$, $\theta=\theta_b+z/T$ określamy
$$
 I_z(g)=e^{-\mathcal P(s,\theta)}\Lambda(W(\cdot,\theta)g).
$$
Z (131.1), (131.5) i definicji $\Gamma$ wynika $\sup_z\|I_z\|\le e^{o(R)}$ jak w (129.2). Liczba składników jest wielomianowa. Fazą w (130.4) jest
$$
 \phi(z,x)=R^{-1}\big(\mathcal P(x,\theta)-\mathcal P(s,\theta)+\log V(x,\theta)\big).
$$
Logarytm istnieje na iloczynie dysków przez (131.2). Pochodna po $z$ w $s$ zanika w granicy, a jej pochodna po $x$ ma graniczny model $i\Phi_{x\theta}(x,\theta_b)$ niezerowy w $s$. Zmniejszając $\rho$ z góry otrzymujemy dolną osłonę ilorazu różnicowego przez porównanie z jego wartością w środku. Tak więc (130.4) ma tu wszystkie założenia dotyczące fazy i normy.
