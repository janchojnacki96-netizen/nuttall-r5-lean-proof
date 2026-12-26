# Lambda II. Kongruencja R5 dla rosnącego rzędu

26 grudnia 2026 · Λ.B1–B8, C1–C8 · dowód analityczny do audytu

**Wynik.** Niech $Y=\pi e^{4t}$, $r\ge1$ całkowite, $\Phi$ jak w [I](LAMBDA_I.md), $\Psi(t)=\int_t^\infty\Phi(v)\,dv$. Tutaj $\Phi=\Theta$ z I. Dla $t$ rzeczywistego zachodzi

$$
\boxed{Y\ge 2r-\tfrac12\quad\Longrightarrow\quad
(-1)^{r(r-1)/2}\det[\Psi^{(i+j)}(t)]_{i,j=0}^{r-1}>0.}
\tag{1}
$$

Działa też warunek $Y\ge 2r+3/2$ dla samej $\Phi$. Poniżej podajemy wspólny zespolony obszar niezerowości. Dla przykładu $r=100$ w (1) wystarcza $t\ge\tfrac14\log(199.5/\pi)$. Twierdzenie dotyczy ogona w zmiennej ciągłej. Nie daje znaku $D(n,r)$ na całej siatce ani całej półosi dla dowolnego $r$.

## 1. Którą macierz przedłużamy? (B1–B3)

Źródłem normalizacji jest wersja R5 wskazana przez główny README, commit [dfaede6](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/dfaede6d37bb019d97a223d500cbade407e0f994/W5). W szczególności [Statement](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/Statement.lean) definiuje $\Phi,\Psi_1,W,x$, [AnalyticTargets](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/AnalyticTargets.lean) definiuje normalizedKernel, analyticCoeff i thetaCoefficient, a [ThetaNormalizationMatrixCongruence](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/ThetaNormalizationMatrixCongruence.lean) składa macierz do rzędu 5. Używamy definicji, wszystkie poniższe rachunki prowadzimy bez założenia wyniku Lean.

Bierzemy $|\Im t|<\pi/8$, $x=1/\sqrt Y$, $B=1/x$, z gałęziami dodatnimi na osi. Całkę definiujemy poziomo do prawej. Zbieżność lokalnie jednostajna wynika z $\Re Y>0$. Niech

$$
h(u)=\tfrac14\log(1+xu),\quad g(u)=e^{u/x}(1+xu)^{-5/4},\quad
c=2\pi^{1/4} e^Y Y^{-5/4}.
$$

W otoczeniu zera bierzemy logarytm z wartością 0. Dosłownie jak w R5

$$
K(u,v)=c\,g(u)g(v)\Psi(t+h(u)+h(v)),\quad
A_{ij}=[u^iv^j]K,\quad T_{ik}=[u^i]g(u)h(u)^k/k!.
$$

Wskaźniki od 0 do $r-1$. Rozwinięcie Taylora daje dla każdego rzędu

$$
A=cT[\Psi^{(i+j)}(t)]T^{\mathsf T},\qquad
T_{ii}=(x/4)^i/i!.
$$

Współczynnik zawiera oba dzielniki $i!j!$. Macierz $T$ jest dolnotrójkątna i odwracalna. Czynnik w wyznaczniku $c^r\prod_i T_{ii}^2$ jest holomorficzny i nie znika, na osi jest dodatni. Lokalnie zachowane są krotności zer. Dla $\Phi$ zastępujemy $5/4$ przez $9/4$ w $g$ i bierzemy $c=\pi^{1/4}e^Y/(2Y^{9/4})$.

## 2. Jedna poprawka dla całej sumy (B4, C4)

Wstawmy $s=(B+u)(B+v)$ i $p=n^2$, $n\ge1$. Dla $\Re z>0$ oznaczmy

$$
H(z)=\int_0^\infty e^{-zw}(1+w)^{1/4}\,dw
=e^z z^{-5/4}\Gamma(5/4,z).
$$

Podstawienie $y=\pi e^{4v}$ daje dla składnika $\Psi$ w punkcie $t$ wyrażenie

$$
\frac{p^{-1/4}}{4\pi^{1/4}}[2\Gamma(9/4,pY)-3\Gamma(5/4,pY)]
=\frac{pY^{5/4}e^{-pY}}{2\pi^{1/4}}[1-H(pY)/4].
$$

Druga równość wynika z całkowania przez części. Wystarczy wyprowadzić wzory na osi dodatniej i skorzystać z holomorficzności w prawej półpłaszczyźnie. Przy przesunięciu argumentu $Y$ przechodzi w $s$, a $s-Y=(u+v)/x+uv$. Stąd dokładnie

$$
K=e^{-uv}M(s),\qquad
M(s)=\sum_{n\ge1}p e^{-(p-1)s}(1-H(ps)/4).
\tag{2}
$$

Dla $\Phi$ mamy $M_0(s)=\sum_{n\ge1}p^2e^{-(p-1)s}(1-3/(2ps))$. To uwzględnia wszystkie kwadraty i człon całkowy. Kontrola na zwartych podzbiorach $\Re s>0$ wynika z $|H(z)|\le1/\Re z+1/(4(\Re z)^2)$ przez wklęsłość. Wolno pobierać współczynniki pod sumą i całką dzięki wzorowi Cauchy’ego na dostatecznie małym polidysku.

Dla porównania z thetaCoefficient z R5 podstawienie $w=x^2 a/p$ w $H(ps)$ dla rzeczywistego $x>0$ daje miarę $e^{-a}(1+ax^2/p)^{1/4}x^2\,da/p$ i wewnętrzny czynnik $e^{-d(u+v)-q uv}$ z $d=(p-1)/x+ax$, $q=p+ax^2$. W części bez całki mamy $a=0$. Współczynnik to dokładnie

$$
\sum_{k=0}^{\min(i,j)}
\frac{(-1)^{i+j-k}d^{i+j-2k}q^k}{(i-k)!(j-k)!k!}.
$$

## 3. Lemat o mnożeniu macierzy współczynników (B5–B7)

Przechodzimy do $C=PAP$, $P_{ii}=\sqrt{i!}$. W tej skali $e^{-uv}$ odpowiada $J=\operatorname{diag}((-1)^i)$. Mnożenie przez $u$ odpowiada lewemu mnożeniu przez $S_{i+1,i}=\sqrt{i+1}$, z zerami poza podprzekątną. Mnożenie przez $v$ odpowiada prawemu mnożeniu przez $S^{\mathsf T}$. Ucięcie jest dokładne, bo potęgi nie maleją. Niech $R=\|S\|_2=\sqrt{r-1}$.

**Lemat.** Dla dowolnego rzeczywistego $b$ i $a\ge0$ mnożnik $e^{-a(B+u)(B+v)}$ działa na tak zapisanej macierzy $X$ z oszacowaniem w normie spektralnej

$$
\|\mathcal M_a(X)\|_2\le e^{-a d}\|X\|_2,\qquad
d=2b^2-(|B-2b|+R)^2.
\tag{3}
$$

**Dowód.** Dla $Q=B+u$ wprowadźmy
$f_k(u)=e^{ab^2/2-abQ}\sqrt{a^k/k!}(Q-b)^k$ (dla $k=0$ współczynnik wynosi 1).
Rozwinięcie wykładnika daje $\mathcal M_a(X)=\sum_k(-1)^k f_k(S)X f_k(S)^{\mathsf T}$. Dla $|u|\le R$ zachodzi

$$
\sum_k |f_k(u)|^2=\exp(a(|Q-2b|^2-2b^2))\le e^{-ad}.
$$

Przeniesienie tego oszacowania na **wiersz** operatorów ma znaczenie. Dla $r>1$ niech $U=S/R$, $D=(I-U^*U)^{1/2}$. Odwzorowanie $Vh=(DU^jh)_{j\ge0}$ jest izometrią przez teleskopowanie i $U^r=0$. Spełnia $VU=L^*V$ dla jednostronnego przesunięcia $L$. Zatem $f_k(S)=V^* f_k(RL^*)V$. Norma skończonego wiersza $[f_k(RL^*)]_k$ jest ograniczona przez supremum euklidesowej normy wiersza na okręgu. Istotnie, $L^*$ jest kompresją mnożenia przez $e^{-i\theta}$ do nieujemnych modów Fouriera, również dla każdej jego potęgi, a szeregi $f_k$ zbiegają jednostajnie. Stosujemy punktową nierówność Cauchy’ego i całkujemy. Dla $r=1$ wystarczy podstawienie zera. Iloczyn wiersza, macierzy blokowej z blokami $(-1)^kX$ i transpozycji wiersza ma normę co najwyżej $e^{-ad}\|X\|_2$, bo transpozycja zachowuje normę spektralną. Przejście do granicy jest dozwolone przez zbieżność szeregu wykładniczego z pochodnymi na zwartych zbiorach. To kończy dowód.

## 4. Jawny obszar niezerowości (B4–B8)

Przy $d>0$ z (3) mamy także $\Re B^2\ge d$ przez $\Re B^2-d\ge 2(\Re B-b)^2$. Niech $h_*(z)=1/z+1/(4z^2)$ dla $z>0$. Zastosowanie (3) do (2) na $J$, z $a=p-1$ oraz $a=p-1+pw$, daje

$$
\|C-J\|_2\le E(d)=\tfrac14 h_*(d)+
\sum_{n\ge2}(p+h_*(d)/4)e^{-(p-1)d}.
\tag{4}
$$

Dla $\Phi$ analogicznie, używając $1/s=\int_0^\infty e^{-as}\,da$, otrzymujemy

$$
E_0(d)=\frac3{2d}+\sum_{n\ge2}\left(p^2+\frac{3p}{2d}\right)e^{-(p-1)d}.
$$

Obie funkcje maleją. Dla $d=3/4$ mamy $h_*(d)/4=4/9$. Pierwszy wyraz sumy ma ograniczenie $(4+4/9)e^{-9/4}$, iloraz kolejnych jest najwyżej $(9/4)e^{-15/4}$. Dla $d=7/4$ ograniczenia dla $E_0$ wynoszą odpowiednio $(16+4\cdot6/7)e^{-21/4}$ i $(9/4)^2e^{-35/4}$. [Test wymierny](check_lambda_II.py) dowodzi $E(3/4)<0.95$ oraz $E_0(7/4)<0.99$.

Skoro $\|J^{-1}(C-J)\|_2<1$, cała droga $J+\tau(C-J)$ dla $0\le\tau\le1$ jest odwracalna. Także $|\det C|\ge(1-E)^r$ w pierwszym przypadku. Na osi rzeczywistej droga jest rzeczywista, więc znak to $\det J=(-1)^{r(r-1)/2}$. Biorąc $b=B/2$ na osi, mamy $d=Y/2-r+1$, co daje (1) i jego wersję dla $\Phi$.

Dla zespolonego $B$ wybór $b=\Re B/2$ daje $d=(\Re B)^2/2-(|\Im B|+R)^2$. Bardziej elastycznie, dla $B=|B|e^{i\theta}$, $|\theta|\le\theta_0<\pi/4$, można wziąć $b=|B|/(2\cos\theta)$. Wówczas $|B-2b|=|B|\,|\tan\theta|$ oraz

$$
d\ge |B|^2(1-\tan^2\theta_0)/2-2|B|R\tan\theta_0-R^2.
$$

To pokrywa ogon w każdym domkniętym podsektorze. Gdy $d\to\infty$, (4) dąży do zera również dla zmiennego $r$. Przy stałym $r$ i $x\to0$ w tym sektorze $A\to\operatorname{diag}((-1)^i/i!)$. Przy $\Re Y<0$ składniki szeregu $\Phi$ rosną, na $\Re Y=0$ dla $Y\ne0$ również nie zanikają. Nie twierdzimy, że mamy przedłużenie przez te promienie ani klasyfikację Stokesa dla innych reprezentacji.

**Granica metody.** Dla ustalonego rzeczywistego $x>0$ normy $\|C_r\|_2$ nie mogą być ograniczone niezależnie od $r$. Inaczej $|[u^i]K(u,0)|\le C/\sqrt{i!}$ dawałoby funkcję całkowitą. Tymczasem przy $u\downarrow-B$ na osi czynnik $(1+xu)^{-5/4}$ jest nieograniczony, a $\Psi(t+h(u))$ ma dodatnią dolną granicę. Ostatnie wynika z parzystości $\Phi$ i dodatniości na $[0,\infty)$, zob. [I §5](LAMBDA_I.md). Sprzeczność przez jednoznaczność przedłużenia. To wyklucza stały promień dla tej konkretnej kontroli normy. Nie dowodzi optymalności stałej 2 w (1) ani zera wyznacznika.

## 5. Mellin–Barnes dla całej macierzy (C1–C8)

Niech $P(Y)=\Psi(\frac14\log(Y/\pi))$. Parzystość $\Phi$ wynika z periodyzacji Gaussa w [I §5](LAMBDA_I.md). Dlatego $P(Y)+P(\pi^2/Y)=C_*=\int_{-\infty}^\infty \Phi(t)dt>0$. Przy $Y\to0^+$ mamy stałą plus resztę mniejszą co do modułu od dowolnej dodatniej potęgi $Y$.

Dla $\Re s>1/4$ bezwzględne całkowanie składników z §2 najpierw po dolnym końcu $Y$ daje

$$
\mathcal P(s)=\int_0^\infty P(Y)Y^{s-1}dY
=\frac{(2s-1/2)\Gamma(s+5/4)\zeta(2s+1/2)}{4\pi^{1/4}s}.
\tag{5}
$$

Rzeczywiście całka po $0<Y<y$ daje $y^s/s$, a suma po $p$ to $\sum n^{-2s-1/2}$. Bez korzystania z oszacowań dzeta na pionach można kontynuować całość. Niech $U(Y)=\Phi(\frac14\log(Y/\pi))$. Wtedy $s\mathcal P(s)=\tfrac14\int_0^\infty U(Y)Y^{s-1}dY$ przez części. Prawa strona jest całkowita. W każdym sektorze $|\arg Y|\le\eta<\pi/2$ funkcja $U$ maleje wykładniczo na końcu nieskończonym, na drugim przez $U(Y)=U(\pi^2/Y)$ i jednoznaczność holomorficzną. Wolno obrócić promień całki o $\operatorname{sgn}(\Im s)\eta$, gdyż łuki na obu końcach zanikają dla ustalonego $s$. Stąd w dowolnym skończonym pasie pionowym

$$
|s\mathcal P(s)|\le C e^{-\eta |\Im s|}.
$$

Jedynym biegunem całego iloczynu (5) jest $s=0$, o residuum $C_*$. Pozorne bieguny w $1/4$ i w $-5/4-k$ są usuwalne. Inwersja Fouriera dla $e^{c_0 u}P(e^u)$, $c_0>1/4$, daje po przedłużeniu do $|\arg Y|<\pi/2$

$$
A_{ij}=\frac{c}{2\pi i}\int_{\Re s=c_0}\mathcal P(s)Y^{-s}
 b_i(s)b_j(s)\,ds,\qquad
 b_i(s)=[u^i]e^{u/x}(1+xu)^{-5/4-s}.
\tag{6}
$$

Istotnie wspólne przesunięcie mnoży $Y$ przez $(1+xu)(1+xv)$, a mały polidysk zachowuje dodatni margines kątowy. Funkcje $b_i$ są wielomianami w $s$ ze współczynnikiem wiodącym $(-x)^i/i!$. Dla każdego ustalonego bloku poziome łączniki zanikają przez powyższe oszacowanie z $\eta>|\arg Y|$. Przesunięcie w lewo za 0 dodaje macierz $c C_* b_i(0)b_j(0)$. Reszta na pionie $\Re s=\sigma\ne0$ ma ograniczenie

$$
\frac{|c|}{2\pi}|Y|^{-\sigma}\int_{\mathbb R}
|\mathcal P(\sigma+i v)b_i(\sigma+i v)b_j(\sigma+i v)| e^{|v\arg Y|}dv .
$$

Jawnie zachowujemy zależność $c,b_i$ od $x$. Samo przesunięcie w prawo nie daje małego błędu po pomnożeniu przez $e^Y$. Do granicy w §4 użyliśmy (2). Dalsze poprawki wynikają z $H(z)=\sum_{k=0}^{N-1}(1/4)_{\underline{k}}z^{-k-1}+\mathcal R_N$, gdzie $|\mathcal R_N|\le |(1/4)_{\underline N}|/(\Re z)^{N+1}$ dla $N\ge1$. Jest to rozwinięcie $(1+w)^{1/4}$ z resztą Taylora pod całką §2.

**Operator i wyznacznik.** Dla $d\mu(s)=\mathcal P(s)Y^{-s}ds/(2\pi i)$ na pionie skierowanym w górę mamy faktoryzację $A=cVB$ przez $L^2(|\mu|)$, gdzie $Bz=\sum_{i<r}z_i b_i$ (tu $B$ lokalnie oznacza operator), $(Vh)_i=\int b_i h\,d\mu$. Oba operatory są ograniczone przez skończoność wszystkich momentów wariacji. Rozwinięcie wyznaczników i Fubini dają

$$
\det A=\frac{c^r x^{r(r-1)}}{r!\prod_{i<r}(i!)^2}
\int\prod_{a<b}(s_b-s_a)^2\prod_{a=1}^r d\mu(s_a).
$$

Kwadrat nie jest modułem do kwadratu. Wzór obowiązuje dla każdego skończonego $r$. Opcjonalnie przy ustalonym $x$ można wybrać $d_i=2^{-i}/(1+\|b_i\|_{L^2(|\mu|)})$ i zastąpić $b_i$ przez $d_i b_i$ dla wszystkich $i\ge0$. Wtedy obydwa operatory są Hilberta–Schmidta przez sumowalność kwadratów norm, iloczyn jest klasy śladowej i ma wyznacznik Fredholma po dodaniu identyczności. Taka waga jest pomocnicza i nie definiuje kanonicznego zespolonego rzędu.

**Interpolacja.** Przekątna z §4 odpowiada residuom $\Gamma(s)$ w $s=-k$, co wynika z $\Gamma(1)=1$ i rekurencji gamma. Całkowite funkcje $e^{\pm i\pi z}/\Gamma(1+z)$ oraz ich sumy z $\sin(\pi z)h(z)$ dla całkowitych $h$ dają te same dane. Nawet przy równaniu $(z+1)D(z+1)=-D(z)$ można mnożyć przez funkcję całkowitą okresu 1 równą 1 w zerze. Jednoznaczność wraca np. po żądaniu, by $e^{-i\pi z}\Gamma(1+z)D(z)$ było ograniczone w $0\le\Re z\le1$ przy tej rekurencji i $D(0)=1$. Iloraz w tej normalizacji przedłuża się okresowo i jest stały z twierdzenia Liouville’a. To dodatkowe założenie o wzroście.

Klasyczne definicje i inwersja użyte w §§2 i 5: [DLMF 8.2](https://dlmf.nist.gov/8.2), [DLMF 2.5](https://dlmf.nist.gov/2.5), [DLMF 5.2](https://dlmf.nist.gov/5.2).
