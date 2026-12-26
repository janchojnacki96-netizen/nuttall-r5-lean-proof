# Lambda XI. Rozdzielenie faz w skończonym bloku Tody

26 grudnia 2026 · Λ.F9 i Λ.H6 · projekt dowodu do recenzji

[Poprzedni krok](LAMBDA_X.md) · [Test skalarny i suma po potęgach liczb pierwszych](LAMBDA_XIb.md) · [Kontrola](check_lambda_XI.py)

**Wynik w skrócie.** W normie z X kontrolujemy bez RH średnią odpowiednio małych potęg strat przez potęgę logarytmu. Po zmniejszeniu czasu stukrotnie kontrolujemy nawet zwykłą średnią. Maksimum nadal jest otwarte. Pokazujemy, co się dzieje z każdą ustaloną pozycją od najgorszej. Dokładna theta pozwala wybrać fazę niezależnie dla każdej z dowolnie wielu ustalonych par. W takim teście inne pary nie mogą skompensować jednej wybranej. Oszacowanie maksimum wymaga więc dodatkowej własności theta.

## 1. Którą stratę mierzymy

Niech $L=\log R$, $k=\lfloor R/(2L)\rfloor$, $m\sim2R$, $a=k/1000$. Używamy drogi
$$
U=\sqrt{kt}=\alpha L,\qquad t=U^2/k,\qquad 0<\alpha\le1
$$
ze stałym $\alpha$. Tu $\alpha$ określa wyłącznie czas. Jądro jest zawsze pełnym jądrem Nuttalla. W X §8.3 mamy $\alpha=1$.

Z [X §§1 i 4](LAMBDA_X.md) bierzemy rzeczywistą przestrzeń $g(z)=e^{-tz^2/2}P(-z^2)$, $\deg P<k$, z normą $L^2(\mathbb R)$, oraz formy
$$
 B(g)=\sum_{\Re w>0}g(w)^2,\qquad
 \widetilde B(g)=-\frac1{2\pi}\Im\int_{-a}^a
      \frac{A_m'(x+2i)}{A_m(x+2i)}g(x+2i)^2\,dx .
$$
Tutaj $A(z)=\xi(1/2+iz/2)/\xi(1/2)$, $A_m$ to obcięcie Taylora do stopni poniżej $m$ z X (4), a $w=2\gamma-2i(\Re\rho-1/2)$ dla zera $\rho$ dzeta o rzędnej $\gamma$. Liczymy z krotnościami. W normie form kwadratowych $\|\widetilde B-B\|\le e^{-c k}$ przez X (6). Wyniki dla $\widetilde B$ są zależne od tego oszacowania. Dla $B$ nie jest potrzebne.

Niech $\ell_1\ge\ldots\ge\ell_k\ge0$ oznaczają uporządkowane części ujemne wartości własnych $\widetilde B$ w bazie ortonormalnej. Część ujemna liczby $x$ to $\max(0,-x)$. W szczególności $\ell_1=\widetilde\epsilon$ z X. Dla $j\ge1$ połóżmy
$$
 b_j=\sup\big(\{0\}\cup\{b>0:\ \#\{w:\Re w>0,\ -\Im w\ge b\}\ge j\}\big).
$$
W tym jednym zliczeniu bierzemy **różne** punkty. Każda sprzężona para może dostarczyć co najwyżej jeden ujemny kierunek, niezależnie od krotności. Kres nie musi być osiągnięty. Mamy $b_1=d_* = 2\sup_\rho|\Re\rho-1/2|\le1$.

**Twierdzenie 1.** Dla każdego ustalonego $j$ mamy
$$
 \boxed{\displaystyle \lim_{R\to\infty}
 \frac{\log(1+\ell_j)}{\log R}=4\alpha b_j.}
 \tag{1}
$$
Ponadto dla dowolnych $j$ ustalonych różnych punktów z $-\Im w\ge b>0$ mamy dla dużych $R$
$$
 \ell_j\ \ge\ c_{\rm zb}\, R^{4\alpha b} L^{-b/2}.
 \tag{2}
$$
Próg i stała mogą zależeć od całego wybranego zbioru. Nie zakładamy jego oddzielenia od pozostałych wysokości. Przypadek $j=1$ w (1) zgadza się z X (8). W §5 podajemy bezwarunkowe oszacowanie zbiorcze dla rosnącej liczby indeksów.

**Związek z Deficytem i Todą.** Z [Deficytu I](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8a5e821aca448afb6df0efe987ed2c0c1dc8505/papers/deficit-asymptotics/Dowod_deficytu.tex) i [Tempa §9](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/4f68b1455c1f2d4760cdc8c66b77a19b42a832c0/papers/deficit-asymptotics/Tempo.tex#L399-L467) korzystamy w dwóch odrębnych miejscach. Zgodność zakresu pochodnych przy $2k\le2R-m$ jest warunkowa jak w X §4. Wnioski o samych formach działają dla dowolnego $m\sim2R$. Z Tempa przenosimy pomysł osobnego strojenia amplitudy i fazy. Tam reguluje się względną fazę dwóch wkładów siodłowych przy porównywalnych modułach. Tutaj mamy ciągły parametr fazy w rzeczywistym teście. Poniżej wyprowadzamy jego działanie od podstaw.

Dla $s>0$ dodanie $s\|g\|^2$ odpowiada zastąpieniu $h_{m,a}(t)$ w X §5 przez $h_{m,a}(t)+s\sqrt{\pi/t}$. Podczas różniczkowania $s,m,a$ są zamrożone. Dodatniość wszystkich kolejnych wyznaczników $\tau_i$ do $k$ jest równoważna $\ell_1<s$ przez kryterium Sylvestera. Zachodzi $\tau_{i+1}\tau_{i-1}=\tau_i\tau_i''-(\tau_i')^2$. Gdy żaden z tych wyznaczników nie jest zerem, liczba zmian znaku od $\tau_0=1$ do $\tau_k$ jest dokładnie $\#\{j:\ell_j>s\}$, bo ilorazy $\tau_i/\tau_{i-1}$ są elementami diagonalnymi eliminacji przez kongruencję. Dla wyjątkowego $s$ liczbę tę odzyskujemy jako granicę z prawej, gdyż każdy wyznacznik jest wielomianem w $s$ z dodatnim współczynnikiem wiodącym.

## 2. Pełna theta usuwa wszystkie inne punkty

Piszemy $q=\pi e^{4v}$ oraz
$$
 \Theta(v)=e^v\sum_{n\ge1} n^2q(2n^2q-3)e^{-n^2q},\qquad
 \theta(v)=\frac{\Theta(v)}{\int_{\mathbb R}\Theta}.
$$
Z [I](LAMBDA_I.md) i [VI §1](LAMBDA_VI.md) mamy parzystość, dodatniość, $\int\Theta=\xi(1/2)/4$ oraz
$$
 A(z)=\int_{\mathbb R}\theta(v)e^{izv}\,dv,\qquad
 \theta(v)\asymp\exp(9|v|-\pi e^{4|v|}).
 \tag{3}
$$
Porównanie po prawej na dodatniej półosi wynika z wydzielenia $n=1$ i zbieżności $\sum n^4 e^{-\pi(n^2-1)}$. Po drugiej stronie trzeba użyć parzystości **pełnej** sumy.

Ustalmy zero $w$ funkcji $A$ o krotności $d$. Wprowadzamy
$$
 Q_w(z)=\frac{A(z)}{(z-w)^d},\qquad
 p_w(v)=(-i)^d e^{-iwv}\int_{-\infty}^v
       \frac{(v-s)^{d-1}}{(d-1)!}\theta(s)e^{iws}\,ds .
$$
Wtedy
$$
 Q_w(z)=\int_{\mathbb R}p_w(v)e^{izv}\,dv,\qquad
 |p_w(v)|\le C_w\theta(v).
 \tag{4}
$$
**Dowód.** Dla $0\le j<d$ całki $\int s^j\theta(s)e^{iws}ds$ znikają przez krotność. Dla $v\ge0$ zastępujemy zatem całkę w definicji przez minus całkę od $v$ do nieskończoności. Po obu stronach idziemy od $v$ na zewnątrz o odległość $y\ge0$. Iloraz wartości theta jest przez (3) ograniczony przez
$$
 C\exp(9y-\pi e^{4|v|}(e^{4y}-1)).
$$
Po pomnożeniu przez $y^{d-1}e^y$ to nadal całkowalna majoranta niezależna od $v$. Tak samo zanikają pochodne potrzebne do całkowania przez części do rzędu $d-1$. Z $(i\partial_v-w)^d p_w=\theta$ dostajemy (4) przez całkowanie przez części. W punkcie $w$ ułamek ma wartość $A^{(d)}(w)/d!\ne0$. Pozostałe różne zera $A$ pozostają zerami $Q_w$.

## 3. Wybór fazy i przejście do skończonego bloku

Ustalmy $w=x-ib$, $x,b>0$. Oznaczamy $f^\#(z)=\overline{f(\bar z)}$. Przy $M>0$ kładziemy
$$
 c_w=\frac{i\,e^{-iMx+i t\Im(w^2)/2}}{Q_w(w)},\qquad
 f(z)=c_w e^{iMz} Q_w(z),\qquad
 G_w(z)= e^{-tz^2/2}\big(f(z)+f(-z)+f^\#(z)+f^\#(-z)\big).
$$
Jest to funkcja parzysta i rzeczywista na osi. Jedynie pierwszy składnik nawiasu przeżywa w $w$. Otrzymujemy
$$
 G_w(w)=i\,e^{Mb-t\Re(w^2)/2},\qquad
 B(G_w)=-2d\,e^{2Mb-t\Re(w^2)} .
 \tag{5}
$$
Tutaj i niżej $B$ oznacza też sumę na funkcjach, dla których jest bezwzględnie zbieżna. Na wszystkich innych czwórkach $G_w=0$. Usunięcie $i$ przed wykładnikiem w $c_w$ odwraca znak wkładu przy tym samym module. Przez Plancherela i (4) norma na osi jest ograniczona niezależnie od $M,t$. Na tym etapie funkcja nie musi należeć do badanego bloku.

**Obcięcie częstotliwości.** Weźmy
$$
 V=\tfrac14\log L+C_0,\qquad M=2U-V-1 .
$$
Dla dużego $R$ mamy $M>0$. Z (3)–(4) dla dostatecznie dużego stałego $C_0$ mamy
$\int_{|v|>V}|p_w(v)|e^{|v|}dv\le R^{-30}$ dla dużych $R$. Rzeczywiście po podstawieniu $y=e^{4|v|}$ zostaje ogon wielomianowej wagi razy $e^{-\pi y}$ od $e^{4C_0} L$. Zostawiamy $|v|\le V$ w każdym z czterech składników. Na $|\Im z|\le1$ błąd jest ograniczony przez $C_w R^{-30}e^M e^{-t(\Re z)^2/2}$. Jego norma na osi oraz norma $\ell^2$ na zerach są $O_w(R^{-20})$, bo $e^M\le R^2$, $1/t\le k$ i $\sum_{\Re w'>0}e^{-t(\Re w')^2}=O(t^{-2})$ przez zliczanie zer.

**Obcięcie stopnia.** Teraz występują tylko fale $e^{-tz^2/2}e^{iuz}$ z $|u|\le2U-1$, całkowane względem miar o ograniczonej wariacji. W rozwinięciu Hermite’a z X §8.2 odrzucamy stopnie od $2k$ w górę. Nieparzyste i tak znikają po dodaniu odbić. Dla $n\ge2k$ i $s=u^2/(2t)$ mamy
$$
 \frac{s}{n}\le(1-1/(2U))^2,\qquad
 e^{-s}s^n/n!\le \exp(-c n/U^2)
$$
z nierówności $1-y+\log y\le-(1-y)^2/2$ dla $0<y\le1$. Dla $s=0$ ogon jest zerowy. Współczynniki mają moduł $(\pi/t)^{1/4}(e^{-s}s^n/n!)^{1/2}$. Na mocy (9) z X norma $n$-tej funkcji Hermite’a na zerach jest co najwyżej wielomianem w $n$ razy $e^{C\sqrt n}$, gdyż $1/t\le k\le n$ i $t\le1$. Ponieważ $\sqrt k/U^2\to\infty$, suma norm pominiętych składników jest $O(e^{-c' k/U^2})$ zarówno na osi, jak na zerach. Otrzymujemy dopuszczalne $g_w$ z
$$
 \|g_w-G_w\|_2+\left(\sum_{\Re w'>0}|g_w(w')-G_w(w')|^2\right)^{1/2}
 \le C_w R^{-20}.
 \tag{6}
$$

Dla $j$ różnych wybranych punktów w dolnej prawej ćwiartce i rzeczywistych współczynników $a_\nu$ suma $\sum a_\nu G_{w_\nu}$ ma rozłączne wkłady na zerach. Jej norma na zerach jest co najwyżej $C_{\rm zb} R^2 |a|_2$, a na osi co najwyżej $C_{\rm zb}|a|_2$. Przez (6), Cauchy’ego–Schwarza i X (6) mamy
$$
 \widetilde B\left(\sum_\nu a_\nu g_{w_\nu}\right)
 =-2\sum_\nu d_\nu a_\nu^2 e^{2M b_\nu'-t\Re(w_\nu^2)}
       +O_{\rm zb}(R^{-18})|a|_2^2,\qquad b_\nu'=-\Im w_\nu .
$$
Dla dużych $R$ jest to forma ujemnie określona względem $a$, co dowodzi też liniowej niezależności. Gdy $b_\nu'\ge b>0$, mamy $e^{2Mb}=c_b R^{4\alpha b}L^{-b/2}$. Z zasady minimaksu i ograniczenia normy na osi dostajemy (2).

## 4. Górna granica dla każdej pozycji

Dla $w=x-ib$ z $x,b>0$ i krotnością $d$ dokładny wkład pary wynosi
$$
 2d\big((\Re g(w))^2-(\Im g(w))^2\big).
 \tag{7}
$$
Nałożenie warunku $\Im g(w)=0$ kosztuje co najwyżej jeden wymiar rzeczywisty. Nałóżmy go dla wszystkich punktów z $-\Im w>b_j$ w tej ćwiartce. Jest ich najwyżej $j-1$ przez definicję kresu.

Poniższy szacunek działa też dla $1\le U\le L$, gdy $t=U^2/k$. Odrzucamy ogon $\Re w>2T$ dla $T=20k/U$, którego norma jest $O(e^{-c k})$. Rzeczywiście $\sqrt t\Re w>40\sqrt k$, więc estymata funkcji Hermite’a z X §§3–4 działa jednostajnie przy $|\Im w|\le1$. Daje $|g(w)|\le C\sqrt k\,t^{1/4} e^{-t(\Re w)^2/4}\|g\|_2$. Sumujemy przez lokalne zliczanie zer $O(\log(e+x))$ na przedziale jednostkowym o początku $x$. To zliczanie wynika z różnicy dwóch wzorów na $N$ z [VII §3](LAMBDA_VII.md).

Dla $0\le b\le1$ weźmy koła o promieniu $1/U$ wokół pozostałych punktów z $|\Im w|\le b$. Krotność pokrycia z uwzględnieniem krotności zer wynosi $O(L)$. Z nierówności średniej dla $|g|^2$ i oszacowania przesunięcia z X §8.1 mamy
$$
\begin{aligned}
 \sum_{\substack{0<\Re w\le2T\\|\Im w|\le b}}|g(w)|^2
 &\le C U^2 L \int_{-b-1/U}^{b+1/U}\|g(\cdot+iy)\|_2^2\,dy\\
 &\le C U^2 L \int_{-b-1/U}^{b+1/U} e^{t y^2+4U|y|}dy\,\|g\|_2^2
 \le C U L e^{4bU}\|g\|_2^2 .
\end{aligned}
\tag{8}
$$
To poprawia czynnik przed wykładnikiem z X (9) na tej drodze. Po nałożeniu warunków z początku paragrafu i zastosowaniu minimaksu dostajemy
$$
 \ell_j\le C U L e^{4b_j U}+O(e^{-ck}).
$$
Razem z (2) dla każdego $0<b<b_j$ dowodzi to (1). Gdy $b_j=0$, wystarcza już granica górna. Wówczas nawet $\ell_j\le e^{-ck}$, gdyż po wyeliminowaniu najwyżej $j-1$ par zostają tylko nieujemne składniki dokładnej formy.

**Granica bez RH dla maksimum.** Z [Mossinghoffa, Trudgiana i Yanga, tw. 1.1](https://arxiv.org/pdf/2212.06867#page=2) oraz symetrii wszystkie punkty do $T<R$ spełniają dla dużego $R$
$$
 |\Im w|\le 1-\frac{2}{55.241\,L^{2/3}(\log L)^{1/3}} .
$$
Dla rzędnych poniżej 3 wystarcza skończoność zbioru i otwartość pasa. Przez (8) dla $U=\alpha L$ mamy
$$
 \ell_1\le C L^2 R^{4\alpha}
 \exp\left(-\frac{8\alpha}{55.241}
                 (L/\log L)^{1/3}\right).
 \tag{9}
$$
To poprawia oszacowanie z samego pasa, lecz nadal nie daje potęgi logarytmu.

## 5. Kiedy można udowodnić granicę logarytmiczną

**Twierdzenie 2.** Dla $U=\alpha L$ oraz $0<p\le1$, $8\alpha p<1$, zachodzi
$$
 \boxed{\displaystyle \frac1k\sum_{j=1}^k\ell_j^p\le C_{\alpha,p}L^p.}
 \tag{10}
$$
W szczególności przy $\alpha=1$ można wziąć $p=1/10$. Poza co najwyżej $O(k/L)$ wartościami własnymi straty są wówczas co najwyżej $L^{11}$. Przy $\alpha=1/10$ można wziąć $p=1$ i średnia strat jest co najwyżej $C L$. Zarówno (1), jak i kryterium zerowania z X obowiązują dla obu tych czasów.

**Dowód.** Rozważmy rzeczywisty funkcjonał $v_w:g\mapsto\Im g(w)$ i utożsammy go z wektorem w bazie ortonormalnej. Dla $0\le b\le1$ zachodzi
$$
 \|v_{x-ib}\|^2\le C U\min(1,b^2 U^2)e^{4b U}.
 \tag{11}
$$
Istotnie $|h(x)|^2\le 2\|h\|_2\|h'\|_2$ przez całkowanie pochodnej $|h|^2$. Dla $h=g(\cdot-iy)$, $0\le y\le1$, przesunięcie i normy pochodnych z X §8.1 dają $\|h^{(j)}\|_2\le C U^j e^{2Uy}\|g\|_2$ dla $j=0,1,2$. Stosujemy tam przesunięcie do $g^{(j)}$ stopnia wielomianowego najwyżej $2k-2+j$. Otrzymujemy oszacowanie punktowe dla $g$ i analogiczne z dodatkowym $U$ dla $g'$. Całkowanie $g'$ od osi, na której $g$ jest rzeczywiste, daje drugi wariant w (11).

Tworzymy dodatnią macierz $Q=\sum 2 v_w v_w^T$ po punktach $0<\Re w\le2T$, $-\Im w>0$ z powtórzeniami. Przez (7) mamy $\widetilde B\ge -Q-O(e^{-ck})\,{\rm Id}$. Dla $U=\alpha L$ uwzględniamy tu X (6). Stąd
$$
 \sum_j\ell_j^p\le \operatorname{tr} Q^p+O(k e^{-cpk})
 \le \sum_{w}(2\|v_w\|^2)^p+O(k e^{-cpk}).
 \tag{12}
$$
Ostatni krok widać, budując macierz z kolumnami $\sqrt 2 v_w$. Oba jej iloczyny z transpozycją mają te same niezerowe wartości własne. Na przekątnej macierzy Grama stosujemy wklęsłość $x^p$ do średnich wartości własnych z wagami równymi kwadratom współrzędnych wektorów własnych.

Niech $N(\sigma,T)$ zlicza z krotnościami zera z $\Re\rho>\sigma$ i $0<\gamma\le T$. Stosujemy oszacowanie Jutili z 1983 r. dla każdego ustalonego $0<\delta<1$ z [opisu Simoniča, wzór (3) i początek s. 2](https://arxiv.org/pdf/1910.08274#page=1).
$$
 N((1+b)/2,T)\le C_\delta\, T\log T\,e^{-(1-\delta)b(\log T)/2}.
 \tag{13}
$$
Wybieramy $\delta$ tak, by $4p\alpha<(1-\delta)/2$. Ponieważ $\log T=L-2\log L+O_\alpha(1)$, położenie $b(w)=-\Im w$ spełnia
$$
 \sum_w e^{4pU b(w)}
 =N(1/2,T)+4pU\int_0^1 e^{4pUb}N((1+b)/2,T)\,db
 \le C_{\alpha,p} T\log T .
$$
Istotnie całka po wyłączeniu $T\log T$ jest $O(1/L)$. Teraz (11)–(12) i $T\log T=O_\alpha(k)$ dają (10). Przy użyciu wyłącznie starszego twierdzenia Selberga w (13) wystarcza $32\alpha p<1$.

**Inne zakresy.** Poniższe dwa wzmocnienia odróżniają poprawę średniej od oszacowania ekstremum.

1. Przy $U=L$ mamy także
$$
 \frac1k\sum_j\ell_j^{1/6}\le C L^{14/3}.
 \tag{14}
$$
W istocie twierdzenie Inghama w [tym samym źródle, wzór (2)](https://arxiv.org/pdf/1910.08274#page=1) daje $N((1+b)/2,T)\le C T^{1-2b/(3-b)}(\log T)^5$. Ponieważ $2b/(3-b)\ge2b/3+2b^2/9$, mamy
$$
 e^{2bL/3}N((1+b)/2,T)\le C T L^5 e^{-c b^2 L}.
$$
Składnik $O(b\log L)$ w wykładniku pochłaniamy przez połowę zysku kwadratowego z kosztem $O((\log L)^2/L)$. Całkowanie daje $O(T L^{5-1/2})$. Mnożymy przez $2L/3$, przez $O(L^{1/6})$ z (11) i dzielimy przez $k$ z $T/k=20/L$. To daje (14). Dla każdego stałego $A>0$ najwyżej $O(k/L^A)$ strat przekracza $L^{28+6A}$.

2. Jeżeli $U\to\infty$ i $U=o(L)$, wtedy
$$
 \frac1k\sum_j\ell_j\le C U^2/L .
 \tag{15}
$$
Z X (6) korzystamy przy $kt=U^2\to\infty$. W (11) bierzemy $C U^3 b^2 e^{4bU}$. Całkując pochodną $b^2 e^{4bU}$ przeciw (13), dostajemy sumę wag $b(w)^2 e^{4U b(w)}$ ograniczoną przez $C T\log T/L^2$, bo $\log T\sim L$ i $\int_0^1 (2b+4Ub^2)e^{-c bL}db=O(1/L^2)$. Stąd (15). Przy $U=L^{1/3}$ średnia dąży do zera. Twierdzenie X (1) wymaga kontroli największej straty. Dla tej wolniejszej drogi używamy X (1), nie wzoru XI (1) ze stałą $\alpha$.

## 6. Wniosek dla wykresu

Przy $U=L$ mamy ścisłą kontrolę liczby zmian znaku w ciągu regularizowanych wyznaczników Tody. Na przykład przy $s=L^{11}$ ich liczba w sensie §1 jest $O(k/L)$. To stwierdzenie o blokach pomocniczych, bez przeliczenia na liczbę kolumn DNR. Już jedna zmiana wystarczy do utraty dodatniej określoności. Algebraicznie pojedyncza strata $R^{4b}$ z $0<b<1$ daje w (10) przy $p=1/10$ wkład $R^{0.4b}/k\to0$, choć sama przewyższa każdą potęgę $L$.

Pozostaje dowieść np. $\ell_1\le C L^A$ na nieograniczonym ciągu przy jednej stałej $\alpha>0$. Wtedy (1) wymusi $b_1=0$, [VIII (2)](LAMBDA_VIII.md) da $\lim_{v\downarrow0}v I(1/v)=0$, a [VI §1](LAMBDA_VI.md) da $D(n,r)>0$ dla wszystkich $n,r$. Ustalenie amplitudy i strojenie fazy pozwoliło wykazać (2) w przeciwnym kierunku. W [XI b](LAMBDA_XIb.md) sprowadzamy brakującą kontrolę do jednej funkcji rzeczywistej przy stałym czasie. [XI c](LAMBDA_XIc.md) wyjaśnia znaczenie dokładności wzoru theta.
