# Alfa XXXI · dokładna transformata i odcinek przy zerze

16 grudnia 2026 · [Stan badań](STATUS.md) · [Geometria](ALFA_XXX.md) · [Drugi zakres i złożenie](ALFA_XXXII.md) · [Testy](check_alfa_xxx_xxxii.py)

**Lemat XXXI.1 do audytu.** Dla jednej wagi z [XXVI](ALFA_XXVI.md) nie istnieje ciąg zer $T_{p,m}(t)=0$ z $q=m/2\to\infty$, $\lambda_q=p/q\to\lambda\in(1,2)$ oraz $\varepsilon_q\to0$. Kluczowe są droga siodłowa o nachyleniu zależnym od argumentu $w$ i porównanie błędu ucięcia z oszacowaniem (30.8). W §§1–2 obejmujemy także $\varepsilon_q\to e>0$ do zastosowania w [XXXII](ALFA_XXXII.md).

## 1. Dane, dokładne momenty i sposób użycia lematu macierzowego

Niech $a_1,b_0>0$, $c\in\mathbb R$, $P_1>0$ na $[1,\infty)$ będzie rzeczywistym wielomianem stopnia $n_1$ o współczynniku wiodącym $c_1$, $k\ge2$ ustalone całkowite. Ustalamy oznaczenia

$$
\begin{gathered}
f(t)=e^{ct^k}P_1(e^{b_0t^k})\exp(-a_1e^{b_0t^k}),\quad
g_m=I^mf,\quad Ih(t)=\int_t^\infty h(v)\,dv,\\
T_{p,m}=(-1)^{p(p-1)/2}\det[g_m^{(i+j)}]_{i,j=0}^{p-1},\qquad
a_1 e^L=q\varepsilon,\quad \varepsilon=\varepsilon_q=\frac1{kL(1-\theta)},\\
T_0=(L/b_0)^{1/k},\qquad t=\theta T_0,\quad 0\le\theta<1,\quad
\nu=c/b_0+n_1,\quad N_0=c_1 e^{\nu L},\\
h(x)=f(t+(T_0-t)x)/N_0,\quad
z=L((\theta+(1-\theta)x)^k-1),\quad
x=1+\varepsilon H_L(z),\quad
H_L(z)=kL((1+z/L)^{1/k}-1).
\end{gathered}
$$

Równanie na $L$ przy ustalonym $q,\theta$ ma jedno rozwiązanie dodatnie, rosnące w $\theta$ do nieskończoności. Wobec tego $t$ przebiega całą półoś. Przy $\varepsilon$ ograniczonym z góry mamy $L=\log q+O(\log\log q)$, $q\varepsilon\gtrsim q/\log q$. Na dodatniej półosi $\int_0^\infty h(x)\,dx\le q^{C_0}$ przez całkowalność $f$ i $(T_0-t)^{-1}=kL\varepsilon/T_0$.

Przedłużmy $h$ na lewo od zera funkcją $B(x)$ równą tam wielomianowi lub funkcji wymiernej bez biegunów na tej półosi, o takim samym rozwinięciu w zerze do stopnia $N-1$, gdzie $N>2p-2-m$. Dla $\Re w>0$ kładziemy

$$
\mathcal L(w)=\int_{-\infty}^0 e^{qwx}B(x)\,dx+\int_0^\infty e^{qwx}h(x)\,dx,
\quad W(w)=\sqrt{\frac{q}{2\pi\varepsilon}}w^{-m}\mathcal L(w),\quad
M_{ij}=\int_{\Re w=c_0} w^{i+j}W(w)\frac{dw}{2\pi i},\quad c_0>0.
$$

Pion jest skierowany w górę. Jak w [XVIII §6](ALFA_XVIII.md) dokładnie

$$
g_m^{(i+j)}(t)= N_0 (T_0-t)^m q^{1-m}\sqrt{2\pi\varepsilon/q}
(-q/(T_0-t))^{i+j}M_{ij}. \tag{31.1}
$$

Istotnie po $m$ całkowaniach z prawej przedłużenie daje te same wartości i pochodne w zerze do żądanego rzędu. Transformata dostaje czynnik $(qw)^{-m}$, a przy odwróceniu Fouriera każda pochodna daje $-qw$ i zmiana zmiennej daje $q$. Zgodność pierwszych $N$ współczynników i $N+1$ całkowań przez części na obu półosiach dają przy ustalonym $q$ zanik $O_q(|w|^{-N-1})$ dla $\mathcal L$ na pionie. To uzasadnia odwrócenie również dla największego momentu.

Stosujemy [XXX](ALFA_XXX.md) z $e=\lim\varepsilon_q$ oraz oznaczeniami $A_q,K_q^{\rm arc},G_q,\ell_q,D_q$. Dokładny potencjał i amplituda są dane przez

$$
\begin{aligned}
z_0&=\log w+\log H_L'(z_0),\\
V_q&=2\log w-w-\varepsilon\big(w H_L(z_0)-e^{z_0}\big),\\
f_0(w)&=\frac{\exp(\nu z_0) H_L'(z_0)}
{\sqrt{w(H_L'(z_0)-H_L''(z_0))}} .
\end{aligned}
$$

**Wystarczą dwa oszacowania** na dokładnie zdeformowanej drodze momentów.

**Część skończona.** Na głównym łuku z **krótkimi stałymi** wyjściami, razem oznaczonych przez $\Sigma_q$, w stałym otoczeniu mamy

$$
W=e^{-q V_q}(f_0+O((q\varepsilon)^{-1/5})). \tag{31.2}
$$
**Ogon.** Na pozostałych półprostych $\Gamma_q$ od końców obcięcia zachodzi

$$
\int_{\Gamma_q} \sqrt{q/(2\pi\varepsilon)}\,
        e^{qD_q(w)}|\mathcal L(w)|\,|dw|\le e^{-c_* q}. \tag{31.3}
$$

Wówczas [XX §3](ALFA_XX.md) daje odwracalność macierzy na $\Sigma_q$. Pierwiastek w $f_0$ kontynuujemy z dodatniej półosi, więc $f_0$ ma granicę $w^{\nu-1/2}$ bez zer. Dokładna amplituda jest holomorficzna i dodatnia na rzeczywistym przecięciu przez symetrię i (31.2). Z XXX mamy stałe karty i dodatni zapas kąta. Na środkowej części wykresy w kącie są regularnymi krzywymi w płaszczyźnie. Można je podzielić na skończenie wiele zwykłych wykresów po obrocie. W [XXIII §§1, 3](ALFA_XXIII.md) wystarczają ograniczone pochodne, dolna granica ilorazu cięciwy do długości i rozdzielenie fragmentów poza wspólnymi końcami. W karcie środkowej łuku z XXX pochodna radialna zastępuje poziomą pochodną w dowodzie dodatniej pochodnej normalnej. Na $\Gamma_q$, łącznie z końcami obcięcia, odległość od głównego łuku ma dodatnie minimum. Z (23.3) jądro po normalizacji jest tam $O_{\log}(1)$, czyli ograniczone przez stałą potęgę logarytmu. Po rozwinięciu aktualizacji z XX §4 i nierówności Hadamarda różnica ilorazu wyznaczników od 1 ma moduł najwyżej

$$
\sum_{j\ge1}\frac{j^{j/2}}{j!}\big(C(\log q)^C e^{-c_*q}\big)^j=o(1).
$$

To wystarcza do wykluczenia zera w (31.1). Odwracalność mniejszego bloku nie występuje w tym kroku.

## 2. Przejście przez siodło przy dużym argumencie

Niech $w$ przebiega ustalony zwarty zbiór poza zerem i ujemną półosią w górnej połowie płaszczyzny. Piszmy $\psi=\arg w$, $0\le\psi\le\psi_*<\pi$ i $l=\tan(\psi/2)$. Przy $z=z_0+s$ różnica fazy w nawiasie w definicji $V_q$ i jej wartości siodłowej to

$$
wH'_L(z_0)(s+1-e^s)+O(|w|\,|s|^2/L)
$$

dla $|s|\le c L$ z małym ustalonym $c$. Prowadzimy drogę

$$
s=t'-i\min(l t',\psi),\qquad -S\le t'\le R_1. \tag{31.4}
$$

Dla $l=0$ jest to prosta rzeczywista. Dla $l>0$ punkt załamania $\psi/l$ jest oddzielony od zera i nie większy od 2. Pokażemy spadek w fazie granicznej

$$
F(t')=\Re(e^{i\psi}(s+1-e^s))\le -c_1\min((t')^2,|t'|) .
$$

Przed załamaniem mamy $F=t'+\cos\psi-e^{t'}\cos(\psi-l t')$, bo $\cos\psi+l\sin\psi=1$. Dla $0\le t'\le\psi/l$ współczynnik $\cos v+l\sin v$ przy $v=\psi-lt'$ jest co najmniej 1 przez wzór $\cos(v-\psi/2)/\cos(\psi/2)$. Stąd $F'\le1-e^{t'}$. Po załamaniu $F'=\cos\psi-e^{t'}$. Dla $t'=-u$, $0\le u\le1+\cos\psi$, mamy $\psi\le v\le\psi+\sin\psi\le\pi$, więc współczynnik jest najwyżej 1 i $F'\ge1-e^{t'}$. Dla większego $u$ wystarcza $F\le-u+\cos\psi+e^{-u}\le e^{-u}-1$, a przy $u\ge4$ mamy $F\le-u+2$. To daje oszacowanie, również przy $\psi=0$ bez załamania.

Bierzemy $R_1>2$ duże i stałe. Po prawej wracamy pionowo w $z$ do osi rzeczywistej przy $\Re z=\Re z_0+R_1$. Wysokość jest $O(1/L)$, bo $\Im z_0=\psi+O(1/L)$. Na tym pionie i dalej w prawo $-e^{\Re z}/2$ wystarcza do spadku względem siodła po zwiększeniu $R_1$, gdyż $0\le H_L(z)\le z$ dla rzeczywistego $z\ge0$. Na całym pozostałym odcinku z (31.4) zachowujemy ścisły spadek z mniejszą stałą dla dużego $q$ i dostatecznie małego $S/L$. Rzeczywiście $H'_L(z_0)=1+O(1/L)$, a dla $t'\le-1$ błąd kwadratowy dzielony przez $|t'|$ jest $O(S/L)$. W pobliżu zera oba błędy są $O((t')^2/L)$.

Na tej drodze amplituda w zmiennej $z$, po wyjęciu wykładnika i $\varepsilon$, to
$H_L'(z)e^{\nu z}P_1(e^{L+z})/(c_1 e^{n_1(L+z)})$. Na lewym odcinku kosztuje co najwyżej potęgę $q$ dla $|\Re z|\le L/2$. Na prawym ogonie jest pochłaniana przez spadek. W oknie $|t'|\le(q\varepsilon)^{-2/5}$ błąd wykładnika w przybliżeniu kwadratowym jest $O((q\varepsilon)^{-1/5})$, a iloraz wielomianowy wynosi $1+O(e^{-L})$. Poza oknem zachodzi spadek co najmniej $c(q\varepsilon)^{1/5}$ w pełnym wykładniku. Ponieważ $e^{i\psi}(1-il)^2=1+l^2$, całka Gaussa z orientacją rosnącego $t'$ daje dokładnie pierwiastek w $f_0$. Tym samym od początku (31.4) do nieskończoności otrzymujemy wkład (31.2) z podanym błędem. Pozostaje połączyć początek tej drogi z dokładną lewą całką. Dla dolnej połowy wszystkie konstrukcje odbijamy.

## 3. Jedno ucięcie Taylora przy $\varepsilon\to0$

W dalszej części przyjmujemy $e=0$, $d=\lambda-1\in(0,1)$, $A=-2d+2i\sqrt{1-d^2}$. Piszmy $u=\Re w$. Na każdej ustalonej mniejszej tarczy $|x|\le r_1<1$ mamy

$$
\sup |h(x)|\le e^{o(q)}. \tag{31.5}
$$

Jest to (26.3). Dokładniej $|\theta+(1-\theta)x|\le1-(1-\theta)(1-r_1)$, zatem $|e^z|\le \exp(-(1-r_1)/(k\varepsilon))$, a pozostałe czynniki kosztują $\exp(O(L))$.

Parametry dobieramy w następującej kolejności. Z (30.8) na łuku granicznym $K$ i górnym promieniu $w=v A$, $v\ge1$, oraz odbiciu wybieramy $\gamma>2d$ bliskie $2d$ i $r_1<1$ bliskie 1 tak, by

$$
D(w)+E(w)\le-c_2,\qquad
E(w)=\gamma\left(\log\frac{\gamma}{r_1|w|}-1\right),\qquad c_2>0. \tag{31.6}
$$

Wystarcza ciągłość na $K$. Na promieniu po zwiększeniu współczynnika pochodna po $\log|w|$ jest jeszcze mniejsza niż w XXX §5. Ponadto dla $r_0<r_1$ dostatecznie bliskiego 1 mamy

$$
D(w)-r_0|w|\le-c_3<0. \tag{31.7}
$$

Na $K$ korzystamy z $D=-u$ i $\arg w$ oddzielonego od $\pm\pi$. Na promieniu $D+u=\Re\varphi\le0$, a $u=-d|w|$, więc wystarcza $r_0>d$. Możemy wybrać $r_1$ od razu dostatecznie duże. Na ustalonej części skończonej te osłony z mniejszymi stałymi obowiązują dla dokładnych danych przez zbieżność z XXX. Dla dużego modułu na dokładnych wyjściach działają z (30.7) i $\gamma>2d$, z zapasem $c_4(1+\log|w|)$ po ustaleniu dużego promienia.

Przyjmijmy $N=\lfloor\gamma q\rfloor$ i $B$ równy wielomianowi Taylora $h$ stopnia $N-1$ w zerze. Zatem $N>2p-2-m$ dla dużego $q$. Na lewej półosi pierwsza całka w $\mathcal L$ to suma wyrazów $(-1)^j h^{(j)}(0)/(qw)^{j+1}$. Jest to również całka z $e^{qwx}B(x)$ po promieniu od nieskończoności do 0, $x=-t'e^{-i\psi}$, z dowolnym $w\ne0$, $\psi=\arg w$. Wynika to bezpośrednio z całki gamma dla jednomianów. W szczególności na całym promieniu $wx=-|w|t'$.

Na odcinku $0\le t'\le r_0$ zastępujemy $B$ przez $h$, a część $t'\ge r_0$ odkładamy. Z (31.5) koszt bezwzględny obu błędów razem jest ograniczony przez

$$
e^{o(q)}
\left(e^{-q r_0 |w|}+
 \frac{N!}{r_1^N(q|w|)^{N+1}}\right). \tag{31.8}
$$

Istotnie na pierwszym odcinku reszta ma moduł $\le e^{o(q)}(t'/r_1)^N/(1-r_0/r_1)$. Na pozostałej części $|B|\le N e^{o(q)}(1+(t'/r_1)^N)$ po oszacowaniu każdego współczynnika na okręgu promienia $r_1$. Całkujemy z wagą $e^{-q|w|t'}$ przy $|w|$ oddzielonym od zera. Drugi wyraz w (31.8) jest co najwyżej $\exp(q E(w)+o(q))$ jednostajnie, bo $N+1\ge\gamma q$ i wzór Stirlinga daje koszt zaokrąglenia $O(\log q)$ poza czynnikiem $|w|^{-N-1}$. Zatem po normalizacji z (31.3) obie reszty mają wykładniczy spadek także na nieskończonej części wyjść.

## 4. Pozostały odcinek i ogon

Po (31.8) zostaje zwykła całka z dokładnego $h$ od $x_b=-r_0e^{-i\psi}$ przez zero do dodatniej nieskończoności. Wykorzystujemy całkowitość $h$ i deformujemy tylko skończoną część. Na dowolnym ustalonym zwartym fragmencie dróg bierzemy w (31.4) $S=h_*/\varepsilon$ dla dostatecznie małego $h_*>0$. Ponieważ $1/(\varepsilon L)=k(1-\theta)\le k$, mamy wymagane małe $S/L$ i $S\to\infty$. Współrzędna lewego końca to

$$
x_-=1+\varepsilon H_L(z_0-(1-il)S)
=1-(1-il)h_*+O(h_*^2)+O(\varepsilon).
$$

Stąd $|x_-|\le1-h_*/2$ oraz $\Re(w x_-)\le u-c h_*$, gdyż $\Re(w(1-il))=|w|$. Łącząc $x_b$ z $x_-$ odcinkiem, pozostajemy wewnątrz ustalonego koła o promieniu mniejszym od 1. Na całym odcinku przez liniowość części rzeczywistej i (31.5) koszt jest co najwyżej

$$
\exp\left(q\max(-r_0|w|,u-c h_*)+o(q)\right).
$$

Na $K$ i przy obu końcach (31.6)–(31.7) dają $E(w),-r_0|w|\le u-c'$ dla pewnego $c'>0$. Nierówności trwają w stałym otoczeniu głównego łuku z **dostatecznie krótkimi** wyjściami. Nie potrzebujemy tam definicji $D$ po obu stronach łuku. Porównujemy bezpośrednio z $u$. Ponieważ $\Re(w+\varepsilon(wH_L(z_0)-e^{z_0}))=u+o(1)$, wszystkie te składniki są względnie wykładniczo małe. Z §2 otrzymujemy (31.2) na $\Sigma_q$ i jej otoczeniu.

Na dowolnym ustalonym dalszym fragmencie wyjścia mamy $D_q+u\le-c''$ od miejsca obcięcia przez (30.6) i zbieżność. Wkład siodła jest po normalizacji wykładniczo mały z (30.6), odcinek do $x_-$ ma spadek przez poprzednie oszacowanie i (31.7), a błędy z (31.8) przez (31.6)–(31.7). To daje (31.3) na tej części. Nie używamy (31.2) dla całej transformaty daleko od łuku.

Dla $|w|$ powyżej ustalonej dużej stałej mamy $u\le-d |w|/2$ na dokładnych wyjściach. Zamiast drogi przez siodło łączymy $x_b$ prosto z $r_0$ i odtąd całkujemy po półosi. Na odcinku stosujemy (31.5), na półosi $\int_0^\infty h(x)\,dx\le q^{C_0}$. Oba wkłady są ograniczone przez $\exp(-q d r_0|w|/2+o(q))$. Wobec (30.7) i (31.8) dostajemy całkowalną majorantę po normalizacji, $\exp(-c q(1+\log|w|))$. Promień rozdziału można wybrać przed wyborem $h_*$ na pozostałej części skończonej. Ustalenie krótkich wyjść wymaga jedynie nierówności w otoczeniu $K$.

Wreszcie zmiana drogi w (31.1) jest dokładna. Przy ustalonym $q$ cała transformata jest holomorficzna poza zerem i ma zanik $O_{q,c_0}(|w|^{-N-1})$ dla $\Re w\le c_0$ przy dużym module, przez całkowanie przez części prawej całki i skasowanie pierwszych $N$ wyrazów. Na odcinkach poziomych domykających deformację przy wysokości $\pm Y$ koszt największego momentu to $O_q(Y^{2p-2-m-N})=o(1)$. Nowa droga i pion przechodzą przez dodatnią półoś i są homotopijne w płaszczyźnie rozciętej po ujemnej półosi. Wszystkie przesłanki §1 są spełnione, co daje lemat XXXI.1.
