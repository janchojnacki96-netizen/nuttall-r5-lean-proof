# Alfa XXVI · jeden składnik i oszczędność stałego procentu

16 grudnia 2026 · [G06 i G07](STATUS.md) · [Dwa składniki i więcej](ALFA_XXV.md) · [Lemat macierzowy](ALFA_XXIII.md) · [Testy](check_alfa_xxiii_xxvi.py)

**Twierdzenie XXVI.1 do audytu.** Niech $k\ge2$ będzie ustaloną liczbą całkowitą, $a_1,b_0>0$, $c\in\mathbb R$, a $P_1$ rzeczywistym wielomianem dodatnim na $[1,\infty)$. Dla

$$
f(t)=e^{ct^k}P_1(e^{b_0 t^k})\exp(-a_1 e^{b_0 t^k})
$$

istnieją $\eta_f>0$ i $r_f$ takie, że

$$
m_f(r)\le(2-\eta_f)r\qquad (r\ge r_f). \tag{26.1}
$$

To jednostronny wynik. Nie wyznacza największej możliwej $\eta_f$, granicy $m_f(r)/r$ ani jej istnienia. Dowód korzysta z kryterium Tody z [XVIII §2](ALFA_XVIII.md), geometrii skalarnej [XIX](ALFA_XIX.md)–[XXI](ALFA_XXI.md), XX.2 w wersji XXIII i zewnętrznych znaków [XXIV §5](ALFA_XXIV.md). Nie wymaga lokalnego testu dwóch siodeł, H3, ani (25.1).

**Różnica w metodzie.** Na wysokim pionie przy $\lambda=p/q>1$ występuje koszt $2(\lambda-1)\log |w|$ w wykładniku na jednostkę $q$. Osłona rzędu $\varepsilon$ w (19.7) nie wystarczy do (26.1). W przypadku jednej wagi możemy na całej początkowej części drogi zastosować $\lfloor\gamma q\rfloor$ całkowań przez części przy stałej $\gamma>0$. Po obcięciu prowadzimy obie półproste ukośnie w lewo. Daje to na pozostałym odcinku rzeczywistej całki stratę liniową w $|\Im w|$, bez czynnika $\varepsilon$. Trzeba uzasadnić tę zmianę również dla $\theta\to1$.

## 1. Który ciąg trzeba wykluczyć

Wystarczy wykazać istnienie $\delta_f>0$ i $m_0$, dla których $T_{p,m}(t)>0$ dla wszystkich $m=2q\ge m_0$ całkowitych, $1\le p\le(1+\delta_f)q$, $t\ge0$. Istotnie biorąc $m=\lceil 2r/(1+\delta_f)\rceil$ i stosując XXI §1 dostajemy (26.1) z dowolnym $0<\eta_f<2\delta_f/(1+\delta_f)$ od dostatecznie dużego rzędu.

Gdyby takiej pary stałych nie było, dla $j\to\infty$ istniałyby $m_j\ge j$, $p_j\le(1+1/j)q_j$ i punkt niedodatniego testu. Przez ścisły znak na dalekim ogonie i ciągłość możemy wybrać punkt zerowy. Pomijamy indeks $j$. Używamy normalizacji XXV §§2–3, zachowując tylko pierwszy składnik. W szczególności

$$
\zeta(x)=\theta+(1-\theta)x,\qquad z=L(\zeta(x)^k-1),\qquad
h(x)=\frac{f(T\zeta(x))}{c_1\exp(\nu_1 L)},\quad
T=(L/b_0)^{1/k},\quad t=\theta T .
$$

Oszacowania rzeczywiste z XXV §3 działają z zerową sumą pozostałych składników. Dostajemy na podciągu $\lambda=p/q\to\lambda_\infty\in[\lambda_{\min},1]$ z $\lambda_{\min}>0$, $\varepsilon\in[c'/\log q,E]$, $\varepsilon\to\varepsilon_\infty$ i $L\to\infty$.

Jeśli $\varepsilon_\infty>0$, mamy $\theta\to1$ oraz $\delta_+=o(\varepsilon)$ przy $\delta=\lambda-1$. Stosujemy pierwszy wiersz podziału z XXIV §5 i (21.4). Jeśli $\varepsilon\to0$, $\lambda_\infty<1$, to $\delta<-K_0\varepsilon$ od pewnego miejsca, więc stosujemy pierwszy lub drugi wiersz. W obu przypadkach potrzebne są jedynie $\delta_+\le\varepsilon/4$, graniczna zwartość i warunki na pierwszą wagę, bez parametru $B$. Wybór $\theta_1$ w XXIV §5 może rozpoczynać się od dowolnego $\theta_0\in(0,1)$, gdy nierówność na $\delta_+$ już zachodzi. Niezerowość pełnej macierzy wyklucza oba przypadki.

Zostaje wyłącznie

$$
\delta\longrightarrow0,\qquad \varepsilon\longrightarrow0. \tag{26.2}
$$

W dalszym dowodzie **nie ograniczamy ilorazu** $\delta/\varepsilon$. Właśnie to pozwoli przejść od ciągów do stałego procentu.

## 2. Jeden początek dla dokładnej transformaty i siodła

Dla $n=\lfloor\gamma q\rfloor$ z ustalonym małym $\gamma>0$ używamy dokładnej transformaty

$$
\mathcal L(w)=\int_0^\infty e^{qwx}h(x)\,dx+
 \sum_{l=0}^{n-1}\frac{(-1)^l h^{(l)}(0)}{(qw)^{l+1}},\qquad
W=\sqrt{\frac{q}{2\pi\varepsilon}}\,w^{-2q}\mathcal L .
$$

Ponieważ $n>2p-2-m$ od pewnego miejsca przez (26.2), XVIII §6 odtwarza wszystkie potrzebne pochodne. Funkcja $h$ jest całkowita. Dla dowolnego ustalonego $0<r_0<1$ mamy na $|x|\le r_0$

$$
|\zeta(x)|\le 1-(1-\theta)(1-r_0),\qquad
\Re z\le-\frac{1-r_0}{k\varepsilon},\qquad
\sup |h(x)|\le q^C\exp\left(q\varepsilon e^{-(1-r_0)/(k\varepsilon)}\right)
=\exp(o(q)). \tag{26.3}
$$

Dwa pierwsze wzory wynikają z nierówności trójkąta i $|\zeta|^k\le|\zeta|$. W ostatnim użyliśmy $\exp L=q\varepsilon/a_1$, $|\zeta|\le1$ i stałego stopnia wielomianu. Istotna jest możliwość użycia **modułu** $\exp(z)$ nawet przy ujemnym cosinusie. Dla szeregu nieskończonego mogłoby tam nie być zbieżności.

Na skończonej drodze $\Sigma$ z [XX §1](ALFA_XX.md) bierzemy wyjście $w=A+(-\kappa_1+i)(v-b)$ do stałej wysokości $V$, z $A=a+ib$. Przy (26.2) końce dążą do $\pm 2i$. Używamy ciągłości w trzech małych parametrach $\delta,\varepsilon,1/L$ bez rozwijania w $\delta/\varepsilon$. Na stałym obwodzie $V[0]\to 2\log w-w$ w normie analitycznej, gdyż $H(z)\to z$ na zwartych. Jakobian końców w XVIII §1 jest niezerowy. Z tego wynikają zbieżność kart, dodatnia pochodna pozioma na środkowej części łuku oraz ujemna część rzeczywista $\varphi$ na ustalonym ukośnym wyjściu, z osłoną $-c_V(v-b)^{3/2}$ przy końcu jak w XX §1. Kąt ma stały zapas dla ustalonego $\kappa_1>0$. Te argumenty korzystają z otwartych nierówności w punkcie bazowym.

Aby otrzymać (20.2) bez obcięcia w $x_1$, wybieramy małe stałe $h_*>0$ i początek drogi w zmiennej $z$ równy

$$
z_-=z_0(w)+(-1+i/10)h_*/\varepsilon .
$$

Prowadzimy ją jak w XX §1 od $s=-h_*/\varepsilon$ do $R_0$ według $z=z_0(w)+s-i\min(s,1)/10$. Ponieważ $1/(\varepsilon L)=k(1-\theta)\le k$, mamy $h_*/\varepsilon\le k h_* L$. Wystarczy wybrać $k h_*<\xi$ z tamtego dowodu. Jednostajnie dla dowolnego ustalonego $V$ obraz początku spełnia

$$
x_-=1+\varepsilon H(z_-)=1-h_*+i h_*/10+O_k(h_*^2)+O_V(\varepsilon).
$$

To konsekwencja osłony $H(z)=z+O_k(|z|^2/L)$ dla $|z|/L$ dostatecznie małego. Zmniejszając $h_*$ dostajemy $|x_-|\le1-h_*/2$, $\Im x_-\ge h_*/20$. W szczególności na całym odcinku od **zera** do $x_-$ działa (26.3) wraz z dyskami stałego promienia $r_*>0$.

Dla $w=u+iv$ na górnej połowie i w małym otoczeniu mamy $|w|\ge c_0>0$, $u\ge-u_*$ i $\Re(wx_-)\le u-c_*$ dla pewnych stałych $u_*,c_*>0$ niezależnych od dużego ustalonego $V$ po zmniejszeniu $u_*$. W tym paragrafie $c_*$ oznacza lokalny zapas. Istotnie $u-\Re(wx_-)=u(1-\Re x_-)+v\Im x_-$. Dla $u\ge0,v\ge0$ działa dolna granica modułu, a przy małym ujemnym $u$ mamy $v\ge c_0/2$. Przy osi rzeczywistej zostaje zapas przez ciągłość.

Po $n$ całkowaniach przez części na odcinku od zera do $x_-$ dolne wyrazy kasują dokładnie sumę w $\mathcal L$. Przez (26.3) i osłonę Cauchy'ego wyrazy w $x_-$ kosztują najwyżej $\exp(q(u-c_*)+o(q))$ dla $\gamma<r_*c_0/10$. Reszta kosztuje najwyżej

$$
\exp(q\max(0,\Re(wx_-))+o(q))\left(\frac{\gamma}{r_*|w|}\right)^n .
$$

Zatem przy $u_*<\gamma\log(10)/2$ oba koszty są wykładniczo mniejsze od skali $\exp(q(u+O_V(\varepsilon)))$. Na pozostałej części drogi obowiązuje dowód XX §1 z $B_1=0$. Dolny koniec $-h_*/\varepsilon$ dąży do $-\infty$. Na odcinku poza oknem gaussowskim koszty amplitudy są wielomianowe w $q$, a $q\varepsilon\gtrsim q/\log q$. Na dodatniej półosi $\exp(-q\varepsilon e^z)$ pochłania każdy ustalony stopień w $\exp z$. Otrzymujemy

$$
W=e^{-qV[0]}(\mathfrak f_1+O_{\log}(q^{-1/5})).
$$

Przejście na dolną połowę wynika przez sprzężenie. W całym argumencie $\mathcal L$ jest jedną i tą samą funkcją, więc XX.2 i (23.3) stosują się do dokładnej wagi na $\Sigma$.

## 3. Półproste po obcięciu

Wybierzmy stałą $0<d<u_*/4$ i $\kappa_1=d/V$. Od wysokości $V$ kontynuujemy tę samą prostą. Dla $V$ dostatecznie dużego, a następnie dużego $q$ z (26.2), mamy

$$
u(v)=a-\frac dV(v-b)\le-\frac{dv}{2V},\qquad v\ge V .
$$

Nachylenie może być tak małe, by na części skończonej obowiązywał warunek kąta z XX §1. Stałe w §2 ustalano przy $|u_-|\le u_*$ i $|w|\ge c_0$ przed wyborem $V$. Stałe w osłonie kart i w błędzie siodła po wyborze $V$ mogą od niego zależeć.

**Dokładność deformacji.** Przy ustalonym $q$ integrand jest holomorficzny poza zerem. Dla $\Re w\le1$ po $n+1$ całkowaniach przez części na $[0,\infty)$ dostajemy $\mathcal L(w)=O_q(|w|^{-n-1})$ jednostajnie, bo $\int_0^\infty e^{qx}|h^{(n+1)}(x)|dx<\infty$. Poziome odcinki na wysokości $R\to\infty$ mają długość $O(R)$, a ich wkład do każdego momentu jest $O_q(R^{2p-2-m-n})=o(1)$. Nowa droga tak jak pion przechodzi przez dodatnią półoś i pozostawia zero po lewej. Deformacja w całkach momentów jest więc dozwolona. Ocenę jednostajną po $q$ wykonujemy już na zmienionej drodze.

**Oszacowanie miary.** Na $[0,x_c]$, $x_c=1/2$, ponownie wykonujemy $n$ całkowań przez części z dyskami promienia $r_c=1/4$ z (26.3). Z góry wybieramy $\gamma<r_c c_0/10$ oraz $\gamma<r_c/10$. Wyrazy w zerze kasują sumę. W $x_c$ dostajemy czynnik $\exp(-qd x_c v/(2V))$ razy $\exp(o(q))$ z szeregu geometrycznego. Na $[x_c,\infty)$ wystarcza $\int_{x_c}^\infty |h(x)|dx\le q^C$ z dodatniej skali, całkowalności $f$ i $(T-t)^{-1}=kL\varepsilon/T$. Resztę po częściach szacujemy przez $n!\le n^n$. Zatem jednostajnie

$$
|\mathcal L(w)|\le \exp(o(q))\left[
 \left(\frac{\gamma}{r_c v}\right)^n+\exp(-qd x_c v/(2V))\right]. \tag{26.4}
$$

Po dodaniu normalizacji z XIX §1 dla $v\ge V$ mamy

$$
D(w)=\Re(2G-\ell-2\log w)\le 2\delta_+\log(2v)+o(1)+C/v.
$$

Istotnie $G-\lambda\log w=O(1/|w|)$ jednostajnie na zewnątrz stałego obwodu, a $\Re\ell\to0$ przez zbieżność parametrów. Stała $C$ jest niezależna od $V$. Dla $s=v/V\ge1$ i $b_*=d x_c/2$ ustalamy $V$ tak duże, by $C/V<\min(b_*/8,\gamma/8)$. W pierwszym wyrazie (26.4) mamy $n/q\ge\gamma/2$ i $\log(r_c V/\gamma)>1$. W drugim $s\ge1+\log s$. Ponieważ $2\delta_+\log(2V)=o(1)$ i $2\delta_+\log s$ można pochłonąć przez dowolną stałą dodatnią razy $\log s$, po zwiększeniu $q$ oba wykładniki na jednostkę $q$ są najwyżej

$$
-c(1+\log s)
$$

dla pewnego $c>0$. Strata obejmuje $\sqrt{q/(2\pi\varepsilon)}$ i wszystkie $\exp(o(q))$ powyżej. Całkując po obu półprostych otrzymujemy wariację $O(\exp(-c' q))$ z $c'>0$.

## 4. Wniosek i zastosowanie

Obie półproste są oddzielone od $K$ i dotykają końców obcięcia. Właśnie w tej sytuacji działa (23.3). Jądro jest na ich iloczynie ograniczone przez potęgę $\log q$. Przez aktualizację z XX §4 i nierówność Hadamarda iloraz pełnego wyznacznika i wyznacznika części skończonej wynosi $1+o(1)$. Mianownik jest niezerowy przez §2. Otrzymaliśmy sprzeczność z zerem testu, co wyklucza (26.2) i kończy dowód (26.1).

Dla $k=2$ porównajmy $f_1(t)=\exp(-\exp(t^2))$ oraz $f_2(t)=f_1(t)+b\exp(-4\exp(t^2))$ z dowolnym **ustalonym** $b>0$. Z (26.1) i (25.2) wynika

$$
\liminf_{r\to\infty}\frac{m_{f_2}(r)-m_{f_1}(r)}r\ge\eta_{f_1}>0.
$$

Także dla pierwszego składnika theta przy całkowitym $k\ge2$ mamy $P_1(Y)=\pi Y(2\pi Y-3)>0$ na $[1,\infty)$. Wniosek dotyczy więc porównania tego składnika z parą lub pełną sumą w tym zakresie. Nie wolno zamieniać granic $b\downarrow0$ i $r\to\infty$ na podstawie tego dowodu.

**Co pozostaje.** Potrzebna jest niezależna kontrola istnienia wspólnej drogi i norm z XXIII, osłony (26.3) w deformacji siodłowej i przejścia od (26.4) do wszystkich momentów. Kolejnym problemem matematycznym jest dolna granica dla pojedynczej wagi. Ujemnego świadka z XXV nie ma już skąd wziąć, ponieważ brakuje drugiego siodła. Wynik nie dostarcza stałego procentu dla pełnej theta ani dla $k=1$.
