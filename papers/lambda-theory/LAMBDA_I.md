# Lambda I. Spirala, całkowanie i ostry próg dla drugiego rzędu

**Zakres.** Λ.A1–A7 i Λ.E1–E8. Podajemy dowody w jawnych klasach. Z [PR #241, G00 i G06](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/README.md) bierzemy definicje. Poniższe dowody nie zakładają twierdzeń o deficycie, R5 ani RH. Symbol $\Theta$ oznacza tu konkretnie jądro

$$
q(x)=\pi e^{4x},\qquad
\Theta(x)=e^x\sum_{n\ge1} n^2q(x)(2n^2q(x)-3)e^{-n^2q(x)}.
$$

Trzy wyniki dla pełnego szeregu są szczególnie przydatne.

1. Na konturze, na którym argument jądra pozostaje dodatni, całkowania są dobrze określone dla $\Re\lambda>0$. Na całej dodatniej półosi pierwotnej zmiennej występuje przeszkoda już dla pojedynczej eksponenty.
2. Dla dowolnych ustalonych $m,j$ dostajemy asymptotykę wyznacznika po $m$ całkowaniach. Surowe fazy rzędów 1 i 2 uniemożliwiają wspólną kontrolę sektorową dla $\Im\lambda\ne0$. Jawny czynnik usuwa tę przeszkodę na ogonie.
3. Dla $m=0$ wszystkie zera wyznacznika rzędu 2 na dostosowanym konturze odpowiadają rzeczywistym parametrom $0<\lambda<1/2$. Każdy taki parametr daje co najmniej jedno zero. Próg wypada dokładnie w punkcie Sry dla tej normalizacji.

## 1. Dziedziny i rachunek (Λ.A1–A5)

Pracujemy na pokryciu $t=e^w$, zapisując $w$ wraz z punktem. Dla holomorficznej $f$ na $U$ otwarta dziedzina kompozycji jest dana przez

$$
\Re\lambda>0,\qquad e^{\lambda w}\in U,\qquad
g_\lambda(e^w)=f(e^{\lambda w}).
$$

Jest to wystarczająca dziedzina wspólnej holomorficzności, bez roszczenia maksymalności. Dla $e^{-x}$ można wziąć całe $U=\mathbb C$. Dla $\Theta$ wystarcza $\Re e^{4x}>0$, czyli suma pasów $|\Im x-k\pi/2|<\pi/8$, $k\in\mathbb Z$. Na zwartych podzbiorach szereg i każdą ustaloną pochodną ogranicza sumowalny ciąg postaci $C n^N e^{-cn^2}$, $c>0$. Dotyczy to deformacji Nuttalla przy $\lambda=1$ i Sry przy $\lambda=1/2$. Dla innego jądra, w szczególności dualnego, wymagana jest jego własna dziedzina $U$.

Przy $0<a\le t\le b<\infty$ wystarczy $\max(a^\alpha,b^\alpha)|\beta|\max(|\log a|,|\log b|)<\pi/8$ dla $\lambda=\alpha+i\beta$, bo $|\sin y|\le |y|$. Dla $\beta\ne0$ wartości $\Im(t^\lambda)=t^\alpha\sin(\beta\log t)$ przebiegają także przerwy między pasami, gdzie wyrazy szeregu nie dążą do zera. Żadne otwarte otoczenie rzeczywistej $\alpha$ nie wystarcza dla tego szeregu na całej półosi.

Zmiana $w\mapsto w+2\pi i k$ mnoży argument $f$ przez $e^{2\pi i k\lambda}$. Ustalenie logarytmu głównego oznacza ograniczenie do $|\Im w|<\pi$. Na pokryciu $P_\lambda w=\lambda w$, więc $P_\mu P_\lambda=P_{\mu\lambda}$ oraz $P_{1/\lambda}P_\lambda=I$ dla $\lambda\ne0$. W płaszczyźnie zastosowanie pośredniego logarytmu z odjęciem $2\pi i k$ daje dodatkowy czynnik $e^{-2\pi i k\mu}$ w argumencie końcowym. Te reguły dotyczą kompozycji określonych w rozważanych dziedzinach. Gdy $U$ jest symetryczna i $f(\bar x)=\overline{f(x)}$, sprzężenie zamienia parę $(\lambda,w)$ na $(\bar\lambda,\bar w)$.

Niech $E_t=t\partial_t$, $x=e^{\lambda w}$. Wtedy $E_t^k g_\lambda=\lambda^k(E_x^kf)(x)$ przez indukcję. Oznaczając przez $s,S$ liczby Stirlinga pierwszego rodzaju ze znakiem i drugiego rodzaju, mamy

$$
t^k g_\lambda^{(k)}=\sum_{\ell=0}^k
\left(\sum_{h=\ell}^k s(k,h)\lambda^h S(h,\ell)\right)x^\ell f^{(\ell)}(x).
$$

Wystarczy rozwinąć $t^k\partial_t^k=E_t(E_t-1)\cdots(E_t-k+1)$ i odwrotną zmianę bazy dla $E_x^h$. Macierz to $s\,\operatorname{diag}(\lambda^h) S$, jej odwrotność otrzymujemy przez $1/\lambda$. Zmiana bazy pojedynczej listy pochodnych wymaga dalszego argumentu, zanim użyje się jej jako kongruencji macierzy Hankela.

## 2. Kontur i regularizacja (Λ.A6–A7, Λ.E2–E3, E5–E7)

Niech $\nu=1/\lambda$, $\Re\nu>0$, $\gamma(x)=x^\nu$, $w=\nu\log x$ dla $x>0$. Tak wybrany kontur spełnia $\gamma(x)^\lambda=x$. Załóżmy, że $f$ jest holomorficzna w otoczeniu dodatniej półosi, ograniczona przy $0^+$ i $\int_1^\infty y^N|f(y)|\,dy<\infty$ dla wszystkich całkowitych $N\ge0$. Dla $m\ge1$ połóżmy

$$
G_m(\gamma(x))=\frac1{(m-1)!}\int_x^\infty
 (\gamma(y)-\gamma(x))^{m-1} f(y)\gamma'(y)\,dy,
\qquad G_0(\gamma(x))=f(x).
\tag{1}
$$

To dokładnie $m$ kolejnych całek ogonowych względem $dt$ na tej samej spirali. Dla ustalonego górnego punktu $y$ długość poprzedzającego łuku jest co najwyżej $|\nu|y^{\Re\nu}/\Re\nu$. To uzasadnia przez absolutną zbieżność zmianę kolejności, a kolejne całki z potęg różnicy dają (1). Także przy $x=0$ na zwartych zbiorach parametrów majorantą dla $y<1$ jest $C y^{m\inf\Re\nu-1}$, dla $y\ge1$ wystarcza wielomian razy $|f(y)|$. Stąd holomorficzność w parametrze i ciągłość do $x=0$ przy parametryzacji (1). W szczególności

$$
G_m(0)=\frac{\nu}{(m-1)!}\int_0^\infty y^{m\nu-1} f(y)\,dy.
$$

Dla $G_0$ ciągłość w zerze wymaga dodatkowo istnienia granicy $f(0^+)$, którą ma $\Theta$. Przez $G_m(0)$ rozumiemy granicę wzdłuż krzywej. Dla $x>0$ można zmieniać krótki odcinek przy dolnym końcu w dziedzinie holomorficzności, co daje lokalne przedłużenie w $t$. Różniczkowanie daje $\partial_t^kG_m=(-1)^k G_{m-k}$ dla $k\le m$, a potem $(-1)^m\partial_t^{k-m}G_0$. Każde $G_m$, $m\ge1$, zanika na końcu nieskończonym wraz z dowolnym czynnikiem wielomianowym w $x$ dzięki warunkom momentowym. Dla $G_0$ i jego pochodnych potrzebna jest osobna kontrola punktowa, spełniona dla $\Theta$ i $e^{-x}$.

W (1) wolno deformować ścieżkę w $y$ na wybranej gałęzi w obrębie homotopii względnie końców, jeśli całki po łącznikach przy nieskończoności zanikają. Dla $\Theta$ wystarczają poziome ogony w $|\Im y|\le d<\pi/8$, bo na pionowych łącznikach przy $\Re y=R$ mamy oszacowanie $C\exp(9R-c e^{4R})$ dla $c>0$ przy dużym $R$, a pozostałe czynniki mają wzrost co najwyżej wielomianowy. Przy $\lambda=\alpha>0$ podstawienie $t=x^\nu$ daje dokładnie $I^m[f((\cdot)^\alpha)](t)$ z G06. Nie potrzeba przechodzenia granicznego przez niestabilną rodzinę prostych konturów.

**Przeszkoda na nieruchomej osi.** Dla $f(x)=e^{-x}$ i $\beta\ne0$ nie istnieje nawet zwykła całka niewłaściwa z $g_\lambda$ przy nieskończoności. Weźmy $T\to\infty$ z $\beta\log T$ nieparzystą wielokrotnością $\pi$. Na $[T,T+cT^{1-\alpha}]$ mamy $|t^\lambda+T^\alpha|\le1/4$ dla dostatecznie małego stałego $c>0$, przez ograniczenie $|\lambda|t^{\alpha-1}$ na tym odcinku. Część rzeczywista całki po odcinku jest co najmniej $cT^{1-\alpha}e^{T^\alpha-1/4}\cos(1/4)$, wbrew kryterium Cauchy’ego. Zjawisko dotyczy także prostej $1+i\beta$. Sama wartość $\lambda=1$ w (1) jest regularna. Dla modelu $e^{-x}$ wszystkie $G_m$ przy $\lambda=1$ są równe $e^{-t}$, więc wyznaczniki wyższych rzędów znikają pomimo tej regularności.

## 3. Asymptotyka pełnej theta dla dowolnego ustalonego rzędu (Λ.E1–E7)

Niech $p_j=j(j-1)/2$, $B_j=\prod_{k=0}^{j-1}k!$,

$$
T_{j,m}=(-1)^{p_j}\det[\partial_t^{a+b}G_m]_{0\le a,b<j}.
$$

**Twierdzenie 1.** Dla $f=\Theta$, $x\to+\infty$, $j\ge1$, $m\ge0$ ustalonych, jednostajnie na każdym zwartym zbiorze w $\Re\nu>0$,

$$
T_{j,m}(\gamma(x))
=B_j\left[\Theta(x)\left(\frac{\gamma'(x)}{4q(x)}\right)^m\right]^j
\left(\frac{16q(x)}{\gamma'(x)^2}\right)^{p_j}
(1+o(1)).
\tag{2}
$$

**Dowód.** Dla $z$ w małym stałym dysku wokół dużego $x$ mamy

$$
\Theta(z)=2\pi^2e^{9z-q(z)}(1+O(1/q(x))).
$$

Wynika to z wyjęcia $n=1$ i zsumowania $O(n^4 e^{-(n^2-1)\Re q(z)})$ po $n\ge2$. W tym samym dysku

$$
G_m(\gamma(z))=\Theta(z)\left(\frac{\gamma'(z)}{4q(z)}\right)^m(1+o(1)).
\tag{3}
$$

Istotnie, dla $m\ge1$ prowadzimy ogon poziomo od $z$ i podstawiamy $y=z+u/(4q(x))$. Po podzieleniu przez główny czynnik w (3) całkowana funkcja na każdym skończonym odcinku różni się jednostajnie o $o(1)$ od

$$
\frac{u^{m-1}}{(m-1)!} a^m e^{-au},\qquad a=q(z)/q(x),\quad\Re a\ge c>0.
$$

Jej całka graniczna od zera do nieskończoności wynosi 1. Dla $v=u/(4q(x))$ ilorazy $\gamma'(z+v)/\gamma'(z)$ i $(\gamma(z+v)-\gamma(z))/(v\gamma'(z))$ mają moduł ograniczony przez $C(1+u)^N$ dzięki wzorowi potęgowemu i całkowaniu po odcinku. Iloraz wartości theta jest ograniczony przez $C\exp(9v-\Re q(z)(e^{4v}-1))\le C e^{-cu/2}$ dla dużych $x$. To uzasadnia (3) z jednostajną resztą.

Dla lokalnego $L=\log G_m$ w zmiennej $t$ dostajemy z (3), na mniejszym dysku, pochodne logarytmu czynnika $1+o(1)$ rzędu $o(1)$ względem $z$ z oszacowań Cauchy’ego. Zastosowanie $(\gamma')^{-1}\partial_z$ daje przy $t=\gamma(x)$

$$
L''=-\frac{16q}{(\gamma')^2}(1+o(1)),\qquad
L^{(k)}=O(q|\gamma'|^{-k})\quad(k\ge3).
$$

Tu $\gamma''/\gamma'=(\nu-1)/x$, a wyższe ilorazy pochodnych przez $\gamma'$ są $O(x^{1-k})$. Wybierzmy $h=\gamma'(x)/(4\sqrt q)$. W skończonym rozwinięciu do stopnia $2j-2$ funkcja

$$
\frac{G_m(t+h(u+v))G_m(t)}{G_m(t+hu)G_m(t+hv)}
$$

zbiega współczynnikami do $e^{-uv}$, bo w logarytmie pozostaje tylko wyraz mieszany $-uv$ w granicy. Wyznacznik bloku współczynników $[u^av^b]$ dla $0\le a,b<j$ wynosi dokładnie

$$
h^{2p_j}(-1)^{p_j}T_{j,m}/(B_j^2G_m(t)^j).
$$

Rzeczywiście mianowniki po normalizacji przez $G_m(t)$ dają dwie operacje trójkątne z jedynkami na przekątnej. Pozostałe skale to $h^a/a!$ i $h^b/b!$. Graniczna przekątna $(-1)^a/a!$ daje wyznacznik $(-1)^{p_j}/B_j$. To kończy dowód (2).

## 4. Koszt, usuwanie fazy i powrót ze znakiem (Λ.E1, E4, E8)

Na przedziale $J\subset(0,\infty)$ definiujemy koszt niezerowości jako najmniejsze $m\ge0$, przy którym wszystkie $T_{j,m}(\gamma(x))$ dla $1\le j\le r$, $x\in J$ są niezerowe. Koszt sektorowy wymaga ponadto, by dla każdego $j$ wartości leżały w ustalonym dla niego domkniętym sektorze o rozwarciu mniejszym niż $2\pi$. Puste minimum wynosi $+\infty$. To dwa pomocnicze koszty, odrębne od $m_f(r)$ dla minorów addytywnych z G00.

**Wniosek 1.** Dla $\Theta$, $\Im\lambda\ne0$, $r\ge2$ i każdego $J=[X,\infty)$, $X>0$, koszt sektorowy jest nieskończony. Istotnie jedyny czynnik zmieniający fazę głównego wyrazu (2) to

$$
(\gamma'(x))^{j(m-j+1)}
=\nu^{j(m-j+1)}x^{(\nu-1)j(m-j+1)}.
$$

Przy $m\ge1$ już $j=1$ daje niezerową częstość względem $\log x$, a przy $m=0$ wystarczy $j=2$. Dobierając ciąg $\log x$ osiągamy w granicy dowolny kierunek. Tymczasem dla dostatecznie dużego $X$ koszt niezerowości wynosi zero z (2) przy $m=0$. Dla $\lambda>0$ oba koszty wynoszą zero na dostatecznie odległym ogonie. Skok kosztu sektorowego występuje zatem także w pobliżu $\lambda=1$.

**Wniosek 2.** Po podzieleniu przez główny czynnik w (2) dostajemy zbieżność do 1. Dla ustalonych $r,m$ i zwartego zbioru parametrów wszystkie te ilorazy na wspólnym dostatecznie odległym ogonie leżą w $|z-1|<1/2$. Czynniki są dodatnie dla parametrów rzeczywistych. Jeśli przy rzeczywistym $\lambda_0$ wszystkie $T_{j,m}$ są ściśle dodatnie na $[a,\infty)$, $a>0$, to na całym tym przedziale znormalizowane wartości mają dodatnią część rzeczywistą w pewnym zespolonym otoczeniu $\lambda_0$. Wystarczy połączyć ogon z dodatnim minimum na zwartym fragmencie. Jeśli $m\ge 2r-2$ i dla $\lambda_0$ zachodzi także ścisły znak na całym $[0,a]$, to na $[0,\infty)$ można użyć tej samej argumentacji, przyjmując w czynniku normalizującym na $[0,a]$ wartość z $a$. Ciągłość przy zerze wynika wtedy z (1) i wzorów dla pochodnych do rzędu $m$.

Ogólniej, dla ciągłej drogi z rzeczywistymi końcami, jeśli znormalizowany wyznacznik startuje dodatnio, kończy się liczbą rzeczywistą i po drodze omija $(-\infty,0]$, to kończy się dodatnio. Przy samej niezerowości trzeba kontrolować przyrost ciągłego argumentu modulo $2\pi$. Pokazuje to przykład $f(x)=e^{-x}$, $m=0$, $j=2$, gdzie $(\gamma')^2 T_{2,0}/f^2=(1-\nu)/x$. Półokrąg $\nu=1-\delta e^{i\theta}$, $0<\delta<1$, $0\le\theta\le\pi$, omija zero, lecz zmienia znak. Samo ominięcie parametru krytycznego nie przenosi dodatniości.

## 5. Ścisłe oszacowanie krzywizny pełnej theta (Λ.A7, E8, G5)

**Lemat.** Dla $L(x)=\log\Theta(x)$ na $x\ge0$ zachodzi

$$
L^{(4)}(x)<0,\quad L''(0)<0,\quad L'(0)=L'''(0)=0.
$$

**Symetria.** Dla $J(x)=e^x\sum_{n\in\mathbb Z} e^{-\pi n^2 e^{4x}}$ mamy $J(-x)=J(x)$. Istotnie, periodyzacja $e^{-\pi a u^2}$ dla $a>0$ ma współczynniki Fouriera $a^{-1/2} e^{-\pi n^2/a}$ przez całkę Gaussa (jej transformata spełnia $H'(s)=-2\pi sH(s)/a$ przez części). Oba szeregi są bezwzględnie zbieżne, a podstawienie $u=0$, $a=e^{4x}$ daje symetrię. Różniczkowanie daje $\Theta=(J''-J)/16$. Ponieważ dla $x\ge0$ każdy składnik $\Theta$ jest dodatni, $L$ istnieje i jest parzysta.

**Rachunek.** Użyjmy $D=q\partial_q$, $\partial_x=4D$ i $d=2q-3$. Wydzielamy pierwszy składnik

$$
\Theta=e^x q d e^{-q}(1+R),\qquad
R=\sum_{n\ge2}R_n,\qquad
R_n=\left(n^4+\frac{3n^2(n^2-1)}d\right)e^{-(n^2-1)q}.
$$

Wprost przez różniczkowanie, dla $L_1=\log(e^xqd e^{-q})$,

$$
D^2 L_1=-q(1+6/d^2),\qquad
-D^4L_1=q+q(6/d^2+108/d^3+324/d^4).
\tag{4}
$$

Dla $0\le k\le4$ funkcje $(-D)^kR_n$ są dodatnie i malejące na $q\ge3.14$. Aby to sprawdzić, piszemy $1/d=\int_0^\infty e^{-v(2q-3)}dv$. Dla każdego wykładnika $z=bq\ge9$ działanie $(-D)^k$ na $e^{-bq}$ daje $P_k(z)e^{-z}$, gdzie $P_0=1$, $P_{k+1}=z(P_k-P_k')$. Wielomiany $P_1,\ldots,P_5$ są dodatnie dla $z\ge9$, co widać po rozwinięciu w $z-9$ albo ze wzorów

$$
z,\quad z^2-z,\quad z^3-3z^2+z,\quad
z^4-6z^3+7z^2-z,\quad z^5-10z^4+25z^3-15z^2+z.
$$

Zatem $D^2\log(1+R)\le D^2R$ oraz

$$
D^4\log(1+R)\le D^4R+12(DR)^2 D^2R.
\tag{5}
$$

Istotnie w czwartej pochodnej dla $B=1+R$ pominięte składniki wynoszą $-(4(DB)(D^3B)+3(D^2B)^2)/B^2-6(DB)^4/B^4\le0$, a dodatnie mianowniki są co najmniej 1.

**Ogon.** Dla $n\ge3$, $q_0=3.14$, $z=(n^2-1)q_0\ge25$ mamy $P_k(u)\le u^k$ dla $u\ge25$, $0\le k\le4$. Z reprezentacji całkowej powyżej wartość $(-D)^k R_n$ przy $q_0$ jest więc ograniczona przez $q_0^k(-\partial_q)^kR_n(q_0)$. Rozwijając pochodną iloczynu i używając $2q_0/(2q_0-3)<2$ dostajemy ograniczenie

$$
2n^4 z^k e^{-z}\sum_{i=0}^k\frac{k!}{(k-i)!}(2/25)^i
<4n^4 z^4 e^{-z}.
$$

Iloraz kolejnych majorant jest co najwyżej $(4/3)^4 2^4 e^{-7q_0}<1/1000$. Zatem cały ogon od $n=3$ wnosi mniej niż $0.002$ dla wszystkich pięciu rzędów, również przy $q\ge q_0$ przez monotoniczność.

**Cztery przedziały.** Z $R_2=(16+36/d)e^{-3q}$ i oszacowania ogona wynika $-DR<0.025$, $D^2 R<0.22$ na całej półosi $q\ge q_0$. To wraz z (4) daje nawet $L''(x)<0$ wszędzie dla $x\ge0$. Poprawka $12(DR)^2D^2R$ jest mniejsza niż $0.002$. Wystarczy następująca tabela.

| Zakres $q$ | Dolna granica $-D^4L_1$ | Górna granica $D^4R_2$ |
|---|---:|---:|
| $[3.14,3.3]$ | 18 | 14.7 |
| $[3.3,3.5]$ | 14 | 10.1 |
| $[3.5,4]$ | 9 | 6.4 |
| $[4,\infty)$ | 4 | 2.15 |

Dla drugiej kolumny bierzemy $q$ z lewego końca i malejące wyrazy $q/d^k$ z prawego w (4). Dla trzeciej bierzemy lewy koniec. Wszystkie zaokrąglenia można odtworzyć ułamkami, zastępując $e^u$ od dołu przez $\sum_{i=0}^{60}u^i/i!$ dla $u>0$, jak w [check_lambda_I.py](check_lambda_I.py). Po dodaniu $0.004$ do trzeciej kolumny pozostaje ścisła nierówność w każdym wierszu. Z (5) otrzymujemy $L^{(4)}<0$, co kończy dowód.

## 6. Klasyfikacja rzędu drugiego (Λ.A7, D2, E5–E8, G5)

**Twierdzenie 2.** Dla $f=\Theta$ i $m=0$ zachodzi

$$
\frac{(\gamma'(x))^2 T_{2,0}(\gamma(x))}{\Theta(x)^2}
=\frac{-L'(x)}x\big(K(x)-\nu\big),\qquad
K(x)=1+\frac{xL''(x)}{L'(x)},\qquad x>0.
\tag{6}
$$

Zbiór wartości $K$ to dokładnie $(2,\infty)$. W konsekwencji

- dla $\Re\nu\le2$ lewa strona (6) ma dodatnią część rzeczywistą na całym $x>0$,
- dla $\Im\nu\ne0$ jej urojona część ma stały ścisły znak przeciwny do $\Im\nu$,
- wyznacznik ma zero na konturze wtedy i tylko wtedy, gdy $\lambda\in(0,1/2)$.

**Dowód.** Dla dowolnego niezerowego jądra lokalnie $T_{2,0}=-G_0^2\partial_t^2\log G_0$. Dwukrotne użycie $\partial_t=(\gamma')^{-1}\partial_x$ daje (6). Według lematu $-L''$ jest dodatnia i ściśle rosnąca na $x>0$, bo $L'''(0)=0$ i $L^{(4)}<0$. Stąd

$$
0<-L'(x)=\int_0^x -L''(u)\,du < -xL''(x).
$$

Wynika $K(x)>2$. Granica w zerze wynosi 2, bo $L''(0)<0$. Na drugim końcu $L'\sim-4q$ i $L''\sim-16q$ z asymptotyki $\Theta(z)$ przed (3) i oszacowań Cauchy’ego, więc $K\to\infty$. Wystarczają ciągłość i twierdzenie o wartości pośredniej.

**Wniosek rzeczywisty.** W sensie G00

$$
m_{\Theta((\cdot)^\alpha)}(2)=0\quad\Longleftrightarrow\quad\alpha\ge1/2.
$$

Dla dodatniej funkcji warunek drugiego rzędu oznacza wklęsłość jej logarytmu. Istotnie logarytmiczna różnica narożna na prostokącie w zmiennych addytywnych to całka z drugiej pochodnej po prostokącie. Znak przenosi się do brzegu przez ciągłość. Dla $0<\alpha<1/2$ logarytm jest zaś ściśle wypukły blisko zera i odpowiednio mały prostokąt narusza wymagany znak. Dla $\alpha\ge1/2$ wszystkie niedegenerujące prostokąty mają ścisły znak.

**Granice wyniku.** W (6) decydujące jest usunięcie czynnika $(\gamma')^{-2}$, który na rzeczywistej osi parametrów jest dodatni. Twierdzenie 2 nie określa najmniejszej dodatniej liczby całkowań przy $\alpha<1/2$. Kontrola wyższych rzędów w (2) dotyczy ogona przy ustalonych $j,m$. Rosnące rzędy na ogonie traktuje [V](LAMBDA_V.md), jądro dualne [IV](LAMBDA_IV.md), a kolumny $D(n,r)$ [VI](LAMBDA_VI.md). Pozostaje m.in. środkowy przedział dla wyższych rzędów. Wyniki o spiralach odnoszą się do konturu (1), bez wykluczenia innych konturów i innych normalizacji.

## 7. Dolna granica deficytu przy niecałkowitym $2\alpha$ (Λ.A7, E4, H3)

Dla $f(t)=\Theta(t^\alpha)$ używamy teraz **rzeczywistej** definicji G00. Oznacza ona, że $m_f(r)$ jest najmniejszą liczbą całkowań ogonowych, po której wszystkie minory $[I^m f(x_i+y_j)]$ rzędu $s\le r$ dla rosnących nieujemnych węzłów mają znak nieujemny po pomnożeniu przez $(-1)^{s(s-1)/2}$. Puste minimum wynosi $+\infty$.

**Twierdzenie 3.** Niech $p=2\alpha\notin\mathbb Z$, $k=\lfloor p\rfloor$. Dla każdego $r\ge k+2$ takiego, że $r-k$ jest parzyste, zachodzi

$$
m_f(r)\ge r-1.
$$

Dla $k=0,1$ dostajemy mocniej

$$
0<\alpha<1/2\ \Longrightarrow\ m_f(2s)\ge2s,\qquad
1/2<\alpha<1\ \Longrightarrow\ m_f(2s+1)\ge2s+1
\qquad (s\ge1).
$$

Dla następnego rzędu pozostaje to samo dolne ograniczenie przez monotoniczność w $r$. W szczególności po przejściu od $\alpha=1/2$ do dowolnego $1/2<\alpha<1$ rząd 3 wymaga co najmniej trzech całkowań, mimo że rząd 2 nie wymaga żadnego.

**Dowód.** Dwie elementarne własności będą potrzebne.

1. Jeśli funkcja $G$ ma powyższą własność znakową do rzędu $r$, ma ją także $IG$. Istotnie, $IG(x+y)=\int_0^\infty {\bf1}_{v\ge x}G(v+y)\,dv$. Po rozwinięciu wyznacznika i uporządkowaniu zmiennych całkujemy iloczyn dwóch wyznaczników. Pierwszy, z funkcji wskaźnikowych, jest równy 0 lub 1 przez odjęcie kolejnych wierszy. Drugi ma wymagany znak. Wszystkie używane funkcje maleją na ogonie szybciej od dowolnej potęgi.
2. Dla gładkiej we wnętrzu $G$ o tej własności mamy także
$(-1)^{s(s-1)/2}\det[G^{(j)}(v_i)]_{i,j=0}^{s-1}\ge0$
dla $0<v_0<\cdots<v_{s-1}$, $s\le r$. Wystarczy zlać węzły kolumn do zera przez dodatnie różnice skończone z krokiem dążącym do zera. Jeśli pochodne są ciągłe w zerze, wolno potem brać $v_0=0$ i zlewać tam pierwsze węzły wierszy w ten sam sposób. Zlanie wszystkich wierszy w punkcie wewnętrznym daje $T_{s,m}\ge0$ dla $G=I^m f$.

Przez parzystość i lemat z §5 funkcja $f$ ma przy zerze rozwinięcie zbieżne w potęgach $t^p$,

$$
f(t)=f(0)-c t^p+O(t^{2p}),\qquad c>0.
$$

W szczególności $f^{(j)}(0)=0$ dla $1\le j\le k$, a $f^{(k+1)}(t)\to-\infty$ przy $t\downarrow0$. Wybierzmy $m=2r-3-k$, $h=r-1$. W macierzy rzędu $r$ dla $I^m f$ tylko prawy dolny element jest nieograniczony, gdyż wynosi $(-1)^m f^{(k+1)}(t)$. Jeśli

$$
T_{h,m}(0)>0,
\tag{7}
$$

to rozwinięcie po tym elemencie daje $T_{r,m}(t)\to-\infty$. Istotnie znak rozbieżności to $(-1)^{r-1}(-1)^{m+1}=(-1)^{r+m}=-1$.

Pozostaje dowieść (7) przy założeniu przeciwnym do tezy. Dla granicy $r-1$ połóżmy $\ell=k$ i $b=r-2$. Dla mocniejszej granicy $r$ przy $k=0,1$ połóżmy $\ell=k+1$ i $b=r-1$. W obu przypadkach $m=b+h-\ell$. Zakładamy $m_f(r)\le b$. Wtedy $G=I^b f$ i $I^m f$ mają wymaganą własność znakową. Wektor

$$
V(v)=(G(v),G'(v),\ldots,G^{(h-1)}(v))
$$

ma w zerze $\ell$ liniowo niezależnych wierszy $V^{(i)}(0)$, $0\le i<\ell$, w następującym sensie.

- Przy $\ell=k$ ostatnie $k$ kolumn dają macierz antytrójkątną z antyprzekątną $(-1)^b f(0)$, gdyż po niej występują tylko zerowe pochodne $f$ do rzędu $k-1$. Dla $k=0$ nie ustalamy żadnego wiersza.
- Przy $\ell=1$, $k=0$ wystarczy $G(0)>0$.
- Przy $\ell=2$, $k=1$ ostatnie dwie kolumny mają wyznacznik $(I^2 f)(0) f(0)-(If)(0)^2<0$. Z §6 wynika ścisła wklęsłość $\log f$, więc $f(0)f(u+v)<f(u)f(v)$ dla $u,v>0$. Całkowanie po ćwiartce daje potrzebną nierówność.

Wektory $V(v)$ dla $v>0$ rozpinają całą przestrzeń wymiaru $h$. W przeciwnym razie $G$ spełniałaby niezerowe liniowe jednorodne równanie różniczkowe o stałych współczynnikach. Dla równania rzędu $d\ge1$ wektor $Z=(G,\ldots,G^{(d-1)})$ spełniałby $Z(v_0)=e^{-(v-v_0)A}Z(v)$ dla ustalonej macierzy $A$. Wszystkie jego składowe zanikają szybciej niż $e^{-Cv}$ dla każdego $C>0$, co wynika z podwójnego wykładnika w $\Theta(v^\alpha)$ i całek ogonowych. To wymusza $Z(v_0)=0$, wbrew dodatniości $G$. Równanie rzędu 0 również jest niemożliwe.

Zatem wyznacznik z pierwszymi $\ell$ wierszami $V^{(i)}(0)$ oraz pozostałymi $a=h-\ell$ wierszami $V(v_j)$, $0<v_1<\cdots<v_a$, jest niezerowy dla pewnego wyboru węzłów. Z własności 2 ma wszędzie jeden słaby znak. Przejście graniczne w zerze jest dopuszczalne, bo pochodne do rzędu $h+\ell-2$ są ciągłe przy $\ell\ge1$.

Macierz dla $T_{h,m}(0)$ ma ostatnie $\ell$ wierszy równe, z dokładnością do znaku $(-1)^a$, ustalonym wierszom $V^{(i)}(0)$. Pierwsze $a$ wierszy mają postać

$$
(-1)^i\int_0^\infty\frac{v^{a-1-i}}{(a-1-i)!}V(v)\,dv,
\qquad 0\le i<a.
$$

To wynika z $I^m f=I^a G$ oraz przemienności pochodnych z całkowaniem po przesunięciu, uzasadnionej ciągłością i zanikiem odpowiednich pochodnych. Rozwijając te wiersze przez wieloliniowość i porządkując zmienne, otrzymujemy całkę z opisanego wyżej wyznacznika razy wyznacznik potęg. Ten ostatni jest, do stałej o ustalonym niezerowym znaku, dodatnim iloczynem Vandermonde’a. Nie występuje więc kasowanie, a na pewnym zbiorze otwartym iloczyn jest niezerowy. Przy $a=0$ wystarcza już niezależność ustalonych wierszy. W obu przypadkach otrzymaliśmy niezerowość. Słaby znak dla $I^m f$ z własności 2 i ciągłość do brzegu dają (7). Sprzeczność z $T_{r,m}\ge0$ kończy dowód.
