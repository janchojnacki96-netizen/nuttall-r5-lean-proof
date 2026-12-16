# Alfa XL · oszczędność względem r dla pojedynczej wagi

16 grudnia 2026 · [G07, punkt 1](STATUS.md) · [Dwie skale](ALFA_XXXIX.md) · [Testy](check_alfa_xxxix_xliii.py)

**Twierdzenie XL.1 · projekt dowodu do niezależnego audytu.** Dla pojedynczej wagi

$$
f(t)=e^{ct^k}P_1(e^{b_0t^k})\exp(-a_1e^{b_0t^k}),
\quad k\in\{2,3,\ldots\},\quad a_1,b_0>0,\quad c\in\mathbb R,
$$

z ustalonym wielomianem rzeczywistym $P_1$ dodatnim na $[1,\infty)$ otrzymujemy

$$
\boxed{\displaystyle
\liminf_{r\to\infty}\frac{(r-m_f(r))\log r}{r}\ge \frac1k .}
\tag{40.1}
$$

Razem z [XXVII](ALFA_XXVII.md) daje to dla każdego ustalonego $0<\delta<1$ i dostatecznie dużego $r$

$$
\frac{1-\delta}{k}\frac r{\log r}\le r-m_f(r)\le K_f\frac r{\log\log r}.
\tag{40.2}
$$

Dla $k=2$ lewa stała może być dowolnie bliska $1/2$ od dołu. Nie znamy zgodnej górnej granicy dla oszczędności. W szczególności (40.1) nie dowodzi równoważności z $r/(k\log r)$. Nowe miejsca do kontroli to geometria [XXXIX](ALFA_XXXIX.md), droga pionowa w §2 oraz stosowanie metody macierzowej przy malejących odległościach w §3.

## 1. Normalizacja i obcięcie

W zakresie (39.1) przyjmijmy z [XXXI §1](ALFA_XXXI.md)

$$
\begin{gathered}
T_0=(L/b_0)^{1/k},\quad t=\theta T_0,\quad
\zeta=\theta+(1-\theta)x,\quad z=L(\zeta^k-1),\quad
x(z)=1+\varepsilon H(z),\\
\mathfrak h(x)=f(T_0\zeta)/(c_1e^{\nu L}),\quad
\nu=c/b_0+\deg P_1,\qquad
\mathcal E(w)=\Re(w+\varepsilon(wH(z_0)-e^{z_0})).
\end{gathered}
$$

Tutaj $c_1$ to współczynnik wiodący $P_1$, $h$ bez wyróżnienia oznacza wyłącznie $2+2\varepsilon-\lambda$. Poza dalekim ogonem $L=\log q+O(\log\log q)$, $\varepsilon\gtrsim 1/\log q$. Bierzemy $r_0,r_1,\gamma$ z XXXIX §5. Na dysku $|x|\le r_1$ mamy $|\zeta|\le1+(\log 2)/(kL)$, stąd $\Re z\le\log 2+O(1/L)$. Dlatego

$$
\sup_{|x|\le r_1}|\mathfrak h(x)|\le\exp(q(2\varepsilon+o(h))).
\tag{40.3}
$$

Użyliśmy $a_1 e^L=q\varepsilon$ oraz kosztu $O(L)$ w logarytmie od pozostałych czynników. Całkowity wykładnik $k$ i jedna waga są tu istotne.

Z lewej w (31.1) przedłużamy przez wielomian Taylora stopnia $N-1$, $N=\lfloor\gamma q\rfloor>2p-2-m$. Obracamy go jak w XXXI §3, a następnie zastępujemy przez dokładną funkcję do $x_b=-r_0 e^{-i\psi}$, $\psi=\arg w$ w górnej połowie. Pozostaje całka od $x_b$ przez zero w prawo. Błąd ma osłonę (31.8) z mnożnikiem $\exp(q(2\varepsilon+o(h)))$. Czynnik $(1-r_0/r_1)^{-1}=O(\varepsilon^{-2})$ oraz $N$ mieszczą się w błędzie. Po pomnożeniu przez $e^{qD}$, według (39.9) i wzoru Stirlinga, koszt wynosi najwyżej

$$
\exp(-qh)\max(1,|w|/R)^{-q\varepsilon^2}
\tag{40.4}
$$

dla dużego $q$. Przy nieograniczonym $|w|$ używamy dokładnego $N+1\ge q\gamma$. Całka z osłony po obu wyjściach jest wykładniczo mała w $qh$.

Na $K$ mamy $D=-\mathcal E$. W rurze o szerokości $b^6$ wokół $K$ wraz z wyjściami długości $b^4$ tę samą osłonę, z $h/2$ w miejscu $h$, otrzymujemy bezpośrednio względem skali $\exp(q\mathcal E)$, porównując z najbliższym punktem łuku. Pochodne $\mathcal E$ i $\log |w|$ są tam ograniczone, a $b^4=o(h)$. To porównanie wymaga tylko potencjału na jednej gałęzi, bez przechodzenia z $G$ przez łuk.

## 2. Pierwsze siodło przy argumencie bliskim pi

Celem na powyższej rurze jest (31.2) z błędem $O_{\log}(q^{-1/5})$. Na pozostałych częściach wyjść potrzebujemy małej wariacji po normalizacji. Odbijamy górną połowę przez sprzężenie.

Na zwartym zakresie $0<c\le|w|\le V$ oddzielonym od ujemnego cięcia stosujemy wprost (31.4) z $S=h_*/\varepsilon$ jak w XXXI §4. Nowy $x_b$ leży w dysku (40.3), a $\Re(w x_b)=-r_0|w|$ jest ściśle mniejsze od $\Re w$ ze stałym zapasem. Drugi koniec łącznika jest w mniejszym dysku i ma koszt $\Re w-c h_*$ jak tam. Stała strata pochłania (40.3). Na dalszej części radialnych wyjść przy $|w|\ge V$ dużym wystarczy połączyć $x_b$ z $r_0$ odcinkiem w tym samym dysku i całkować po osi od $r_0$. Ponieważ $\Re w\le-|w|/2$, dostajemy zanik $e^{-c q|w|}$ po normalizacji, przez $D\le 2(\lambda-1)\log |w|+C$ z (39.7) i wartości w końcu. Ogon rzeczywisty wykorzystuje $\int_0^\infty\mathfrak h\le q^{C_0}$.

**Pozostaje dowolny ciąg w części ograniczonej z $\rho=\pi-\psi\to0$.** Z XXXIX mamy $\rho\gtrsim b\gtrsim\sqrt\varepsilon$, $u=\Re w\le-c$, $v=\Im w\asymp\rho$, $|w|\ge 2-o(1)$. Na łuku w tym przypadku $w\to-2$, na wyjściu $|w|$ może być większe. Nie używamy stałości $\tan(\psi/2)$.

Piszmy $z_0=\sigma+i\psi_0$, $\psi_0=\psi+O(1/L)$, $\sigma=\log |w|+O(1/L)$, $W=wH'(z_0)=e^{z_0}$. Niech $Y_b=\Im x_b=r_0\sin\rho$. Na pionie $\Re z=\sigma$ wybieramy wysokość $y_b$ tak, by $\Im x(\sigma+i y_b)=Y_b$. Mamy

$$
y_b\sim \rho/\varepsilon\to\infty,\qquad
y_b/L=O(\rho),\qquad \Re z(x_b)\le \log2+O(1/L)-c\,\rho^2/\varepsilon<\sigma.
$$

Pierwsze dwa fakty wynikają z $\partial_y\Im x=\varepsilon\Re H'= \varepsilon(1+o(1))$ do wysokości $2Y_b/\varepsilon$. W trzecim, przy $\Re x_b=r_0\cos\rho$, maleje część rzeczywista $\zeta^k$ po dodaniu małej części urojonej, a strata w części rzeczywistej $x_b$ względem $r_1$ wynosi co najmniej $c\rho^2$. Mnożnik przejścia z $x$ do $z$ wynosi $(1+o(1))/\varepsilon$. Ostatnia luka jest oddzielona od zera przez $\rho^2/\varepsilon\gtrsim1$.

Idziemy od $x_b$ poziomo w prawo do $x(\sigma+i y_b)$, następnie w $z$ pionowo w dół do $\sigma$, po czym po osi do nieskończoności. Ta zamiana odcinka jest legalna przez całkowitość w $x$. Na pionie definiujemy

$$
F(y)=\Re(wH(\sigma+iy)-e^{\sigma+iy}).
$$

Funkcja $\Re(wH(\sigma+iy))$ jest wklęsła na $[0,y_b]$, bo $H''=(1/k-1)(1+z/L)^{1/k-2}/L$ i $\Re(wH'')>0$. Przez styczną w $y=\psi_0$ mamy dla $s'=y-\psi_0$

$$
F(y)-F(\psi_0)\le
\Re W(1-\cos s')-\Im W(s'-\sin s').
\tag{40.5}
$$

Tu $\Re W\le-c$, $\Im W\asymp\rho>0$. Dla $-\psi_0\le s'\le1$ mamy spadek $c(s')^2$, gdyż na części ujemnej koszt drugiego wyrazu jest $O(\rho(s')^2)$. Dla $s'\ge1$ mamy spadek $c\rho s'$. Na górze także po zastąpieniu $-\Re e^{\sigma+iy_b}$ przez $e^\sigma$ spadek względem siodła jest co najmniej $\Im W(y_b-\psi_0)-(\Re W+|W|)\gtrsim\rho^2/\varepsilon$. Ostatni koszt w nawiasie to $O(\rho^2)$.

Na poziomym łączniku w $x$ ograniczamy wykładnik na jednostkę $q$ przez $\Re(wx)+\varepsilon e^{\Re z(x)}$. Jest to funkcja wypukła części rzeczywistej $x$, gdyż w tym otoczeniu 1 mamy $\partial_{\Re x}^2\Re z\ge0$. Na lewym końcu wystarcza (39.9) z $r_0$ oraz (40.3), na prawym działa dopiero co uzyskany spadek. Czynniki wielomianowe na tej drodze kosztują $\exp(O(L))$. Na dodatniej części rzeczywistej drogi od $\sigma$ dalej faza maleje, gdyż $u<0$, $H'>0$. Punkt początkowy ma ścisły spadek przez (40.5).

W oknie $|s'|\le(q\varepsilon)^{-2/5}$ działają rozwinięcie Gaussa i amplituda z (31.2). Poza nim otrzymaliśmy zanik z wykładnikiem przynajmniej rzędu $\min((q\varepsilon)^{1/5},q\varepsilon\rho)$ na pionie. Czynnik od kierunku w dół to $-i/\sqrt{-w(H'-H'')}$ przy pierwiastku z dodatnią częścią rzeczywistą w mianowniku. Jest równy $1/\sqrt{w(H'-H'')}$ kontynuowanemu od dodatniej półosi przez górę, bo $\rho\gg 1/L$. Daje to (31.2). Na odrzuconych częściach pionu w zmiennej $z$ oraz na łącznikach przy porównaniu z siodłem na dalszym wyjściu używamy $D+\mathcal E=\Re\varphi\le0$. Na wyjściu od obcięcia $b^4$ sam wkład siodła po normalizacji zanika co najmniej jak $\exp(-c q b^{13/2})$ przez (39.6). Wraz z (40.4) i ogonem daje to (31.3) z prawą stroną $\exp(-q/(\log q)^{C})$ dla pewnej stałej $C$.

## 3. Zależność osłon macierzowych od b

Nie wystarczy wstawić $\lambda=2$ w lemat z ustalonymi dyskami. Podajemy zmiany w dowodzie [XX §3](ALFA_XX.md) i [XXIII](ALFA_XXIII.md). Wystarcza koszt $q^{o(1)}$ w osłonach jądra na pozostałych wyjściach. Przez (39.2) każda stała potęga $b^{-1}$ jest tu wielomianem w $\log q$ w sensie osłony.

1. W dyskach fizycznych promienia $c b$ wokół końców po przeskalowaniu długości przez $b$ i fazy przez $b^2$ karty z (39.4) są regularne na stałych dyskach. Karta $(-3\varphi/4)^{2/3}$ ma zatem skalę $b^{4/3}$, a pochodną rzędu $b^{1/3}$ w tych dyskach. Bierzemy w karcie promień $\rho_A=b^{12}$. Dysk fizyczny ma promień porównywalny z $b^{12-1/3}$, mniejszy od długości wyjścia $b^4$. Skoki na brzegach dysków korzystają z $q\rho_A^{3/2}\to\infty$. Kąty wyjścia mają stały zapas z XXXIX §3.
2. Na odcinkach o odległości od końca między $c b$ a małą stałą używamy kolejnych pierścieni o promieniach różniących się dwukrotnie. Po przeskalowaniu długości przez promień $l$ mamy regularne wykresy z ograniczoną krzywizną i długością przez (39.4)–(39.5). Pochodna normalna ma rozmiar $\gtrsim l$ przez (39.3). Na pozostałej zwartej części jest oddzielona od zera. Soczewkę prowadzimy jak w XXIII §3 w karcie do odległości $c b$, dalej wzdłuż normalnej z szerokością porównywalną z $b^{12-1/3}$, interpolując w obrębie jednego przeskalowanego wykresu. Szerokość jest mniejsza od $b^6$ i od lokalnego promienia krzywizny. Na brzegach po obu stronach mamy $\Re\varphi\gtrsim b^{18}$, przez potęgę $3/2$ na początku i osłonę pochodnej dalej. Na wyjściu poza dyskiem działa (39.6).
3. Norma operatora Cauchy'ego na konturze błędu kosztuje co najwyżej stałą potęgę $1/b$. Istotnie w przeskalowanych wykresach pojedynczy brzeg ma tę samą osłonę co w XXIII §3 przez odjęcie jądra prostej. Wspólne węzły na dyskach mają kąty oddzielone od zera i osłonę $C/(s+t)$ w odległościach łukowych. Poza nimi wystarcza nawet odwrotność odległości razy długość dla rozdzielonych brzegów. Dla sąsiednich kawałków jednego brzegu używamy wspólnego wykresu. W §2 XXXIX i w klinach z §3 odległość między niesąsiednimi fragmentami po tej konstrukcji jest co najmniej stałą razy $b^{12}$ po wyłączeniu otoczeń węzłów o promieniu porównywalnym z promieniem dysku. Wynika to na skali $b$ z rozdzielenia obu granicznych gałęzi, dalej z rozłącznych klinów i zbieżności na zwartej części. Liczba wykresów jest $O(1+|\log b|)$.
4. W modelu zewnętrznym trzeba oszacować także wykładnik czynnika Szegő. Na łuku i w rurze mamy ograniczony logarytm $f_0$ z ograniczoną pochodną, z osobnymi gałęziami u obu końców. Dla $f_q=W e^{qV}$ poprawka logarytmu jest $O_{\log}(q^{-1/5})$ i ma taką samą osłonę pochodnej w węższej rurze przez Cauchy'ego. W całce z XX §3 przy $w$ bliskim łuku odejmujemy wartość logarytmu w $w$, a całka stałej daje połowę tej wartości. Na tym samym lokalnym fragmencie stosujemy osłonę pochodnej (dla poprawki tylko w odległości $\le b^6/4$, dalej wystarcza jej moduł podzielony przez $b^6/4$). Dla $f_0$ fragment można wziąć do odległości $c b$ od $w$ na tym samym arkuszu. Na reszcie wystarcza $|T(w)/(s-w)|\le C/b$ dla ograniczonego $w$, a $\int_K |ds/T_+(s)|=O(1+|\log b|)$ przez podział powyżej. Gdy $w$ jest dalej od łuku stosujemy bezpośrednią osłonę dla $f_0$ od odległości $c b$, dla poprawki od $b^6/4$. Przy nieskończoności iloraz jest ograniczony. Dostajemy $|\log D_q|\le C b^{-1}(1+|\log b|)=o(\log q)$, zatem $D_q^{\pm1}=q^{o(1)}$. Pozostałe czynniki modelu na zewnątrz dysków kosztują potęgi $1/b$.
5. W rachunku (20.4) dopasowanie na okręgach ma więc błąd $q^{-1+o(1)}$ przez $1/(q\rho_A^{3/2})$ i osłony modelu. Pozostałe skoki są wykładniczo małe z dokładnością do potęg $1/b$ i $q^{o(1)}$. Iloczyn normy operatora z normą supremum błędu zmierza do zera. Argument wiersza jednorodnego XX.2 daje odwracalność, a argument pierwszej kolumny XXIII §4 daje osłonę $q^{o(1)}$ na obu dalszych wyjściach. W ostatnim przejściu można wziąć $d_0=b^6$ w osłonach Cauchy'ego, bo odległość od łuku wynosi co najmniej $c b^4$. Przy samym obcięciu używamy usuwalności skoku w pierwszej kolumnie jak w (23.3).

W rezultacie szereg aktualizacji z XXXI §1 ma sumę od pierwszego wyrazu włącznie równą $o(1)$ przez §2. Zmiana drogi pierwotnych momentów jest dokładna przez końcowy argument XXXI §4, gdyż $N>2p-2-m$. To wyklucza zera w (39.1).

## 4. Powrót do minimum

Bierzemy $m=\lceil r-(1-\delta)r/(k\log r)\rceil$. Gdyby na tym poziomie znaki zawodziły dla ciągu $r\to\infty$, przez ścisły znak na ogonie i ciągłość mielibyśmy zera z $p\le r$. Małe rozmiary i ogon usuwa [XXV §3](ALFA_XXV.md). Przyjmujemy podciąg z granicami $\lambda\le2$ i $\varepsilon$ ograniczonym. Wszystkie przypadki z granicą $\lambda<2$ eliminuje [XXXII §4](ALFA_XXXII.md), gdzie ograniczenie od 2 jest potrzebne dopiero po wyborze granicy.

Jeżeli $\lambda\to2$ i $\varepsilon\to e>0$, w granicznym (30.1) przy $\lambda=2$ nadal $R-h_{\rm XXX}>0$ i jest to funkcja ściśle rosnąca w $R>0$, bo $2+eR>2$. Przy $a\le0$ w (30.3) mamy teraz $\tau=(1-d)/(1+d)$, lecz wciąż $\tau d<C^2$ i $\arg(1+\tau(1+i\tan(\alpha/2)))<(\pi-\alpha)/2$, przez $\tau/(1+\tau)<\tau$ dla $\tau>0$. Przy $a>0$ pozostaje argument XXX §1. Zatem wszystkie wymagane nierówności geometryczne są ścisłe, a [XXXII §§1–3](ALFA_XXXII.md) działają bez zmiany. W (32.6) można np. wziąć $B_*>10$ i $2(\lambda_q-1)\le3$.

W ostatnim przypadku $\lambda\to2$, $\varepsilon\to0$ mamy $\lambda-2\le 2(1-\delta)/(k\log r)+O(1/\log^2 r)$, zaś $\varepsilon\ge1/(kL)$ i $L\sim\log r$. Stąd $h\ge\delta\varepsilon$ dla dużych $r$. Działa (39.1) i §§1–3. Otrzymana sprzeczność ze wszystkimi możliwymi ciągami zer zapewnia ścisłe znaki. Przejście do $SR_r$ przez [XXI §1](ALFA_XXI.md) daje (40.1).

**Co dalej.** Aby wykazać ostrość $1/k$, należałoby dla każdego ustalonego $\delta>0$ odrzucić poziom $\lfloor r-(1+\delta)r/(k\log r)\rfloor$ od pewnego miejsca albo znaleźć inny próg. W tym zakresie przy $\theta=0$ warunek (39.1) odpada. Zanik rozdzielenia w jednym modelu nie jest świadkiem ujemnego minoru.
