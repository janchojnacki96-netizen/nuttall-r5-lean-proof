# Alfa XIX · pełna reszta i wspólna wysokość obcięcia

16 grudnia 2026 · [G07](STATUS.md) · [XVIII](ALFA_XVIII.md) · [Macierz](ALFA_XX.md) · [Wnioski](ALFA_XXI.md) · [Testy](check_alfa_xix_xxii.py)

**Wynik XIX.1 do audytu.** Dla $k=3/2,5/2,\ldots$ i pełnej theta kontrolujemy całą resztę poza dwiema wagami pomocniczymi. Po obcięciu obu wag na tej samej wysokości zachowujemy dokładną równość macierzy. Powyżej obcięcia całkujemy tylko pełną transformatę. Dowód działa przy $qU\le C\log q$ z dowolną stałą $C$, w szczególności na obu oknach H2 i H3 z XVIII §4.

Wracamy do argumentów z Alfy VIII (tail.tex, saddlehalf.tex) i IX (saddle.tex). Wprowadzamy wspólną wysokość i osobno szacujemy dwa poziome odcinki. Dzięki temu odpadają oszacowania błędów poszczególnych momentów przez odwrotność macierzy. Poniżej podajemy argument od danych skalarnych XVIII. Żadna osłona jądra nie jest założeniem XIX.1.

## 1. Dane i dokładny podział

Używamy oznaczeń XVIII §§1, 4, 6. Mamy $m=2q$ całkowite, $\lambda=p/q=1+\delta$, $|\delta|\le C_0\varepsilon$, $0\le\theta\le\theta_c<1$, $k$ ustalone. Stałe mogą zależeć od tych ograniczeń. Piszemy

$$
P=\pi/2,\quad \mu=1-1/k,\quad B=\log4,\quad B_3=\log9,\quad
\zeta(x)=\theta+(1-\theta)x,\quad z=L(\zeta(x)^k-1),\quad x=1+\varepsilon H(z).
$$

Litera $z$ pod całką oznacza zmienną całkowania. Amplitudę zespoloną z XVIII §3 oznaczymy później przez $Z$. Dla $j=1,2$ oraz $x_1=1/10$ wprowadzamy

$$
h_j(x)=j^4 e^{9z/4}\left(1-\frac{3e^{-z}}{2q\varepsilon j^2}\right)
 e^{-q\varepsilon j^2e^z},\qquad h_F=H_F.
$$

Funkcja $H_F$ jest określona w XVIII §6. W prawej półpłaszczyźnie $\zeta$ używamy głównej potęgi. Na rzeczywistej półosi $h_F$ jest sumą takich składników od 1. Dla $x<0$ w pobliżu zera wykorzystujemy przedłużenie **pełnej** funkcji przez parzystość z XVIII §6. Nie przedłużamy analitycznie pojedynczych składników przez punkt rozgałęzienia.

$$
\mathcal L(h;s,N)=\int_s^\infty e^{qwx}h(x)\,dx+
 e^{qws}\sum_{l=0}^{N-1}\frac{(-1)^l h^{(l)}(s)}{(qw)^{l+1}},\quad
 L_F=\mathcal L(h_F;0,J),\quad L_j=\mathcal L(h_j;x_1,n).
$$

Bierzemy $R=P(1+d)+\eta$, $J=\lfloor2Rq\varepsilon\rfloor$, $n=\lfloor\gamma q\rfloor$ z małymi stałymi dodatnimi $\eta,\gamma$ dobranymi niżej. Zapisujemy $L_R=L_F-L_1-L_2$. Dla dowolnej transformaty $L_\bullet$ oznaczamy

$$
W_\bullet(w)=\sqrt{q/(2\pi\varepsilon)}\,w^{-m}L_\bullet(w),\qquad
\mathcal M_C(W)=\int_C v_p(w)v_p(w)^{\mathsf T} W(w)\,\frac{dw}{2\pi i},
\quad v_p=(1,w,\ldots,w^{p-1})^{\mathsf T}.
$$

Oszacowania dotyczą wariacji miary po przeniesieniu wykładnika z jądra do wagi, czyli

$$
d\mu_\bullet=e^{q(2G-\ell)}W_\bullet\,\frac{dw}{2\pi i},\quad
D=\Re(2G-\ell-2\log w),\quad
F_u=wH(z_u)-e^{z_u+u},\quad E=\Re(w+\varepsilon F_0).
$$

W szczególności $D=\Re\varphi-E$ na prawym arkuszu. Litera $u$ jako indeks oznacza logarytm kwadratu numeru składnika. W zapisie $w=u+iv$ oznacza część rzeczywistą punktu.

Niech $K$ będzie poziomicą z §2, $A=a+ib$ jej górnym końcem. Ustalmy dużą stałą $V$ i oznaczmy $A'=A+\varepsilon^5$, $a'=\Re A'$, $a'_+=\max(a',0)$, $a'_-=\min(a',0)$. Droga $\Gamma_3$ to $K+\varepsilon^5$ z wyjściem

$$
w_3(v)=a'_++a'_-v/b+iv,\qquad b\le v\le V
$$

i jego odbiciem. Powyżej $V$ i poniżej $-V$ kontynuujemy po pionach ze stałą częścią rzeczywistą $\Re w_3(V)$. Te dwa piony oznaczamy przez $C_\infty$. Drogi są skierowane w górę. Niech $\Sigma,\Gamma_2$ będą drogami z XX §1 kończącymi się na tych samych wysokościach $\pm V$. Łączniki $B_1,B_2$ biegną u góry od końca każdej drogi do $w_3(V)$, u dołu w odwrotnym kierunku po odbiciu. Wtedy dla macierzy $M_F$ na pierwotnej prostej

$$
\begin{aligned}
M_F={}&\mathcal M_\Sigma(W_1)+\mathcal M_{\Gamma_2}(W_2)
+\mathcal M_{\Gamma_3}(W_R)+\mathcal M_{C_\infty}(W_F)\\
&+\mathcal M_{B_1}(W_1)+\mathcal M_{B_2}(W_2),\\
\|\mu_R\|_{\Gamma_3}
+\|\mu_F\|_{C_\infty}+\|\mu_1\|_{B_1}+\|\mu_2\|_{B_2}
&\le \exp(-c q\varepsilon^3).
\end{aligned}
\tag{19.1}
$$

Tu i dalej kreski normy na drodze oznaczają wariację. Równość wynika z przeniesienia pełnego pionu na $\Gamma_3\cup C_\infty$, rozdzielenia **tylko na skończonej części** i deformacji dwóch skończonych całek. Wszystkie drogi przecinają oś rzeczywistą po prawej od jedynego możliwego bieguna $w=0$. Zanik przy ustalonym $q$ z XVIII §6 wystarcza do deformacji pełnego pionu, gdyż $J>2p-2-m$ z §3 poniżej. Wielomiany przy $x_1$ nie zmieniają równości, bo odejmujemy dokładnie te same funkcje, które dodajemy. Osłona w (19.1) pozostaje prawdziwa z ustaloną potęgą $1+|w|$ pod całkami.

## 2. Poziomica i faza na wyjściu

W otoczeniu głównego łuku mamy $\varphi'=T M$, $M=-J_{\rm in}$ z XVIII. Można dopuścić dowolny ustalony, ograniczony fragment wyjścia, poszerzając dziedzinę potencjału z dala od zera i ujemnej półosi. Dla $V^{(0)}=2\log w-w-\varepsilon w(\log w-1)$ przy końcach $a\pm ib$ wzór dla $-J_{\rm in}$ wynosi

$$
\frac{2}{R_a w}+\varepsilon\int_0^\infty
\frac{dt}{(t+w)\sqrt{(t+a)^2+b^2}},\qquad R_a=\sqrt{a^2+b^2}. \tag{19.2}
$$

Istotnie $\langle1/(\xi-w)\rangle=0$ wewnątrz obwodu przez deformację do nieskończoności. Po odjęciu $\log w$ używamy wzoru na iloraz różnicowy logarytmu jako całkę z $1/((t+\xi)(t+w))$ oraz $\langle1/(\xi+t)\rangle=1/\sqrt{(t+a)^2+b^2}$ z residuum. Obwód omija ujemną półoś. Zbieżność przy nieskończoności jest jednostajna. Dla dokładnego potencjału koszt zmiany w (19.2) przy tych samych końcach to $O_V(\varepsilon^2)$ z pochodnymi, przez wzór Cauchy'ego.

Przy parametrach zerowych najpierw tniemy pionowo. Po prawej od cięcia $\varphi'=T/w$ ma dodatnią część rzeczywistą, bo $T$ leży w pierwszej ćwiartce dla $x,y>0$, a $1/w$ w czwartej. Na prawym brzegu cięcia dla $0<y<2$ pochodna po $y$ części rzeczywistej fazy wynosi $\sqrt{4-y^2}/y>0$. Faza w końcu ma część rzeczywistą zero, na dodatniej osi przy zerze dąży w części rzeczywistej do $-\infty$, a w prawo do $+\infty$. Jest więc dokładnie jeden wykres $x_K(y)$ z $\Re\varphi=0$ na prawo od cięcia. Przenosimy cięcie na wykres, zachowując po jego prawej stronie ten sam arkusz.

Dla małych parametrów używamy stałego obwodu wokół tego wykresu. Poza końcami wykres utrzymuje się przez twierdzenie o funkcji uwikłanej. W karcie $w=A+it$ mamy $\varphi=(2i/3)t^{3/2}(1+O(\varepsilon+|t|))$. Wybrana gałąź poziomicy wchodzi z prawego dołu i daje
$x_K(b-\tau)=a+(\sqrt3+O(\varepsilon))\tau+O(\tau^2)$ z jednostajną kontrolą pochodnych przez analityczną kartę. Na dolnym końcu stosujemy odbicie. Aby sprawdzić zgodność stałych, całkujemy $G'$ wokół łuku. Prawy brzeg biegnie w górę, suma pochodnych na brzegach to $V[0]'$, a okres $G$ wynosi $2\pi i\lambda$. Stąd różnica wartości $2G-V[0]$ w końcach na prawym brzegu to $2\pi i\lambda$. Po odbiciu mamy tę samą część rzeczywistą, a po pomnożeniu przez $q$ wykładniki są zgodne, bo $q\lambda=p$. Po obu stronach łuku pochodna normalna skierowana od łuku jest dodatnia z przeciwności pochodnych fazy na brzegach. Łuk i drogi z §1 omijają zero jednostajnie.

Na wyjściu do $V$, na razie bez przesunięcia $\varepsilon^5$, kładziemy $h=\sqrt{v^2-b^2}$, $a_\pm$ jak dla $a'$ i $w=a_++a_-v/b+iv$. Z (19.2) przez $t=1/s-s$,

$$
M(w)=\frac{2}{R_a w}+\varepsilon I(iv)+O_V(\varepsilon^2),\qquad
I(iv)=\int_0^1\frac{ds}{1-s^2+ivs}.
$$

Dla $a\ge0$ mamy $T=ih$, a $\Re M\ge c_V\varepsilon$ przez $\Re I(iv)>0$. Dla $a<0$ mamy $w'/w=1/v$ i
$T=ih+(a_-/b)v(v-b)/h+O_V(\varepsilon^2h)$, gdzie kreska oznacza pochodną po $v$. Rozwinięcie jest jednostajne, gdyż $(v-b)/h^2=1/(v+b)$. Tutaj $\Re T\le0$ dokładnie z kwadratu pierwiastka. W obu przypadkach $\Re(T M w')\le-c_V\varepsilon h$. Przesunięcie zmienia wartość fazy o $O_V(\varepsilon^5)$ przez ograniczoność pochodnej. Zatem

$$
\Re\varphi(w_3(v))\le C_V\varepsilon^5-c_V\varepsilon(v-b)^{3/2},\qquad
|\Re\varphi|_{K+\varepsilon^5}\le C\varepsilon^5 . \tag{19.3}
$$

## 3. Zapas dla trzeciego składnika i koszt pierwszego pionu

Z XVIII §1 i końca §4, przy $qU\le C\log q$, dla $Q_\nu=e^{z_\nu+\nu}$ mamy

$$
a\ge-\pi d\varepsilon-O(\varepsilon^2),\quad
\delta\le(1+Pd)\varepsilon+O(\varepsilon^2),\quad
\Re Q_{B_3}(A)\ge c\varepsilon^2,\quad
\Re(V[B_3]-V[0])(A)\ge c\varepsilon^3 .
$$

Istotnie $\log q/q=o(\varepsilon^N)$ dla każdego stałego $N$, więc dowód przez porównanie średnich $\Re Q_\nu$ obejmuje cały ten zakres. Mamy $J-2q\delta\ge(\pi-2+\eta)q\varepsilon$. Ostatnie dwie osłony przechodzą na górną połowę $K+\varepsilon^5$. Przy końcu wynika to z $\partial_w Q_\nu=1+O(\varepsilon)$, $\Re(w-A)\ge c|w-A|$ i $\partial_\nu V[\nu]=\varepsilon Q_\nu$. Dalej $\Re w\ge c>0$. W konsekwencji $0\le\Im z_{B_3}(w)\le P-c\varepsilon^2$ na tej połowie, przez równanie siodła i symetrię.

Na wyjściu potrzebujemy dokładniejszej osłony niż $D=O_V(\varepsilon)$ dla $t$ nieograniczonego. Liczymy najpierw bez przesunięcia. Mamy $D(b)\le2P(1+d)\varepsilon+O(\varepsilon^2)$ oraz $dE/dv=a_-/b-P\varepsilon+O_V(\varepsilon^2)$ przez $F_0'=H(z_0)$. Z rozwinięcia $T$ z §2 wynika

$$
D'(v)=\varepsilon(P-h\Re I(iv))
-\frac{a_-}{b}\left(1-\frac{v-b}{h}\right)
-\frac{a_+h}{v^2}+O_V(\varepsilon^2).
$$

Przy $v=b$ bierzemy granice. Podstawienie $s+1/s$ daje $\Re I(iv)=\int_2^\infty dt/(t^2+v^2-4)$. Zatem przy $v\ge2$,
$P-\sqrt{v^2-4}\Re I(iv)=\arcsin(2/v)\le 2P/v$ przez wypukłość. Zmiana pierwiastka na $h$ kosztuje $o_V(1)$, a dla $v<2$ wystarczy $P\le2P/v$. Ponadto $1-(v-b)/h\le b/v$. Po całkowaniu i powrocie do przesuniętego wyjścia dostajemy

$$
D(w_3(v))\le 2P(1+d)\varepsilon(1+\log(v/2))+o_V(\varepsilon). \tag{19.4}
$$

Wybieramy $\eta>0$ tak, by $(P(1+d)+3\eta)\theta^{k-1}<P$ jednostajnie. Jest to możliwe przez ścisłą wypukłość $t^{1-k}$ i $\theta_c<1$. Poniżej jeszcze zmniejszymy $\eta$. Na dysku $|x|\le\varepsilon(R+2\eta)$ mamy $|h_F|\le q^{C_1}$. Rzeczywiście rozwinięcie $z$ daje
$|\Im z|\le\theta^{k-1}(R+2\eta)+o(1)$ i $\Re z\ge-L-O(1)$. Przy $\theta=O(\varepsilon)$ wystarcza $L|\zeta|^k=o(1)$ i parzystość, przy $\theta/\varepsilon\to\infty$ błąd to $O(\varepsilon\theta^{k-2})=o(1)$. Tam, gdzie używamy szeregu, ogólnie w pasie $|\Im z|\le P-c\varepsilon^2$, $\Re z\ge-L-O(1)$ mamy dla sumy od $j_0=1$ lub $3$

$$
\left|\sum_{j\ge j_0}h_j\right|\le q^{C_2}(1+e^{3\Re z})\exp(-j_0^2 q\varepsilon\Re e^z). \tag{19.5}
$$

Po wyłączeniu wykładnika zostaje suma wielomianu w $j$ razy $\exp(-c\varepsilon^2(j^2-j_0^2))$, bo $q\varepsilon e^{-L}=\pi$. To daje także lokalnie normalną zbieżność.

Na pionie od $0$ do $i\varepsilon R$ odejmujemy wielomian stopnia $J-1$. Dolne wyrazy po całkowaniu wielomianu przez części kasują sumę w $L_F$. Resztę oraz wyrazy na górze ograniczają odpowiednio

$$
q^{C_3}\int_0^R e^{-q\varepsilon vs}(s/(R+2\eta))^J\,ds,\qquad
q^{C_3} e^{-q\varepsilon vR}
\sum_{l<J}(R/(R+2\eta))^l\sum_{j=0}^l
  (l/(q\varepsilon R|w|))^j . \tag{19.6}
$$

Wynika to z osłon współczynników w zmiennej $x/\varepsilon$. Gdy $u\to0$, mamy $v\ge2-o(1)$ i $|w|\ge2-o(1)$, więc ostatnia suma kosztuje najwyżej $\exp(o(q\varepsilon))$. Maksimum wykładnika pierwszej całki po podzieleniu przez $q\varepsilon$, nawet po dopuszczeniu $s>0$, wynosi

$$
-2R(1+\log(v/2)+\log(1+2\eta/R))+o_V(1).
$$

Otrzymujemy je w $s=J/(q\varepsilon v)$. Na wyjściu stosujemy (19.4), a na przesuniętym łuku przy $u\to0$ mamy $v\to2$ i $D\le2P(1+d)\varepsilon+o(\varepsilon)$ z (19.3) i rozwinięcia $E$. Dla wyrazów na górze wystarcza $1+\log(v/2)\le v/2$. Pozostaje w obu osłonach spadek $c q\varepsilon$ w logarytmie. Gdy $u$ jest oddzielone od zera po prawej, $D=-u+O_V(\varepsilon)$ pochłania koszt $O_V(q\varepsilon)$. Taki podział przez podciągi daje jednostajny zapas, bo każdy ciąg ma podciąg jednego z obu typów.

## 4. Łącznik i dwa piony przy punkcie pomocniczym

Ustalamy małe $\xi>0$. Na górnej połowie przesuniętego łuku przyjmujemy $\psi=\Im z_{B_3}(w)$, na wyjściu $\psi=\Im z_{B_3}(A')$. Niech $x_0=1+\varepsilon H(-\xi L+i\psi)$, $X_0=\Re x_0$. Wtedy

$$
X_0=\frac{(1-\xi)^{1/k}-\theta}{1-\theta}+O(L^{-2})\in[x_1+c,1-c],
\qquad \Im x_0/\varepsilon=\psi(1-\xi)^{-\mu}+O(L^{-2}).
$$

Po pionie z §3 idziemy po $x=X+i\varepsilon R(X)$, $R(X)=P(1+d(1-X))+\eta$, $0\le X\le X_0$, potem pionowo do $x_0$. Na pierwszym fragmencie i pod nim $|\Im z|\le P-c$ dla małego $\eta$ przez tę samą wypukłość co w §3, teraz w punkcie $\zeta(X)\le1-c'$. W przypadku zbliżania się do $\zeta=0$ używamy tego samego rozdziału co przy dysku. Na końcowym pionie $\Im z$ rośnie z wysokością przez dodatniość $\Re\zeta^{k-1}$, więc pozostaje w pasie (19.5). Gdy $u\to0$, $\psi\to P$ i ostatni pion prowadzi w górę przez ścisłą nierówność wypukłości w $(1-\xi)^{1/k}$.

Na pierwszym fragmencie przy $u\to0$ mamy $u\ge-Pd\varepsilon v-O_V(\varepsilon^2)$ z §3 i nachylenia łuku. Zatem

$$
\Re(wx)-E(w)\le -(1-X)(u+Pd\varepsilon v)-\varepsilon v\eta+o_V(\varepsilon)
\le-c\varepsilon .
$$

Ten sam spadek utrzymuje się na pionie końcowym. Przy $u\ge c>0$ wystarcza $X_0\le1-c'$. Wraz z (19.3) i (19.5) daje to potrzebną osłonę. Drogi dla $L_1,L_2$ zaczynamy pionowo w $x_1$ do $x_1+i\varepsilon R(x_1)$, dalej są identyczne jak dla $L_F$. Od tego miejsca pod całką pozostaje dokładnie suma od $j=3$. Wolno to zrobić, bo $\Re\zeta>0$ na wspólnej części, a drogi leżą w dziedzinie zbieżności lub w otoczeniu zera dla pełnej funkcji.

W dysku stałego promienia $r_1$ przy $x_1$ zachodzi $\Re\zeta\ge c$, $|\zeta|\le1-c$, więc $|h_j|\le\exp(q^{1-c'})$ dla $j=1,2$ z pewnym $c'>0$. Wybieramy $\gamma$ tak małe, by $4\gamma/(r_1\inf|w|)<1/2$. Wielomian Taylora stopnia $n-1$ na połowie dysku ma tę samą osłonę z mnożnikiem 2. Po całkowaniu przez części dolne wyrazy kasują sumę w $L_j$, a górne przez Cauchy'ego i szereg geometryczny kosztują najwyżej

$$
C\exp(q^{1-c'}+qux_1-q\varepsilon vR(x_1)).
$$

Jest to kontrolowany punkt łącznika, bo $q^{1-c'}=o(q\varepsilon)$. Reszta na pionie ma osłonę $C\exp(q^{1-c'}+qux_1)(C\varepsilon)^n$, co pochłania nawet koszt $\exp(O_V(q))$. W tym kroku korzystamy z ograniczenia $v\le V$.

## 5. Wspólna całka od trzeciego składnika

Prowadzimy $z=s+i\psi$ od $s=-\xi L$ do nieskończoności. W tym obszarze $1+s/L\ge1-\xi$ i analityczna odwrotność $x(z)$ daje dopuszczalną deformację. Łączniki w nieskończoności znikają dzięki $\cos\psi\ge c\varepsilon^2$. Przez (19.5) koszt całki poza wykładnikiem jest co najwyżej wielomianowy w $q$. Do $s=L$ wynika to z długości i amplitudy, a dalej $e^s\cos\psi$ dominuje nad liniowym wzrostem $|H|$ i nad amplitudą z zapasem całkowalności. Wystarczy więc oszacować $u+\varepsilon\max W$ dla

$$
W(s;w)=\Re(wH(s+i\psi))-e^{s+B_3}\cos\psi,\qquad
R_w(s)=\Re(wH'(s+i\psi)).
$$

Na przesuniętym łuku maksimum wypada w $s_0=\Re z_{B_3}(w)$, gdzie $W'=0$. Dla $\arg w\le\pi/4$ mamy $R_w>0$ i $|R_w'/R_w|=O(1/L)$, więc $e^{-s}R_w$ maleje. Dla większego kąta

$$
R_w=|w|\,|1+(s+i\psi)/L|^{-\mu}
\cos(\arg w-\mu\arg(L+s+i\psi)).
$$

Kąt rośnie w $(0,\pi)$, więc do zmiany znaku oba czynniki po $|w|$ maleją, a potem $W'<0$. Maksimum daje $E(w)-\Re(V[B_3]-V[0])(w)$ po powrocie do $u+\varepsilon W$. Stosujemy §3 i (19.3).

Na wyjściu niech $l=v/b$, $s_0=\Re z_{B_3}(A')$. Ponieważ $w=l A'-(l-1)a'_+$ i $\Im H'(s_0+i\psi)<0$, mamy

$$
0<R_{A'}(s_0)=e^{s_0+B_3}\cos\psi
\le R_w(s_0)\le lR_{A'}(s_0).
$$

Rzeczywiście przy $a'\le0$ mamy dokładne mnożenie przez $l$, a przy $a'>0$ rośnie tylko część urojona $w$. Z monotoniczności powyżej maksimum wypada między $s_0$ i $s_0+\log l$. W tym zwartym przedziale

$$
\Re((w-A')H(s+i\psi))=-\psi(v-b)+O_V(\varepsilon(v-b)).
$$

W $F_0$ odpowiada temu $-P(v-b)+O_V(\varepsilon(v-b))$ przez $F_0'=H(z_0)$ i $\Re(w-A')=O_V(\varepsilon(v-b))$. Ponieważ $\psi=P+O_V(\varepsilon)$, po porównaniu z maksimum w $A'$ dostajemy

$$
D+u+\varepsilon\max W\le
 C_V\varepsilon^5-c\varepsilon^3+C_V\varepsilon^2(v-b)
 -c_V\varepsilon(v-b)^{3/2}\le-c'\varepsilon^3 .
$$

W ostatnim kroku maksimum dwóch wyrazów zależnych od $v-b$ ma rząd $O_V(\varepsilon^4)$. Wraz z §§3–4 kończy to osłonę $\mu_R$ na całej skończonej drodze.

## 6. Wysokie piony i poziome odcinki obcięcia

Przy dużym $v$ i $|u|\le1$ z XVIII §6 otrzymujemy ze stałą niezależną od późniejszego $V$

$$
D(u+iv)\le 2\delta\log v+C\varepsilon+C|u|/v^2. \tag{19.7}
$$

Istotnie przy parametrach zerowych część regularna ma na osi urojonej rzeczywistą część zero, a jej pochodna jest $O(1/v^2)$. Zmiana części regularnej i $\Re\ell$ kosztuje $O(\varepsilon)$ w stałym otoczeniu nieskończoności. Na $C_\infty$ mamy $-C\varepsilon V\le u\le C\varepsilon$ i $v\ge V$. Przy ustalonym $V$ warunek $|u|\le1$ będzie spełniony.

**Pełna transformata.** Wybieramy małą stałą $\eta_1>0$. Droga w $x$ biegnie od zera do $i\varepsilon\eta_1$, następnie po wykresie

$$
x=X+i\varepsilon\eta_1/(1+(X_+)^{k-1}),\qquad X\ge0,\quad X_+=\max(X,0).
$$

Na wykresie i pod nim $|\Im z|\le\pi/4$, $|\Re z-z(X)|\le1$ przez $\partial_x z=\zeta^{k-1}/\varepsilon$ i wybór $\eta_1$. U zera obowiązuje rozszerzenie z §3. Długość nad $[0,2]$ jest ograniczona również dla $k=3/2$ przez monotoniczność wysokości. Na pierwszym pionie stosujemy (19.6) z wysokością $\eta_1$ i dyskiem $c_0\varepsilon$, $c_0>2\eta_1$. Przy dużym $V$ mamy $J/(q\varepsilon\eta_1 v)<1/2$. Wyrazy górne kosztują $q^C e^{-q\varepsilon\eta_1v}$, reszta po rozszerzeniu do nieskończoności i użyciu $J!\le J^J$ kosztuje najwyżej $q^C(C'/v)^{J+1}$. Po (19.7) obie są ograniczone przez $v^{-c q\varepsilon}$ dzięki zapasowi w $J-2q\delta$.

Na wykresie nad $[0,2]$ mamy $uX\le C\varepsilon$ i spadek $c\varepsilon v$ na jednostkę $q$. Dla $X\ge2$ zachodzi $z(X)\ge(X-1)/\varepsilon$ przez wypukłość. Część $\varepsilon e^{z(X)}$ pochłania koszt $uX$, dalsza część z $\varepsilon v/(1+X^{k-1})$ daje co najmniej $c\varepsilon\sqrt v$ przez nierówność między średnimi, a pozostała wystarcza do całkowania i pochłonięcia amplitudy (19.5). Po (19.7) również tu dostajemy $v^{-c q\varepsilon}$ po zwiększeniu $V$.

**Odcinki poziome.** U góry $v=V$ oraz $-1\le u\le C\varepsilon$, o ile po wyborze $V$ oba nachylenia wyjść w XX są dostatecznie małe. Dla $L_j$ stosujemy ten sam wykres od $X=x_1$, poprzedzony pionem do jego początku. Na pionie argument z §4 daje dla reszty $\exp(-c q\log(1/\varepsilon))$ po normalizacji. Wyrazy górne oraz całka po wykresie nad $[x_1,2]$ mają wykładnik podzielony przez $q$ nie większy niż

$$
u x_1+2u_+-c\varepsilon V+o(\varepsilon)
$$

przed dodaniem $D$. Dla $X\ge2$ zachowujemy $ux_1$, a koszt $u_+X$ pochłaniamy jak wyżej, uzyskując spadek $c\varepsilon\sqrt V$. W (19.7) wyraz $C|u|/V^2$ dla ujemnego $u$ pochłania $ux_1$ po wyborze $C/V^2<x_1/2$. Pozostały koszt $O(\varepsilon(1+\log V))$ pochłania spadek. Oba odcinki kosztują więc $O(\exp(-c q\varepsilon))$.

Odbicie daje wszystkie dolne części. Wybór stałych nie jest kołowy. Najpierw ustalamy ograniczenia parametrów, małe $\xi,\eta,\eta_1$ i dużą wysokość $V$. Następnie ustalamy małe $\gamma$ również według XX §1 i jeszcze mniejsze nachylenia wyjść. Dopiero wtedy zwiększamy $q$. Stałe w osłonach na częściach zwartych mogą zależeć od ustalonego $V$. Dowodzi to (19.1). W [XX](ALFA_XX.md) trzeba uwzględnić, że jeden z poziomych odcinków dotyka końca drogi macierzy odniesienia.
