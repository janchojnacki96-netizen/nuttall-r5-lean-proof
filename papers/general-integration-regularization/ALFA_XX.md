# Alfa XX · macierz odniesienia i dwa siodła

16 grudnia 2026 · [G07](STATUS.md) · [Reszta](ALFA_XIX.md) · [Wnioski](ALFA_XXI.md) · [Testy](check_alfa_xix_xxii.py)

**Wynik XX.1 do audytu.** Dla parametrów XIX i $|Z|\le q^{1-\sigma}$, $0<\sigma<1$ ustalonego, otrzymujemy

$$
\frac{\det M_F}{\det M^\circ}
=|1+Z|^2-\beta^2|Z|^2+
O_{\log}\left((1+|Z|)^2(q^{-1/5}+(1+|Z|)/q)\right). \tag{20.1}
$$

Tutaj $M^\circ=\mathcal M_\Sigma(W_1)$ jest odwracalna, $Z=\exp(\mathcal H+i\Theta)$, a $\beta$ pochodzi z XVIII §3. W szczególności $qU\le C\log q$ wymagane w XIX wynika z definicji $Z$ i niezerowej granicy $\mathcal Z$. Znak mianownika po pomnożeniu przez $(-1)^{p(p-1)/2}$ rozstrzygamy w [XXI](ALFA_XXI.md). Przez $O_{\log}$ dopuszczamy ustaloną potęgę $\log q$. Argument rozwija wersję z VIII i IX, podaje macierze lokalne z orientacjami i zachowuje końce obcięcia z XIX.

## 1. Dwie wagi na skończonych drogach

Wybieramy $0<2\kappa<\kappa_1$ małe, przy ustalonym $V$ z XIX. Droga $\Sigma$ składa się z $K$, odcinka $A+(-\kappa_1+i)\tau$ do wysokości $V$ i odbicia. Na $\Gamma_2$ współrzędna rzeczywista przy wysokości $v$ wynosi

$$
x_2(v)=
\begin{cases}
\max(x_K(v)+\varepsilon^6,a+D_*),& |v|\le b,\\
a+D_*-\kappa(|v|-b),& b\le |v|\le V ,
\end{cases}
\qquad D_*=\Re w_*-a+\kappa(\Im w_*-b)
=\kappa B^2\varepsilon^2+O(\varepsilon^3).
$$

Stąd siodło $w_*$ należy do $\Gamma_2$. Współrzędne na wyjściach pozostają większe od $-1$. Obie drogi perturbacji $\Gamma_2,\Gamma_3$ są odległe od $\Sigma$ o co najmniej $c\varepsilon^6$. Wynika to z poziomej różnicy, ograniczonych nachyleń i faktu, że nachylenie wyjścia w XIX to $O(\varepsilon)$. Na $\Sigma$ poza $K$

$$
\Re\varphi\le-c\min(\tau^{3/2},1).
$$

Blisko końca używamy karty z XIX z $t=(1+i\kappa_1)\tau$. Dalej przy zerowych parametrach $\varphi'=\sqrt{1+4/w^2}$ ma na tej prostej dodatnie obie części, więc $\Re((-\kappa_1+i)\varphi')<0$. Pozostaje zastosować zwartość. W karcie $(-3\varphi/4)^{2/3}$ górne wyjście ma kąt $-\pi/3+\arctan\kappa_1+O(\varepsilon)$.

Dla obu wag na tych drogach i w ich dostatecznie małym stałym otoczeniu mamy, przy $\nu=\log j^2$,

$$
W_j=f_{j,q} e^{-qV[\nu]},\qquad
f_{j,q}=\mathfrak f_j+O_{\log}(q^{-1/5}),\qquad
\mathfrak f_j=\frac{j^4 e^{9z_\nu/4}H'(z_\nu)}
 {\sqrt{w(H'(z_\nu)-H''(z_\nu))}}. \tag{20.2}
$$

Pierwiastek kontynuujemy z dodatniej półosi. Model dąży do $j^{-1/2}w^{7/4}$, jest ograniczony i oddzielony od zera. Pierwsza równość definiuje dokładną amplitudę. Poniżej sprawdzamy drugą dla **pomocniczych** transformat z XIX.

Dla górnej połowy prowadzimy $z=z_\nu+s$, $s=t-i\min(t,1)/10$, $-\xi L\le t\le R_0$. Tutaj $\xi>0$ jest małe, $R_0$ duże i ustalone. Różnica faz $wH(z)-e^{z+\nu}$ i jej wartości w siodle podzielona przez $|w|$ wynosi

$$
e^{i\arg w}H'(z_\nu)(s+1-e^s+O(|s|^2/L)).
$$

Dla $t\ne0$, $b_t=\min(t,1)/10$, liczby $t+1-e^t\cos b_t$ i $b_t-e^t\sin b_t$ są ujemne. Dla $t<-2$ wystarcza $|\cos b_t|\le1$, na $[-2,1]$ pierwsza nierówność wynika z dodatniej drugiej pochodnej $e^t\cos(t/10)$, a przy $t\ge1$ bezpośrednio z wykładnika. Dla drugiej używamy $|\sin b_t|\le|b_t|$ dla $t<0$ oraz $e^t(1-t^2/600)>1$ dla $0<t\le1$. Obie liczby mają ścisły ujemny wyraz kwadratowy przy zerze i liniowy spadek przy $-\infty$. Są to współczynniki odpowiednio przy cosinusie i sinusie argumentu $w$. Dla $0\le\arg w\le\pi/2+\eta_0$, po zmniejszeniu $\eta_0,\xi$, dostajemy więc spadek $c\min(t^2,|t|)$. Wybór dużego $R_0$ jest możliwy przed zmniejszeniem $\eta_0$, bo na pionie powrotnym przy $t=R_0$ mamy $|\Im z|\le\pi/2-0.05$ i dominuje $-e^{\Re z+\nu}\cos(\Im z)$. Dalej na rzeczywistej półosi wykładnik podwójnie wykładniczy pochłania amplitudę i wzrost od $H$.

Lewy koniec drogi ma obraz $x_-$ z $\Im x_-\ge c$, $x_1+c\le\Re x_-\le1-c$, bo $\zeta(x_-)\to(1-\xi+i\xi/10)^{1/k}$. Łączymy go prosto z $x_1$. W stałym otoczeniu tego odcinka o promieniu $r_*>0$ mamy $\Re\zeta\ge c$, $|\zeta|\le1-c$, co daje $|h_j|\le\exp(o(q))$. Deformacja nie wymaga zbieżności szeregu w tym otoczeniu, wystarcza analityczność pojedynczego składnika w prawej półpłaszczyźnie $\zeta$. Po $n$ całkowaniach przez części wyrazy w $x_1$ kasują sumę w $L_j$. W drugim końcu koszt jest najwyżej $\exp(q\Re(wx_-)+o(q))$, a dla pozostałej całki

$$
\exp(q\max(u x_1,\Re(wx_-))+o(q))
  \left(\frac{\gamma}{r_*|w|}\right)^n .
$$

Istotnie stosujemy osłonę Cauchy'ego i $n!\le n^n$. Najpierw ustalamy $\gamma<r_*\inf|w|/10$ z dolnym ograniczeniem modułu z łuku granicznego, następnie zmniejszamy dopuszczalny zasięg ujemnych $u$ przez wybór nachyleń. Wtedy $\Re(wx_-)\le u-c'$, a $(1-x_1)\max(0,-u)<\gamma\log(10)/2$. Oba koszty są wykładniczo mniejsze od głównego, którego logarytm modułu na jednostkę $q$ wynosi $u+O_V(\varepsilon)$. Wszystkie nierówności mają zapas na otoczeniu dróg.

W oknie $|t|\le(q\varepsilon)^{-2/5}$ błąd kwadratowego przybliżenia wykładnika wynosi $O((q\varepsilon)^{-1/5})$. Pozostała część ma spadek co najmniej $c(q\varepsilon)^{1/5}$ w wykładniku. Całka Gaussa w kierunku $1-i/10$, z $dx=\varepsilon H'(z)\,dz$ i czynnikiem $\sqrt{q/(2\pi\varepsilon)}$, daje (20.2), bo minus druga pochodna fazy wynosi $w(H'-H'')$. Moduł całki i całka modułu są porównywalne przez ścisły spadek. W dolnej połowie stosujemy sprzężenie.

## 2. Druga droga poza oknami

Dla $v=b+\varepsilon^2 s$, $0\le s\le R_1$ z dużym stałym $R_1$, w normie $C^2$ mamy

$$
\frac{\Re S(x_2(v)+iv)+\Re C(A)}{\varepsilon^3}
=-\frac23\Im(s+i\kappa(s-B^2))^{3/2}
 +B\kappa(s-B^2)+O_{R_1}(\varepsilon).
$$

Wynika to z karty XVIII §1, $C'=B\varepsilon+O(\varepsilon^2)$ i faktu, że $s+i\kappa(s-B^2)$ omija zero. Druga pochodna wyrazu głównego to $-1/2$ razy część urojona $(1+i\kappa)^2/\sqrt{s+i\kappa(s-B^2)}$. Argument ostatniej liczby leży między $3\arctan(\kappa)/2$ i $2\arctan(\kappa)+\pi/4$. Mamy więc ścisłą wklęsłość. Dokładne siodło leży na tym odcinku i zeruje pochodną. Stąd spadek względem $U$ jest co najmniej $c(v-\Im w_*)^2/\varepsilon$.

Na pionowej części poniżej $b$, $t=(w-A)/i$ ma argument między $-\pi$ a $-\pi/2$ i moduł porównywalny z $\varepsilon^2$ przez nachylenie $K$. Mamy $\Im\varphi'\le-c\varepsilon$ oraz $\Im C'=O(\varepsilon^2)$, więc $\Re S$ rośnie do góry. Na przesuniętym łuku w pobliżu końca $\Re w-a\ge D_*$ i $|w-A|\le C'(\Re w-a)$. Stąd $\Re(C(w)-C(A))\ge c\varepsilon D_*$, a $\Re\varphi=O(\varepsilon^6)$. Dalej wystarcza $\Re w\ge c>0$. Na wyjściu dla $\tau=v-b\ge R_1\varepsilon^2$ blisko końca spadek $c\tau^{3/2}$ na prostej bez przesunięcia pochłania $O(\varepsilon^2\sqrt\tau)$ od przesunięcia i $O(\varepsilon\tau)$ od zmiany $C$, po zwiększeniu $R_1$. Z dala od końca działa argument zwartości z §1. Użyliśmy też $U+\Re C(A)=O(\varepsilon^4)$. Zatem poza dwoma odcinkami skali $\varepsilon^2$ mamy spadek $c\varepsilon^3$.

W konsekwencji po zachowaniu dokładnie dwóch okien z XVIII §3, o półszerokości $q^{-1/2}\log^2 q$ w wysokości, wariacja pozostałej $\mu_2$ jest $O_N(q^{-N})$ dla każdego stałego $N$. Istotnie w części bliskiej oszacowanie kwadratowe daje w wykładniku spadek $c\log^4 q/\varepsilon$, a $qU\le C\log q$. Na oknach (20.2) daje dokładnie gęstość z XVIII §3, z dolną orientacją wynikającą z odbicia i odwrócenia kierunku przy mierze $dw/(2\pi i)$.

## 3. Lemat macierzowy XX.2

Podajemy argument również dla zastosowania w XXI. Niech na skończonej drodze $\Sigma$ zorientowanej w górę waga będzie równa $F=f_q e^{-qV_1}$. W całym lemacie przyjmujemy też oba warunki jednostajności z [XXIII §1](ALFA_XXIII.md), w szczególności kontrolę przedłużeń fazy i stosunku długości podłuku do cięciwy. Dla zastosowań do szeregów w XC i C sprawdzenie danych znajduje się w [CI §1](ALFA_CI.md). Zakładamy następujące dane skalarne.

- Łuk $K$ i dwa wyjścia mają jednostajnie ograniczoną długość i regularne karty jak w XIX §2. Końce są oddzielone od siebie. Drogi poza ustalonymi otoczeniami wspólnych końców są rozdzielone, a wyjścia są poprzeczne do łuku w sensie oddzielenia kierunków wychodzących. Zakładamy jednostajne osłony analitycznych kart wraz z odwrotnościami, na środkowej części wykresy z ograniczoną krzywizną i prostoliniowe wyjścia, jak w obu zastosowaniach.
- $G=\lambda\log w+O(1/w)$ ma pochodną analityczną poza $K$, okres $2\pi i\lambda$, $q\lambda=p$. Na $K$ zachodzi $G_++G_-=V_1+\ell$ modulo okres. Faza $\varphi=2G-\ell-V_1$ ma zerową część rzeczywistą na $K$, dodatnią pochodną normalną od obu brzegów, oddzieloną od zera poza otoczeniami końców, i regularne karty $L_A=(-3\varphi/4)^{2/3}$ po lokalnym odjęciu okresu. Łuk w karcie biegnie po ujemnej półosi. Na wyjściach $\Re\varphi\le-c\chi\min(\tau^{3/2},1)$ przy odległości łukowej $\tau$, a kąt początkowy w karcie ma moduł $\le\pi/3-c\chi$.
- Przyjmujemy symetrię względem sprzężenia dla drogi, potencjału i amplitudy, z rzeczywistym dodatnim $f_q$ na przecięciu z osią rzeczywistą. Na drodze $f_q$ jest ograniczona, analityczna lokalnie, a na otoczeniu $K$ o grubości $h$ spełnia $f_q=f_0+O_{\log}(q^{-1/5})$. Tu $f_0,1/f_0$ są analityczne i jednostajnie ograniczone na stałym otoczeniu, logarytm wybieramy z ograniczoną wartością w jednym punkcie. Zarówno $h$, jak i $\chi$ są ograniczone od dołu przez ustaloną odwrotną potęgę $\log q$.

W zastosowaniu §1 mamy $V_1=V[0]$, $f_0=\mathfrak f_1$, a $h,\chi$ można wziąć stałe. Relacja na brzegach wynika przez całkowanie sumy pochodnych od $A$.

**Teza.** Macierz $M^\circ=\mathcal M_\Sigma(F)$ jest odwracalna. Dla argumentów w odległości co najmniej $d_0=(\log q)^{-C_1}$ od $\Sigma$, z dowolnym ustalonym $C_1>0$, mamy

$$
K_q(w,z)=e^{-q(G(w)+G(z)-\ell)}
 v_p(w)^{\mathsf T}(M^\circ)^{-1}v_p(z)
= K_*(w,z)+O_{\log}(q^{-1/5}). \tag{20.3}
$$

Model $K_*$ jest z XVIII §3 z amplitudą $f_0$. To samo dotyczy ustalonej liczby pochodnych po zmniejszeniu otoczenia. Dopuszczamy też punkty w małych stałych dyskach wokół końców obcięcia, o ile w większych dyskach jest tylko ostatni prosty odcinek wyjścia. W szczególności na parach mieszanych mamy $O_{\log}(1)$, także przy dowolnie dużych argumentach.

### Wiersz jednorodny i skoki

Niech $\sigma_3=\operatorname{diag}(1,-1)$, $U(t)=I+t e_{12}$, $L(t)=I+t e_{21}$ i $J_f=\left(\begin{smallmatrix}0&f\\-1/f&0\end{smallmatrix}\right)$. Gdyby macierz była osobliwa, pewien niezerowy wielomian $P$ stopnia poniżej $p$ miałby pierwszych $p$ momentów z wagą $F$ równych zero. Wiersz

$$
(P,\mathcal C(PF))e^{-q(G-\ell/2)\sigma_3},\qquad
\mathcal C H(w)=\int_\Sigma\frac{H(s)}{s-w}\frac{ds}{2\pi i}
$$

zanika w nieskończoności jak $O(1/w)$ przez rozwinięcie drugiego wpisu. Wykładniki są jednowartościowe. Z formuły brzegowej Cauchy'ego, z plusem po lewej, otrzymujemy skok $U(f_q e^{q\varphi})$ na wyjściach. Na łuku jest to

$$
L(f_q^{-1}e^{-q\varphi_-})\,J_{f_q}\,L(f_q^{-1}e^{-q\varphi_+}).
$$

Iloczyn ma przekątną $(e^{-q\varphi_+},e^{-q\varphi_-})$, a wpis dolny lewy zero. W soczewce po stronie plus mnożymy wiersz z prawej przez odwrotność ostatniego czynnika, po stronie minus przez pierwszy. Pozostaje $J_{f_q}$ na $K$ i skoki $L(f_q^{-1}e^{-q\varphi})$ na brzegach soczewki, zorientowanych tak jak $K$.

### Model zewnętrzny

Niech $g=\tfrac14\log((w-A)/(w-\bar A))$ od nieskończoności, $T\sim w$ z cięciem po $K$ i

$$
\log D_q(w)=\frac{T(w)}{2\pi i}\int_K\frac{\log f_q(s)}{T_+(s)(s-w)}\,ds,\qquad
N=D_q(\infty)^{\sigma_3}
\begin{pmatrix}\cosh g&-i\sinh g\\ i\sinh g&\cosh g\end{pmatrix}
D_q^{-\sigma_3}.
$$

Z $g_+-g_-=i\pi/2$ i $D_{q,+}D_{q,-}=f_q$ mamy $N_+=N_-J_{f_q}$, $\det N=1$, $N(\infty)=I$. Dla $f_0$ odjęcie wartości logarytmu w $w$ i ściągnięcie obwodu na dwa brzegi daje dokładnie $\log\mathcal D$ z XVIII §1, bo dodatni obwód biegnie w dół po brzegu plus. W szczególności model i odwrotność czynnika skalarnego są ograniczone. Dla ilorazu $f_q/f_0$ bierzemy mały logarytm. W odległości do $h/2$ od $K$ odejmujemy jego wartość w punkcie, dla $|s-w|\le h/4$ stosujemy Cauchy'ego z kosztem $O(1/h)$, na reszcie wystarcza podzielenie przez odległość. Dalej od łuku stosujemy całkę bez odejmowania, z $T(w)/(s-w)=O(1)$ przy nieskończoności. Całka z $|ds/T_+(s)|$ jest jednostajnie ograniczona. Wynika stąd $D_q/\mathcal D=1+O_{\log}(q^{-1/5})$ oraz $N,N^{-1}=O(\operatorname{dist}(w,\{A,\bar A\})^{-1/4})$ blisko końców.

### Jawna macierz lokalna

Wybieramy $\rho=(\log q)^{-C_2}$ z $C_2$ tak dużym, że $\rho=o(\min(h,\chi,d_0))$. U góry kładziemy $\zeta=q^{2/3}L_A$, zatem $2\zeta^{3/2}/3=-q\varphi/2$ na gałęzi rozciętej po $K$. Niech $\omega=\exp(2\pi i/3)$, $y_j=\omega^j\operatorname{Ai}(\omega^j\zeta)$ i $Y_j=(y_j,y'_j)^{\mathsf T}$. Używamy [tożsamości 9.2.12](https://dlmf.nist.gov/9.2.E12) i [asymptotyk 9.7.5–6](https://dlmf.nist.gov/9.7#ii) z NIST DLMF. Mamy $Y_0+Y_1+Y_2=0$. Kolumny $\mathcal A$ wybieramy kolejno

$$
\begin{array}{c|c}
\arg\zeta &\mathcal A\\ \hline
(0,2\pi/3)&(Y_0,-Y_2)\\
(2\pi/3,\pi)&(-Y_1,-Y_2)\\
(-\pi,-2\pi/3)&(-Y_2,Y_1)\\
(-2\pi/3,0)&(Y_0,Y_1).
\end{array}
$$

Przy dodatnim promieniu skierowanym od zera i trzech pozostałych do zera są to skoki $U(1)$, $L(1)$ na obu skośnych i $J_1$ na ujemnym. Dla każdej używanej funkcji Airy'ego argument po obrocie ma moduł kąta do $2\pi/3$. Stąd jednostajnie w czterech sektorach

$$
\mathcal A=\zeta^{-\sigma_3/4} B_A
 (I+O(|\zeta|^{-3/2}))e^{-2\zeta^{3/2}\sigma_3/3},
\qquad B_A=\frac1{2\sqrt\pi}\begin{pmatrix}1&i\\-1&i\end{pmatrix}.
$$

Wyznacznik jest stały i niezerowy przez wrońskian i tę granicę. Dla $f=f_q$ kładziemy

$$
E_A=N f^{\sigma_3/2} B_A^{-1}\zeta^{\sigma_3/4},\qquad
P_A=E_A\mathcal A e^{-q\varphi\sigma_3/2} f^{-\sigma_3/2}.
$$

Pierwszy czynnik jest analityczny przez $K$, bo $\operatorname{diag}(-i,i) B_A=B_A J_1$. W końcu ma wzrost najwyżej rzędu $|w-A|^{-1/2}$ dla ustalonego $q$, więc osobliwość jest usuwalna. Jego wyznacznik jest stały niezerowy. Macierz $P_A$ daje dokładne skoki przez sprzężenie, przy czym na $K$ obie wartości $\varphi$ są przeciwne lokalnie. Zarówno ona, jak i odwrotność są ograniczone przy końcu dla ustalonego $q$.

W klinie między dodatnią osią karty a faktycznym wyjściem przenosimy skok na to wyjście. Gdy wychodzi poniżej osi, w klinie mnożymy $P_A$ z prawej przez $U(f e^{q\varphi})$, gdy powyżej, przez jego odwrotność. Zmiana kąta w dysku promienia $\rho$ to $O(\rho)=o(\chi)$, więc w klinie na okręgu $\Re\varphi\le-c\chi\rho^{3/2}$. Na okręgu po tej zmianie

$$
P_A N^{-1}=I+O(1/(q\rho^2))+
 O(\rho^{-1/2}e^{-c q\chi\rho^{3/2}}). \tag{20.4}
$$

Pierwszy błąd to iloczyn $O((q\rho^{3/2})^{-1})$ i kosztu $O(\rho^{-1/2})$ od $N,N^{-1}$. Na dole stosujemy $\overline{P_A(\bar w)}$ z odbitymi danymi. Odbicie wymienia strony, a odwrócenie kierunku je przywraca. $N(\bar w)=\overline{N(w)}$ z symetrii $f_q$ w obu zastosowaniach, logarytm na rzeczywistym przecięciu jest rzeczywisty, bo tam $f_q>0$ dla dużego $q$. Ewentualny okres fazy znika w skokach. To uzasadnia (20.4) na dole przy tej samej normalizacji.

### Odwracalność

Brzegi soczewki do okręgów prowadzimy po promieniach karty $\pm2\pi/3$. Na zewnątrz w stałych kartach można kontynuować je po prostych równoległych do ujemnej półosi z przesunięciem równym wysokości przecięcia z okręgiem. Odległość od łuku jest porównywalna z $\rho$. Przy promieniu $s$ w karcie i kącie $\omega_0$ od ujemnej półosi mamy $\sin(3\omega_0/2)\ge c\rho/s$, więc $\Re\varphi\ge c\rho^{3/2}$. Na środkowej części łączymy te krzywe przez odsunięcie normalne porównywalne z $\rho$ z gładką interpolacją na stałej długości. Tu wystarcza dodatnia pochodna normalna. Na wyjściach poza dyskami mamy $\Re\varphi\le-c\chi\rho^{3/2}$.

Dzielimy otwarty wiersz z prawej przez model lokalny w dyskach i zewnętrzny poza nimi. Na pozostałym konturze skoku $\mathcal E$ oznacza różnicę macierzy skoku od identyczności. Przez (20.4) i skończoną długość

$$
\|\mathcal E\|_1+\|\mathcal E\|_2+\|\mathcal E\|_\infty
=O(1/(q\rho^2))+O(\rho^{-1/2}e^{-c q\chi\rho^{3/2}}).
$$

Norma brzegowego operatora Cauchy'ego w $L^2$ jest $O(\rho^{-2})$. Podajemy uzasadnienie dla używanej geometrii. Dzielimy drogi i okręgi w punktach przecięć i na odcinki długości porównywalnej z $\rho$, dostatecznie krótkie w skali krzywizny. Karty i proste zapewniają po przeskalowaniu ograniczone pochodne do rzędu drugiego i dolną granicę stosunku cięciwy do długości. Kąty na okręgach między odrębnymi gałęziami są oddzielone od zera. W szczególności promienie soczewki są oddzielone od wyjścia także przy $\chi\to0$. Na jednej części po odjęciu jądra Hilberta w parametrze długości łuku zostaje jądro ograniczone w skali jednostkowej. Na dwóch częściach stykających się wystarcza $C/(s+t)$ dla odległości od węzła i test Schura z wagą $t^{-1/2}$. Pozostałe części dzieli co najmniej $c\rho$ przez konstrukcję równoległych odcinków, rozdzielenie w kartach i gładkość środkowego łuku. Każdy blok ma więc normę $O(1)$, a liczba par jest $O(\rho^{-2})$.

Dla ustalonego $q$ otrzymany wiersz $R$ ma granice w $L^2$ i co najwyżej logarytmiczny wzrost przy sztucznych końcach, z całek Cauchy'ego gładkich gęstości. Przy prawdziwych końcach jest ograniczony, gdyż pierwotna waga jest tam analityczna, a punkt leży wewnątrz drogi. W węzłach podziału wartości sektorowe są ograniczone. Całki po małych okręgach znikają. Stąd $R=\mathcal C(R_-\mathcal E)$ i $R_-=\mathcal C_-(R_-\mathcal E)$. Norma operatora po prawej wynosi $o(1)$, więc $R=0$, wbrew wyborowi wielomianu. To dowodzi odwracalności bez warunku na jakikolwiek mniejszy blok.

### Jądro, także w punkcie obcięcia

Z tej samej macierzy wyznaczamy moniczny $P$ stopnia $p$ ortogonalny do stopni poniżej $p$ oraz $S_0$ stopnia $<p$ o momentach $-\mathbf 1_{j=p-1}$, $0\le j<p$. Niech $Y$ ma pierwszą kolumnę $(P,S_0)^{\mathsf T}$ i drugą z jej całek Cauchy'ego z wagą $F$. Wtedy $Y=(I+O(1/w))w^{p\sigma_3}$ przez rozwinięcie w nieskończoności i $\det Y=1$ przez brak skoku i usuwalność osobliwości logarytmicznych. Mamy dokładnie

$$
v_p(w)^{\mathsf T}(M^\circ)^{-1}v_p(z)
=\frac{P(w)S_0(z)-S_0(w)P(z)}{z-w}.
$$

Po scałkowaniu prawej strony z $F(z)P_0(z)$ dla $\deg P_0<p$ wolno zastąpić $P_0(z)$ przez $P_0(w)$ z ortogonalności do ilorazu różnicowego stopnia $\le p-2$. Zostaje $P_0(w)\det Y(w)$, co charakteryzuje jądro.

Dla $e^{-q\ell\sigma_3/2}Y e^{-q(G-\ell/2)\sigma_3}$ powtarzamy te same operacje z granicą $I$ w nieskończoności. Teraz $R-I=\mathcal C(R_-\mathcal E)$, a z nierówności operatorowej $\|R_--I\|_2=O_{\log}(q^{-1})$. Gęstość ma normy $L^1,L^2$ rzędu $O_{\log}(q^{-1})$. W odległości $d_0$ od $\Sigma$ dostajemy dla pierwszej kolumny znormalizowanej macierzy model $N_1$ z błędem $O_{\log}(q^{-1})$, ponieważ soczewka i dyski są znacznie węższe od tej odległości. Wzór Cauchy'ego daje to również dla pochodnych.

Blisko końca obcięcia pierwsza kolumna jest analityczna **przez całe wyjście** poza $K$ z samego wzoru wielomianowego. Na stałym okręgu w większym dysku, przecinającym ostatni odcinek poprzecznie, koszt błędu jest $O_{\log}(q^{-1})(1+\operatorname{dist}(w,\Sigma)^{-1/2})$ przez Cauchy'ego i Schwarza dla gęstości w $L^2$ na prostej. Prawa strona jest całkowalna po okręgu. Wzór Cauchy'ego dla różnicy pierwszych kolumn daje zatem tę samą osłonę $O_{\log}(q^{-1})$ wraz z pochodnymi na połowie dysku, również w punkcie styku z $B_1$.

W wyznaczniku dwóch kolumn stały czynnik o wyznaczniku jeden znika. Po wyjęciu wykładników i zamianie $D_q$ na $\mathcal D$ otrzymujemy

$$
K_*(w,z)=\frac{i\sinh(g(z)-g(w))}
 {(z-w)\mathcal D(w)\mathcal D(z)} .
$$

Gdy argumenty są bliżej niż $d_0/4$, stosujemy iloraz różnicowy po odcinku we wspólnym otoczeniu, z osłonami dla odległości $d_0/2$ lub w dysku końca obcięcia. W przeciwnym razie dzielimy wprost. Przy nieskończoności model jest ograniczony. To dowodzi (20.3), z identycznym argumentem na niewielkich otoczeniach punktów.

## 4. Złożenie

Stosujemy XX.2 z $d_0=(\log q)^{-8}$ i w razie potrzeby większym wykładnikiem. Dyski promienia $\varepsilon^9$ wokół obu siodeł są dozwolone. Odcinek $B_1$ blisko punktu styku pokrywa ostatni argument §3, a jego reszta jest oddzielona od $\Sigma$. Dla $B_2$ i $C_\infty$ odstęp przy wysokości $V$ wynika z $\kappa_1>2\kappa$ i z wyboru $\Gamma_3$. Dla dużego $q$ są to stałe dodatnie odstępy. Na parach z różnych dróg nie potrzeba żadnego odstępu **między argumentami** ze względu na usuwalność przekątnej.

W (19.1) każda zmiana macierzy ma postać całki z $v_p v_p^{\mathsf T}$. Przenosząc po jednym czynniku $e^{q(G-\ell/2)}$ z wiersza i kolumny do miary, otrzymujemy dokładnie szereg z XVIII §3 na sumie rozłącznej dróg z jądrem $K_q$. Całki są bezwzględnie zbieżne, a przy ustalonym $p$ szereg urywa się po $p$ przez rangę. Nie zakładamy odwracalności $M_F$.

Wariacja poza oknami jest $O_N(q^{-N})$ dla każdego $N$ przez §2 i XIX. Na oknach stosujemy (20.2), (20.3) oraz rachunek Gaussa z XVIII §3. W szczególności $K_*(w_*,w_*)=i g'(w_*)/\mathcal D(w_*)^2$. Mnożnik $1+i\kappa$ pochodzi od $dw/i$, a w iloczynie z odwrotnym pierwiastkiem z $(1+i\kappa)^2 S''$ nie zależy od wyboru małego dodatniego $\kappa$ przez ciągłość gałęzi. To pozwala zmniejszyć nachylenie w §1 bez zmiany modelu H1. Dolna masa jest sprzężona. Iloczyn dwóch wpisów mieszanych daje ujemny składnik $-\beta^2|Z|^2$ w rozwinięciu wyznacznika drugiego rzędu. Przy $|Z|\le q^{1-\sigma}$ warunek z XVIII na iloczyn wariacji, osłony jądra i kwadratu szerokości jest spełniony, gdyż iloczyn jest $O_{\log}(q^{-\sigma})$. Otrzymujemy (20.1).

Macierz odniesienia jest rzeczywista przez odbicie i orientację. Dla ustalonych $p,q$ przy wspólnych stałych z XIX i §1 jest też ciągła w $\theta$ na całym rozważanym przedziale. W szczególności $n=\lfloor\gamma q\rfloor$ nie zmienia się. Zmiany $J$ w pełnej transformacie nie dotyczą tej macierzy i nie zmieniają odtworzonych rzeczywistych momentów. To kończy sprawdzenie trzech wejść z XVIII §3 w zakresie XIX.
