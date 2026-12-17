# Alfa LIII · redukcja pełnej theta do pary sprzężonych całek

17 grudnia 2026 · [Parametry i faza](ALFA_LII.md) · [Wybór liczb całkowitych](ALFA_LIV.md) · [Punkt 2](STATUS.md)

**Projekt dowodu do audytu.** Zachowujemy LII i zakładamy $q\to\infty$, $p,m=2q$ całkowite, $\theta\to\theta_0$, $C=kLs\to C_{\theta_0}$. Nie zakładamy znaku wyznacznika. Ustalamy mały przedział otwarty $I_0$ wokół $X_0$ o domknięciu w zakresie ścisłej wklęsłości z (52.7). Przez $X_j$ oznaczamy parametr z (52.4), gdy istnieje w rozważanym zakresie.

## 1. Teza lokalna i użycie macierzy odniesienia

Posługujemy się [XXXVI](ALFA_XXXVI.md), [XXXVII §1](ALFA_XXXVII.md) i [XLIV §§1–2](ALFA_XLIV.md). W (44.2) potrzebna jest tu wyłącznie nierówność $1+S>P(1-k)(1-\theta)$ z zapasem oraz $S>0$ oddzielone od zera. Obie mamy z LII. Wybieramy $X_c$ dostatecznie blisko 1, poza $I_0$. Dla (44.4), (36.7) i (36.8) wystarcza wybór stałych z XLIV §2, który wykorzystuje powyższy zapas przy $X_c$. W szczególności nie używa (44.3) przy $X_0$. Wykorzystujemy wniosek o odwracalności $M^\circ$ i osłonę znormalizowanego jądra $K_q$ z (20.3), (23.3). Na małych stałych dyskach wokół $\pm2i\cosh v_0$ można przyjąć stałą osłonę jądra i jego pierwszych pochodnych, zmniejszając długość wyjść i dyski. Funkcja $\mathcal D$ i jej odwrotność mają tam ograniczone granice przez stały obwód z XX §3.

Jak w (37.1) przedstawiamy
$$
M-M^\circ=\int v_p(w)v_p(w)^{\mathsf T}
 e^{-q(2G(w)-\ell)}\,d\mu(w).
$$

**Lemat LIII.1.** Miara jest sumą błędu o wariacji $O(e^{-c q\varepsilon})$ i par sprzężonych miar dla $X_j\in I_0$. Wszystkie argumenty leżą co najmniej $(\log q)^{-8}$ od $K$. Każda górna miara spełnia

$$
\begin{aligned}
\|\mu_j\|_{\rm TV}&\le C_1(qj)^{-1/2}\exp(q\Re F_{*,j}),\\
\mu_j(1)&=(qj)^{-1/2}\exp(q F_{*,j})\big(\mathcal A_j+o(1)\big).
\end{aligned}
\tag{53.1}
$$

Tu $\mu_j(1)$ oznacza całkę z funkcji 1. Współczynnik $\mathcal A_j$ jest gładki, ograniczony i oddzielony od zera. Poza promieniem $C_2q^{-1/2}\log^2 q$ od $w_{*,j}$ pierwszą osłonę można pomnożyć przez $O_N(q^{-N})$ dla każdego stałego $N$. Możemy traktować miary na parametrach drogi z zaznaczoną współrzędną $w$.

## 2. Kontur poza otoczeniem maksimum

Po odjęciu $M^\circ$ używamy rozkładu z XXXVII §1 z resztą od 0 do $X_c$ i $-J_n$. Pion w $X_c$ i ogony pierwszej części mają ścisły zapas z XLIV §2. W górnej połowie zmiennej $w$ stosujemy drogę w $x$ jak w XLIV §3. Wybieramy stałe
$$
0<X_m<U_-<X_0<U_+<X_c,
\qquad \overline I_0\subset(U_-,U_+).
$$
Przedział $[U_-,U_+]$ bierzemy w małym stałym otoczeniu $X_0$. Na zewnątrz niego działa (44.3) na $[X_m,X_c]$ przez jednoznaczność maksimum i (52.6). Działa też wybór $L_1,X_m$ z XLIV §3 dzięki $S>0$. Na odcinku od 0 do $X_m$, pionie w $X_m$ i obu zewnętrznych wykresach używamy więc dokładnie osłon XLIV §4. Na brzegach części środkowej dobieramy wysokość tak, by $\Im z=P-\delta$ dla małego stałego $\delta>0$. Można to zrobić z zapasem w (44.3) przez ciągłość. Dozwolone jest przesunięcie współrzędnych rzeczywistych końców o $O(\varepsilon^2)$, gdyż zapas w ilorazie przez $\varepsilon$ jest stały.

W części środkowej parametryzujemy $x$ przez
$$
 z=L((\theta+(1-\theta)x)^k-1)=\sigma+i y,\qquad
 \sigma=L((\theta+(1-\theta)U)^k-1),\qquad U_-\le U\le U_+ .
$$
Początkowo $y=P-\delta$. Tutaj $\Re e^{L+z}$ rośnie co najmniej jak dodatnia potęga $q$. Szereg jest normalnie zbieżny. Rozdzielamy go **przed** zmianami wysokości, a następnie zmieniamy drogi skończenie wielu pojedynczych składników. Całkę po $w$ na tym etapie trzymamy na przesuniętej drodze z XXXVII. Dla $x$ z górnej drogi $\Im x>0$, więc istnieje bezwzględna zbieżność na pionie. Na wysokości $y>P$ nie sumujemy nieskończonego szeregu.

## 3. Całka po w dla każdego ustalonego x

Dla $U\in[U_-,U_+]$ i $|y-P|\le 2\delta$ mamy
$x=U+i\varepsilon(\theta+(1-\theta)U)^d y+O(\varepsilon^2)$.
Po ustaleniu $x$ deformujemy dokładne momenty, bez mnożników zawierających $G$. Wymagamy, by po normalizacji faza $A(w)+wx$ osiągała maksimum części rzeczywistej w $w(x)$ z LII. Wyjaśniamy geometrię, bo pion ze stałą częścią rzeczywistą nie daje wymaganego zaniku.

Piszmy $l_U=(U(2-U))^{-1/2}$ i $w_s=w(x)=2il_U+O(\varepsilon)$. W małym stałym otoczeniu $w_s$ używamy odcinka
$$
 w=w_s+(-1+i)t,\qquad |t|\le h,\quad h>0\ \text{małe i stałe}.
$$
Przez $A''_0=-ic(U)$ część rzeczywista spada o co najmniej $c' t^2$. Wyjście w lewo od osi urojonej jest legalne. Odcinek jest ponad końcem $K$, oddzielony od niego i od zera. Właściwe momenty są tam holomorficzne, bo $m$ jest całkowite. Normalizację włączamy po deformacji. Wszystkie użyte gałęzie $G$ są przedłużone nad końcem od prawej.

Do dolnego końca odcinka dochodzimy po drodze przesuniętej w prawo. Od $x_K(0)+\varepsilon^5$ idziemy poziomo do łuku o przesunięciu $H\varepsilon$, potem po nim i pionie $a+H\varepsilon+i b l'$ aż do wysokości $\Im w_s-h$. Na górze od wysokości $\Im w_s+h$ do góry idziemy po pionie $a-H\varepsilon+i b l'$. Oba połączenia z odcinkiem są poziome. Wybieramy najpierw małe $h$, potem duże stałe $H$. Istotne są trzy sprawdzenia.

- Na poziomych łącznikach $\partial_{\Re w}\Re(A+wx)$ przy przesunięciu pionowym o $\pm h$ wynosi $\pm c(U)h+O(h^2+\varepsilon)$ przez rozwinięcie w $w_s$. Maksimum leży przy pionie w obu przypadkach.
- Na zwartych wysokościach $l'\ge1$ stosujemy (44.5) z $X=U$, $Y=(\theta+(1-\theta)U)^d y$ i $H_1=\pm H$. Przy przesunięciu w lewo jesteśmy oddzieleni od $l'=1$. Wyraz $\pm H(U-X_{l'})/2$ jest ściśle ujemny z modułem $\ge c_h H$ na odpowiednich pionach. Na przesuniętym łuku przy jego końcu działa ubytek $\ge H\varepsilon(1-U_+)/2$ jak w XLIV §4, poza nim stały spadek przez $-u(1-U)$. Stąd wybieramy $H$, by pozostać poniżej $\Re B(x)-c'\varepsilon$, bo $\Re B(x)=O(\varepsilon)$. Początkowy łącznik jest przy przecięciu z osią i ma stały zapas.
- Na nieograniczonej części górnego pionu można dobrać próg wysokości niezależnie od $H$. Najpierw na $u=a$ działa (36.4) oraz $-\Im w\Im x\le-c\varepsilon\Im w$. Przy przejściu od $a$ do $a-H\varepsilon$ część rzeczywista maleje, gdyż $\partial_u D=O(s/|w|+|w|^{-2})$ przez (36.3) i $\Re x\ge U_-/2$. Dla ustalonego $H$ wystarcza duże $q$. Połączenie pionów w nieskończoności znika dla dokładnych momentów.

Wynika stąd, że poza odcinkiem mamy spadek co najmniej $c'\varepsilon$ względem $\Re B(x)$ i całkowalny ogon. Na odcinku można stosować Gaussa z jakobianem $(-1+i)/(2\pi i)$. Stałe są jednostajne również na krótkich pionach w zmiennej $z$, które połączą różne wysokości w $U_\pm$.

## 4. Osobne wysokości dla składników

Wybieramy nieco większy zwarty przedział $I_1\subset(0,1)$, zawierający $[U_-,U_+]$ we wnętrzu. Dla indeksów z $X_j\in I_1$ piszemy $u=z+2\log j$, $a_j'=\Re u_{*,j}$. W tej części $a_j'$ jest współrzędną siodła. Dla $t=\Re u-a_j'$ wybieramy
$$
 \Im u=\Im u_{*,j}-\kappa t\quad (|t|\le t_0),
 \qquad \delta=\kappa t_0.
$$
Bierzemy stałe $\kappa\in(0,1/2)$ i małe $t_0>0$. Poza odcinkiem utrzymujemy wysokości $\Im u_{*,j}+\delta$ po lewej i $\Im u_{*,j}-\delta$ po prawej. Ograniczamy wykres do zakresu $U_-\le U\le U_+$. Łączniki do wysokości $P-\delta$ omówimy poniżej. Na odcinku $\Re F$ spada od siodła o co najmniej $c\varepsilon t^2$ przez $F''/\varepsilon\to-2il Z^d$ i kierunek $1-i\kappa$.

Na poziomach stałych wystarcza tożsamość
$$
 \Re F/\varepsilon=
 2\left(l_U\alpha_U-Sv_U\right)-2 l_U Z_U^d y
 -e^{\Re u}\cos y+O(\varepsilon)
 \tag{53.2}
$$
z (52.3), gdzie $v_U=\operatorname{arcosh} l_U$, $\alpha_U=\arccos(1-U)$, $Z_U=\theta+(1-\theta)U$. Ostatni człon z cosinusem zachowujemy dokładnie, również przy rosnącym $\Re u$. Przy $y=P$ pierwsze dwa wyrazy mają w granicy sumę $\le0$, z równością wyłącznie przy $U=X_0$.

Dla ograniczonego $t$ mamy $U=X_j+O(\varepsilon)$ i $e^{a_j'}=2l_{X_j} Z_{X_j}^d+O(\varepsilon)$. Różnica względem wysokości $P$ w granicy, po podzieleniu przez $2l_{X_j} Z_{X_j}^d$, to
$$
-\delta+e^t\sin\delta\quad(t\le-t_0),\qquad
\delta-e^t\sin\delta\quad(t\ge t_0).
$$
Oba wyrażenia są ujemne ze stałym zapasem, gdyż $e^{t_0}\sin\delta>\delta$. Przy $t\to-\infty$ zyskujemy stały spadek od wzrostu wysokości, przy $t\to+\infty$ działa rosnący ujemny wyraz w (53.2). Przez rozważenie podciągów mamy jednostajny ubytek $c\varepsilon$ względem zera poza odcinkiem. W $U_\pm$ istnieje stały zapas przy $y=P$, więc wybieramy $\delta$ na tyle małe, by pozostawał także na łącznikach. Tam przy $y>P$ dodatni wkład od $-\cos y$ jest $O(\delta)$ w (53.2), bo wtedy $t$ jest ograniczone z góry. Przy $y\le P$ ten wkład jest niedodatni.

Na centralnych odcinkach z $X_j\notin I_0$ używamy ścisłego zapasu w (52.6). Jeżeli $X_j\in I_0$, cały odcinek mieści się między $U_\pm$. Poza $I_1$ są dwie możliwości określone przez porównanie $2\log j$ z wartościami (52.4) na końcach $I_1$.

1. Przy mniejszych indeksach $\Re u\le-cL$ na całej drodze środkowej. Podnosimy ją na $P+\delta$ z takimi samymi łącznikami. W (53.2) dostajemy ścisły spadek. Liczba tych składników i liczba składników z $I_1$ są ograniczone potęgą $q$. Amplitudy z (52.5) bez wykładnika również są co najwyżej wielomianowe.
2. Przy większych indeksach $\Re u\ge cL$. Pozostawiamy $P-\delta$. Wyraz $-\sin\delta\, e^{\Re u}$ dominuje. Sumowanie jest dozwolone, gdyż $e^{\Re u}=j^2 e^\sigma$. Po zachowaniu połowy zaniku, drugą połowę można sumować z dowolnym ustalonym wielomianem w $j,q$, korzystając z $q\varepsilon e^\sigma=\pi e^{L+\sigma}\ge1$.

Zatem przy wyborze par dla $I_0$ pozostaje błąd z §1. W szczególności odejście powyżej $P$ było potrzebne tylko po rozdzieleniu składników.

## 5. Masa i jej argument

W zmiennych $t$ z §4 i $t'$ z §3 na drodze $w=w(x(u))+(-1+i)t'$ wyrazy kwadratowe są rozdzielone, gdyż $A'(w(x))+x=0$ dla całej drogi. Piszmy
$$
D_w=-(-1+i)^2 A''(w_*),\qquad
D_u=-(1-i\kappa)^2 F''(u_*)/\varepsilon.
$$
Obie części rzeczywiste są oddzielone od zera od dołu przez dodatnią stałą. Przyjmując pierwiastki z dodatnią częścią rzeczywistą, otrzymujemy
$$
\mathcal A_j=
\frac{(-1+i)(1-i\kappa)}{i\sqrt{2\pi}}\,
\frac{x'(u_*)}{\varepsilon}
\frac{e^{9u_*/4}}{\sqrt{D_w}\sqrt{D_u}} .
\tag{53.3}
$$

Istotnie wspólny mnożnik to $\sqrt{q/(2\pi\varepsilon)}$ z (36.1), a dwa czynniki Gaussa dają $2\pi/(q\sqrt{\varepsilon})$ przed podzieleniem przez $2\pi i$ i pierwiastki. Pozostaje $q^{-1/2}$ po wyłączeniu $x'/\varepsilon$. Czynnik w nawiasie z (52.5) wynosi $1+o(1)$ w oknie. Dla $|t|\le(q\varepsilon)^{-1/2}\log^2 q$ i $|t'|\le q^{-1/2}\log^2 q$ reszta w wykładniku to
$$
O\big(q\varepsilon |t|^3+q|t'|^3+q\varepsilon |t||t'|^2\big)=o(1)
$$
przez ograniczone pochodne i $x'=O(\varepsilon)$. Poza oknem wystarczają kwadratowe spadki oraz osłony z §§3–4. Na oknie $w-w_*=O(q^{-1/2}\log^2 q)$. Do $\mu_j$ włączamy tylko iloczyn dwóch centralnych odcinków, a resztę do wspólnego błędu. Kończy to dowód (53.1). Dolna masa jest sprzężeniem, bo odbicie zmienia znak $i$ i odwraca kierunek drogi $w$.

**Do audytu.** Osobne sprawdzenie jest potrzebne dla legalności deformacji przed normalizacją, użycia (36.8) w otoczeniu $C_{\theta_0}$, kontroli na łącznikach i dwuwymiarowej reszty Gaussa. [Następny krok](ALFA_LIV.md) używa mas wraz z ich argumentami.
