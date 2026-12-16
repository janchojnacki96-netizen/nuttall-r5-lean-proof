# Alfa XXX · łuk dla jednej wagi aż do stosunku 2

16 grudnia 2026 · [Stan badań](STATUS.md) · [Początek w XXVI](ALFA_XXVI.md) · [Oszacowanie przy małym parametrze](ALFA_XXXI.md) · [Wniosek o minimum](ALFA_XXXII.md) · [Testy](check_alfa_xxx_xxxii.py)

**Cel.** Dla $m=2q$ i rozmiaru $p$ badamy $\lambda=p/q$. W [XXVI](ALFA_XXVI.md) wystarczała geometria przy $\lambda\to1$. Teraz potrzebujemy każdego ustalonego limitu $1<\lambda<2$. Przy małym $\varepsilon$ oba końce łuku przechodzą do lewej półpłaszczyzny. Łuk może się zaginać względem wysokości. Wykorzystamy promień jako funkcję kąta.

**Lemat XXX.1 do audytu.** Dla $1<\lambda<2$, $e\ge0$ ustalonych, potencjał graniczny

$$
V(w)=2\log w-w-e w(\log w-1)
$$

ma łuk $K$ i proste wyjścia spełniające geometryczne warunki [XX §3](ALFA_XX.md) z dodatnimi stałymi na każdym ustalonym skończonym odcinku wyjść. Można dobrać kierunki o ściśle ujemnej części rzeczywistej. Własności na części skończonej trwają przy przejściu do rzeczywistych danych $\lambda_q\to\lambda$, $\varepsilon_q\to e$, $L\to\infty$ z XXVI. Stałe mogą zależeć od pary granicznej i długości odcinka. Nie dostajemy jednostajności przy $\lambda\uparrow2$.

## 1. Końce i faza

Zachowujemy orientację od dołu do góry oraz definicje $J_0,J_1,J_{\rm in}$ z [XVIII §1](ALFA_XVIII.md). Piszemy $A=a+ib$, $b>0$, $R=|A|$, $T(w)=\sqrt{(w-A)(w-\bar A)}\sim w$ na zewnątrz łuku. Wszystkie logarytmy w potencjale są od dodatniej półosi. Średnie z XVIII przedłużają się do $-R<a<R$ przy $b>0$ przez zmianę obwodu wokół łuku po prawej stronie zera, bez dotykania ujemnej półosi. Można zacząć od łuku koła o promieniu $R$. Równania $J_0=0,J_1=2\lambda$ przyjmują postać

$$
h=\frac{\lambda R}{2+eR},\qquad
\frac2R=1+e\log(R-h),\qquad
a=R-2h,\qquad b=\sqrt{R^2-a^2}. \tag{30.1}
$$

Istnieje jedno $R>0$, gdyż $R-h>0$ ma pochodną $1-2\lambda/(2+eR)^2>0$. Lewa strona drugiego równania maleje od nieskończoności do zera, prawa jest niemalejąca i ostatecznie dodatnia. Dla $e=0$ mamy $R=2$ i $a=-2(\lambda-1)$.

Przyjmujemy prawy brzeg, czyli od strony dodatniej nieskończoności. Z [XIX (19.2)](ALFA_XIX.md) dostajemy

$$
\varphi'=TM,\qquad
M(w)=-J_{\rm in}(w)=\frac{2}{Rw}
  +e\int_0^\infty\frac{dt}{(t+w)\sqrt{(t+a)^2+b^2}} . \tag{30.2}
$$

Całka po obwodzie daje te same wartości dla dowolnego pobliskiego łuku z tymi końcami. Wzór stosujemy przez analityczne przedłużenie od prawego brzegu. Ustalamy $\varphi(A)=0$. Dla jasności, na zewnątrz obwodu definiujemy

$$
G'(w)=-\frac{T(w)}{2}\left\langle \frac{V'(\xi)}{\xi-w}\right\rangle_\xi .
$$

Po przejściu do środka obwodu usuwamy residuum w $\xi=w$, co daje $2G'=V'+TM$. W nieskończoności $G'=\lambda/w+O(w^{-2})$ przez oba równania końców. Normalizujemy $G-\lambda\log w\to0$, $\ell=2G(A)-V(A)$. Na prawym arkuszu $\varphi=2G-\ell-V$. Dla potencjału granicznego tożsamość z (30.2) przedłuża się wzdłuż wyjść, ponieważ całka w (30.2) jest holomorficzna poza ujemną półosią i zerem. Na łuku wstawimy cięcie dopiero po wyznaczeniu poziomicy.

Dla $a>0$ wystarcza argument [XXI §2](ALFA_XXI.md). Po prawej od pionowego cięcia w górnej połowie $T$ leży w pierwszej ćwiartce, $M$ w czwartej. Na cięciu przy $0<y<b$ część rzeczywista fazy na prawym brzegu rośnie do zera, bo $-\Im M(a+iy)>0$. W prawo rośnie do nieskończoności. Stąd jeden wykres poziomicy po prawej. Na pionowym wyjściu $\Re M(a+iv)>0$ dla $v\ge b$, co daje ścisły spadek przez $T=i\sqrt{v^2-b^2}$. Poniżej zajmujemy się $a\le0$.

## 2. Jawny wzór po zmianie skali

Oznaczmy

$$
d=-a/R,\quad \alpha=\arg A=\arccos(-d),\quad C=\cos(\alpha/2),\quad
\tau=eR/2,\quad s=w/R,\quad P(s)=\sqrt{1+2ds+s^2}.
$$

Z (30.1)

$$
0\le d<1,\quad \pi/2\le\alpha<\pi,\qquad
\lambda=(1+d)(1+\tau),\qquad
0\le\tau<\frac{1-d}{1+d}. \tag{30.3}
$$

W sektorze $s=\rho e^{i\theta}$, $0\le\theta\le\alpha$, wybieramy $P>0$ na dodatniej półosi i kontynuujemy przez wnętrze sektora. Jest to pierwiastek na przedłużeniu prawego arkusza. Zmiana skali w (30.2) daje

$$
\begin{aligned}
U(s)=\tfrac12 w\varphi'(w)
&=P(s)\left(1+\tau\int_0^\infty
\frac{s\,dt}{(s+t)\sqrt{1-2dt+t^2}}\right)\\
&=P(s)+2\tau s H(s),\\
\cosh H(s)&=\frac{\cosh((\log s)/2)}{C},\qquad
P(s)=2 C\sqrt{s}\sinh H(s).
\end{aligned} \tag{30.4}
$$

Tutaj $H$ jest lokalnym oznaczeniem używanym tylko w §§2–3. Dla dodatniego $s$ bierzemy dodatnie $H$. Istotnie podstawienie $y=(t-d+\sqrt{1-2dt+t^2})/(1-d)$ sprowadza całkę do

$$
\int_1^\infty \frac{2s\,dy}{(1-d)y^2+2(s+d)y-(1+d)}
=\frac{s}{P}\log\frac{1+s+P}{1+s-P}=\frac{2sH}{P}.
$$

Ostatnia równość wynika z $(1+s)^2-P^2=4C^2s$. Wewnątrz sektora kontynuujemy tę samą gałąź. Na $\rho=1$ mamy rzeczywiste $H\ge0$.

## 3. Istnienie jednej poziomicy i spadek na wyjściu

Dla $0<\rho<1$ piszemy $H=X-iY$ z $X>0$, $0\le Y\le\theta/2$. Aby to sprawdzić, niech $v=-\log\rho/2>0$. Wtedy

$$
\cosh X\cos Y=\cosh v\cos(\theta/2)/C,\qquad
\sinh X\sin Y=\sinh v\sin(\theta/2)/C .
$$

Po podzieleniu przez odpowiednio $\cosh X,\sinh X$ suma kwadratów lewych stron wynosi 1. Prawa suma maleje w $X$, a dla $X=v$ wynosi $1/C^2>1$. Stąd $X>v$ i $\tan Y=\tan(\theta/2)\tanh v/\tanh X$. Dla $\rho>1$ wzór ma postać $H=X+iY$ z tymi samymi nierównościami i $v=\log\rho/2$.

**Wewnątrz koła.** Przy $\rho<1$ z (30.4) mamy

$$
\begin{aligned}
\Re P
&=2C\sqrt\rho\big(\cos(\theta/2)\sinh X\cos Y+
                  \sin(\theta/2)\cosh X\sin Y\big)\\
&\ge2C\sqrt\rho\,X\cos(\theta/2-Y)
\ge 2 C^2\sqrt\rho\, X,\\
\Re U&\ge 2X(C^2\sqrt\rho-\tau d\rho)>0 .
\end{aligned} \tag{30.5}
$$

Użyliśmy $\cos\theta\ge-d$, $\sin\theta\ge0$ i $\tau d<C^2=(1-d)/2$. To ostatnie wynika z (30.3). Zatem $\Re\varphi$ ściśle rośnie z promieniem.

**Na okręgu.** Przy $\rho=1$, $0<\theta<\alpha$, wyrazy w $U$ mają argumenty $\theta/2$ i $\theta$ (drugi może być zerowy). Mamy $\Im U>0$. Ponieważ $\partial_\theta\Re\varphi=-2\Im U$, na całym okręgu w zakresie $0\le\theta<\alpha$ część rzeczywista fazy jest dodatnia. Natomiast przy $\rho\downarrow0$ dąży do $-\infty$ przez $U=1+O(\rho(1+|\log\rho|))$. Dla każdego kąta $0\le\theta<\alpha$ istnieje dokładnie jeden promień $\rho_K(\theta)<1$ na poziomie zero. Przy $\theta=\alpha$ i $\rho<1$ mamy ścisłą ujemność przez (30.5), więc $\rho_K(\theta)\to1$ przy $\theta\uparrow\alpha$. Odbicie daje drugą połowę. Na zwartej części poza końcami nachylenie, krzywizna i dolna granica pochodnej normalnej wynikają z (30.5) oraz twierdzenia o funkcji uwikłanej.

**Na wyjściu.** Dla $\rho>1$, $\theta=\alpha$ mamy $\Im P>0$ przez (30.4). Ponieważ $\Im P^2=2\rho\sin\alpha\,d(1-\rho)$, mamy $\Re P<0$ przy $d>0$, a przy $d=0$ część rzeczywista jest zerowa. Również $\Re(sH)=-\rho(dX+\sin\alpha\,Y)<0$. Ponieważ $(d,\tau)\ne(0,0)$, mamy $\Re U<0$. Na promieniu od końca na zewnątrz $\Re\varphi$ ściśle maleje.

## 4. Karty, odchylenie prostej i dokładne dane

W zmiennej $\xi=\log(w/A)$ przy górnym końcu wzdłuż $\xi>0$ mamy $U=u_*\sqrt{\xi}(1+O(\xi))$ z $u_*\ne0$. W (30.4) $P^2=(e^{2i\alpha}-1)\xi+O(\xi^2)$, a nawias w pierwszej linii dąży do $1+\tau(1+i\tan(\alpha/2))$. Argument $u_*$ jest więc równy

$$
\beta=\alpha/2+\pi/4+\arg(1+\tau(1+i\tan(\alpha/2))),
\qquad \pi/2<\beta<3\pi/4 .
$$

Górna granica wynika z $\tau<\cot^2(\alpha/2)$, dolna z $d>0$ lub $\tau>0$. Zatem $\varphi=(4/3)u_* \xi^{3/2}(1+O(\xi))$. Krzywa z wnętrza koła i sektora ma kierunek $\arg\xi=-(\pi+2\beta)/3$ w punkcie końcowym. Jest to jedyna graniczna półprosta zerowa w tej ćwiartce. Karta $(-3\varphi/4)^{2/3}$ prowadzi ją na ujemną półoś, a wyjście ma w karcie argument $2(\beta-\pi)/3$ ściśle między $-\pi/3$ a 0. Dostajemy na każdym ustalonym fragmencie wyjścia

$$
\Re\varphi(w)\le-c\min(|w-A|^{3/2},1) . \tag{30.6}
$$

To uzasadnia również regularną parametryzację głównego łuku przy końcach. Na całym łuku można użyć skończenie wielu wykresów. Poza małymi otoczeniami wspólnych końców odległości od rozłącznych fragmentów są dodatnie przez prostotę i zwartość. W przypadku $a>0$ kąt pionowego wyjścia w karcie to $2\arg M(A)/3$ jak w XXI §2, z modułem ściśle mniejszym od $\pi/3$.

**Kierunek w nieskończoności.** Dla $a<0$ zachowujemy wyjście radialne. Dla $a\ge0$ mamy koniecznie $e>0$. Odchylamy pion nieznacznie w lewo, do kierunku $-\kappa+i$ z ustalonym $\kappa>0$. Przy $a=0$ odchylamy promień pionowy z §3. W obu przypadkach przy $w=u+iv$, $v$ dużym i $0\le\kappa\le1/2$, otrzymujemy

$$
\Re\varphi=2(\lambda-1)\log |w|+O(1)+u+
 e\,(u\log|w|-v\arg w-u)\le-c_e v .
$$

Istotnie $u\le a$ i $\arg w$ jest oddzielony od zera. Najpierw ustalamy wysokość, od której obowiązuje ostatnia nierówność, potem zmniejszamy $\kappa$ na skończonym odcinku przez (30.6) i otwarty warunek kąta. Proste pozostają rozłączne z resztą łuku. W każdym przypadku wybrany kierunek ma dodatnią część urojoną i ujemną rzeczywistą. Dolne wyjście otrzymujemy przez odbicie.

**Powrót do $V_q$.** Przyjmujemy $V_q=V[0]$ z XVIII dla konkretnych $L,\varepsilon_q$ z [XXVI](ALFA_XXVI.md). Na ustalonym otoczeniu zbudowanej drogi skończonej mamy w normie analitycznej $V_q\to V$. Wynika to z $H_L(z)=kL((1+z/L)^{1/k}-1)\to z$ oraz z równania $z_0=\log w+\log H_L'(z_0)$ na tej samej gałęzi. Wybieramy stały obwód wokół łuku. Jak w XXI §2 kolumny jakobianu $(J_0,J_1)$ po końcach to $-M(A)(1,A)^{\mathsf T}/2$ i sprzężenie. Nie znikają, bo $\Im M(A)<0$ przez (30.2), i są niezależne. Otrzymujemy dokładne końce $A_q,\bar A_q$ oraz zbieżność kart. Na środkowej części stosujemy twierdzenie o funkcji uwikłanej. Od strony dolnego końca używamy fazy wyzerowanej w tym końcu. Jej część rzeczywista zgadza się z górną, ponieważ całka $G_q'$ po obwodzie to $2\pi i\lambda_q$, a suma pochodnych brzegowych wynosi $V_q'$. Po ściągnięciu obwodu różnica wartości $2G_q-V_q$ na końcach po prawym brzegu jest $2\pi i\lambda_q$. To samo rozumowanie dotyczy parametrów granicznych. Nie ma nieznanej stałej rzeczywistej przy sklejaniu. Na obu brzegach pochodne normalne od łuku są dodatnie przez zmianę znaku $T$.

Na dokładnych wyjściach zachowujemy kierunki graniczne i zmieniamy punkty początkowe na $A_q,\bar A_q$. Na każdej ustalonej części (30.6) utrzymuje się z mniejszą stałą. Z dala od końca na wyjściu pochodną fazy można obliczać jako $2G'_q-V'_q$ poza obwodem. W całym argumencie nie wymagamy bliskości $V_q$ i $V$ przy nieograniczonym $w$. Do oszacowania odrzuconych części wystarczy

$$
D_q(w)=\Re(2G_q-\ell_q)-2\log|w|
\le 2(\lambda_q-1)\log |w|+C_0 \qquad (|w|\ge R_0) . \tag{30.7}
$$

Stałe te wynikają z rozwinięcia na zewnątrz stałego obwodu i ograniczoności $\ell_q$. Powyższe własności dają lemat XXX.1.

## 5. Dodatkowy zapas dla $e=0$

Tu $R=2$, $d=\lambda-1\in(0,1)$, $a=-2d$. Piszemy $D$ dla granicy $D_q$. Mamy ścisłą nierówność na całym $K$ i górnym wyjściu radialnym oraz jego odbiciu,

$$
D(w)+ 2d\left(\log\frac{2d}{|w|}-1\right)
 \le 2d\log d <0 . \tag{30.8}
$$

**Na łuku** $D=-\Re w$. Piszmy $w=x+iy$, $T(w)=P_0+iQ_0$ na przedłużeniu prawego brzegu, gdzie $P_0>0$ poza końcami przez (30.5). Przy parametryzacji kątem $\theta$ mamy $d\log|w|/d\theta=Q_0/P_0$ z warunku poziomicy i $w\varphi'=T$. Wobec $P_0Q_0=(x+2d)y$ pochodna lewej strony (30.8) wynosi

$$
y-(x+2d)Q_0/P_0
=y\left(1-\frac{(x+2d)^2}{P_0^2}\right)>0
$$

w górnej otwartej połowie. Istotnie $(P_0^2-(x+2d)^2)(1+y^2/P_0^2)=b^2>0$. Maksimum osiągamy w $A$, gdzie ma ono wskazaną wartość.

**Na wyjściu** $D=\Re(\varphi-w)$. Pochodna po $\log|w|$ lewej strony (30.8) wynosi $\Re T-x-2d<0$, gdyż $x+2d<0$, $\Re T<0$ i działa ta sama tożsamość kwadratowa. To kończy dowód. Na dowolnym ustalonym zwartym fragmencie obu dróg możemy w (30.8) zastąpić $2d$ przed nawiasem i w liczniku przez nieco większą stałą $\gamma>2d$. To pozwala zastosować odwrócenie Fouriera w [XXXI](ALFA_XXXI.md). Zapas $-2d\log d$ zanika przy $d\uparrow1$.
