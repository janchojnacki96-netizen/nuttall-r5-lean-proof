# Alfa XXXVII · skok na ujemnej półosi i zmienna droga momentów

16 grudnia 2026 · [G07](STATUS.md) · [Macierz odniesienia](ALFA_XXXVI.md) · [Próg](ALFA_XXXVIII.md)

Utrzymujemy (36.1) oraz $\theta\le\theta_c<1$. Poniżej podajemy argument do audytu, który sprowadza całą poprawkę do jednej rzeczywistej całki. Dla małych dodatnich $x$ potrzebna jest inna droga w zmiennej $w$ niż przy $X_c$. Koszt bezwzględny na jednym wspólnym pionie byłby za duży.

## 1. Rozkład

Ustalmy $w_0=x_K(0)+\varepsilon^5$, $X_b=-B\varepsilon^2$ z $B=d^2$ i $\max(1/\sqrt2,c_*/2)<d<P/2$, $\rho=\theta/(1-\theta)$. Przez $h_+(x)$ dla $x<0$ rozumiemy granicę z góry z potęgą o argumencie wyjściowym w $(-\pi,\pi)$. Korzystamy z niej tylko do $X_b$. W szczególności $\Im h_+(x)=0$ dla $x\ge-\rho$.

**Lemat XXXVII.1.** Przy $M,M^\circ$ z XXXVI mamy

$$
\begin{aligned}
M-M^\circ&=\int v_p(w)v_p(w)^{\mathsf T}e^{-q(2G(w)-\ell)}
                \,d(\mu_b+\mu_e)(w),\\
d\mu_b(u)&=\frac{(-1)^{p+1}}{\pi}\sqrt{\frac{q}{2\pi\varepsilon}}\,
 e^{qD(u)}\int_{X_b}^0 e^{qux}\Im h_+(x)\,dx\,du,\qquad u\in[w_0,\infty),\\
\|\mu_e\|_{\rm TV}&\le e^{-c q\varepsilon}.
\end{aligned} \tag{37.1}
$$

Całka z $\mu_e$ może być sumą całek po dodatkowych parametrach. Wszystkie użyte punkty $w$ leżą w odległości co najmniej $(\log q)^{-8}$ od $K$. Jeśli $\rho\ge B\varepsilon^2$, miara $\mu_b$ znika dokładnie.

**Początek dowodu.** Rozdzielamy $\mathcal L_c$ i resztę
$\int_0^{X_c}e^{qwx}h(x)\,dx-J_n(w)$ z interpolacją (36.6). Pierwszą część przenosimy na $K$ i piony do nieskończoności. Po odjęciu $M^\circ$ zostaje ogon z XXXVI §4. Resztę przenosimy na $K+\varepsilon^5$ i odpowiednio przesunięte piony. W obu przypadkach łączniki na wysokości zmierzającej do nieskończoności znikają już przy ustalonym $q$ przez $2p-2-m<-2$ i ograniczoność transformat w zamkniętym pionowym pasie w prawej półpłaszczyźnie.

Dla górnej połowy drogi $w$ całkę od $0$ do $X_c$ w zmiennej $x$ zapisujemy jako sumę trzech całek.

1. Od $X_b$ górną drogą z §2 do $X_c+i\varepsilon Y_c$.
2. Pionowo w dół do $X_c$.
3. Ze znakiem minus od $X_b$ do $0$ po górnym brzegu osi.

Druga całka wraz z $-J_n$ daje dokładnie przeciwny znak do reszty pionu z (36.7), z tą samą osłoną po normalizacji. Pierwszą oszacujemy w §§2–4. Na dole bierzemy sprzężone drogi w $x$.

Dla trzeciej przesuwamy górną połowę drogi $w$ od $w_0$ na dodatnią oś do $+\infty$, dolną od $+\infty$ do $w_0$. Wykładnik $e^{qwx}$ ma moduł co najwyżej 1 przy $x\le0$, a najwyższy moment zapewnia znikanie łuku w nieskończoności. Sumujemy **przed** normalizacją. W mierze $dw/(2\pi i)$ otrzymujemy $(-h_++h_-)/(2\pi i)=-\Im h_+/\pi$. Na osi $G$ jest rzeczywiste, $e^{-iq\Im\ell}=(-1)^p$. Stąd (37.1), wraz ze znakiem.

## 2. Górna droga w zmiennej $x$

Piszemy $x=X+iY$. Na początkowym fragmencie idziemy po paraboli w płaszczyźnie $x$, czyli na stałej wysokości w zmiennej $\sqrt x$. Dla małej stałej $X_m>0$ bierzemy

$$
\begin{aligned}
x&=(z_1+i d\varepsilon)^2,\quad 0\le z_1\le\sqrt{X_m+d^2\varepsilon^2}
 &&(X_b\le X\le X_m),\\
Y&=c_*\varepsilon\sqrt X &&(X_m\le X\le X_c).
\end{aligned}\tag{37.2}
$$

W $X_m$ łączymy wysokości pionem w dół, bo $2d>c_*$. Łączna długość jest ograniczona. Przy $X_c$ dochodzimy do $\varepsilon Y_c$.

W obszarze między tą drogą a osią funkcja $h$ jest holomorficzna we wnętrzu. Dla $k\ge1/2$ ma osłonę $q^C$ aż do górnych wartości brzegowych. Sprawdzamy to dla szeregu. Niech $\zeta=\theta+(1-\theta)X$. Na części zwartej pod drugim wykresem mamy

$$
|\Im z|\le c_*\sqrt X\,\zeta^{k-1}+o(1)\le c_*+o(1)<P.
$$

Przy $k<1$ korzystamy z $\zeta\ge X$ i $k\ge1/2$, przy $k\ge1$ z $\zeta\le1$. Pod parabolą $Y\le 2d\varepsilon\sqrt{X+d^2\varepsilon^2}$. Dla $k>1/2$ i $\zeta/\varepsilon^2\to\infty$ stosunek $Y/\zeta\to0$, a górna granica dla $|\Im z|$ jest co najwyżej

$$
(1+o(1))2d\left(d\varepsilon\zeta^{k-1}+\sqrt{\max(X,0)}\,\zeta^{k-1}\right).
$$

Pierwszy wyraz jest $o(1)$ również dla $k<1$, drugi w nawiasie ogranicza $X_m^{\min(1/2,k-1/2)}$. W pozostałym przypadku $|\zeta|=O(\varepsilon^2)$ mamy $Y=O(\varepsilon^2)$ i $L|\theta+(1-\theta)x|^k=O(L\varepsilon^{2k})=o(1)$.

Przy $k=1/2$ używamy dokładnej nierówności
$\Im\sqrt{\theta+(1-\theta)x}\le\sqrt{1-\theta}\,\Im\sqrt{x}$
dla $\Im x\ge0$. Wynika z malejącej części urojonej pierwiastka przy przesuwaniu argumentu w prawo. Pod parabolą $\Im\sqrt{x}\le d\varepsilon$, więc $|\Im z|\le 2d/\sqrt{1-\theta}$. Dla $\theta$ do małej ustalonej $\theta_0>0$ daje to stały zapas do $P$. Dla $\theta\ge\theta_0$ mamy $\zeta\ge\theta_0/2$, zatem $|\Im z|\le C_{\theta_0}(\sqrt{X_m}+\varepsilon)$ przy $\theta\le\theta_c$. Zmniejszamy $X_m$ po ustaleniu $\theta_0$.

W konsekwencji dla $k\ge1/2$ mamy wszędzie zapas do $P$, a $\Re(L+z)\ge-O(1)$ i $\Re(L+z)\le O(L)$. Zbieżność normalna i osłona wynikają z tego samego sumowania co (35.3), z $\Re e^{L+z}$ oddzieloną od zera.

Dla **skończonej sumy** z $1-2/\pi<k<1/2$ wystarczy słabsze $|h|\le \exp(q^{1-\xi})$ dla pewnego stałego $\xi>0$. W całym omawianym obszarze $|\theta+(1-\theta)x|\le1-c$ przez $X_c<1$, $\theta_c<1$ i $Y=O(\varepsilon)$. Zatem $|e^{L+z}|\le\exp((1-c)^k L)$ i teza wynika z bezpośredniej osłony każdego składnika po zmniejszeniu $\xi$. Tego przedłużenia nie stosujemy do szeregu nieskończonego.

Małe półkole nad punktem $-\rho$, jeżeli potrzebne, znika przez ograniczoność przy ustalonym $q$. Uzasadnia to rozbicie w §1.

Dla ustalonego $q$ można zamienić kolejność całek po $x$ i $w$ na pierwszej drodze z §1, ponieważ przy ograniczonym $u$ mamy $e^{-qvY}\le1$ oraz całkowalną potęgę $w$. Dla każdego $x$ wybierzemy teraz nową drogę od $w_0$ w górę. Zmiany w części skończonej są w $\Re w>0$. Na końcu jest pion lub, dla części parabolicznej, półprosta w domkniętej pierwszej ćwiartce. W tym ostatnim przypadku wolno obrócić koniec, bo $uX-vY\le0$ w całym sektorze obrotu z §4. W każdym przypadku deformujemy dokładne momenty, przed pomnożeniem przez $e^{q(2G-\ell)}$. Wystarczy uzyskać

$$
D(w)+uX-vY\le-c\varepsilon \tag{37.3}
$$

z całkowalnym zapasem na ogonie. We wszystkich dalszych osłonach czynniki wielomianowe w $q$ oraz $\exp(q^{1-\xi})$ są pochłaniane przez zmniejszenie $c$.

## 3. Część zwarta $X_m\le X\le X_c$

Wystarczy $Y=c_*\varepsilon\sqrt X$, bo większe wysokości poprawiają (37.3). Niech $l_X=1/\sqrt{X(2-X)}$, czyli $X_{l_X}=X$. Dla $l\ge l_X$ na pionie $u=a+\varepsilon^5$ główny koszt w (37.3) jest najwyżej

$$
2\varepsilon\big(U(l)+X-l c_*\sqrt X\big)
$$

przez (36.2) oraz $1+A_3(l)\ge X$. Jest ściśle ujemny. Istotnie

$$
\frac{d}{dl}\frac{U(l)+X}{l}
  =\frac{2X_l-1-X}{l^2}<0\quad(l\ge l_X),\qquad
\frac{U(l_X)+X}{l_X}=\arccos(1-X)<c_*\sqrt X .
\tag{37.4}
$$

Ostatnia nierówność wynika z (36.5) i rośnięcia $2\arcsin\sqrt{X/2}/\sqrt X$, np. przez szereg o dodatnich współczynnikach. Zapas jest jednostajny na rozważanym przedziale. Do dowolnej ustalonej wysokości stosujemy (36.2), dalej (36.4) i $Y\ge c_*\varepsilon\sqrt{X_m}$ dają koszt $\le-c\varepsilon v$.

Dla $1\le l\le l_X$ zwiększamy $u$ o $H_1\varepsilon$ z dużą stałą $H_1$. Dodaje to do kosztu
$H_1\varepsilon(X-X_l)+o(\varepsilon)$ przez (36.2). Na zbiorze równości $X=X_l$ jest już ścisły zapas, więc przez zwartość jeden $H_1$ wystarcza dla wszystkich tych $X,l$. W $l_X$ wracamy poziomo na poprzedni pion. Wzdłuż łącznika zmiana wynosi $o(\varepsilon)$.

Do tego przesuniętego pionu dochodzimy od $w_0$ krótkim odcinkiem w prawo i górną połową $K+\varepsilon^5+H_1\varepsilon$. Na zwartych częściach poza końcem $D+uX=-u(1-X)+O(\varepsilon)$ wystarcza. Przy $u\to0$ na samym łuku $D+uX-vY\le2P\varepsilon+o(\varepsilon)$, a pochodna pozioma $D$ po prawej zmierza do $-1$ przez kartę końca. Zyskujemy co najmniej $(1-X_c)H_1\varepsilon/2$, więc zwiększamy $H_1$ w razie potrzeby. Odcinek początkowy leży w obszarze ścisłego spadku. Wszystkie drogi są odsunięte od $K$ co najmniej o $c\varepsilon^5$ dzięki ograniczonemu nachyleniu wykresu i kierunkom w końcu.

## 4. Małe $X$ na paraboli

Niech $h_1=z_1+i d\varepsilon$, więc $x=h_1^2$. Dla każdego takiego punktu wybieramy kąt $\alpha$ przez $e^{i\alpha}=i|h_1|/h_1$. Wówczas $0\le\alpha<\pi/2$ oraz

$$
\cos\alpha=\frac{d\varepsilon}{|h_1|},\qquad
\Re(e^{i\alpha}x)=-d\varepsilon|h_1|.
$$

Na całym sektorze od $\alpha$ do $\pi/2$ część rzeczywista iloczynu z $x$ jest niedodatnia, bo tak jest na obu promieniach brzegowych. Dla małego stałego $\eta_2>0$ i dostatecznie dużego stałego $R_0$, z (36.3) dla $w=R e^{i\gamma}$, $R\ge R_0$, $0\le\gamma\le\pi/2$,

$$
D(w)\le(2+\eta_2)\varepsilon-(2-\eta_2)\frac{\cos\gamma}{R}.
\tag{37.4a}
$$

Rzeczywiście graniczny ogon po $-2/w$ ma tylko nieparzyste potęgi z rzeczywistymi współczynnikami, zatem jego część rzeczywista jest $O(\cos\gamma/R^3)$ przez $|\cos((2j+1)\gamma)|\le(2j+1)\cos\gamma$. Błąd parametrów to $O(\varepsilon/R)$, a $-2s\log R\le0$.

Od $w_0$ idziemy po osi do $R_0$, potem po okręgu do kąta $\alpha$ i dalej promieniowo. Na końcowym promieniu

$$
D+\Re(wx)\le(2+\eta_2)\varepsilon-
 (2-\eta_2)\frac{d\varepsilon}{R|h_1|}-R d\varepsilon|h_1|
 \le -c\varepsilon-cR\varepsilon^2 .
$$

Istotnie $2\sqrt2\,d>2$, więc po wybraniu małego $\eta_2$ i pozostawieniu małego stałego ułamka ostatniego składnika wystarcza nierówność między średnimi i $|h_1|\ge d\varepsilon$. Na okręgu $\Re(wx)\le R_0 X_m\cos\gamma$, gdzie $\cos\gamma\ge d\varepsilon/\sqrt{X_m+2d^2\varepsilon^2}$. Ustalamy $X_m$ po $R_0$ tak małe, by $R_0^2 X_m<1/2$ i $d/(R_0\sqrt{2X_m})>4$. Daje to (37.3) na łuku okręgu. Na początkowym odcinku rzeczywistym graniczne $D$ jest ściśle ujemne, bo rośnie do zera przez $\sqrt{1+4/u^2}-1>0$. Zmniejszamy $X_m$ jeszcze raz, by $R_0 X_m$ nie przekraczało połowy zapasu na tym zwartym odcinku. Droga jest odsunięta od $K$ co najmniej o $c\varepsilon^5$, a ogon jest całkowalny z kosztem $O(1/(q\varepsilon^2))$ po wyłączeniu zaniku. Przy $X_m$ pion w dół obsługuje §3. Przez odbicie otrzymujemy to samo dla dolnej połowy. To dowodzi (37.1).

## 5. Pierwszy wyraz skoku

Dla $0\le\rho<B\varepsilon^2$ i $\rho<z\le\min(B\varepsilon^2,\rho+q^{-1/2})$ mamy

$$
\Im h_+(-z)=
\frac{\beta\sin(\pi\mu)}{N_0}\,[(T_0-t)(z-\rho)]^\mu
(1+O((T_0 q^{-1/2})^k)).
\tag{37.5}
$$

Wcześniejsze potęgi są rzeczywiste na tym brzegu, a szereg $F$ w zerze jest zbieżny. Na tym krótkim odcinku znak skoku jest stały. Dla każdego $u\ge w_0$ moduł całki wewnętrznej w (37.1) po ograniczeniu do tego odcinka jest co najwyżej

$$
(1+O((T_0 q^{-1/2})^k))\frac{|\beta\sin(\pi\mu)|\Gamma(1+\mu)(T_0-t)^\mu}
 {N_0(qu)^{1+\mu}} e^{-qu\rho}.
\tag{37.6}
$$

Wystarczy przedłużyć przedział w $z-\rho$ do nieskończoności. Przy $\theta=0$ zachodzi równość z tym samym rzędem błędu względnego, gdyż $u\sqrt q\to\infty$ jednostajnie.

Na części $z-\rho>q^{-1/2}$ sam wykładnik daje dodatkowe $e^{-u\sqrt q}$. Dla $k\ge1/2$ wystarcza osłona wielomianowa z §2. Dla sum skończonych z mniejszym $k$ na **tym krótkim ujemnym odcinku** mamy $|L+z_{\rm faza}|\le C L\varepsilon^{2k}=o(L)$, gdzie $z_{\rm faza}$ jest zmienną z (36.1). Stąd $|h_+|\le\exp(q^{o(1)})$ bezpośrednio z postaci skończonej sumy. W obu przypadkach koszt reszty jest zatem co najwyżej prawa strona (37.6) razy $O(e^{-u\sqrt q/2})$ w module. Dla dowodu XXXVIII można ją scałkować w wariacji osobno. Nie zakładamy stałego znaku skoku na całym odcinku do $X_b$.
