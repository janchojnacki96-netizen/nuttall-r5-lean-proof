# Alfa LVII · dwa siodła po przeciwnej stronie zera dla kwadratu

17 grudnia 2026 · [Miara](ALFA_LVI.md) · [Dopasowanie](ALFA_LVIII.md) · [Punkt 1](STATUS.md)

**Projekt dowodu do audytu.** Pracujemy z $f(t)=e^{-e^{t^2}}$, w (56.1) z $H$ dostatecznie bliskim $H_c=8\log2$ oraz $\theta=O(\varepsilon)$ nieujemnym. Najpierw ustalamy mały kąt $\delta>0$, potem otoczenie $H_c$ jak w LVI §4. Analiza dotyczy miary (56.2) w $|\psi|\le\delta$.

## 1. Równania siodła

W stałym małym dysku wokół 2 niech $P(w)=\mathcal P(w)+i\pi\lambda$, z gałęzią rzeczywistą na osi. Z (39.8) przy $h\asymp\varepsilon/B$ mamy
$$
P'(w)=2/w+O(\varepsilon),\quad P''(w)=-2/w^2+O(\varepsilon)
$$
z pochodnymi na mniejszych dyskach. Istotnie $P'=J'+2(\lambda-1)/w$ z $J$ z (39.7), a pierwszy wyraz w (39.8) jest $O(b^2)$ w tym dysku. Dla $x$ blisko $-1$ istnieje zatem rozwiązanie $W(x)$ blisko 2 równania $P'(W)+x=0$. Mamy
$$
W(x)=-2/x+O(\varepsilon),\qquad
D_0(x)=P(W(x))+xW(x),\qquad D_0'=W.
$$
Błędy są holomorficzne i rzeczywiste na osi, z tymi samymi osłonami dla ustalonej liczby pochodnych.

Wybieramy **ujemną** gałąź pierwiastka w zmiennej $x$,
$$
Y=(1+z/L)^{1/2},\qquad
x(z)=-\frac{\theta+Y}{1-\theta},\qquad
x_z=-\varepsilon/Y,\qquad
F(z)=D_0(x(z))-\varepsilon e^z.
$$
Dla ograniczonego $z$ mamy $F'/\varepsilon=-W/Y-e^z$. W otoczeniu $\log 2+i\pi$ dostajemy
$$
z_*=\log 2+i\pi+O(\varepsilon),\qquad
F'(z_*)=0,\qquad F''(z_*)=2\varepsilon+O(\varepsilon^2).
\tag{57.1}
$$
Drugi punkt to sprzężenie. Piszmy $x_*=x(z_*)$, $w_*=W(x_*)$, $F_*=F(z_*)$, $\psi_*=-\arg(-x_*)$. Wtedy
$$
r_*:=|x_*|=1+2\theta+\varepsilon\log 2+O(\varepsilon^2),
\quad \psi_*=-\pi\varepsilon+O(\varepsilon^2),\quad
w_*=2+O(\varepsilon).
$$
W (56.2) wybieramy $r_b=r_*$ w $|\psi|\le\delta$ i gładko przechodzimy do $r_0$ między $\delta$ i $2\delta$. Zachodzą warunki LVI §§1 i 4. Dla $x=x_b(\psi)$ o małym kącie przesuwamy centralną część promienia w $w$ równolegle, tak aby przechodziła przez $W(x)$ z kierunkiem $e^{i\psi}$. Przesunięcie prostopadłe jest $O(\varepsilon|\psi|)$ przez rzeczywistość błędu w $W$. Dwa krótkie łączniki stawiamy w małej stałej odległości po obu stronach $W$. Jest to deformacja skończona w obszarze regularnym dokładnych momentów, w stałej odległości od $K$. Część rzeczywista spada kwadratowo wzdłuż przesuniętego promienia przez $P''(W)e^{2i\psi}=-1/2+O(\varepsilon)$. Poza tą częścią mamy stały spadek przez $2+2\log(|w|/2)-|w|<0$ z dala od 2 w zmiennej promienia, również na łącznikach przez ciągłość. Mnożnik różniczki dla ustalonego $\psi$ pozostaje $e^{i\psi}$.

Z (56.5) w $w=2$ i definicji $E_0$ w XLV §2 otrzymujemy
$$
\Re F_*=\varepsilon(H_c-H)-4\theta+o(\varepsilon).
\tag{57.2}
$$
Istotnie $D(2)-2r_0+2\varepsilon=E_0(2)+O(\varepsilon^2 B)$ przez $\gamma=2+O(\varepsilon)$ i $R=2+O(\varepsilon B)$. Zastępując $W$ przez 2 tracimy $O(\varepsilon^2)$ przez stacjonarność. Wówczas $2\Re x_*=-2r_0-4\theta+O(\varepsilon^2)$ oraz $-\varepsilon\Re e^{z_*}=2\varepsilon+O(\varepsilon^2)$. W (57.2) można też wstawić bieżące $hB/\varepsilon$ zamiast jego granicy.

## 2. Dlaczego pozostałe obroty są mniejsze

Dla $x=-r_* e^{-i\psi}$ piszmy $z(\psi)=L((\theta+(1-\theta)x)^2-1)$. Na stałym małym kącie rzeczywista część $D_0(x)$ ma postać stałej plus $O(\varepsilon\psi^2)$, z pochodną $O(\varepsilon|\psi|)$, bo $D_0'=-2/x+O(\varepsilon)$ z rzeczywistym błędem na osi. Z kolei przy $|\psi|\ge|\psi_*|$ mamy
$$
\Re z(\psi_*)-\Re z(\psi)
\ge c(\psi^2-\psi_*^2)/\varepsilon .
$$
Wynika to z wyrazów $(1-\theta)^2r_*^2\cos(2\psi)-2\theta(1-\theta)r_*\cos\psi$ oraz $\theta=O(\varepsilon)$. W punkcie $\psi_*$ strata między $-\varepsilon\Re e^{z_*}$ i $\varepsilon e^{\Re z_*}$ to $O(\varepsilon^3)$. Dla $2\pi\varepsilon\le|\psi|\le\delta$ względem wartości w siodle mamy więc spadek co najmniej
$$
c'\min(\psi^2,\varepsilon)-O(\varepsilon\psi^2+\varepsilon^3)
\ge c''\min(\psi^2,\varepsilon)
$$
po zmniejszeniu $\delta$. W szczególności nie występuje suma wielu porównywalnych obrotów.

Dla $\psi=\varepsilon u$, $|u|\le2\pi$, zachodzi $z=\log2-iu+O(\varepsilon)$ z dwiema pochodnymi po $u$. Po odjęciu stałej i podzieleniu przez $\varepsilon$ część rzeczywista dąży w $C^2$ do $-2\cos u$. W pobliżu $\pm\pi$ maksima są dokładnie w $\pm\psi_*$ po powrocie do kąta, bo tam zeruje się cała pochodna zespolona. Otrzymujemy spadek co najmniej $c(|\psi|-|\psi_*|)^2/\varepsilon$ w tych otoczeniach i $c\varepsilon$ na pozostałej zwartej części w $u$.

## 3. Masy obu okien

Załóżmy teraz $q\Re F_*=O(\log q)$, co zapewnimy w LVIII. Niech
$$
C_w=-e^{2i\psi_*}P''(w_*),\qquad
C_\psi=-\varepsilon F''(z_*) z'(\psi_*)^2,\qquad
\mathcal A_*=\frac{e^{i\psi_*} x_b'(\psi_*)}
 {i\sqrt{2\pi}\sqrt{C_w}\sqrt{C_\psi}} .
$$
Mamy $C_w\to1/2$, $C_\psi\to2$ i $\mathcal A_*\to1/\sqrt{2\pi}$ przy pierwiastkach o dodatnich częściach rzeczywistych, gdyż $x_b'=-i x_b$ oraz $\varepsilon z'(\psi_*)\to-i$. Wybieramy okna o szerokości $q^{-1/2}\log^2 q$ w promieniu względem $W(x)$ i $\sqrt{\varepsilon/q}\log^2 q$ w kącie wokół każdego z siodeł. Poza nimi wariacja jest $O_N(q^{-N})$ dla każdego $N$ przez §2 i LVI. W oknie wokół $\psi_*$ masa wynosi
$$
\mu_*(1)=q^{-1/2}(-1)^p e^{qF_*}\big(\mathcal A_*+o(1)\big),\qquad
\|\mu_*\|_{\rm TV}=O(q^{-1/2} e^{q\Re F_*}).
\tag{57.3}
$$
Drugie okno daje sprzężenie. Współrzędne $w$ leżą w odległości $O(q^{-1/2}\log^2 q)$ od odpowiedniego środka. W iloczynie różniczek w (56.2) liczymy $dw$ przy ustalonym $\psi$. Zmiana środka $W$ nie wnosi dodatkowego składnika. Podobnie jak w LIII §5 pierwsza pochodna po promieniu znika dla każdego kąta, więc brak wyrazu mieszanego rzędu drugiego. Reszty wykładnika kosztują $O(q^{-1/2}\varepsilon^{-1/2}\log^6q)$ przez $O(\varepsilon^{-2})$ dla trzeciej pochodnej po kącie i ograniczone pochodne krzywizny radialnej. Mnożnik z dwóch całek Gaussa przed pierwiastkami wynosi $2\pi\sqrt\varepsilon/q$. Daje to (57.3) łącznie z orientacją. Znak $(-1)^p$ pochodzi od $\ell$.

## 4. Pochodne parametrów potrzebne do dostrojenia

Przy ustalonym $q$ różniczkujemy po $\lambda$ i $\theta$ osobno. W poniższych wzorach $F_*$ nie zawiera $-i\pi\lambda$.
$$
\begin{aligned}
 \Re\partial_\lambda F_* &= B+O(\log B),&
 \Im\partial_\lambda F_* &= O(\varepsilon),\\
 \Re\partial_\theta F_* &=-4+o(1),&
 \Im\partial_\theta F_* &=2\pi\varepsilon+o(\varepsilon).
\end{aligned}
\tag{57.4}
$$
Podajemy uzasadnienie różniczkowania przy zbliżających się końcach.

**Regularność.** W (39.2) parametry można zmieniać zespolenie o $c h$ w $\lambda$ i $c/B$ w $\theta$ przy dostatecznie małym stałym $c$. W tym opisie $\bar A$ w równaniach oznacza drugi koniec $a-ib$ kontynuowany holomorficznie, podobnie stałą fazy rzeczywistą na danych rzeczywistych zapisujemy jako $\ell-i\pi\lambda$. Równanie $e^L=q/(2L(1-\theta))$ daje $L_\theta=L/((1+L)(1-\theta))$. Zmiana $\varepsilon$ jest $O(c\varepsilon/B)$. Ustalamy obwód z XXXIX §1 z zapasem rzędu $b$ na radialnych krawędziach. W otoczeniach $|D_1-h_{\rm real}|\le c_0 h_{\rm real}$, $|R-2|\le C\varepsilon B$ z małym $c_0$ zachowujemy osłonę całki z $1/|T|$ przez $O(B)$. Tu skale w promieniach są rzeczywiste. Obie reszty $E_i$ z (39.2) są holomorficzne, ograniczone przez $O(\varepsilon^2 B)$ również dla zwiększonych stałych w tych otoczeniach. To wynika z rozwinięcia $V'$ po stałym pierścieniu do obu brzegów osobno, bez szacowania wewnątrz małego koła wokół 0.

Odwzorowanie z końca XXXIX §1 w jednostkach $\varepsilon B,h_{\rm real}$ jest kontrakcją na mniejszym polidysku. Istotnie zmiana jego pierwszej składowej od $D_1$ ma po przeskalowaniu pochodną $O(1/B)$ z $\varepsilon\log D_1$. Druga składowa bez reszt ma pochodną po $R$ wielkości $O(h+\varepsilon)$ przed przeskalowaniem, a po nim $O(\varepsilon B^2)$. Pochodne reszt w zmiennych przeskalowanych wynikają z Cauchy'ego i po podzieleniu przez najmniejszą skalę $h$ są $O(\varepsilon B^2)$. Zachowanie polidysku wynika z $D_{1,\rm new}=h+O(\varepsilon^2 B)$ dla zespolonego $h$, $R_{\rm new}=2+O(\varepsilon B)$, po wyborze dużego $C$, małego $c_0$, potem małego $c$. Dostajemy holomorficzną zależność.

Na dysku przy 2 zachodzi $P'=2/w+O(\varepsilon)$ także przy tej kontynuacji z (39.8). Mamy też $P(w)=2+2\log(w/2)+O(\varepsilon B)$ na tym dysku. Dla ostatniej osłony całkujemy $J'$ od końca jak w (45.4). Na skali $b$ całka jest $O(b^2+\varepsilon b B)$, dalej wystarcza $O(b^2/t+\varepsilon(1+|\log t|)+\varepsilon^2 B/b)$ na pierścieniach o promieniu $t$ względem $a$. Można prowadzić drogę od końca na zewnątrz w kierunku ujemnej części rzeczywistej, następnie po zewnętrznym łuku do 2, z ciągłą gałęzią po górze. Wartość początkową daje $2G(A)-\ell=V(A)$, $\log A=\log2+i\pi+O(b+\varepsilon B)$. W $P(A)=-A-\varepsilon F_0(A)+i\pi\lambda$ liniowy składnik w $A+2$ zgadza się z rozwinięciem $2+2\log(A/2)$, co zostawia błąd $O(\varepsilon B)$. Stąd w stałym otoczeniu 2 mamy $\partial_\theta P=O(\varepsilon B^2)=o(1)$ oraz tę samą osłonę dla pochodnej po $w$.

**Zmiana rozmiaru.** Przy ustalonym potencjale $\partial_\lambda G'=1/T$, $T=\sqrt{(w-a)^2+b^2}$ od nieskończoności. Rzeczywiście suma brzegów pochodnej jest zerowa po zróżniczkowaniu $G'_++G'_-=V'$, osobliwości w końcach są co najwyżej odwrotne pierwiastkowe, a po pomnożeniu przez $T$ granica w nieskończoności to 1. Przy różniczkowaniu można trzymać lokalne cięcie ustalone poza końcami przez analityczną kontynuację. Całkując i korzystając ze stacjonarności w $A$ dostajemy
$$
\partial_\lambda P(w)=2\log\frac{w-a+T(w)}{b}
$$
z gałęzią rzeczywistą przy 2. Ponieważ $b^2\sim8h$, wstawienie $w_*$ daje pierwszą linię (57.4).

**Zmiana czasu.** W siodle pochodne po $w,z$ znikają. Pozostaje $P_\theta(w_*)+w_* x_\theta(z_*)-\varepsilon_\theta e^{z_*}$. Pierwszy wyraz jest $o(1)$ i ma część urojoną $o(\varepsilon)$ przez rzeczywistość na osi i $\Im w_*=O(\varepsilon)$. Trzeci ma osłony $O(\varepsilon)$ i $O(\varepsilon^2)$ odpowiednio dla modułu i części urojonej. W drugim możemy wstawić $-2/x_*$ z błędami $O(\varepsilon)$ i $O(\varepsilon^2)$ przez rzeczywistość błędu w $W$ i $\Im x_\theta=O(\varepsilon)$. Otrzymujemy
$$
-2\frac{x_\theta}{x}=-2\left(\frac1{1-\theta}+
\frac{1+Y_\theta}{\theta+Y}\right),\qquad
Y_\theta=O(\varepsilon^2),\quad \Im Y(z_*)=\pi\varepsilon+O(\varepsilon^2).
$$
To daje drugą linię (57.4). [Wybór liczb całkowitych](ALFA_LVIII.md) wymaga obu linii z tą dokładnością.
