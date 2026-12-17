# Alfa CCXXXIV · obliczalne odcięcie małych rozmiarów i dużych czasów

17 grudnia 2026 · [Reguły Z, T, W](ALFA_CCXXXIII.md) · [XXXIV](ALFA_XXXIV.md) · [Obszar środkowy](ALFA_CCXXXV.md)

**Wynik.** Przy $q\ge r$, $s\ge h/(4\log(1/h))$, $1\le p\le r$ można obliczyć $X_{\rm ext}$, $\theta_1<1$ i $C_s\ge3$ takie, że dla $\log q\ge X_{\rm ext}$ mamy ścisły znak dodatni, jeżeli $\theta\ge\theta_1$ lub $s>C_s h$. Używamy kroku macierzowego [CCXXXVI §1](ALFA_CCXXXVI.md), wyłącznie dla jednej transformaty z zaniedbywalnym ogonem. Nie stosujemy (34.2) z niewiadomą stałą.

## 1. Dane do Tody

Niech $A(t)=a_1\exp(b_0t^k)$, $\kappa_t=b_0kt^{k-1}$. W kryterium [XVIII §2](ALFA_XVIII.md) zapiszmy
$$
 \delta(R,K)=R^2/(128(1+2K)^2).
$$
Gdy $p/N\le\delta(R,K)$ zachodzi wymagana ścisła nierówność. Żeby uzyskać $K$, wystarczy na dysku $R$ znaleźć górną granicę modułu drugiej pochodnej logarytmu oraz dolną dodatnią granicę jej przeciwności w 0 i wziąć iloraz. Działa to przez Cauchy'ego.

**Daleki ogon.** Piszemy $U=b_0t^k$, $\psi(z)=U((1+z/(kU))^k-1)$. Na stałym małym dysku, po T w $1/U$, $\psi=z+O_*(1/U)$ i $\Re e^\psi>1/2$. W $f_k(t+z/\kappa_t)$ wyłączamy składnik wiodący $c_1\exp(\nu(U+\psi)-A(t)e^\psi)$, $\nu=c/b_0+\deg P_1$. Resztę względną ograniczamy sumując dla każdego pozostałego jednomianu stopnia $d$ z wagi $j$ moduł ilorazu współczynników razy
$$
 \exp\big((d-\deg P_1)U+|d-\deg P_1|\sup|\psi|-(a_j-a_1)e^U/2\big).
$$
W wymusza sumę poniżej $1/2$. Logarytm poprawki ma wtedy moduł co najwyżej dwukrotności sumy. Na dysku o połowę mniejszym T daje $N\ge A(t)/2$ i osłonę $4A(t)$ na drugą pochodną po zmniejszeniu promienia i zwiększeniu $U$. Zapisujemy $R_t,K_t=8,\delta_t=\delta(R_t,8)$. Wybieramy $C_0>2/\delta_t$ i próg, od którego $A(t)\ge C_0 q$ wymusza wymagane $U$. Dodatniość do rozmiaru $q$ przechodzi na całki przez argument Rolle’a i całkowanie ostatniego wiersza z XVIII §2.

**Małe rozmiary.** Oznaczamy $n'=2q-1$. Jak w XXXIV §1 wybieramy $\sigma>t$ z $n'=(\sigma-t)A'(\sigma)$, $U=b_0\sigma^k$, $b=\kappa_\sigma(\sigma-t)$, $M=A(\sigma)$. Mamy $n'=bM\le k_+ U a_1 e^U$. Każdy warunek $U\ge U_0$ wymuszamy więc przez $2q-1> k_+ U_0 a_1 e^{U_0}$. Jeśli $b<1$, to $A(t)\ge e^{-2}n'$ dla $k_-U>2$, bo $1-t/\sigma=b/(kU)$ i $1-(1-x)^k\le2kx$ dla $0\le x\le1/2$. Stosujemy ten sam ogon z $p\le \delta_t e^{-2} n'/2$.

Dla $b\ge1$ rozważamy wielomian z XVIII §2
$$
 P(z)=\int_t^\infty (v-t-(\sigma-t)z)^{n'} f_k(v)\,dv .
$$
Po $y=\kappa_\sigma(v-\sigma)$ faza po wyjęciu $(1-z)^{n'}$ to $M H$, gdzie
$$
 H=b\log(1+y/(b(1-z)))-e^{\psi(y)}+1 .
$$
Używamy małego dysku w $y,z$ i $1/b\in[0,1]$ z usuwalną osobliwością w 0. T dla $H_y=0$ daje $y_*(z)$, bo $-H_{yy}(0,0)=1/b+\beta$, $\beta=1+(k-1)/(kU)\ge3/4$ po zwiększeniu $U$. Wybieramy małe $a>0$ tak, aby wzdłuż $y_*+[-a,a]$ rzeczywista strata od siodła była co najmniej $|y-y_*|^2/8$ przez osłonę trzeciej pochodnej. Amplituda po wyłączeniu $c_1 e^{\nu U-M}$ ma część główną $e^{\nu\psi}$ i poprawkę względną jak dla ogona.

Na osi poza $[-a,a]$ otrzymujemy obliczalne $c_a>0$ z $e^{\psi(y)}-1-y\ge c_a|y|$. Dla $y\le-4$ wystarcza $|y|-1$. Dla $y\ge1$, $k_-U\ge1$ mamy
$$
 \psi(y)=\int_0^y (1+s/(kU))^{k-1}\,ds
 \ge ((1+y)^{k_-}-1)/k_- .
$$
W wymusza $e^{\psi(y)}\ge 2(1+y)$ od wybranego końca, a na pozostającym zbiorze zwartym Z i T stosujemy do $e^y-1-y$. Na osi $|\psi(y)|\le |y|/k_-$ dla $y\le0$, a $\psi(y)\le y$ dla $y\ge0$. Funkcję $f_k(v)$ ogranicza $C\exp(\nu b_0 v^k-A(v))$ przez sumowanie jednomianów jak wyżej na $b_0v^k\ge0$, przez maksimum funkcji $x^j e^{-b x}$ na $x\ge1$ dla $j\ge0$, $b>0$. Przy $|z|/(1-|z|)<c_a/4$ osłona modułu potęgi z XVIII daje łączny koszt ogona po normalizacji co najwyżej $4C' e^{-Mc_a a/2}/(M c_a)$ dla dostatecznie dużego $M$, przez bezpośrednią całkę wykładniczą. Zmniejszamy dysk w $z$ aż $|\Re H(y_*,z)|<c_a a/4$ i łączniki z końcami $[-a,a]$ zachowają ścisły spadek przez Z.

Dla jasności, w każdym użyciu Gaussa w tych notatkach przy parametrze $N_*$ i $|x|\le N_*^{-2/5}$ błąd wykładnika jest najwyżej $\sup|H'''| N_*^{-1/5}/6$. Zmianę amplitudy liczymy przez jej pierwszą pochodną, zmianę wykładniczej przez $|e^u-1|\le |u|e^{|u|}$. Resztę odcinka o spadku $c x^2$ ogranicza po przeskalowaniu
$\sqrt{2\pi/c}\exp(-cN_*^{1/5}/2)$ razy osłona amplitudy. Gdy $c$ maleje jak potęga $1/X$, stosujemy W. Reguła dotyczy także prostej zespolonej z dodatnią częścią rzeczywistą ujemnej krzywizny w parametrze rzeczywistym.

Dla $N_*=M$ po wyłączeniu $(1-z)^{n'}e^{M H(y_*,z)}/\sqrt M$ i stałej niezależnej od $z$ zostaje $\sqrt{2\pi}\exp(\nu\psi(y_*))/\sqrt{-H_{yy}(y_*,z)}$ z obliczalnym błędem $O_*(M^{-1/5})$. Zmniejszamy dysk tak, aby wartość główna pozostawała w prawej półpłaszczyźnie z zapasem. Po ograniczeniu błędu do połowy zapasu T ogranicza drugą pochodną logarytmu nawiasu na mniejszym dysku przez stałą $C'$. Zatem
$$
 N=-(\log P)''(0)\ge n'\frac{b\beta}{1+b\beta}-C'\ge n'/4
$$
po zwiększeniu progu. Na całym mniejszym dysku T daje ograniczenie $C''n'$ przez wzór na wyłączone czynniki, bo $M\le n'$. Bierzemy jego promień $R_p$, $K_p=4C''$ i dowolne wymierne
$$
 0<\lambda_0<\min(1/4,\delta_t e^{-2}/2,\delta(R_p,K_p)/4).
$$
Wystarcza dla $p\le\lambda_0 q$ przez $n'\ge q$ i $2p-2\le n'$. Pochodne wielomianu do tego rzędu dają dokładne pochodne $g_m$ z dodatnimi czynnikami.

## 2. Dwie pełne transformaty i kolejność wyborów

Po §1 pozostaje $\lambda\in[\lambda_0,1]$ i $A(t)<C_0q$. Z $A(t)/q=\varepsilon\exp(-L(1-\theta^k))\ge\varepsilon\exp(-1/(k_-\varepsilon))$ dostajemy $E$ przez podwajanie. Ustalamy stałe CCXXXIII §3 dla tego prostokąta. Korzystamy z pełnej transformaty [XXXIV §2](ALFA_XXXIV.md), bez wielomianów brzegowych. Początek $x_0\le0$ daje te same momenty, bo odwrócenie zawiera $(x_+)^{m-1-i-j}$. Wymuszamy $qs\ge10$ przez W.

**Pierwszy obszar, $s\ge K_0\varepsilon$ dla $K_0\ge1$.** Bierzemy $x_0=0$. Na pionie $a+iV'$ mamy
$$
 |\mathcal L|\le C q^j\exp(C'qa).
$$
Na $x\le1$ wystarcza ograniczenie rzeczywistej funkcji. Dalej $x=1+\varepsilon H_L(z)$, $H_L'(z)=(1+z/L)^{1/k-1}$, dla $z\ge0$, $L\ge1$ wystarcza $(1+z)^{1/k_-}$ na pochodną. Wybieramy przez W takie $z_0'>0$, aby $\sup a\,(1+z)^{1+1/k_-}\le e^z/2$ od $z_0'$ w prawo. Na reszcie Z daje $C'$. W ogonie całkujemy po użyciu $e^z\ge 1+z$ i zwiększeniu $q\varepsilon$ ponad dwukrotność wykładników amplitudy z zapasem. Z (233.2) wybieramy $V_2>V_0$ tak, aby $\log V_2>2(C_\infty+C'C_a)+2$. Pozostaje koszt $q^j(V')^{-qs}$ z obliczalnym mnożnikiem. Całkę od $V_2$ liczymy wprost.

Na skończonym odcinku $K$ i pionach do $V_2$ stosujemy §3 poniżej. Zaczynamy tam na wysokości rzeczywistej w zmiennej $z$ równej $-b_*/\varepsilon$ z małym stałym $b_*\in(0,1/8)$. Przy $1/(\varepsilon L)=k(1-\theta)\le k_+$ z T otrzymujemy $\Re x\in[1-2b_*,1-b_*/2]$ na początkowym pionie po zmniejszeniu $b_*$ i zwiększeniu $K_0$, bo $\varepsilon\le1/K_0$. Wybieramy $K_0$ po $V_2$ i $b_*$, tak aby $c_a K_0 b_*/4>2+\sup|\Re F_0|$ z (36.2) na rurze, początek był przed siodłem o ponad 1 i spełnione były nierówności §3. W szczególności $a L\ge c_a K_0/k_+$.

**Drugi obszar, $s\le K_0\varepsilon$, $\theta\ge\theta_1$.** Bierzemy $x_0=-M_0$. Przy $a\le C_a(1+K_0)\varepsilon$ wybieramy $V_1$ przed $M_0$. Na wysokim pionie w $w$ przesuwamy całkę do wysokości $\omega=1/10$ w $z$, z pionem początkowym przy $z_b=L((\theta+(1-\theta)x_0)^k-1)$. Wymagamy $1+z_b/L\ge1/2$. Na poziomej części $\Im x\ge c\varepsilon$ przez $\Re H_L'\ge c$ na $z_b\le\Re z<\infty$, $0\le\Im z\le\omega$. Wystarczy $|\arg(1+z/L)|\le 2\omega/L$ oraz $\Re(1+z/L)\ge1/2$. Dla $\Re z\le0$ mamy $\Re x\le1$ przez $\Im H_L'\ge0$. Dla $\Re z\ge0$ działa poprzednia osłona wielomianowa z powiększonym współczynnikiem. Po pozostawieniu połowy zaniku $e^{\Re z}\cos\omega$ na całkowalność otrzymujemy z (233.2) koszt na jednostkę $q$
$$
 C_3\varepsilon-c\varepsilon V'-2s\log V',
$$
poza mnożnikiem $C q^j$. Ujemny odcinek w $z$ ma długość najwyżej $L$. Bierzemy $c V_1>C_3+2$, $V_1>V_0$. Na początkowym pionie $\Re x\le-M_0$, $\Im x\ge0$. Wybieramy $M_0$ tak, aby $c_a M_0>C_\infty+2$. Pozostaje spadek co najmniej $\varepsilon+2s\log V'$.

Na skończonej drodze do $V_1$ wybieramy $M_0$ jeszcze większe, aż $c_a M_0/6>2+\sup|\Re F_0|$ i $-M_0/(2E)<\inf\Re z_0-1$. Zaczynamy przy $-M_0/(2\varepsilon)$ w zmiennej $z$. Wybieramy $\theta_1>1/2$ tak blisko 1, by $\theta-(1-\theta)M_0>1/2$ i na początkowym pionie
$$
 1-2M_0/3<\Re x<1-M_0/3.
$$
Błąd od $1-M_0/2$ ogranicza T przez stałą razy $M_0^2 k_+(1-\theta)+E/L$ z osłony $H_L''$. Wymuszamy też §3, używając $aL\ge c_a/(k_+(1-\theta_1))$. Żaden wybór nie wraca do $V_2,K_0,V_1$.

## 3. Jednostajna część skończona

Dla każdego z $V_1,V_2$ w rurze $u=\Re w\ge a/2$, $|\Im w|\le V_i+1$ punkt $z_0=\sigma_0+i\psi_0$ z (36.1) spełnia $|\psi_0-\arg w|\le C_i/L$ z równania uwikłanego. W górnej połowie $\psi_0\ge0$ przez to samo równanie i $|\arg(1+z_0/L)|\le2|\psi_0|/L$. Wymuszamy $aL>4 C_i \sup|w|$ i dostajemy $\cos\psi_0\ge u/(2\sup|w|)$. Włączamy małe otoczenie końców przez zmniejszenie grubości rury. Na dojściu wzdłuż osi i pionu do wysokości $\psi_0$ działa zapas z §2 względem $u+\varepsilon\Re F_0$ i osłona (34.5) ze skończonej sumy.

Na poziomej części do $\Re z=L$, przy $1+\Re z/L\ge1/2$, mamy $|\Re(wH_L'')|\le C_i'(u/L+1/L^2)\le C_i''u/L$ przez jawne potęgi i ograniczenie $|\psi_0|$. Dla $x=\Re z-\sigma_0$ strata fazy po wyłączeniu $\varepsilon$ wynosi co najmniej
$$
 c_i u(e^x-1-x)- C_i'' u x^2/L .
$$
Bierzemy np. $c_i=\inf e^{\sigma_0}/(2\sup|w|)$. Mamy $e^x-1-x\ge\min(x^2,|x|)/4$ dla rzeczywistych $x$. Wymuszamy $C_i''/L<c_i/16$ dla $x\ge-1$ (dla $x>1$ używamy $x^2/2$), a dla $x<-1$ wystarczy $C_i'' |x|/L<c_i/8$. W pierwszym obszarze zmniejszamy $b_*$ przed wyborem $K_0$, w drugim zwiększamy $\theta_1$ po wyborze $M_0$. Stałe $C_i''$ liczymy na $1+\Re z/L\ge1/2$ i $aL\ge1$, więc są ustalone już przy wyborze $V_i$. Za $L$ połowa $e^{\Re z}\cos\psi_0$ pochłania wielomian przez W i $u\ge c_a h/2$.

Przy $|x|\le1$ wyższe wagi mają dodatkowy spadek co najmniej $q\varepsilon u\,c_i\min_{j>1}(e^{B_j}-1)/\exp(1)$. Niższe stopnie pierwszej wagi kosztują $O_*(e^{-L})$. Stosujemy Gaussa z §1 z $N_*=q$, krzywizną $\varepsilon w(H_L'-H_L'')$ i jakobianem $\varepsilon H_L'$. Względem czynnika $e^{-qV[0]}$ otrzymujemy $f_0$ z (36.8) i błąd $O_{\rm pol}(q^{-1/5})$. Mały rzeczywisty spadek $\gtrsim\varepsilon u$ kosztuje tylko potęgę $1+X$ przy całkowaniu modułu. To wszystkie dane §1 [CCXXXVI](ALFA_CCXXXVI.md). Po dołączeniu ogonów z §2 wymagamy tam błędu ilorazu poniżej $1/2$.

W obu obszarach wykluczyliśmy zero. Bierzemy $C_s>\max(3,K_0/(1-\theta_1))$. Przy $s>C_s h$ zakres $\theta\le\theta_1$ jest w pierwszym obszarze, a przy $\theta\ge\theta_1$ działa jeden z dwóch. Dodatniość wynika przez ciągłość od dalekiego ogona dla ustalonego $p,m$ i monotoniczność czasu. Przy innych rozmiarach ta sama argumentacja daje dodatniość dla $\theta\ge\theta_1$. Jest to wspólny próg po maksimum skończonej listy progów Z, T i W.
