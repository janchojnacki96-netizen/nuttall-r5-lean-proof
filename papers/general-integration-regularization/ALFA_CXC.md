# Alfa CXC · wybór zwycięskiej grupy przy zmiennych kosztach

17 grudnia 2026 · B · [Wzór](ALFA_CLXXV.md) · [Połączenie grup](ALFA_CXCI.md)

**Dane.** Przy $k_c\le k<1/2$ bierzemy $Y=e^{t^k}$,
$$
 f=e^{-Y}+\sum_j d_j e^{-a_jY}>0,\quad a_j>1,\quad
 |d_j|\le C a_j^C,\quad u_j=\log a_j,\qquad
 D_n\le C A_n(1+\log A_n)^C .\tag{190.1}
$$
Wagi są uporządkowane, niezerowe wyrazy spełniają (91.5), a ostatnia nierówność dotyczy **kosztów całych grup** (99.1) z (78.2), gdzie $A_n$ jest pierwszą wagą grupy. Znak $d_j$ jest dowolny. Zapis $f>0$ dotyczy całej półosi. W szczególności przy dodatnich współczynnikach wystarcza $d_j\ge\exp(-C a_j)$, co obejmuje w (185.1) także $\gamma=1/2$ i $\gamma=1$.

Zachowujemy $T,W,J,b,d,M_d,c,\lambda_r$ z CLXXI dla aktualnej funkcji. Dla $u\le dT$ wkład kosztu do (77.5) jest $O(T^{C+2}r^{d-1})$. To samo na każdym stałym zwartym przedziale $x=u/T<1$ z jego własnym wykładnikiem. Dlatego na ciągach $M\to0$ nadal $c\to0$. Pierwszą niecałkowitą potęgę daje CLXXXIX. W tej notatce rozważamy dolną granicę, gdy wygrywa koniec i $\lambda_r\to\lambda>c_{\rm v}$, dopuszczając $\lambda=\infty$.

## 1. Trzy lokalne postacie

Dla skończonej granicy kładziemy $\rho=b$ i używamy poziomów CLXIV, dla nieskończonej $\rho=c$ i poziomów CLXXII. Najpierw $p=r$ i $q=q(h)$ rzeczywiste. Piszemy
$$
 N=q\rho,\quad D=T\rho^{2k},\quad
 \ell=(1-u/T)^{1/k}/\rho^2,\quad u=T-D\ell^k,\quad \theta=z\rho^2 .
$$
Skrajne $\ell$ dąży do $\ell_0=\lambda$ w pierwszym przypadku i do 1 w drugim. W małej stałej karcie wokół $\ell_0$ mamy $D/W\to\infty$ i $A=e^u\le r\exp(-c_1 D)$, więc (190.1) daje koszt $o(r/T^B)$ dla każdej ustalonej potęgi $B$.

Niech $S(\ell,z,h)$ będzie dokładnym działaniem w siodle. Stosujemy (166.1) na górnej karcie zespolonej, a w przypadku rzeczywistym gałąź z $v>2$ z CLXIV, gdzie $S=H(X_0)$. Definiujemy $L_r=r\rho$ dla ograniczonej skali oraz $L_r=r/(kTU)$ dla rosnącej. We wszystkich trzech przypadkach $r/L_r=O_{\log}(1)$. Przy $m=\ell-z$ dostajemy
$$
 P_r(\ell,z,h)=N\Re S/L_r\ \longrightarrow\ 
 P(\ell,z,h)=
 \begin{cases}
 2\Psi(m)-2h,&\lambda<\infty,\\
 \log m+2h,&\lambda=\infty .
 \end{cases}\tag{190.2}
$$
Wybieramy krótki ustalony przedział $h$ jak w CLXXI §2 lub CLXXIV §1. Przy $c_{\rm v}<\lambda\le1/2$ na zerze działania mamy $0<m<1/2$ z zapasem. Przy większej skończonej granicy mamy $m>1/2$ z zapasem. W obu zakresach $\Psi'>0,\Psi''<0$ przez CLXIII. Przy rosnącej skali $m=e^{-2h}$ w granicy. W każdej karcie $P_z<0$, $P_\ell>0$.

Zbieżność w (190.2) zachodzi w $C^2$ na nieco mniejszej karcie. Dla skończonej skali stosujemy (164.1), (166.1) z odwracalnym granicznym jakobianem. Dla rosnącej skali powtarzamy CLXXIII w zmiennych $\Re v/\tau,\Im v,\Re X,D\Im X$. Dokładniej bierzemy części rzeczywiste obu równań (166.1), część urojoną pierwszego dzielimy przez $\tau$, drugiego mnożymy przez $D$. Granice tych czterech równań przy zmiennych $a,t,x,y$ w podanej kolejności to
$$
 x-2/t^2,\quad (z+x)^k-\ell^k,\quad
 2/t-4a/t^3,\quad k(z+x)^{k-1}y-\pi/2.
$$
Jakobian jest odwracalny przez kolejność $x,t,a,y$. Wszystkie reszty znikają z dwiema pochodnymi po zmiennych i parametrach. Dla części urojonej pierwszego równania stosujemy nieparzysty szereg CLXXII po wstawieniu $\Re v=\tau a$. Pozostają osłony $O(c^2+\tau+\varepsilon/\tau+1/(D\tau))$. W drugim równaniu używamy różnicy wartości na odcinku długości $y/D$. Pochodne $\tau$ po $h$ do rzędu dwa są $O(\tau)$, a czynniki $D,c$ są stałe. Ten sam rachunek w (172.2) daje (173.2) z dwiema pochodnymi. Iloraz $N\tau/L_r$ dąży do 1 z pochodnymi. Wszystkie użyte rozwiązania mają holomorficzne przedłużenia w parametrach na mały wspólny dysk przez zespolenie równań rzeczywiście analitycznych i odwracalność granicznego jakobianu. Do tego przedłużenia używamy osobnych szeregów części rzeczywistych i urojonych.

## 2. Rozdzielenie progów

Stałe grupy przy końcu rozdrabniamy jak w XCI przy odstępie $1/r$ w $u$. Granice stałych grup w tej karcie są zachowane przez (99.1). Dla nowej części $i$ bierzemy pierwsze $\ell_i$, koszt $D_i$ i $b_i=D_i/L_r$. Z (91.3) w pierwszej stałej grupie istnieje część o $b_i=o(1)$, a jej $\ell_i$ różni się od skrajnego o $o(1)$. Inne $b_i$ mogą być dowolnie duże. Zachowujemy prostokąt wokół $(\ell_0,0)$ z $0\le b_i\le b_0$ dla małego stałego $b_0$. Odstęp od $\ell_0$ i zakres czasów dobieramy tak, by na tej karcie działały (190.2) i równania
$$
 P_r(\ell_i,z_i(h),h)=b_i.
$$
Kandydatów wewnątrz karty, ale z kosztem powyżej $b_0$, odrzucamy w otoczeniu granicznego zwycięskiego czasu przez $P_r\le o(1)$ w maksimum po położeniach przy tym czasie. Dla dalszych położeń mamy bezwzględny zapas CLXVIII §1 albo CLXXIV §1. Największy $z_i$ dąży jednostajnie do granicznego pierwiastka dla $(\ell_0,0)$, a zwycięskie $(\ell_i,b_i)$ zbiegają do tej pary.

Przy $P=F(\ell-z)+s h$, $s=\pm2$, graniczny próg to $z=\ell-F^{-1}(b-sh)$. Współrzędne $(z,z_h)$ mają pochodną po $(\ell,b)$ z wyznacznikiem
$$
 -s F''/(F')^3\ne0 .
$$
Na krótkim przedziale i małym prostokącie macierze pochodnych dla dokładnych progów są jednostajnie bliskie jednej odwracalnej macierzy. Stąd dla każdej pary $i,j$ różnica $z_i-z_j$ lub jej pochodna ma na całym przedziale ten sam znak i moduł co najmniej stała razy $|\ell_i-\ell_j|+|b_i-b_j|$. Wystarczy całkować macierz wzdłuż odcinka i wybrać większą współrzędną obrazu przez stałą macierz.

Usuwamy zatem zbiór długości $O(r^{-1/20+o(1)})$ po zsumowaniu wszystkich par. Wybieramy $h_0$ w środkowej połowie przedziału. Na $|h-h_0|\le2r^{-1/5}$ zwycięzca $*$ jest stały i
$$
 z_*(h)-z_i(h)\gtrsim r^{-1/20}(|\ell_*-\ell_i|+|b_*-b_i|),\qquad i\ne *.
\tag{190.3}
$$
Pochodne unormowanych różnic są ograniczone. Przy $z=z_*(h)$ wszystkie grupy z $|u_i-u_*|>r^{-7/8}$ w tym prostokącie tracą co najmniej $r^{1/16}$ w wykładniku. Istotnie $\Delta\ell\gtrsim|\Delta u|/D$ i $1-7/8-1/20>1/16$. W tych szacunkach na każdej osobnej drodze w siodle koszt grupy wchodzi jako $-D_i+r^{o(1)}$ przez (91.4). Na przesuniętym prostokącie stosujemy (91.4) przy $|A_iY|\le C r$. Dalej po prawej w CLXXIV lub CLXVI mamy dodatni cosinus z zapasem co najmniej stała razy $\tau$ lub stałym, więc wracamy do sumy pierwotnej. Uściślenie tego rozdzielenia i odzyskanie wygrywającej sumy są w [CXCI](ALFA_CXCI.md).
