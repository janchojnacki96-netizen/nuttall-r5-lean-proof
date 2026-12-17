# Alfa CXCI · odzyskanie znaku po połączeniu najbliższych grup

17 grudnia 2026 · B · [Progi](ALFA_CXC.md) · [Złożenie](ALFA_CXCII.md)

**Lemat do dolnej granicy.** Przy danych CXC i założeniu, że część zatrzymana ma zapas z CLXXI §2 lub CLXXIV, na każdym z dopuszczalnych krótkich odcinków poziomów istnieje jeden całkowity poziom $2q$, jeden $p\in\{r-1,r\}$ i dwa czasy, w których iloraz względem odniesienia ma przeciwne znaki. Dotyczy to trzech kart (190.2), przy wejściach analitycznych CLXIV, CLXVI, CLXXIV i CI.

## 1. Suma na jednej drodze

Początki części po rozdrobnieniu oznaczamy przez $A_i=e^{u_i}$. Bierzemy zwycięzcę $*$ z (190.3). Łączymy wszystkie części z $|u_i-u_*|\le r^{-7/8}$, również kosztowne. Na tej liście piszemy
$$
 a_i'=A_i/A_*,\quad y=A_*Y,\quad
 B(y)=\sum_i e^{-(a_i'-1)y} B_i(a_i'y),\qquad
 B_i(x)=\sum_{j\in i} d_j e^{-(a_j/A_i-1)x}.
$$
Ich dokładny wkład to $e^{-y}B(y)$. Niektóre przesunięcia są ujemne. Przy $p=r$, rzeczywistym $q(h)$ i $z=z_*(h)$ kładziemy
$$
 y_*(h)=N e^{g_*(X_*)}=N v_*/g_*'(X_*),\qquad R_0=r\rho/D .
$$
Przez stacjonarność $\partial_u(NS)=-y_*$ w środku, bo przy ustalonych $p,q,z$ położenie wagi zmienia tylko $-A Y$. Druga pochodna kosztuje $O_{\log}(r)$ przez CXC. Zatem dla każdej części na liście
$$
 -D_i+D_*-\Re((a_i'-1)y_*)\le O_{\log}(r^{-3/4}).
$$
Istotnie $N\Re S_i-D_i\le0=N\Re S_*-D_*$ przez wybór największego czasu i $P_{r,z}<0$, również gdy $b_i>b_0$. Reszta wynika z $r(r^{-7/8})^2=r^{-3/4}$.

Z (91.4) dla każdej części, a następnie z (91.2) i (91.1) dostajemy dla dowolnego ustalonego $K$ i $|y|\le Kr$
$$
 e^{D_*}|B(y)|\le \exp\big(r^{o(1)}+Cr^{-7/8}|y-y_*|\big),\qquad
 e^{D_*}J(B,y_*)\ge \exp(-r^{o(1)}).\tag{191.1}
$$
Tutaj $J(B,y_*)$ to maksimum modułów pochodnych do rzędu liczności listy minus jeden. Przy odzyskiwaniu części $*$ przerwa między nią i dopełnieniem jest $\gtrsim 1/r$ w skali względnej. Na zmianę bazy i odcięcie dopełnienia wydajemy $\exp(r^{o(1)})$ przez (91.5). Tylko dla części $*$ cofamy przesunięcie do zera. Jej szerokość jest $r^{-1+o(1)}$, więc koszt jest takiego samego typu. W zerze pochodne dominują $e^{-D_*}$ z definicji (78.2).

## 2. Wybór poziomu bez dolnej granicy dla pojedynczej wagi

Funkcja $y_*/R_0=(q/r)D v_*/g_*'$ ma jednostajny promień analityczności w $h$ przez CXC. Na progu jej granicą jest
$$
 \frac1{k\ell_0^{k-1}}
 \begin{cases}
 (1+\sqrt{1-2\mu})/\mu,&0<\mu<1/2,\\
 (1+i\sqrt{2\mu-1})/\mu,&\mu>1/2,\ \lambda<\infty,\\
 i\sqrt2 e^h,&\lambda=\infty .
 \end{cases}
$$
Pierwsze dwie linie dotyczą $\mu=\Psi^{-1}(h)$ przy skończonym $\lambda$. Pochodna granicy nie znika, w drugiej linii wystarczy część rzeczywista. Otrzymujemy wspólny promień lokalnej odwrotności. Dla przedłużenia poza przedział (190.3) zachowujemy tę samą listę i tę samą gałąź progu, bez ponownego maksymalizowania.

Stosujemy XCII §3 do $F(h)=e^{D_*}B(y_*(h))$. W $h_0$ przez odwrotność i (191.1) co najmniej jeden współczynnik rzędu $j<r^{o(1)}$ ma moduł $\ge e^{-r^{o(1)}}$. Na dysku promienia $r^{-1/6}$ mamy $|F|\le e^{r^{o(1)}}$, bo $r^{-7/8}R_0 r^{-1/6}=o(1)$. Przy $s=r^{1/5}(h-h_0)$ obcięcie do stopnia $n=\lfloor r^{1/100}\rfloor$ na $|s|\le2$ ma błąd $O(e^{-c n\log r})$. Wybieramy maksimum modułu wielomianu na $[-1,1]$. Przez nierówność Markowa i zmianę skali jak w (92.5) odpowiadający mu poziom $h_*$ daje dla $y_0=y_*(h_*)$, $B_0=B(y_0)$
$$
 e^{D_*}|B_0|\ge e^{-r^{o(1)}},\qquad
 B(y)/B_0=1+O(r^{-1/11})\quad (|y-y_0|\le R_0 r^{-1/3}).\tag{191.2}
$$
Względny błąd od ruchu wielomianu wynosi najwyżej $\exp(O(n^2 r^{1/5-1/3}))-1$. To wystarcza też na końcu odcinka.

## 3. Normalizacja i reszty

Zamrażamy $B_0$. Na karcie rzeczywistej wybieramy $p$ tak, by $(-1)^p B_0>0$. Na zespolonej wystarczy $p=r$. Zaokrąglamy $q$ do najbliższej liczby całkowitej. Zmiany działania $NS$ są $O_{\log}(1)$, a środków $O_{\log}(1/r)$ przez (36.1), (36.3) oraz równania siodła. Rzeczywiście zmiana $s=1-p/q$ wynosi $O(1/r)$, zmiana $L$ przy stałym czasie również, a odwrotności skal, jakobiany odwrotne i pochodne po tych parametrach kosztują potęgi $T$.

Na przedziale $|z-z_*(h_*)|\le r^{-1+1/100}$ model dla pojedynczej wagi $A_*$ mnożymy przez $B_0$. W środku logarytm modułu z przekątną jądra ma wielkość $r^{o(1)}$ przez (191.1)–(191.2) i $N\Re S_*=D_*$ przed zaokrągleniem. Z (190.2) mamy $-\partial_z(N\Re S_*)\gtrsim L_r$. Prefaktor ma logarytm modułu $O(T)$ w całym zakresie. Zatem przez ciągłość ustawiamy $L_* |B_0|=2$ w (164.3) albo $|Z_* B_0|=1$ w CLXVII. Otrzymane $z_r$ leży w środkowej połowie przedziału. Na prawym końcu model znika szybciej niż każda potęga. Grupy poza listą zachowują stratę $\gtrsim r^{1/16}$ z CXC, bo koszt zmian wynosi $O_{\log}(r^{1/100})$.

Sprawdzamy względny błąd na **wspólnej** drodze dla $A_*$. W oknie promienia $r^{-7/20}$ w obu rzeczywistych zmiennych mamy $|y-y_0|/R_0=O_{\log}(r^{-7/20}+r^{-1+1/100})$ z równania na $g$ i $D e^{g(X_*)}=O(1)$. Obowiązuje (191.2). Reszta sześcienna po pomnożeniu przez $N$ to $O_{\log}(r^{-1/20})$. Iloraz całki z modułu Gaussa do modułu całki jest $O_{\log}(1)$ z CLXIV, CLXVI i CLXXIV. Poza oknem, na lokalnej drodze przy $|y|\le Kr$, strata jest co najmniej $r^{3/10}/T^C$ przez te same osłony krzywizny i dalsze liniowe spadki. Koszt $B/B_0$ w logarytmie to najwyżej $O(r^{1/8})+r^{o(1)}$.

Na prawej części lokalnej drogi przy $|y|>Kr$ wracamy do sumy oryginalnej. Tam $\Re y\gtrsim \tau_0 |y|$ z $\tau_0=1$ przy ograniczonej skali i $\tau_0=\tau$ w CLXXIV. Tak duży moduł wymaga położenia na prawo od środka, bo tam $|y_*|=O(N/D)$ i $\Re g$ rośnie. Na prawym łączniku działa ta sama osłona kąta. Na ograniczonym prostokącie $\Re(NF)\le O(N\tau_0)$ przez (164.1) lub (172.2) z ruchem $O(N/D)=o(N\tau)$ w ostatnim przypadku. Zatem zanik $\gtrsim \tau_0 r$ pochłania tę osłonę i koszty współczynników, bo $N/r\to0$. Na lewym łączniku iloczyn jest mały. Na nieprzesuniętej części poza lokalnymi otoczeniami stosujemy bezpośrednio CLXIV §1, CLXVI i CLXXIV §1. Ich stała strata w skali $L_r$ wystarcza bez kosztu grupy, bo nawet maksymalna wysokość **bez** kosztu w tej karcie wynosi $o(L_r)$ z góry przez (190.2) i wybór progu. Dalszy ogon to CLVI §3. Dla pominiętych części w karcie argument na ich osobnych drogach jest taki sam, z (91.4) zamiast (191.1) przy małych iloczynach. W szczególności nie przenosimy osłony momentowej na nieograniczony prawy koniec.

## 4. Dwa znaki

W wybranych czasach wariacja po zsumowaniu listy jest $O_{\log}(1)$. Stosujemy odejmowanie wierszy z CLXX §3 przy promieniu $O_{\log}(r^{-7/20})$. Na karcie rzeczywistej (164.5) daje $-1+o(1)$ i $1+o(1)$ w $z_r$ i na prawym końcu. Na zespolonej w (170.1) mamy $Z_*B_0$. Przy ruchu $z_r-y'/N$ z ograniczonym $y'\ge0$ działa (167.2) z granicznym $v$ jak w §2 przed podzieleniem przez $k\ell_0^{k-1}$. Można wybrać dalszy podciąg z granicą $h_*$. Część urojona jest dodatnia z zapasem, rzeczywista nieujemna. Wystarcza jeden obrót, by otrzymać oba znaki z zapasem. W obu przypadkach odniesienie jest ciągłe i odwracalne między czasami, stąd $m_f(r)>2q$.
