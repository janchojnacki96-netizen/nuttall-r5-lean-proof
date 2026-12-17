# Alfa XLIV · jawna granica dla szeregów poniżej połowy

17 grudnia 2026 · [G07](STATUS.md) · [Założenia](ALFA_XXXV.md) · [Przeszkoda](ALFA_XLI.md) · [Kontrole](check_alfa_xliv_xlvi.py)

**Twierdzenie XLIV.1 · projekt dowodu.** Przy założeniach o szeregu z [XXXV §1](ALFA_XXXV.md), również bez (35.2), dla $f(t)=F(t^k)$ i każdego ustalonego $0<k<1/2$ zachodzi

$$
\boxed{\limsup_{r\to\infty}
\frac{k\log r}{2r}\big(m_f(r)-2r\big)\le\mathcal C(k)},\qquad
\mathcal C(k)=\max_{v>0}\frac{2\cosh v\,\arctan(e^{-v})-P e^{-(1-k)v}\cosh^k v}{v},
\quad P=\pi/2 . \tag{44.1}
$$

Obejmuje to pełną $\Phi(t^k)$ z (35.1). Dla ustalonego $k$ wynik zastępuje nieokreśloną stałą w górnym oszacowaniu. Z (41.9) wynika też górne ograniczenie $1/(1+x_*)$ po podzieleniu lewej strony przez $1-2k$ i wzięciu drugiego limsup przy $k\uparrow1/2$. Kolejności granic tu nie zamieniamy.

Dla oszacowania modułu z kontaktem opisanym w [XLI §§5–6](ALFA_XLI.md) stała jest optymalna w pierwszym rzędzie. Tam wykazano konieczność, poniżej wystarczy dowolny ścisły zapas. **Dolne oszacowanie dla tej metody nie przechodzi na minimum.** Znak $m_f(r)-2r$ dla pełnej theta w tym zakresie jest nadal otwarty.

## 1. Skala i dwa zapasy

Ustalmy $\Delta>0$ i weźmy
$m=\lceil 2r+2r(\mathcal C(k)+\Delta)/(k\log r)\rceil$.
Wykluczymy ciąg zer $T_{p,m}(t)$ przy $p\le r$, $r\to\infty$, $t\ge0$. Zachowujemy [oznaczenia (36.1)](ALFA_XXXVI.md), w tym $q=m/2$, $s=1-p/q$ oraz

$$
a_1e^L=q\varepsilon,\quad \varepsilon=\frac1{kL(1-\theta)},\quad
t=\theta(L/b_0)^{1/k},\quad z=L((\theta+(1-\theta)x)^k-1).
$$

Małe rozmiary usuwa (34.2) z rozszerzeniem w XXXV, duże $t$ usuwa ten sam argument na ogonie z XXXIV §1. Zostaje $s\asymp1/\log q$ przez (41.8). Bierzemy podciąg z granicą $\theta_\infty$. Gdy $\theta_\infty=1$, stosujemy przypadek z [XXXVIII §4, znak odniesienia](ALFA_XXXVIII.md). Nadal $s/\varepsilon\to0$, $\varepsilon L\to\infty$, $qs\to\infty$, a użyte tam osłony szeregu z XXXV §1 działają dla każdego ustalonego $k>0$.

Dalej $\theta_\infty<1$. Po kolejnym przejściu do podciągu

$$
S=\lim s/\varepsilon\ge(\mathcal C(k)+\Delta)(1-\theta_\infty)>0,\qquad
1+S>P(1-k)(1-\theta_\infty).
\tag{44.2}
$$

Ostatnia nierówność wynika z (41.8). Dla $0<X<1$ oznaczmy

$$
l_X=(X(2-X))^{-1/2},\qquad Y_{\max}(X)=P(\theta_\infty+(1-\theta_\infty)X)^{1-k}.
$$

Z (41.6)–(41.7), wklęsłości potęgi $1-k$ i $\arccos(1-X)<P$ otrzymujemy

$$
l_X(\arccos(1-X)-Y_{\max}(X))-S\operatorname{arcosh} l_X<0 .
\tag{44.3}
$$

Istotnie $Y_{\max}\ge(1-\theta_\infty)P X^{1-k}+\theta_\infty P$. To daje ścisły zapas na każdym zwartym podprzedziale. W pobliżu zera wykorzystamy osobno $S>0$.

## 2. Odcięcie i macierz odniesienia

W [XXXVI §§2–5](ALFA_XXXVI.md) zmieniamy dobór stałych. Geometria §2 i (36.2)–(36.4) pozostają ważne. Na stałym obwodzie $H$ jest analityczne w $1/L$ przy zerze, $H(z)=z+O(1/L)$ dla każdego z tych $k$, więc potencjał do pierwszego rzędu i karty z XIX są te same. W szczególności $a=2\varepsilon(1+S+o(1))$, $b=2+O(\varepsilon^2)$. Nie używamy tu przedłużenia szeregu do ujemnych $x$.

Wybieramy małe $\eta>0$ z $(2+2\eta)P(1-k)(1-\theta_\infty)<2(1+S)$, następnie

$$
P(1-k)(1-\theta_\infty)<d<1+S,\qquad
X_c=1-h_0,\quad Y_c=P-dh_0,\quad Y_c<R_c<Y_{\max}(X_c)
$$

dla dostatecznie małego stałego $h_0>0$. W miejsce (36.5) mamy

$$
U(l)+X_c-S(1+A_3(l)-X_c)<Y_c(1+\log l)\qquad(l\ge1)
\tag{44.4}
$$

oraz (44.3) przy $X_c$ z $Y_c$ w miejsce $Y_{\max}$. Dla tej drugiej nierówności lewa strona wynosi $(d-1-S)h_0+O(h_0^2)$. W (44.4) przy $l=1$ zapas wynosi $(1+S-d)h_0$. Ponieważ $A_3$ rośnie, a $dU/d\log l\le P$, do $\log l=(1+S-d)/(2d)$ pozostaje co najmniej połowa zapasu. Dalej pochodna $U$ względem $\log l$ spełnia $dU/d\log l\le P-c$. Zmniejszamy $h_0$.

Na dysku promienia $\varepsilon R_c$ przy $X_c$ mamy $|\Im z|\le R_c P/Y_{\max}(X_c)+o(1)<P$ i osłonę $q^C$ przez (35.3). Zachowujemy (36.6) z tą samą interpolacją pochodnych w obu częściach całki. W (36.7) na $K$ przy $u\to0$ koszt po normalizacji wynosi najwyżej

$$
-u h_0+2\varepsilon(P-Y_c)+o(\varepsilon)
\le-2\varepsilon h_0(1+S-d)+o(\varepsilon)
$$

przez $u\ge a$. Na pionach do ustalonej wysokości zachowujemy wyraz z $s$ w (36.2) i stosujemy (44.4). Przy dużych wysokościach działa silnia z (36.7) i (36.4).

Dla krótkiej części siodłowej w rurze z XXXVI §4 mamy teraz
$e^\sigma\cos\psi=u(1+O(\varepsilon))-v(1-k)(1-\theta)\psi\varepsilon+O(\varepsilon^2)\ge c u$
przez wybór $\eta$ i $u\ge a-c_2\varepsilon$. Wysokość łącznika przy $u\to0$ w jednostkach $\varepsilon$ dąży do $Y_{\max}(X_c)>Y_c$. Na poziomej części $\Re z\ge-C h_0 L$, $\cos\psi\gtrsim\varepsilon$, więc $\Re e^{L+z}\ge1$ i (34.5) działa. W osłonie reszty kwadratowej wystarcza $u\gtrsim\varepsilon$. Dla $b+\eta\le v\le V_*$ porównanie z $A$ w XXXVI §4 nadal odrzuca niedodatnią różnicę $-2s A_3(l)$, a dla $v\ge V_*$ zachowujemy tamtą małą stałą wysokość. Dobieramy $h_0$ po $\eta$, a długość krótkich wyjść i $c_2$ po $h_0$. W ten sposób otrzymujemy (36.8), zanik na dalszych pionach i wniosek XXXVI §5 o odwracalności $M^\circ$ i osłonie jądra.

## 3. Droga bez przejścia przez zero

Z [XXXVII §1](ALFA_XXXVII.md) zachowujemy rozdzielenie $\mathcal L_c$ i reszty oraz przesunięcie o $\varepsilon^5$. Zmieniamy drogę w górnej połowie. Wybieramy duże, lecz **stałe** $L_1>1$, takie że

$$
l\arcsin(1/l)-S\operatorname{arcosh}l<-2\qquad(l\ge L_1).
$$

To możliwe przez $S>0$. Bierzemy $0<X_m<\min(X_c,X_{L_1}/2)$, gdzie $X_l=1-\sqrt{1-l^{-2}}$. Na $[X_m,X_c]$ wybieramy ciągłą, kawałkami gładką funkcję

$$
\max\{0,\arccos(1-X)-S\operatorname{arcosh}(l_X)/l_X\}
 <Y(X)<Y_{\max}(X),\qquad Y(X_c)=Y_c.
$$

Wystarczy stała kombinacja wypukła obu brzegów dobrana w $X_c$, przez (44.3) i §2. Idziemy od zera **po osi** do $X_m$, potem pionowo do $X_m+i\varepsilon Y(X_m)$, po wykresie $x=X+i\varepsilon Y(X)$ i pionowo w dół w $X_c$. Na całym obszarze deformacji $\Re x\ge X_m$ mamy $|\Im z|<P$ z jednostajnym zapasem przez rozwinięcie na zwartym przedziale. Na początkowym odcinku potrzebna jest tylko wartość rzeczywista. Wszędzie $|h(x)|\le q^C$ przez XXXV. Ostatni pion razem z $-J_n$ obsługuje (36.7). Nie ma składnika z ujemnej półosi.

## 4. Powrót na pion bliższy osi

Jak w XXXVII §2 po zamianie kolejności całkowania deformujemy dokładne momenty dla każdego pozostałego $x=X+i\varepsilon Y$ z osobna. Wystarczy $D(w)+uX-v\varepsilon Y\le-c\varepsilon$ dla $w=u+iv$ z całkowalnym zapasem na ogonie. Przy $v=bl$, $u=a+\varepsilon H_1$ dla ograniczonego $H_1$ i na zwartych przedziałach $l\ge1$ koszt podzielony przez $2\varepsilon$ to

$$
U(l)+X-S(1+A_3(l)-X)-lY+\tfrac12H_1(X-X_l)+o(1).
\tag{44.5}
$$

Dla $H_1\ge0$ stosujemy (36.2) z kartą końca. Dla $H_1<0$ używamy wzoru tylko przy $l$ oddzielonym od 1, gdzie pochodna jest analitycznie przedłużona. Dodatkowe $\varepsilon^5$ w $u$ nie wpływa na rozwinięcie.

**Na wykresie.** Przy $l=l_X$ koszt główny to $l_X(\arccos(1-X)-Y)-S\operatorname{arcosh}l_X<0$, niezależnie od $H_1$. Od $w_0=x_K(0)+\varepsilon^5$ dochodzimy w prawo do $K+\varepsilon^5+H_1\varepsilon$, następnie po tym łuku i pionem aż do $l_X$. Wybieramy dużą dodatnią stałą $H_1$. Wystarczy jedna przez zwartość, bo $X-X_l<0$ dla $1\le l<l_X$. Na łuku poza końcem działa $-u(1-X)+O(\varepsilon)$, przy końcu pochodna pozioma $D$ po prawej zmierza do $-1$ i zyskujemy co najmniej $H_1(1-X_c)\varepsilon/2$ jak w XXXVII §3.

Na wysokości $l_X$ wracamy poziomo aż do $u=\kappa\varepsilon$ dla małego stałego $\kappa>0$. Zmiana kosztu to $o(\varepsilon)$. Dla $l\ge l_X$ na tym pionie (44.5) przyjmuje postać

$$
l\arcsin(1/l)-lY-S\operatorname{arcosh}l
+\tfrac12\kappa(X-X_l)+o(1).
\tag{44.6}
$$

Część bez $\kappa$ jest malejąca i ma jednostajny ujemny zapas już przy kontakcie. Zatem wystarcza dowolne dostatecznie małe $\kappa$.

**Na odcinku rzeczywistym i pionie w $X_m$.** Teraz $X\le X_m$, $Y\ge0$. Idziemy tak samo do $l=L_1$ zamiast $l_X$. Na całym $[1,L_1]$ mamy $X-X_l\le-X_{L_1}/2$, więc zwiększenie stałej $H_1$ wystarcza. Przy $L_1$ prawy koniec łącznika ma ścisły zapas, lewy ma go z (44.6) już dla $Y=0$ przez wybór $L_1$. Pomiędzy nimi działa liniowość w $H_1$ w (44.5). Dalej działa (44.6).

**Ogon.** Powyższe rozwinięcia stosujemy do dowolnej ustalonej wysokości. Przy dużym $v$ na pionie $u=\kappa\varepsilon$ z (36.4) i $s/\varepsilon\to S>0$ dostajemy koszt $\le-c\varepsilon(1+\log v)$. Przesunięcia pionów są legalne przez $2p-2-m<-2$, również dla $Y=0$. Odległość od $K$ jest co najmniej $c\varepsilon^5$ jak w XXXVII §3, bo powrót w lewo jest na wysokościach $l\ge\min(l_{X_c},L_1)>1$. Dół otrzymujemy przez sprzężenie.

## 5. Znak

Otrzymujemy (37.1) z samą $\mu_e$ i $\|\mu_e\|_{\rm TV}\le e^{-cq\varepsilon}$. Z osłony jądra w XXXVI §5 i rozwinięcia XX.2 mamy $\det M/\det M^\circ=1+o(1)$. Tym samym wykluczyliśmy ciąg zer. Stałe dobrane po przejściu do podciągu nie muszą działać dla $\theta_\infty\uparrow1$, gdyż sam przypadek granicy 1 został wcześniej oddzielony. Ciągłość od dodatniego ogona i kryterium [XXI §1](ALFA_XXI.md) dają $m_f(r)\le m$. Przejście z $\Delta$ do zera kończy argument.

**Do audytu.** Zależności krytyczne to (36.2) do końca łuku, znak w (44.6), osłona jądra przy przejściu przez przedłużenia pionów i wspólny lemat macierzowy XX.2. Oszacowanie traci informację o fazie sumy na brzegu pasa. Nie daje wartości granicy w (44.1) ani efektywnego rzędu początkowego.

## 6. Wymierne ograniczenie dla ćwiartki

Dla $k=1/4$ otrzymujemy

$$
0.267552<\mathcal C(1/4)<0.267553,\qquad
m_{\Phi(t^{1/4})}(r)\le 2r+2.140424\,r/\log r
\quad\text{dla dostatecznie dużych }r .
\tag{44.7}
$$

Druga nierówność wynika z (44.1) przez **ścisłą** pierwszą osłonę i $2/k=8$. Tylko pierwsza para ograniczeń dotyczy obliczenia skończonego. Nie uzyskujemy stąd żadnej dolnej granicy z dodatnią poprawką dla $m_f$.

Piszmy $N=H-R$ dla licznika w (44.1), $H=2\cosh v\arctan(e^{-v})$, $R=P e^{-3v/4}\cosh^{1/4}v$. Z $H'=H\tanh v-1$, $H''=H-\tanh v$ mamy $0<H''\le P$. Istotnie $\arctan x>x/(1+x^2)$ daje $H>1$, a $\arctan x\le x$ daje $H\tanh v\le1-e^{-2v}$. Ponadto

$$
R''=R\left((3/4-\tanh(v)/4)^2+\frac1{4\cosh^2 v}\right),\qquad 0<R''<2 .
$$

Przy $0<v\le1/10$ mamy $N(v)/v\le3P/4-1+P/20<0.267553$ przez $P<11/7$. Dla $v\ge4$ wystarcza $H\le1+e^{-8}<257/256$. Na $[0.1,4]$ bierzemy siatkę $v=j/1000$. Funkcja $N(v)-0.267553v$ ma drugą pochodną większą niż $-2$, więc pomiędzy kolejnymi węzłami jest co najwyżej o $1/(4\cdot10^6)$ powyżej cięciwy.

Funkcja `quarter_bound` w [skrypcie](check_alfa_xliv_xlvi.py) sprawdza ujemny znak po dodaniu tej poprawki we wszystkich 3901 węzłach oraz dolne ograniczenie przy $v=1.474$. W jednostkach $10^{-24}$ zaokrągla na zewnątrz. Zaczyna od szeregu naprzemiennego dla $e^{-1/1000}$ do stopnia 8 z błędem poniżej jednej jednostki. Dla $x=e^{-v}$ liczy

$$
H=(1+x^2)\arctan(x)/x,\qquad R=P\sqrt{x}\sqrt[4]{(1+x^2)/2}.
$$

W arctan stosuje 32 wyrazy z osłoną kolejną potęgą oraz redukcję do $\pi/4-\arctan((1-x)/(1+x))$ dla większych $x$. Stałą $P$ ogranicza tym samym szeregiem ze wzoru Machina, a pierwiastki całkowitym pierwiastkiem z zaokrągleniem na zewnątrz. Weryfikacja przedziału dla $\mathcal C(1/4)$ jest niezależna od oszacowań macierzowych.
