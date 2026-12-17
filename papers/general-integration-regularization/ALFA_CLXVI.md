# Alfa CLXVI · sprzężone siodła po drugiej stronie przejścia

17 grudnia 2026 · B · [Skalowanie](ALFA_CLXIV.md) · [Znak](ALFA_CLXVII.md)

Używamy danych CLXIV, teraz $\mu=\lambda-z$ w zwartym podprzedziale $(1/2,\infty)$, $z>0$ oddzielone od zera. Współczynniki $q,p,b,N$ są stałe przy zmianie $z$ w danym rzędzie. Wspólny wykładnik po podzieleniu przez $N$ to
$$
 S(v,X)=F(v,X)-\exp(g(X)),\qquad
 g(X)=u_i-\log N+L b^{2k}(z+(1-\theta)X)^k .
$$
Tu $g$ zawiera również logarytm $A_i/N$. Niech $D=T b^{2k}$, więc $D/W\to\infty$. Na otoczeniu $\mu$ w zmiennej $X$ mamy zbieżność z pochodnymi
$$
 g(X)/D\longrightarrow (z+X)^k-\lambda^k .
$$
Korzystamy z dodatniej gałęzi w otoczeniu $\lambda$. Wszystkie granice poniżej są jednostajne na wskazanym przedziale.

## 1. Dwa równania dokładne

Równania stacjonarności w górnej karcie zapisujemy jako
$$
 F_v(v,X)=0,\qquad
 (g(X)+\log g'(X)-\log v)/D=0 .\tag{166.1}
$$
Gałęzie logarytmów są rzeczywiste na dodatniej osi, zaś $g'$ jest pochodną po $X$. W granicy układ ma rozwiązanie
$$
 X=\mu,\qquad v=v_+(\mu)=\frac{1+i\sqrt{2\mu-1}}{\mu}.
$$
Pierwsze równanie to $-2/v+2/v^2+\mu=0$, a drugie ma pochodną po $X$ równą $k\lambda^{k-1}>0$. Pochodna pierwszego po $v$ jest niezerowa. Dlatego w małym otoczeniu istnieje jedno rozwiązanie $(v_*,X_*)=(v_+,\mu)+o(1)$ z wybranymi gałęziami, także z jedną pochodną po $z$. Wystarczy zastosować kontrakcję z odwrotnością granicznego jakobianu na małej kuli, korzystając z (164.1) i zbieżności drugiego równania. Rozwiązanie dolne jest sprzężone. Ponieważ $\Im g(X_*)=\arg v_*-\arg g'(X_*)$, mamy
$$
 D\Im X_*\longrightarrow \frac{\arg v_+}{k\lambda^{k-1}},
 \qquad e^{g(X_*)}=v_*/g'(X_*)=O(1/D).
$$
Pierwsza równość wynika z całkowania po pionie od $\Re X_*$ i zbieżności $g'/D$. Zatem dla $S_*=S(v_*,X_*)$
$$
 \Re S_*=2(\Psi(\mu)-h)+o(1),\qquad
 \frac{d S_*}{dz}=-v_+(\mu)+o(1).\tag{166.2}
$$
W pierwszej równości bierzemy część rzeczywistą (164.1), $|v_+|^2=2/\mu$, $\Re(1/v_+)=1/2$. W drugiej stacjonarność zostawia $\partial_z F-v_*\,\partial_z g/g'$. Iloraz dąży do 1 z definicji $g$, a $\partial_z F=o(1)$ przez $\partial_z\theta=b^2$ i analityczność (36.3) po odjęciu logarytmu z niezmiennym $s$.

## 2. Prostokąt deformacji

Zaczynamy od jednego pionu $\Re v=\Re v_*$. Dla rzeczywistego $X$ wyraz $vX$ ma na nim stałą część rzeczywistą. W granicy część zależna od $t=\Im v$ przy $d=1/\mu$ wynosi z dokładnością do stałej
$$
 -\log(d^2+t^2)-2d/(d^2+t^2).
$$
Jej jedyne maksima są w $t=\pm\sqrt{2d-d^2}$ i mają ściśle ujemną drugą pochodną. Poza ustalonymi małymi otoczeniami obu punktów otrzymujemy stały ubytek, także na nieograniczonym końcu przez (36.3) z pozostawieniem całkowalnej potęgi. Istotnie przy $A_iY\le rT^4$ mamy $X\le\mu+o(1)$ przez (164.2), a przy większym iloczynie stosujemy CLVI §3. Dla $X<\mu-\rho$ z małym stałym $\rho>0$ wystarcza już ubytek od liniowego składnika $\Re v_* X$ względem jego wartości w $\mu$. Dla $X>\mu+\rho$ iloczyn jest duży. Wszystkie te oszacowania są względem $\Re S_*$. W obszarze dużego iloczynu poza oknem wolno użyć osłon na rzeczywistej osi. W samym oknie deformujemy cały przedział, bez cięcia według iloczynu.

Tylko w małym górnym otoczeniu $t$ przenosimy $[\mu-\rho,\mu+\rho]$ na poziomą prostą $\Im X=\Im X_*$. Punkt rozgałęzienia jest poza prostokątem. Dla całego prostokąta po zmniejszeniu $\rho$ mamy $|\Im g|\le\pi/2-c$ z pierwszego wzoru po (166.1), bo $\arg v_+$ ma stały zapas do $\pi/2$. Na lewym łączniku dodatkowy koszt $O(1/D)$ w fazie pochłania stały ubytek, na prawym $\Re g\ge c_\rho D$ i $\Re e^g\ge c'\exp(c_\rho D)$. Przesunięcie robimy w całce wewnętrznej przy ustalonym $w$. W dolnym otoczeniu stosujemy sprzężenie. To rozdzielenie pozwala uniknąć zmiany drogi przy nieograniczonym $|t|$.

## 3. Całka na przesuniętym prostokącie

W rzeczywistych współrzędnych $t=\Im v$, $x'=\Re X$ mieszana pochodna drugiego rzędu $S$ jest równa $i$. Zatem **część rzeczywista rozdziela się na sumę dwóch funkcji jednej zmiennej**. W pierwszej zmiennej mamy ujemną krzywiznę oddzieloną od zera w małym otoczeniu przez §2. W drugiej
$$
 \Re\big(e^g((g')^2+g'')\big)\ge c D^2 e^{\Re g}
$$
przez zapas kąta, $g'/D$ bliskie dodatniej półosi i $g''=O(D)$. W odległości do $1/D$ od środka jest to co najmniej $c'D$, bo $e^{\Re g(X_*)}\asymp1/D$. Dalej korzystamy z wklęsłości i spadku już osiągniętego. Zatem poza oknem o obu promieniach $N^{-2/5}$ tracimy co najmniej $c N^{1/5}$ w wykładniku. Na oknie pochodne trzeciego rzędu są ograniczone potęgą $T$. Błąd Taylora po pomnożeniu przez $N$ wynosi $O_{\log}(N^{-1/5})$.

Ujemny hesjan w zmiennych $(t,x')$ ma postać
$$
 H_*=\begin{pmatrix}F_{vv}&-i\\-i&e^g((g')^2+g'')\end{pmatrix}_{(v_*,X_*)}.
$$
Części rzeczywiste przekątnych są odpowiednio $\gtrsim1,\gtrsim D$, moduły $O(1),O(D)$. Dlatego $|\det H_*|\asymp D$. Całkowanie Gaussa kolejno po obu zmiennych daje $2\pi/(N\sqrt{\det H_*})$. Gałąź pierwiastka to iloczyn głównych pierwiastków pierwszej przekątnej i jej dopełnienia Schura, którego część rzeczywista też jest dodatnia. Z $dx\,dw/(2\pi i)=b\,dx'\,dt/(2\pi)$ wynika, że górna masa jest równa $(1+o(1))m_+$, gdzie
$$
 m_+=(-1)^p\sqrt{\frac{q}{2\pi\varepsilon}}\,
 \frac{b\,\exp(N S_*)}{N\sqrt{\det H_*}} .\tag{166.3}
$$
Wariacja na oknie jest $O(|m_+|)$, bo całka z modułu ma ten sam rząd przez osłony przekątnych. Otrzymaliśmy masę sprzężoną na dole. Wnioski o znaku w [CLXVII](ALFA_CLXVII.md) wykorzystują tylko czasy, w których obie wariacje są wielomianowe w $T$.
