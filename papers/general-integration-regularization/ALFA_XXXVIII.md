# Alfa XXXVIII · nadwyżka ponad 2r, pary rzędów i porównanie theta

16 grudnia 2026 · [G07–G08](STATUS.md) · [Macierz odniesienia](ALFA_XXXVI.md) · [Skok](ALFA_XXXVII.md) · [Certyfikaty](verify_alfa_xxxviii.py)

**Twierdzenie XXXVIII.1 · projekt dowodu do niezależnego audytu.** Dla $f(t)=F(t^k)$ z [XXXVI §1](ALFA_XXXVI.md), przy ustalonym $k\ge1/2$ dla szeregów lub $k>1-2/\pi$ dla sum skończonych, z pierwszą niecałkowitą potęgą $\beta t^\mu$ w zerze, otrzymujemy

$$
\boxed{m_f(r)-2r\ \sim\ \frac{2}{k}\frac{r}{\log r\,\log\log r}.}
\tag{38.1}
$$

W szczególności deficyt z G07 jest w tej klasie ujemny od pewnego rzędu. Argument daje też regułę zaokrąglenia (38.7). Zależy od XX.2, XXIII, zakresu dodatniego (34.2) oraz XXXVI–XXXVII. Nie ma jeszcze niezależnej kontroli całego argumentu, efektywnego rzędu początkowego ani formalizacji Lean. [§6](#cert) zawiera odrębne wyniki skończone.

| Funkcja | Pierwsza potęga $\mu$ | Granica $(m_f(r)-2r)\log r\,\log\log r/r$ |
|---|---|---|
| $\exp(-\exp(t^{3/2}))$ | $3/2$ | $4/3$ |
| $\Phi(t^{3/4})$, pełna theta | $3/2$ | $8/3$ |
| $\Phi_{12}(t^{3/4})$, pierwsze dwa składniki | $3/4$ | $8/3$ |

We wszystkich trzech przykładach krytyczny rozmiar jest nieparzysty. Pomimo tej samej granicy w dwóch ostatnich wierszach różnica ich minimów rośnie do nieskończoności według (38.9).

## 1. Maksimum na dodatniej półosi

Piszemy $s=1-p/q>0$, $m=2q$ w zakresie (36.1). Jeśli nie zaznaczono inaczej, w definicji progu zawsze bierzemy $\theta=0$. Stosujemy oznaczenia $e=e(q)=\varepsilon|_{\theta=0}$ i $L_0=L|_{\theta=0}$, zatem $a_1e^{L_0}=qe$ i $e=1/(kL_0)$. Przez $D_\theta$ rozumiemy funkcję $D$ z XXXVI dla odpowiedniego przesunięcia.

Na $[w_0,\infty)$ funkcja $D_\theta$ ma jedyne maksimum w punkcie $u_*$ dla dużego $q$. Na ograniczonych częściach tego przedziału jest jednostajnie ujemna, bo graniczna funkcja po prawej od łuku rośnie do zera przez $\sqrt{1+4/u^2}-1>0$. Na dużej półosi, przy $y=1/u$, równanie stacjonarności ma postać

$$
uD_\theta'(u)=-2s+(2+O(\varepsilon))y+O(y^2)=0 .
$$

Prawa strona jest analityczna w $y,s,\varepsilon$ i ma dodatnią pochodną po $y$. Stąd $y_*=1/u_*=s(1+O(\varepsilon))$, z analitycznym ilorazem $y_*/s$ przed ograniczeniem $s=O(\varepsilon)$. Przez (36.3) otrzymujemy

$$
\begin{aligned}
d_\theta&=D_\theta(u_*)=2\varepsilon-2s(\log(1/s)+1)+O((\varepsilon+s)^2),\\
D_\theta''(u_*)&=-2s^3(1+O(\varepsilon)).
\end{aligned}
\tag{38.2}
$$

Po wyłączeniu $2s\log s$ reszta w pierwszej linii jest analityczna w $(s,\varepsilon)$, gdyż $\log(y_*/s)$ jest analityczny. Na $[u_*/2,2u_*]$ mamy $|D_\theta'''|\le C s^4$, a strata od maksimum jest co najmniej $c s^3(u-u_*)^2$, przez równanie dla $uD_\theta'$. Dalej w lewo i w prawo tracimy co najmniej $cs$, a dla $u\ge 2u_*$ mamy dodatkowo $uD_\theta'\le-cs$. Osłony są jednostajne przy $\theta\le\theta_c$.

W obszarze możliwego skoku z (37.1) mamy $\theta=O(e^2)$. Na dostatecznie dużej półosi, przy tych samych $q,p$,

$$
D_\theta(u)-u\rho\le D_0(u)+C e\theta-u\rho\le D_0(u)-u\theta/2.
\tag{38.3}
$$

Tutaj $D_0$ oznacza wartość przy $\theta=0$ dla bieżącego $s,e$. W (36.3) składnik $-2s\log u$ jest wspólny. Pozostałe składniki mają pochodną po $\theta$ rzędu $O(e)$ przez obwód, $\partial_\theta L=L/((1+L)(1-\theta))$ i $\partial_\theta\varepsilon=O(e)$. Na zwartej części przy $w_0$ wystarczy ścisła ujemność. Nie przedłużamy $D_0$ przez jego łuk.

## 2. Równanie progu

W poniższych wzorach $u_*,d_0,D_0'',A,\mathcal D,T_0,N_0$ liczymy przy $\theta=0$ z **dokładnego** modelu XXXVI. W szczególności $\mathcal D$ to funkcja z XX §3 z amplitudą $f_0$ z (36.8). Definiujemy dodatnie liczby

$$
\begin{aligned}
\kappa(u)&=\frac{b}{2((u-a)^2+b^2)\mathcal D(u)^2},\\
Z(p,q)&=\kappa(u_*)\sqrt{\frac{q}{2\pi e}}\,
\frac{|\beta\sin(\pi\mu)|\Gamma(1+\mu) T_0^\mu}
 {\pi N_0(q u_*)^{1+\mu}}
\sqrt{\frac{2\pi}{q|D_0''(u_*)|}}\exp(qd_0),\\
\mathcal H(p,q)&=\log Z(p,q).
\end{aligned} \tag{38.4}
$$

W tym modelu skalarnym wolno dopuścić rzeczywiste $p,q$. Niech $X_f(p)=2q$ będzie rozwiązaniem $\mathcal H(p,q)=0$ w zakresie $s\sim e/\log(1/e)$. Nazwa $X_f$ dotyczy tylko niniejszego modelu.

Przez (38.2) i (36.9) czynnik przed $\exp(qd_0)$ jest asymptotycznie równy

$$
\frac{|\beta\sin(\pi\mu)|\Gamma(1+\mu)}{\pi\sqrt2}\,
\frac{T_0^\mu s^{\mu+3/2}}{N_0\sqrt e\,q^{1+\mu}}.
$$

Jego logarytm wynosi $-(1+\mu+\nu)\log q+O(\log\log q)$. Pochodne tego logarytmu po $q,p$ są $O(1/(qs))$, bo po wyjęciu potęg $s,e,L_0,q$ zostaje analityczna jednostka z dodatnią granicą. Dla $\mathcal D(u_*)$ wynika to z całki po stałym obwodzie i $1/u_*=y_*$. Mamy $q e'=-e/(1+L_0)$. Z (38.2)

$$
\begin{aligned}
\partial_q\mathcal H&=-2\log(1/s)+O(e+s+1/(qs)),\\
\partial_p\mathcal H&= 2\log(1/s)+O(e+s+1/(qs)),\\
(\partial_q+\partial_p)\mathcal H&=2e-2s+O((e+s)^2+1/(qs)).
\end{aligned}
\tag{38.5}
$$

W ostatnim wierszu pochodna $s$ wzdłuż $(1,1)$ wynosi $-s/q$. W szczególności dla stałych $c<1<C$ dodatnich wartości $\mathcal H$ przy $s=c e/\log(1/e)$ i $s=C e/\log(1/e)$ mają znaki odpowiednio dodatni i ujemny. Takie punkty istnieją dla każdego dużego $p$ przez monotoniczność $s$ i $e/\log(1/e)$ w przeciwnych kierunkach. Dostajemy istnienie i jednoznaczność rozwiązania oraz

$$
X_f'(p)=2+\frac{2e}{\log(1/e)}(1+o(1)),\quad
X_f(p)-2p\sim\frac{2p}{k\log p\,\log\log p}.
$$

Dokładniej, jeśli $H_0=\log(1/e)$ w rozwiązaniu, to
$e/s=H_0+\log H_0+1+O(\log H_0/H_0)$. Istotnie $\mathcal H=0$ daje $e/s=H_0+\log(e/s)+1+O(eH_0)$, skąd wynik przez dwukrotne podstawienie. Nie wolno zastąpić w (38.4) $d_0$ przez jego rozwinięcie pierwszego rzędu i zachować dokładności jednego całkowania.

## 3. Znak i rozmiar poprawki

Niech $\sigma=\operatorname{sgn}(\beta\sin(\pi\mu))$. Pokażemy dla każdego ustalonego $C_3$ w zakresie (36.1) z $Z\le(\log q)^{C_3}$, że przy $\theta\le\theta_c<1$

$$
\frac{\det M}{\det M^\circ}
 =1+(-1)^p\sigma\, Z_\theta+O(q^{-1/12}),\qquad
0\le Z_\theta\le(1+O(q^{-1/12})) Z,\qquad
Z_0=(1+O(q^{-1/12}))Z .
\tag{38.6}
$$

**Lokalizacja.** Po podstawieniu (37.1) do wyznacznika i wyłączeniu $M^\circ$ dostajemy skończony szereg z wyrazami
$\int\det[K_q(w_i,w_j)]\,\prod d(\mu_b+\mu_e)(w_i)/n!$ dla $0\le n\le p$ przez wieloliniowość, jak w [XX §4](ALFA_XX.md). Gdy skok znika, (38.6) z $Z_\theta=0$ wynika od razu z osłony jądra i wariacji. W pozostałych przypadkach bierzemy jedno okno $|u-u_*|\le q^{-2/5}$ ze środkiem dla $\theta=0$. Z (37.6), (38.2) i (38.3) wariacja poza oknem jest mniejsza od dowolnej odwrotnej potęgi $q$. Strata w wykładniku to przynajmniej $c q^{1/5}s^3$ w części bliskiej, dalej $cqs$ i zanik potęgowy na ogonie. Na zwartym początku działa strata stała na jednostkę $q$. Wszystkie czynniki z (38.4) poza wykładnikiem i ich odwrotności kosztują najwyżej ustaloną potęgę $q$.

Na oknie przy $\theta=0$ całka z modułu miary razy $\kappa(u)$ wynosi $(1+O(q^{-1/10})) Z$. Rzeczywiście w (37.5) błąd względny na części $0\le z-\rho\le q^{-1/2}$ wynosi $O((T_0 q^{-1/2})^k)$ przez zbieżny szereg, dalej po wyłączeniu $e^{-qu\rho}$ występuje $e^{-u\sqrt q}$. Przy $\theta=0$ górny punkt $B e^2$ przekracza $q^{-1/2}$. Całka z potęgi daje czynnik gamma z (38.4). Błąd sześcienny w wykładniku na oknie to $O(q^{-1/5})$, obcięcie Gaussa jest wykładniczo małe, zmiana pozostałych czynników na oknie jest względnie $O_{\log}(q^{-2/5})$. Dostajemy dokładnie pierwiastek z krzywizny w (38.4).

Dla $\theta>0$ powtarzamy górne oszacowanie, przedłużając całkę w $z-\rho$ do nieskończoności po oszacowaniu skoku. Stosujemy (38.3). Dla $\theta\le q^{-1/2}$ zmiana $(T_0-t)^\mu/N_0$ i $\kappa_\theta(u)$ względem wartości dla $\theta=0$ jest względnie $O_{\log}(q^{-1/2})$ przez regularność parametrów. Przy $\theta>q^{-1/2}$ nowy zanik w (38.3) pochłania wszystkie potęgi $q$. Można więc wziąć $Z_\theta$ jako całkę z $\kappa_\theta(u)\,d|\mu_b|(u)$ po oknie, ograniczając skok do (37.5). Reszta skoku jest zaniedbywalna w wariacji przez ostatnią osłonę XXXVII §5 i ten sam rachunek z (38.3). Wariacja na oknie jest wielomianowa w $\log q$ przez $\kappa_\theta(u)\asymp s^2$. W pierwszym wyrazie szeregu (36.9) pozwala na zamianę $K_q(u,u)$ na $-\kappa_\theta(u)$ z błędem $O_{\log}(q^{-1/5})$ po scałkowaniu. Znak (37.1) daje dokładnie $(-1)^p\sigma$.

**Pozostałe wyrazy.** Dla $j\ge1$ punktów z okna odejmujemy pierwszy z ich wierszy od $j-1$ innych. Przy $l$ dodatkowych punktach poza nim osłona Hadamarda daje po podzieleniu przez silnie i scałkowaniu granicę

$$
\frac{(j+l)^{(j+l)/2}}{j!\,l!}
\,A_q^j B_q^l (2q^{-2/5})^{\max(j-1,0)},
$$

gdzie $A_q$ jest wielomianowe w $\log q$, a $B_q$ mniejsze od każdej odwrotnej potęgi $q$. Wykorzystujemy też osłonę pochodnej po pierwszej zmiennej z XXXVI §5. Dla $j=0$ wystarcza ta sama osłona bez odejmowania. Ponieważ $1/(j!l!)\le 2^{j+l}/(j+l)!$, suma dla $j+l\ge2$ wynosi $O_{\log}(q^{-2/5})$. Przy co najmniej jednym punkcie zewnętrznym można wyłączyć $B_q$ i sumować resztę geometrycznie. To kończy dowód (38.6).

## 4. Przejście do wszystkich rozmiarów i całkowitego minimum

**Znak odniesienia.** Najpierw dla (36.1) wykluczamy ciąg zer $T_{p,m}$ z $\theta\ge1/2$. Przy granicy $\theta_\infty<1$ wybieramy $\theta_c$ powyżej granicy. Wtedy $\mu_b=0$ i iloraz wyznaczników jest $1+o(1)$ bez żadnego warunku na $Z$ przez (37.1) oraz XX.2. Przy $\theta\to1$ używamy drugiego przypadku z [XXXIV §2](ALFA_XXXIV.md). Wyjaśniamy, dlaczego można tu pominąć (34.3). Po wyłączeniu dalekiego ogona z XXXIV §1 mamy $\varepsilon\le E$, $L=\log q+O(\log\log q)$, $s/\varepsilon\to0$, $\varepsilon L\to\infty$ i $qs\to\infty$. W geometrii $a\asymp\varepsilon$ i $aL\to\infty$. Wybór $x_0=-M_0$ jest dopuszczalny przez $\theta\to1$. W osłonie (34.4) zachowujemy $-2s\log v$, a po przesunięciu z końca §2 majoranta $q^{C'}e^{-c q\varepsilon}v^{-2qs}$ jest całkowalna z tym samym zapasem. Są to wszystkie użycia (34.3) w tym przypadku. Osłony sum daje [XXXV §1](ALFA_XXXV.md). Otrzymujemy zatem niezerowość również na takim ciągu.

Z ciągłości i dodatniości w dalekim ogonie wynika $T_{p,m}>0$ dla $\theta\ge1/2$. Teraz bierzemy $\theta_c=1/2$ w XXXVI–XXXVII. W $\theta=1/2$ podpisany wyznacznik odniesienia ma znak dodatni z ilorazu $1+o(1)$. Jest rzeczywisty przez sprzężenie i zmianę orientacji, ciągły dzięki (36.6) i niezerowy przez XXXVI §5. Jest więc dodatni po uwzględnieniu znaku na całym $[0,1/2]$. Znak (38.6) jest wprost znakiem $T_{p,m}$.

**Próg.** Oznaczmy przez $p_*(r)$ największy rozmiar $p\le r$ z $(-1)^p\sigma=-1$. Jest to $r$ lub $r-1$. Niech $\delta_r=r^{-1/20}$. Dla wszystkich dostatecznie dużych $r$ zachodzi

$$
\boxed{X_f(p_*(r))-\delta_r<m_f(r)\le
\left\lceil X_f(p_*(r))+\delta_r\right\rceil.}
\tag{38.7}
$$

W szczególności gdy $X_f(p_*)$ jest dalej niż $\delta_r$ od każdej liczby całkowitej, dostajemy dokładnie $\lceil X_f(p_*)\rceil$. Przy progu leżącym wewnątrz tego pasa zostają najwyżej dwie możliwości.

Dla dolnej granicy bierzemy $m=\lfloor X_f(p_*)-\delta_r\rfloor$ i $p=p_*$. Przez (38.5) mamy $\mathcal H\ge c\delta_r\log\log r$, a także $\mathcal H=O(\log\log r)$. W (38.6) przy $\theta=0$ poprawka ma znak ujemny i jej moduł przekracza 1 z zapasem większym od błędu. Stąd $T_{p,m}(0)<0$. Zlanie węzłów i dziedziczenie $SR_r$ z [XXI §1](ALFA_XXI.md) dają dolną granicę.

Dla górnej bierzemy $m=\lceil X_f(p_*)+\delta_r\rceil$. Przy $p=p_*$ mamy $\mathcal H\le-c\delta_r\log\log r$. Dla mniejszych $p$ w (36.1) wartość $\mathcal H$ tylko maleje przez (38.5). Ewentualny $p=p_*+1$ ma $\mathcal H=O(\log\log r)$ i znak poprawki dodatni. Zatem wszystkie te rozmiary dają $T_{p,m}>0$ dla każdego $t\ge0$. Warunek dolny na $s$ w (36.1) spełnia już rozmiar $r$ przez §2 dla małego $c_->0$. Pozostałe małe rozmiary pokrywa (34.2) z $c_+$ dostatecznie dużym. Dwa zastosowania kryterium wrońskianowego z XXI §1 dają $SR_r$. Dowodzi to (38.7), a przez §2 także (38.1).

**Pary kolejnych rzędów.** Dla dużego $p$ o $(-1)^p\sigma=-1$ otrzymujemy

$$
m_f(p+1)=m_f(p),\qquad m_f(p+2)-m_f(p)\in\{4,5\}.
\tag{38.8}
$$

Wybieramy $m=m_f(p)$, który przez (38.7) leży w $X_f(p)+[-1,2]$. Na tym poziomie rozmiary $p+1$ i $p-1$ mają dodatni znak poprawki i wielomianową w $\log q$ osłonę $Z$. Dla $j\le p-2$ objętych (36.1) mamy $\mathcal H(j,q)\le-c\log\log q$ przez (38.5), bo $X_f(p)-X_f(p-2)=4+o(1)$. Inne rozmiary są pokryte przez (34.2). Wszystkie $T_{j,m}$ dla $j\le p+1$ poza $p$ są więc ściśle dodatnie. Dla $p$ mamy $T_{p,m}\ge0$ przez zlanie węzłów z $SR_p$. Wewnętrzne zero wymuszałoby $T_{p,m}'=0$ i przeczyłoby tożsamości Tody

$$
T_{p+1,m}T_{p-1,m}=(T_{p,m}')^2-T_{p,m}T_{p,m}''.
$$

Wobec tego na otwartej półosi wszystkie te wyznaczniki są dodatnie. Z XXI §1 mamy tam $SR_{p+1}$, a przez ciągłość słaby znak także przy zerze. To rozstrzyga również przypadek bliskości progu do liczby całkowitej. Druga część (38.8) wynika z (38.5) i (38.7), bo $X_f(p+2)-X_f(p)-4$ jest dodatnie rzędu $1/(\log p\,\log\log p)$, większe niż suma obu błędów $\delta$. W szczególności liczba skoków o 5 do rzędu $R$ wynosi asymptotycznie $(2/k)R/(\log R\,\log\log R)$ przez teleskopowanie po parach i (38.1).

## 5. Para theta a pełna suma

Niech $\Phi_{12}$ zawiera składniki $j=1,2$ z [XXXV](ALFA_XXXV.md). Dla ustalonego $k>1/2$ z $2k\notin\mathbb Z$ piszemy $f_{12}(t)=\Phi_{12}(t^k)$ oraz $f_\infty(t)=\Phi(t^k)$. Wtedy

$$
\boxed{m_{f_{12}}(r)-m_{f_\infty}(r)
\ \sim\ k\,\frac{\log r}{\log\log r}.}
\tag{38.9}
$$

Istotnie pochodna składnika w zerze to $x(-8x^2+30x-15)e^{-x}$ przy $x=\pi j^2$. Dla $j\ge3$ jest ujemna. Z parzystości pełnej sumy $\Phi_{12}'(0)>0$, natomiast $\Phi''(0)<0$ przez XXXV §2. Stąd dla pary $\mu_{12}=k$, dla pełnej $\mu_\infty=2k$. Dla obu $k,a_1,b_0,\nu,c_1$ są takie same. Również $d_0,u_*,\kappa$ w (38.4) są **identyczne przy wspólnych $p,q$**. Dlatego

$$
\mathcal H_{12}(p,q)-\mathcal H_\infty(p,q)
=k\log(q u_*/T_0)+O_k(1)=k\log q+O_k(\log\log q).
$$

Między progami dla tego samego $p$ pochodna po $m=2q$ wynosi $-(1+o(1))\log\log q$ przez (38.5). Twierdzenie o wartości średniej daje (38.9), bo zmiana rozmiaru z $r$ na $r-1$ i oba zaokrąglenia wnoszą tylko $O(1)$. Różnicy tej nie można uzyskać przez odejmowanie dwóch oszacowań (38.1). W szczególności żadne stałe ograniczenie różnicy, w tym 2, nie zachodzi dla tej klasy wykładników według argumentu.

Przy $k=3/2,5/2,\ldots$ dla pełnej sumy znika przesłanka (35.2). Para nadal ma $\mu_{12}=k$ i spełnia (38.1). W połączeniu z [XXI (21.2)](ALFA_XXI.md) daje to inny wyraz główny różnicy, $(2+\pi(k-1))r/(k\log r)$. Dla całkowitych $k\ge2$ obowiązuje osobne porównanie [XXV (25.4)](ALFA_XXV.md). Żadna z tych asymptotyk nie rozstrzyga silnej hipotezy dla $k=1$.

Dla jednej wagi $F(v)=e^{-e^v}$ współczynnik liniowy wynosi $-1/\exp(1)$. Razem z powyższymi znakami i $\sin(3\pi/2)=-1$, $\sin(3\pi/4)>0$ otrzymujemy całą tabelę na początku i wskazaną tam parzystość.

<a name="cert"></a>
## 6. Pięć niezależnych od asymptotyki dolnych granic

Dla $f(t)=\exp(-\exp(t^{3/2}))$ [weryfikator](verify_alfa_xxxviii.py) daje następujące **ścisłe wykluczenia** w zerze. Nie korzystamy tu z §§1–5, z XX.2 ani z jakiejkolwiek hipotezy o zerach dzeta.

| $r$ | Odrzucony poziom $m$ | Ujemne wpisy na przekątnej po kongruencji | Wniosek | Nadwyżka minimum ponad $2r$ co najmniej |
|---:|---:|---:|---:|---:|
| 51 | 102 | 26 | $m_f(51)\ge103$ | 1 |
| 101 | 205 | 51 | $m_f(101)\ge206$ | 4 |
| 109 | 222 | 55 | $m_f(109)\ge223$ | 5 |
| 131 | 267 | 66 | $m_f(131)\ge268$ | 6 |
| 151 | 308 | 76 | $m_f(151)\ge309$ | 7 |

W rzędzie 101 wzmacnia to (34.6) o siedem całkowań. Żaden wiersz nie orzeka, że kolejny poziom już wystarcza. Przykłady nie dotyczą pełnej theta.

**Odtworzenie.** Uruchomić w katalogu notatki w Pythonie 3 z mpmath, bez optymalizacji, z dostępnym modułem [verify_alfa_xxxiv_r101.py](verify_alfa_xxxiv_r101.py).

~~~bash
python3 verify_alfa_xxxviii.py
~~~

**Macierz.** Stosujemy opisaną w [XXXIV §4](ALFA_XXXIV.md) normalizację przez $(96/4)^l$ z $l=m-i-j$ oraz usunięcie $(-1)^{i+j}$, teraz dla $0\le i,j<r$. Dodatnie czynniki wierszy i kolumn oraz dwie równe listy znaków zachowują znak wyznacznika. W każdym teście $l\ge2$. Przedziały obejmują wartości

$$
A_{ij}=\frac{96^l}{(l-1)!}\int_0^\infty
 (z/2)^{2l-1}\exp(-\exp(z^3))\,dz .
$$

W module całkowania ustawiamy $S=10^{480}$, $N=480$ oraz największy indeks 308. Osłona na dyskach z XXXIV §4 pozostaje ważna, a na ogonie dla $z\ge15/8$ pochodna logarytmu funkcji podcałkowej jest co najwyżej $615/(15/8)-3(15/8)^2\,660<-1$. Wystarcza ten sam błąd $10^{-280}$ na ogonie, przed mnożnikiem.

**Znak przez kongruencję.** Rekurencja dla wielomianów monicznych z momentami w środkach przedziałów proponuje macierz dolnotrójkątną $B$ o współczynnikach całkowitych. Nie zakładamy poprawności tej propozycji ani ortogonalności. Sprawdzamy niezerową przekątną $B$ i liczymy przedziały dla wszystkich wpisów $C=(B/S)A(B/S)^{\mathsf T}$ przez dwa mnożenia z całkowitymi licznikami nad wspólnym mianownikiem $S^3$. Dla każdego wiersza w każdym teście otrzymano

$$
\inf |C_{ii}|-\sum_{j\ne i}\sup |C_{ij}|\ \ge\ 999/1000 .
$$

Przedziały diagonalne omijają zero. Przy mnożeniu wszystkich elementów pozadiagonalnych przez $\tau\in[0,1]$ macierz pozostaje odwracalna przez ścisłą dominację przekątniową. Zatem znak $\det C$ jest iloczynem znaków na przekątnej. Ponieważ $\det(B/S)^2>0$, jest to też znak $\det A$. Po przemnożeniu przez $(-1)^{r(r-1)/2}$ otrzymujemy we wszystkich pięciu przypadkach $T_{r,m}(0)<0$. Z XXI §1 wynika tabela.

**Inne kontrole.** [Skrypt rachunkowy](check_alfa_xxxvi_xxxviii.py) sprawdza m.in. oba brzegi ujemnej osi dla jawnego modelu momentów, nierówności użyte przy zmianach konturu, skalę Gaussa i wybór parzystości. Nie certyfikuje jednostajnych oszacowań analitycznych. Szczególnej uwagi w niezależnym audycie wymagają przejście od (36.7) do (36.8), deformacje po zmianie kolejności całkowania w XXXVII i jednoczesna kontrola po $p,t$ w (38.6).

## 7. Dalsza granica metody

Dla szeregów z $0<k<1/2$ i sum skończonych z $0<k\le1-2/\pi$ przy (35.2) pozostaje wcześniejsze $2r+O_f(r/\log r)$. W (37.2) na wysokości rzędu $\varepsilon^2$ przy $k<1/2$ argument szeregu może opuścić obszar zbieżności. Przy $k\le1-2/\pi$ w XXXVI §4 może zawieść dolna granica na $e^\sigma\cos\psi$ przy górnym końcu. Dla pełnej theta z $k=1/2$ sama (35.2) jest fałszywa. Osobną otwartą kwestią jest skala $r-m_f(r)$ dla jednej wagi przy całkowitym $k\ge2$, gdzie zlewają się końce łuku z XXX.
