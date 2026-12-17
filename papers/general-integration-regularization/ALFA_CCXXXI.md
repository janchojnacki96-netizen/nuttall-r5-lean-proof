# Alfa CCXXXI · jawne warunki pięciu pochodnych i czterech minimów

17 grudnia 2026 · [C6](PLAN_ABC_PO_CXCVIII.md) · [CXIII](ALFA_CXIII.md) · [CXIV](ALFA_CXIV.md) · [CLXII](ALFA_CLXII.md) · [Test](check_alfa_c_228_232.js)

**Zakres.** W (50.1) oddzielamy przeliczenie osłon na próg od wyprowadzenia samych osłon dla danej sumy. W §§1–3 podajemy skończony test dla jednego rzędu, bez symboli asymptotycznych w hipotezach. W §4 wyprowadzamy $L_0,D,r_0$ z liczbowych stałych wejściowych. Początek ważności oszacowań wejściowych w XLVII i CXIII pozostaje do wyznaczenia z danych funkcji. Nie podajemy bezwarunkowego $r_0(F,K,A_0)$.

## 1. Dane do sprawdzenia

Oznaczmy $h=e(q)$ z CXIII, $\rho=Bh$, $B=\log(a_J/a_1)>0$, $u=\Re\zeta$, $w=\Im\zeta$, $\beta=\beta_s$. Przy ustalonym $p$ na $[0,V_*]$, $V_*=D/h\ge1$, używamy rzeczywistej funkcji
$$
 \mathcal F=A_1+\lambda e^{-\tau v}A_2+E,\qquad
 A_j=1+2R_j\cos\phi_j+(1-\beta^2)R_j^2,\quad
 R_j(v)=|z_j|e^{-uv},\quad \phi_j(v)=\arg z_j-wv ,
$$
gdzie $z_1=z$, $z_2=t_+^2z$. W tym tekście $R_j$ to moduły. Wymagamy, by $\mathcal F$ różniła się od właściwego $T_{p,m}$ w czasie $T_0 v/q$ przez czynnik dodatni, pięciokrotnie różniczkowalny i niezerowy także w 0. Zakładamy
$$
\begin{gathered}
 0<h,\rho\le10^{-5},\quad \rho\le w\le3\rho,\quad
 h\rho\le u\le3h\rho,\quad \rho/2\le\beta\le2\rho,\quad \tau\ge1/h,\\
 0.9\le R_j(v)\le1.1,\qquad
 \operatorname{dist}(\arg z_2-\arg z_1,2\pi\mathbb Z)\le 1/100,\\
 \max_{0\le i\le5}\|E^{(i)}\|_\infty\le\rho^6,\qquad
 10|\lambda|(1+\tau)^5 e^{-\tau}\le\rho^6 .
\end{gathered} \tag{231.1}
$$
Na całym odcinku $|A_j|\le5$ i $|A_j^{(i)}|\le4(4\rho)^i$ dla $1\le i\le5$ przez potęgowanie $-u-iw$ i $-2u$. Oznaczając odległość fazy od $\pi+2\pi\mathbb Z$ przez $\delta_j$, mamy
$$
 A_j''=2R_j((u^2-w^2)\cos\phi_j-2uw\sin\phi_j)+4(1-\beta^2)u^2 R_j^2 .
$$
Dla $\delta_j\le\pi/3$ wynika $A_j''\ge\rho^2/2$ przez $u/w\le3h$. Przy $\delta_j\ge\pi/5$ zachodzi $A_j>1/5$ z postaci $(1-R_j)^2+2R_j(1+\cos\phi_j)-\beta^2R_j^2$.

## 2. Kontrola od 0 do 1

Jeśli $\delta_1(0)>\pi/4$, obie odległości są większe niż $\pi/5$ na tym odcinku. Dla $\lambda\ge0$ znak jest ścisły. Dla $\lambda<0$ odrzucamy poziom przy $\mathcal F(0)<0$. Inaczej $|\lambda|\le30$. Wtedy
$$
 (\partial_v+\tau)\mathcal F
 \ge \tau/5-31\cdot16\rho-(1+\tau)\rho^6>0 .
$$
Zatem test w 0 wystarczy, a w przypadku zera pierwsza pochodna jest dodatnia.

Gdy $\delta_1(0)\le\pi/4$, obie odległości pozostają poniżej $\pi/3$. Stosujemy $\mathcal L=\partial_v^2(\partial_v+\tau)^2$ i oznaczamy
$$
 N=\tau^2 A_1''+2\tau A_1'''+A_1^{(4)}+\mathcal L E,
 \qquad V=\tau^2 A_2''-2\tau A_2'''+A_2^{(4)} .
$$
Wprost z §1, dla $Y=N,V$,
$$
 Y\ge \tfrac14\tau^2\rho^2,\qquad |Y'|\le512\tau^2\rho^3 .
$$
Istotnie po podzieleniu przez $\tau^2$ od drugiej pochodnej odejmujemy najwyżej $512\rho^3/\tau+1024\rho^4/\tau^2+4\rho^6$. Dla pochodnej mamy $256\rho^3+2048\rho^4/\tau+4096\rho^5/\tau^2+4\rho^6$. Zatem
$$
 (e^{\tau v}\mathcal L\mathcal F/V)'=
 e^{\tau v}(N/V)(\tau+N'/N-V'/V)>0
$$
przez $\tau>4096\rho$. Dokładna funkcja $\mathcal L\mathcal F$ ma najwyżej jedno zero, przy którym jej pochodna nie znika. Stąd pochodne $\mathcal F$ rzędów 0–5 nie mogą wszystkie znikać w 0. Zachodzi ten sam wniosek dla oryginalnego wyznacznika. Trzy kroki Rolle’a z CXIV §3 dają najwyżej cztery różne zera $\mathcal F'$ na $(0,1)$, czyli najwyżej dwa minima wewnętrzne. Nie potęgujemy błędu przez $e^\tau$ przed obliczeniem znaku.

## 3. Późniejsze minima bez granicznego wzoru (162.1)

Na $[1,V_*]$ funkcja $G=A_1+\lambda e^{-\tau v}A_2$ i jej pierwsze dwie pochodne różnią się od $A_1$ o co najwyżej $\rho^6$ przez regułę Leibniza. Dla $\mathcal F$ mamy $2\rho^6$. Poza składowymi $\delta_1\le\pi/4$ znak jest ścisły. W każdej składowej $\mathcal F''$ oraz $G''$ są dodatnie. Badamy końce 1 i $V_*$, pozostałe końce mają dodatni znak. Jeżeli minimum $G$ na domkniętej składowej przekracza $\rho^6$, składowa przechodzi automatycznie. Jeśli jest mniejsze od $-\rho^6$, odrzucamy poziom. Na innych składowych wewnętrzne minimum $\mathcal F$ wymagające sprawdzenia spełnia
$$
 |\mathcal F(v_*)|\le 2\rho^6,\qquad
 |A_1(v_*)|\le4\rho^6,\quad |A_1'(v_*)|\le2\rho^6 .
$$
Przy $R=R_1(v_*)$, $\phi=\phi_1(v_*)$ pierwsza osłona na $A_1$ daje $|1-R|\le3\rho$ i $1+\cos\phi\le4\rho^2$. W równaniu pochodnej
$$
 A_1'=2R\{w\sin\phi-u[\cos\phi+(1-\beta^2)R]\}
$$
nawias kwadratowy ma moduł $\le4\rho$. Stąd $|\sin\phi|\le12h\rho+2\rho^5$. Z $1+\cos\phi\le\sin^2\phi$ w tej składowej wynika
$$
 |(1-R)^2-\beta^2 R^2|
 \le 4\rho^6+2.2(12h\rho+2\rho^5)^2.
$$
Używając $||x|-|y||\le\sqrt{|x^2-y^2|}$ dostajemy dla jednego znaku
$$
 \left|\log R+\log(1\pm\beta)\right|\le 40\rho(h+\rho^2). \tag{231.2}
$$
Dla rozdzielenia żądamy ponadto **$80\rho(h+\rho^2)< h$**. To ważne przy dużym ustalonym $B$. Dwie różne składowe dzieli w fazie przynajmniej $3\pi/2$, więc w $\log R$ przynajmniej $3\pi u/(2w)\ge\pi h/2$. W każdym z dwóch przedziałów (231.2) mieści się najwyżej jedno rozważane minimum. Razem z §2 dostajemy najwyżej cztery końcowe porównania w minimach wewnętrznych rozmiaru $r$. Koszt wyszukania składowych, ustalenia znaków pochodnych i sprawdzenia modelu liczymy oddzielnie. Przy $p<r$ stosujemy [CLIII](ALFA_CLIII.md) do zejścia od znanego $SR_r(g_{m+1})$ i wykorzystujemy jedynie pochodne w zerze.

## 4. Przeliczenie danych oszacowań na próg

Oto wystarczający zestaw wejściowy. Przez $l=r-p$, $y=qh\theta$ oznaczamy parametry L. Niech dostępne będą dodatnie liczby $H,M,c,c_b,\alpha$, $M\ge1$, i próg $Q_{\rm out}$, od którego dla poziomów z (50.1) i $|m-X_J|\le A_0$ zachodzą następujące osłony.

- $q\ge r$, $m\ge 2r+4$, $h=e(q)\to0$ maleje przy ustalonym $k$. Poza zakresem ruchomego modelu (47.5) jest ścisły znak. W tym modelu $\log|z|\le \rho(H-c(l+y))$, $\beta_s\le3\rho$, $|t_+^2|\le2$, $Z_\theta\le h^{c_b l-M}$ oraz $Z_\theta\le h^6$ dla $y\ge Y$ z danym $Y$. Błąd ma moduł $\le q^{-\alpha}$. Zależność $y$ od czasu jest rosnąca w zakresie ruchomego modelu i przy $v=D/h$ daje $y\ge D/2$ dla wybranego niżej $D$ albo czas ten wypada już poza zakresem. Wystarczy tu bezpośrednio implikacja $v\ge D/h\Rightarrow y\ge D/2$ w zakresie modelu.
- Wybieramy
$$
 L_0=\left\lceil\max\{3,(H+12)/c,(M+6)/c_b\}\right\rceil,\qquad
 D=\left\lceil 2\max\{1,Y,(H+12)/c\}\right\rceil .
$$
Jeśli dysponujemy tylko przybliżeniami parametrów, przed wzięciem sufitów podstawiamy wymierne ograniczenia z góry na oba wyrażenia. Po tym wyborze w przedziale $l\le L_0$ zakładamy od $Q_{\rm in}(L_0,D)$ reprezentację CXIII ze wskazanym znakiem, $|\lambda|\le h^{-M_1}$, $\tau\ge1/h$, $\|E\|_{C^5}\le q^{-\alpha_1}$ dla danych $M_1,\alpha_1>0$. Zakładamy też osłony na $w,u,\beta,R_j$ i różnicę argumentów z (231.1). W szczególności dolna granica na $u$ wymaga kontroli poprawki z CLXII §3.

Oznaczamy $a=\min(\alpha,\alpha_1)$, a przez $k_-,k_+$ dodatnie krańce zakresu $k$. Z (36.1) mamy $q=a_1 h^{-1}\exp(1/(kh))$. Wybieramy całkowite $n\ge1$ rosnąco aż dla $h=1/n$ zajdą z ostrym zapasem
$$
\begin{gathered}
 h,\rho<10^{-5},\quad 80 Bh(1+B^2h)<1,\quad 20h^6<\rho^2,\quad
 n>\max( M_1+11,6k_+/a,1),\\
 a_1^{-a}n^6\exp(-an/k_+)< B^6,\qquad
 320 n^{M_1+11}\exp(-n)<B^6 .
\end{gathered}
$$
Przy danych obliczalnych wystarczą wymierne osłony w bezpieczną stronę i szukanie ścisłych nierówności po przekątnych. Nierówności pozostają prawdziwe dla wszystkich mniejszych $h$. Dwie ostatnie dają $q^{-a}<\rho^6$ i ostatni warunek (231.1), bo $(1+\tau)^5 e^{-\tau}$ maleje w wymaganym zakresie. Bierzemy dowolne całkowite
$$
 r_0>\max\{Q_{\rm out},Q_{\rm in}(L_0,D),a_1 n \exp(n/k_-)\} .\tag{231.3}
$$
Dla $r\ge r_0$ mamy $h<1/n$. Przy $l>L_0$ lub $v\ge D/h$ w modelu ruchomym dostajemy $|z|\le e^{-12\rho}$ i $Z_\theta\le h^6$. Stąd $1-|z|\ge 6\rho$ i $Q(z)\ge27\rho^2$. Składnik ze skokiem i błąd mają łącznie moduł $\le 10h^6+\rho^6$, więc pozostaje ścisły znak. W szczególności $V_*$ jest bezpiecznym końcem. §§1–3 stosują się do pozostałych rozmiarów i czasów.

**Granica wyniku.** (231.3) jest przelicznikiem dla oszacowań z liczbowym początkiem. Samo $O(q^{-\alpha})$ albo $o(h^2)$ nie dostarcza $Q_{\rm in},Q_{\rm out}$ ani pozostałych stałych. Bez sprawdzenia tych danych dla XLVII i CXIII nie wolno ogłaszać efektywnego początku całego CLXII. Dla jednego zadanego rzędu można niezależnie sprawdzić (231.1), dodatkową nierówność z §3 i znaki na odrzuconych częściach albo zastosować [CCXXIX](ALFA_CCXXIX.md).
