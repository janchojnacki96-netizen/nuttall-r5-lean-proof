# Dodatniość wyznaczników Nuttalla w klinie $r\le 2n$

22 grudnia 2026 · PR #248 · Projekt dowodu do niezależnego audytu

**Teza.** Dla całkowitych $n\ge1$ i $1\le r\le 2n$ mamy

$$
D(n,r)=\det[\beta_{n+j-i}]_{0\le i,j<r}>0.
$$

Poniższy argument dotyczy pełnego jądra theta. Pozwala nawet na $r\le 2n+2$. Ten niewielki zapas obejmuje wyznaczniki $D$ w pierwszej kolumnie pomocniczej w (10) poprzedniej noty. Pozostałe minory $X$ z (10) są innymi funkcjami i pozostają poza tezą.

**Jak czytać dowód.** Dwie sprzężone zmienne w funkcji Schura dają rzeczywisty czynnik sinusowy. Jeśli zmieni on znak, odpowiadające mu dwa wykładniki muszą móc się bardzo różnić. W §4 ograniczamy prawdopodobieństwo tego zdarzenia w rozkładzie o dodatnich wagach. W §5 szacujemy łączną utratę masy dodatniej. Te dwa oszacowania wystarczają do bardzo dużego, jawnego progu. Powyżej niego najniższe zera trzeba wydzielić. W §6 wykorzystujemy do tego regułę Pieriego, z zachowaniem **względnego** oszacowania względem dodatniego składnika głównego.

Dowód nie korzysta z RH, z Deficytu I, z asymptotycznego progu DI*, ze znaku poprzedniej kolumny ani z monotoniczności długości CLPEC. Wejścia liczbowe dotyczą wyłącznie znanej skończonej weryfikacji zer oraz jawnego oszacowania ich liczby. Nie ma tu formalizacji w Lean.

## 1. Przejście do funkcji Schura i wybór skali

Przyjmujemy normalizację z [dodatku o sektorze](../linear-bounds/PL/main.tex). Zera $\rho=\beta+i\gamma$ o $\gamma>0$ liczymy z krotnościami. Piszemy

$$
T_\rho=|\rho-1/2|,\quad x_\rho=-(\rho-1/2)^{-2},\quad
|x_\rho|=T_\rho^{-2},\quad \theta_\rho=\arg x_\rho.
$$

Parzystość funkcji $\xi$ względem $1/2$, jej wzór całkowy i iloczyn Hadamarda dają

$$
\frac{\xi(1/2+\sqrt z)}{\xi(1/2)}
=\sum_{j\ge0}\frac{4^j\beta_j}{\beta_0}z^j
=\prod_{\gamma>0}(1+x_\rho z),\qquad \beta_0=\xi(1/2)/8>0.
$$

Dokładniej, $\xi(1/2+v)=8\int_0^\infty \Phi(u)\cosh(2uv)\,du$. Wynika to z podstawienia $X_j=\pi j^2e^{4u}$ w całce po całej prostej z wagą $e^{2uv}$, początkowo dla $\Re v>1/2$, i z parzystości $\Phi$ przez wzór Jacobiego. Całkę przed ograniczeniem do półosi mnożymy przez $4$. Obie strony przedłużają się do funkcji całych. W drugiej funkcja zmiennej $z$ ma rząd co najwyżej $1/2$, więc stałą w iloczynie ustala wartość w zerze. Z dualnej tożsamości Jacobiego–Trudiego

$$
4^{nr}\beta_0^{-r}D(n,r)=s_{(r^n)}(x).
\tag{1}
$$

Wszystkie stosowane funkcje Schura mają skończony stopień, a $\sum|x_\rho|<\infty$. Możemy przechodzić do granicy po skończonych alfabetach domkniętych na sprzężenie. Przez alfabet rozumiemy listę zmiennych z powtórzeniami. Symbole $e_j$ oznaczają elementarne funkcje symetryczne.

### Dane o zerach

Niech $N_*(t)$ oznacza liczbę $T_\rho\le t$ i $N(t)$ liczbę $\gamma\le t$. Używamy dwóch wyników.

* [Platt i Trudgian](https://arxiv.org/abs/2004.09765) dają $\beta=1/2$ dla $0<\gamma\le 3\cdot10^{12}$. Dla każdej nierzeczywistej zmiennej mamy więc $T>3\cdot10^{12}$ i $|\theta|=2\arcsin(|\beta-1/2|/T)\le1.0001/T$.
* [Hasanalizade, Shen i Wong, wniosek 1.2](https://arxiv.org/abs/2107.06506) dają dla $t\ge e$ błąd w $N(t)$ względem $G(t)=t\log(t/(2\pi e))/(2\pi)$ ograniczony przez $0.1038\log t+0.2573\log\log t+9.3675$. Ponieważ $N(\sqrt{t^2-1/4})\le N_*(t)\le N(t)$, otrzymujemy

$$
 |N_*(t)-G(t)|\le 0.5\log t\quad(t\ge 7\cdot10^{11}).
\tag{2}
$$

Istotnie iloraz podanego błędu i $\log t$ jest w tym zakresie malejący i mniejszy od $0.481$, a zmiana $G$ jest mniejsza niż $\log(t)/t$. Ta sama osłona działa na jednostronnych granicach. W szczególności $N_*(t)\le t\log t$ w tym zakresie.

Dla $r\le9\cdot10^{12}$ mamy $(r+1)|\theta|<\pi$ dla każdej pary. Ze wzoru (4) poniżej wszystkie czynniki są dodatnie. Aby uzyskać ścisłość również w granicy, można wydzielić $n$ zmiennych z prostej krytycznej (twierdzenie Hardy’ego). W rozwinięciu względem tych zmiennych składnik prostokątny jest dodatni, pozostałe są nieujemne przez regułę Littlewooda–Richardsona i (4). Można też użyć bezpośrednio silniejszego ograniczenia sektorowego w pracy podlinkowanej wyżej.

Odtąd $9\cdot10^{12}<r\le 2n+2$. Bierzemy dodatnie rozwiązanie równania $G(U)=n$ i zapisujemy

$$
 H=\log U>27,\quad L=\log(U/(2\pi e))>24,\quad n=UL/(2\pi).
\tag{3}
$$

Rzeczywiście $G(10^{12})<4\cdot10^{12}$, więc $U>10^{12}$. Progi logarytmiczne w tej nocie używają logarytmu naturalnego.

## 2. Cztery fakty o dodatnich zmiennych

Dla ustalonej partycji $\lambda$ i dodatnich zmiennych $w$ rozkład wykładników $M_i$ definiujemy przez prawdopodobieństwa proporcjonalne do jednomianów w $s_\lambda(w)$ z uwzględnieniem ich współczynników. Piszemy $m_i=\mathbb E M_i$. Przy szerokości co najwyżej $R$ każdy $M_i$ jest między $0$ a $R$.

### 2.1. Dwie zmienne i rozkład fazy

Rozwijamy funkcję Schura na rozłącznych parach i pozostałych zmiennych regułą Littlewooda–Richardsona. Wagi są nieujemne na modułach. W każdej parze pojawia się $s_{(b+d,b)}$, $d\ge0$, $b+d\le R$. Przy równych modułach różnica $M_i-M_j$ ma warunkowo rozkład jednostajny na $-d,-d+2,\ldots,d$. Dla zmiennych sprzężonych dostajemy dokładnie

$$
 \frac{s_\lambda(x)}{s_\lambda(|x|)}
 =\mathbb E\prod_{\text{pary }a}
 \frac{\sin((d_a+1)\theta_a)}{(d_a+1)\sin\theta_a},
 \qquad
 \mathbb E[(M_i-M_j)^2\mid d_a]=d_a(d_a+2)/3.
\tag{4}
$$

Nie przyjmujemy niezależności $d_a$. Przy $w_i>w_j$ ten sam rozkład w parze, po ustaleniu jej kształtu, ma wagi proporcjonalne do $\exp(tz/2)$, gdzie $t=\log(w_i/w_j)$ i $z=M_i-M_j$. W szczególności $m_i\ge m_j$. Po zestawieniu $z$ z $-z$ mamy

$$
 \mathbb E[z^2\mid b,d]\le (d+2/t)\mathbb E[z\mid b,d].
\tag{5}
$$

Istotnie dla $z>0$ iloraz wkładów wynosi $z\coth(tz/2)\le z+2/t$. Ponadto w każdym jednomianie tej pary $d\le (R-M_i)+(R-M_j)$.

### 2.2. Znak kowariancji i porównanie kształtów

Dla różnych liter $\operatorname{Cov}(M_i,M_j)\le0$. Wystarczy umieścić je na początku i na końcu alfabetu. We wzorcu Gelfanda–Cetlina, czyli łańcuchu przeplatających się partycji $\lambda^{(k)}$ z ustalonym wierzchołkiem $\lambda^{(m)}=\lambda$, pierwszy wykładnik jest rosnący współrzędnie, ostatni wynosi $|\lambda|-|\lambda^{(m-1)}|$ i jest malejący. Zbiór wzorców jest domknięty na współrzędne minimum i maksimum. Waga $\prod_k w_k^{|\lambda^{(k)}|-|\lambda^{(k-1)}|}$ spełnia warunek kratowy FKG z równością. Nierówność FKG daje tezę. W szczególności

$$
 \operatorname{Var}M_i\le\mathbb E(M_i-M_j)^2.
\tag{6}
$$

Jeżeli zwiększamy partycję współrzędnie, rozkład każdego pojedynczego $M_i$ rośnie stochastycznie. Umieszczamy tę literę jako pierwszą i dopuszczamy dwa porównywalne wierzchołki. Unia obu zbiorów wzorców jest nadal kratą. Stosujemy FKG do rosnącej funkcji pierwszego wykładnika i wskaźnika większego wierzchołka. Stosujemy to porównanie oddzielnie do każdej litery.

### 2.3. Górna granica wynikająca z rozmiaru prostokąta

Jeżeli $\lambda\subseteq(R^P)$, to dla każdej litery $i$

$$
 \sum_{j\ne i}\frac{w_j}{w_i-w_j}(m_i-m_j)
 \le (R-m_i)(P+m_i).
\tag{7}
$$

Wszystkie składniki są nieujemne z §2.1, a przy równych wagach bierzemy granice. Dla dowodu wystarczy zróżniczkować iloraz alternant. Na $m$ zmiennych oznaczmy $D_a=w_a\partial_{w_a}$ i wprowadźmy operator

$$
 \mathcal C_m=\sum_a D_a^2+
 \sum_{a<b}\frac{w_a+w_b}{w_a-w_b}(D_a-D_b).
$$

Działa on na $s_\lambda$ przez mnożenie przez

$$
 C_m(\lambda)=\sum_j\lambda_j(\lambda_j+m+1-2j)
 =m|\lambda|+2\sum_{(a,b)\in\lambda}(b-a).
$$

Istotnie, pisząc $\Delta=\det[w_a^{m-b}]$, stosujemy $\sum_a D_a^2$ do $\Delta s_\lambda=\det[w_a^{\lambda_b+m-b}]$. Wartości własne na obu alternantach są sumami kwadratów ich wykładników. W regule iloczynu, po podzieleniu przez $\Delta$, wyrazy mieszane dla $a<b$ dają

$$
 2\frac{w_aD_a-w_bD_b}{w_a-w_b}
 =\frac{w_a+w_b}{w_a-w_b}(D_a-D_b)+D_a+D_b.
$$

Odejmujemy więc $\sum_j(m-j)^2$ oraz $(m-1)|\lambda|$ od $\sum_j(\lambda_j+m-j)^2$ i otrzymujemy podaną wartość.

W operatorze $\mathcal C_{m-1}^{(i)}$ pomijamy literę $i$. Mamy dokładnie

$$
 2\sum_{j\ne i}\frac{w_j}{w_i-w_j}(D_i-D_j)
 =\mathcal C_m-\mathcal C_{m-1}^{(i)}-D_i^2-mD_i+\sum_j D_j .
$$

Stosujemy oba człony do $s_\lambda$ i dzielimy przez $2s_\lambda$. Po lewej uzyskujemy lewą stronę (7), ponieważ $D_i s_\lambda/s_\lambda=m_i$. Po prawej pierwszy operator już obliczyliśmy. Dla pozostałych korzystamy z rozgałęzienia względem $w_i$ na wyrazy $w_i^k s_\mu(w_{\ne i})$, gdzie $\lambda/\mu$ jest poziomym paskiem długości $k=M_i$. Prawa strona jest zatem średnią ważoną

$$
 \frac{C_m(\lambda)-C_{m-1}(\mu)-k^2-mk+|\lambda|}{2}
 =|\lambda|+\sum_{(a,b)\in\lambda/\mu}(b-a)-k(k+1)/2.
$$

Usuwamy dolne pola w $k$ różnych kolumnach. Wartość $|\lambda|-\sum a$ to liczba pól w pozostałych kolumnach, najwyżej $(R-k)P$. Suma $\sum b$ jest co najwyżej sumą ostatnich $k$ liczb z $1,\ldots,R$. Dostajemy $(R-k)(P+k)$. Uśrednienie i wklęsłość w $k$ kończą dowód. Dla pełnego prostokąta przed użyciem wklęsłości zachodzi równość.

### 2.4. Liczba brakujących wystąpień litery

Dzielimy uporządkowany malejąco dodatni alfabet na pierwszych $p$ liter $A$ i resztę $V$. Tożsamość z dopełnienia w prostokącie ma postać

$$
 s_{(r^p)}(A,V)=(\prod A)^r
 \sum_{\nu\subseteq(r^p)}s_\nu(A^{-1})s_\nu(V).
\tag{8}
$$

Wynika z rozwinięcia względem $A$ i obrotu dopełnienia o $180^\circ$. Dla $w_i\in A$ niedobór $r-M_i$ jest w korespondencji RSK sumą wiersza niezależnych zmiennych geometrycznych o parametrach $q_{ij}=w_j/w_i$, $w_j\in V$, po uwarunkowaniu na $\nu_1\le r$. Tu $\Pr(G=k)=(1-q)q^k$. Warunek jest malejący, bo pierwszy wiersz kształtu jest maksimum sum po rosnących ścieżkach w macierzy. Nierówność Harrisa dla miary produktowej daje stochastyczne ograniczenie z góry przez **nieuwarunkowaną** sumę. Przy remisie na granicy $A,V$ rozdzielamy wagi i przechodzimy do granicy. Stosujemy ograniczenie dla liter z $q_{ij}$ jednostajnie mniejszym od jedności.

Jeśli $(r^p)\subseteq\lambda\subseteq((r+B)^P)$, to z §2.2 dla pojedynczej litery

$$
 R-M_i\ \le_{\mathrm{st}}\ B+\sum_{j>p}G_{ij},\qquad R=r+B.
\tag{9}
$$

Dla nieskończonego alfabetu powyższe fakty wynikają przez granicę po alfabetach skończonych. W (7) wystarczy zachowywać dowolne skończone podsumy. W (4) podział na pary ma sens również w granicy, gdyż każdy jednomian ma skończony nośnik, a suma wszystkich wag na modułach jest skończona. Dokładniej, dołączając kolejne pary w rozwinięciu Littlewooda–Richardsona, poprzednie składniki zachowujemy przez wybór pustych partycji dla dodanych par. Wszystkie sumy na modułach rosną do $s_\lambda(|x|)$, co definiuje rozkład na przeliczalnym zbiorze konfiguracji. Momenty pojedynczych wykładników przechodzą do granicy, bo są ograniczone. W (9) wystarczy przejść do granicy oszacowań funkcji tworzących dla stosowanych parametrów.

## 3. Lemat o alfabecie po odcięciu najniższych zer

Przy $H<300$ kładziemy $Z=B=0$, $p=P=n$. Przy $H\ge300$ wybieramy

$$
 Z=H^5,\quad J=\lceil H^4\rceil,\quad B=2J,\quad K=\lceil H^{18}\rceil,
 \quad p=n-N_*(Z),\quad P=p+J+BK.
\tag{10}
$$

Niech $Y$ składa się ze wszystkich $x_\rho$ o $T_\rho>Z$. Zawsze $p>0$, $P\le1.0001n$, $R=r+B\le2.0001n$. Wynika to z (2), $N_*(Z)\le H^6$ dla $H\ge300$ oraz $J+BK\le 4H^{22}$ w tym samym zakresie. Używamy

$$
 T_0=\max(3\cdot 10^{12}, Z),\qquad h(T)=60H^3/T\le0.001\quad(T\ge T_0).
$$

**Lemat.** Dla każdej partycji spełniającej $(r^p)\subseteq\lambda\subseteq(R^P)$ zachodzi

$$
 s_\lambda(Y)\ \ge\ e^{-20H^3}s_\lambda(|Y|)>0.
\tag{11}
$$

Ważne jest dopuszczenie jednoczesnego wzrostu szerokości i wysokości w (10). Przy $H<300$ lemat daje od razu tezę. W §6 skorzystamy z niego też po dołożeniu pionowych pasków.

### Oszacowanie potrzebne w dowodzie lematu

W alfabecie $|Y|$ możemy zmienić dwie wagi należące do pary o wspólnym $T$, mnożąc je przez $e^v,e^{-v}$, gdzie $0\le v\le h(T)$ i $T\ge T_0$. Ponownie porządkujemy litery. Pierwsza litera po pierwszych $p$ ma efektywną wysokość co najmniej $cU$, $c=0.9999$, bo $G(U)-G(cU)>0.5H+3$ i zmieniamy co najwyżej dwie litery. Przez efektywną wysokość rozumiemy $1/\sqrt w$.

Jeżeli przed zmianą litera miała wysokość $T=yU$ i $y\le0.8$, to należy po zmianie do pierwszych $p$. Dla niej

$$
 \mu_i=\sum_{j>p}\frac{q_{ij}}{1-q_{ij}}
 \le 1.10\, n y^2 A(y),\qquad A(y)=\frac{\operatorname{artanh} y}{y},\quad A(0)=1.
\tag{12}
$$

Do sprawdzenia stałej wystarczy następująca całka. Przy $z=ye^{0.0005}$ sumujemy od $cU$ funkcję $f(t)=z^2U^2/(t^2-z^2U^2)$ przeciwko $dN_*(t)$, dodając najwyżej $2f(cU)$. Dla części $dG$ podstawiamy $t=cUs$ i korzystamy z

$$
 \int_1^\infty\frac{ds}{s^2-b^2}=A(b),\qquad
 \int_1^\infty\frac{\log s\,ds}{s^2-b^2}=
 \sum_{k\ge0}\frac{b^{2k}}{(2k+1)^2}\le A(b).
$$

Wkład główny jest co najwyżej $n z^2(1+2/L)A(z/c)/c$. Całkowanie przez części w (2) ogranicza błąd z dwiema literami przez $(H+4)f(cU)$, gdyż $f(t)\le f(cU)(cU/t)^2$ dla $t\ge cU$. Mamy $f(cU)\le3y^2$ i $A(z/c)/A(y)\le (1-y^2)/(1-z^2/c^2)\le1.003$ z porównania całek. To daje (12). Przyda się również $A(y)\le 1+0.6y^2$ na $[0,0.8]$, przez wypukłość względem $y^2$ i sprawdzenie obu końców.

## 4. Prawdopodobieństwo zmiany znaku przez parę

Niech $i_+,i_-$ oznaczają dwie litery po zmianie wag jak w §3. Dla $w$ po zmianie oznaczmy przez $\Delta(v)=m_+-m_-$ różnicę średnich. Udowodnimy

$$
 0\le\Delta(v)\le 2.5 T \quad(0\le v\le h(T)).
\tag{13}
$$

Dla $y<5/L$ wystarczy $\Delta(v)\le R-m_-\le B+1.5ny^2$ z (9) i (12). Po podzieleniu przez $T$ dostajemy co najwyżej $B/T+7.5/(2\pi)<1.3$.

### Górna granica dla obu sum w (7)

Niech $y\ge5/L$. Dla każdej z dwóch liter

$$
 (R-m_i)(P+m_i)\le 3.55 n^2 y^2.
\tag{14}
$$

Dla $y\ge0.8$ wystarczy $(P+R)^2/4$. Poniżej $0.8$, przy $u=y^2$, nierówności (9) i (12) dają $b=(R-m_i)/n\le1.11u(1+0.6u)$, ponieważ $B/n\le0.01(5/L)^2$. Teraz $b(3.0002-b)$ rośnie do $b=1.5001$. Po podstawieniu górnego ograniczenia i podzieleniu przez $u$ otrzymujemy co najwyżej $3.331+0.768u-1.47u^2<3.55$.

### Dolna granica z obu stron pary

Dodajemy (7) dla obu liter. Zostawiamy wkłady z wysokości $s$ w przedziałach $[T/4,Te^{-h/2})$ oraz $(Te^{h/2},4T]$, gdzie $h=h(T)$. Wszystkie należą do $Y$, gdyż $T\ge5U/L$ w rozpatrywanym przypadku. W pierwszym przedziale średnie są co najmniej $m_+$, w drugim co najwyżej $m_-$. Dla każdej litery z zewnątrz wystarczy więc odpowiednio wkład z $i_-$ lub z $i_+$. Łączna dolna granica wynosi $\Delta(v)S$, gdzie

$$
 S=\sum_{T/4\le s<Te^{-h/2}}\frac{1}{1-e^{-h}(s/T)^2}
 +\sum_{Te^{h/2}<s\le4T}\frac{1}{e^h(s/T)^2-1}.
$$

Przy $g=\log T$ dostajemy

$$
 S\ \ge\ \frac{T}{2\pi}(g-3.23)\log(1/h)
 \ \ge\ 0.46\,\frac{T L^2}{2\pi}.
\tag{15}
$$

Istotnie $G'(s)\ge (g-\log(8\pi))/(2\pi)$. Suma całek obu wag w zmiennej $s/T$ wynosi

$$
 2\cosh(h/2)\operatorname{artanh}(e^{-h})
 -e^{h/2}\operatorname{artanh}(e^{-h/2}/4)
 -e^{-h/2}\operatorname{artanh}(e^{-h/2}/4).
$$

Jest ona większa od $\log(1/h)+0.17$, gdyż $\coth(h/2)\ge2/h$ i $h\le0.001$. Z monotoniczności wag i (2) bezwzględny błąd obu sum nie przekracza $(g+\log4)\coth h$, czyli mniej niż $0.17\,T(g-3.23)/(2\pi)$ z $hT=60H^3$ oraz $h\coth h\le1+h$. Dla drugiej nierówności w (15) wystarczają

$$
 g-3.23\ge 0.91 L,\qquad g-\log(60H^3)\ge0.51 L.
$$

Do $H=30.5$ podstawiamy $g\ge\log(3\cdot10^{12})$ i największe dopuszczalne $H$. Od $30.5$ używamy $g\ge H+\log(5/L)$. Różnice po podstawieniu są dodatnie w $30.5$ i mają pochodne $0.09-1/L$ oraz $0.49-1/L-3/H$, obie dodatnie.

Z (14)–(15) i $ny=TL/(2\pi)$ wynika $\Delta(v)/T\le3.55/(0.46\pi)<2.5$. To dowodzi (13) także przy dowolnych krotnościach.

### Od średniej po zmianie wag do ogona rozkładu

Przy początkowych równych modułach logarytm funkcji tworzącej momenty $M_+-M_-$ ma pochodną $\Delta(v)$. Całkujemy (13) od zera do $h$ i używamy nierówności Chernoffa. W (4) największa wartość różnicy $d_a$ ma warunkowo prawdopodobieństwo $1/(d_a+1)\ge1/(R+1)$. Stąd

$$
 \Pr(d_a>2.99T)\le(R+1)e^{-0.49 hT}.
$$

Wystarczy rozważać $T\le R$ i $T\ge T_0$, bo $d_a\le R$. Liczba liter do $R$ pomnożona przez $R+1$ jest mniejsza niż $e^{3H}$ z (2) i $R\le 0.32 UH$. W szczególności

$$
 \Pr(\exists a:\ d_a>2.99T_a)\le e^{-28H^3}.
\tag{16}
$$

Wszystkie pary w (16) oraz dalej oznaczają pary nierzeczywistych zmiennych.

## 5. Łączna utrata masy dodatniej

Nie wystarczy wykluczyć częste zmiany znaku. Potrzebujemy teraz

$$
 \mathbb E Q\le24H^3,\qquad
 Q=\sum_a\frac{d_a(d_a+2)}{T_a^2}.
\tag{17}
$$

Po (4) i $\mathbb E(M_i-M_j)^2\le2(\operatorname{Var}M_i+\operatorname{Var}M_j)$ dla równych modułów wystarczy ograniczyć $6\sum_{T_i\ge T_0} \operatorname{Var}M_i/T_i^2$. Pracujemy na wszystkich literach $|Y|$ z **niezmienionymi** wagami.

Dzielimy wysokości na przedziały $(aU/2,aU]$ z $a=2^k$, $k\in\mathbb Z$, zostawiając $aU\ge T_0$. W jednym przedziale bierzemy stałe przesunięcie $s=\lceil 2\log(aU)\rceil$ i do litery $i$ o $T_i\ge T_0$ dobieramy $j=i+s$ w kolejności rosnących wysokości. Z (2)

$$
 T_i+2\le T_j\le T_i+100,\qquad
 t=\log(w_i/w_j)=2\log(T_j/T_i)\ge2/T_i.
$$

Rzeczywiście na odcinku długości 2 przyrost $G$ jest co najwyżej $\log(T_i+2)/\pi$, a na odcinku długości 100 co najmniej $100\log(T_i/(2\pi))/(2\pi)$. Błąd w każdym przyroście nie przekracza $\log(T_i+100)$, również gdy trzeba włączyć wszystkie remisy przy $T_i$. W odciętym alfabecie między tymi wysokościami nie usunięto żadnej litery. Przesunięcie o wiele indeksów pozwala ominąć dowolnie małe odstępy.

Z (5)–(6) otrzymujemy $\operatorname{Var}M_i\le (R+aU)(m_i-m_j)$. Suma różnic po przedziale teleskopuje do co najwyżej $sR$, ponieważ $m_i$ maleją. Dla $k\ge0$ daje to łącznie wkład do (17) co najwyżej

$$
 24\sum_{k\ge0}s\left[\frac{R^2}{a^2U^2}+\frac R{aU}\right]
 \le24\cdot 2.1 H[1.36(0.32H)^2+2.2(0.32H)]<9H^3.
$$

Tutaj $s\le2.1H(1+k/H)$ i sumujemy dwa szeregi geometryczne wraz z pierwszymi momentami.

### Przedziały poniżej $U/2$

Teraz $k<0$. Dla obu liter $i,j$ w porównaniu mamy $T_j/U\le1.001a$. Z (9), (12) średnia sumy zmiennych geometrycznych wynosi najwyżej $1.5na^2$, a każdy parametr $q\le0.26$. Stąd

$$
 \Pr(R-M_i>B+5na^2+100H)\le e^{-50H}
$$

i tak samo dla $j$. Przy wykładniku $1/2$ logarytm funkcji tworzącej sumy jest co najwyżej jej średnią, gdyż $-\log(1-(e^{1/2}-1)q/(1-q))\le q/(1-q)$ dla $q\le0.26$.

W rozkładzie dwuliterowym dla $i,j$ część z $d>2B+10na^2+200H$ ma zatem masę co najwyżej $2e^{-50H}$, nawet bez niezależności. Z (5), stosowanego osobno na każdym kształcie, oraz (6)

$$
 \operatorname{Var}M_i\le
 (2B+10na^2+200H+aU)(m_i-m_j)+2R^2e^{-50H}.
$$

Ważne, że w (5) warunkowe średnie różnic są nieujemne. Błąd po zsumowaniu z wagami jest mniejszy od 1, bo poniżej $U$ jest najwyżej $U H$ liter. Teleskopowanie daje tym razem co najwyżej $s(B+1.5na^2)$, gdyż również dla przesuniętych liter $m_j\ge R-B-1.5na^2$.

Dla kontroli stałych zapiszmy $b=n/U\le H/(2\pi)$. Pozostaje ograniczyć

$$
 24\cdot2.1H\sum_{\substack{k<0\\aU\ge T_0}}
 \frac{(2B+10na^2+200H+aU)(B+1.5na^2)}{(aU)^2}.
$$

Sama suma jest co najwyżej

$$
 5b^2+1.5b+
 2H(13B+300H)b/U+
 2B/T_0+\frac{4B(2B+200H)}{3T_0^2}.
$$

Użyliśmy $\sum a^2\le1/3$, $\sum a\le1$, liczby przedziałów $\le2H$ i szeregów geometrycznych w drugą stronę. Trzy ostatnie składniki łącznie są mniejsze od 1, gdyż $U=e^H$, $B=0$ lub $B\le 3H^4$ i w tym drugim przypadku $H\ge300$, $T_0\ge H^5$. Stąd wkład bez błędu jest mniejszy niż $8H^3$. Razem z górnymi przedziałami daje to (17) z zapasem.

### Porównanie części dodatniej i możliwej części ujemnej

Z prawdopodobieństwem co najmniej $1/2-e^{-28H^3}$ mamy jednocześnie $Q\le48H^3$ oraz $d_a\le2.99T_a$ dla wszystkich par, przez nierówność Markowa i (16). Wtedy $(d_a+1)|\theta_a|<3$. Dla $0\le x\le3$ zachodzi

$$
 -\log(\sin x/x)\le0.35x^2.
$$

Iloraz lewej strony przez $x^2$ rośnie z iloczynu Eulera dla sinusa i w $3$ jest mniejszy od $0.35$. Przy $u=(d+1)|\theta|$ czynnik z (4) jest co najmniej $\sin(u)/u$, gdyż $|\sin\theta|\le|\theta|$. Dla $d\ge3$ mamy $(d+1)^2/[d(d+2)]\le16/15$. Dla $d=1,2$ mamy $u<1$ i można użyć $-\log(\sin u/u)\le0.18u^2$. Dla $d=0$ czynnik wynosi jeden. Wobec $|\theta|\le1.0001/T$ każdy czynnik w (4) jest na tym zdarzeniu co najmniej $\exp(-0.4d(d+2)/T^2)$.

Poza tym zdarzeniem iloczyn ma moduł co najwyżej jeden, a ujemny może być jedynie na zdarzeniu z (16). Ostatecznie

$$
 \frac{s_\lambda(Y)}{s_\lambda(|Y|)}
 \ge (1/2-e^{-28H^3})e^{-19.2 H^3}-e^{-28H^3}
 >e^{-20H^3}.
$$

To dowodzi (11). Dla $H<300$ dowód tezy jest zakończony.

## 6. Przywrócenie niskich zer dla $H\ge300$

Przy ustalonej wysokości $T$ parametr $h(T)=60H^3/T$ w końcu przekroczyłby $0.001$. Z tego powodu lemat (11) stosujemy po odcięciu niskich zer. Teraz przywracamy wszystkie $\ell=N_*(Z)\le H^6$ niskie litery $X$. Ich iloczyn jest dodatni przez sprzężenie. Z rozwinięcia względem $X$, z $p=n-\ell$, mamy

$$
 \frac{s_{(r^n)}(X,Y)}{(\prod X)^r}=
 \sum_{\nu\subseteq(r^\ell)}s_\nu(X^{-1})F_\nu,\qquad
 F_\nu=s_{(r^p,\nu)}(Y),\qquad F_0=s_{(r^p)}(Y)>0.
\tag{18}
$$

Istotnie po usunięciu z prostokąta kształtu na $X$ i obrocie dopełnienia dostajemy $p$ pełnych wierszy i dopełnienie $\nu$ w pierwszych $\ell$ wierszach. Trzeba zatem ograniczyć resztę względem $F_0$. Dla $d=|\nu|$ mamy $|s_\nu(X^{-1})|\le(\ell Z^2)^d\le H^{16d}$ przez zliczenie wszystkich wypełnień.

### 6.1. Oszacowanie na modułach

Niech $F_\eta^+=s_{(r^p,\eta)}(|Y|)$ dla $\eta_1\le r$. Dla każdego $m=|\eta|\ge1$

$$
 F_\eta^+/F_0^+\le e^{-0.93Hm}.
\tag{19}
$$

Do $|Y|$ dodajemy $m$ identycznych liter $w=e^{-0.94H}$ i stosujemy (18) w wersji dodatniej z prostokątem o $p+m$ wierszach. Litery te na pewno należą do pierwszych $p+m$, bo po pierwszych $p$ literach $|Y|$ wszystkie wysokości są co najmniej $cU$. W (8) zdarzenie, że każda z dodanych liter występuje $r$ razy, jest zdarzeniem wyzerowania ich wierszy w macierzy RSK. Przez nierówność Harrisa jego prawdopodobieństwo po uwarunkowaniu jest co najmniej

$$
 \left(\prod_{j>p}(1-|Y_j|/w)\right)^m\ge e^{-m}.
$$

W iloczynie indeksujemy sam alfabet $Y$. Dla każdej danej litery dodanej do alfabetu identyfikacja niedoboru z sumą wiersza w (8) zachodzi równocześnie dla wszystkich liter, ponieważ jest to tożsamość wielomianowa względem ich odwrotności. Bezpośrednio z (2) mamy dla $W\ge 7\cdot10^{11}$ granicę $\sum_{T\ge W}T^{-2}\le 2\int_W^\infty (\log t)t^{-2}dt=2(\log W+1)/W$. Przy $W=cU$ dostajemy $\sum_{j>p}|Y_j|\le 4H/U$, więc $\sum_{j>p}|Y_j|/w\le4He^{-0.06H}<1/2$. Jak w §2.4 remisy na granicy rozdzielamy przez granicę. W rozwinięciu prawdopodobieństwo tego zdarzenia jest ilorazem $F_0^+$ przez całą sumę po wyłączeniu $w^{rm}$. Wyraz z $\eta$ jest co najmniej $w^{-m}F_\eta^+$, gdyż $s_\eta(1^m)\ge1$. Stąd $F_\eta^+/F_0^+\le e^m w^m\le e^{-0.93Hm}$, czyli (19).

Gdyby zastosować tylko (19) i (11), za każdy niepusty kształt zapłacilibyśmy czynnik $e^{20H^3}$. Dla małych $m$ byłoby to za dużo.

### 6.2. Mała szerokość

Przy $r\le H^5$ wystarczy mocniejsza granica dla samego $F_0$. Dzielimy $Y$ dodatkowo na wysokości do $V=e^{H/4}$ i wyższe. Dla pierwszej grupy w prostokącie $(r^p)$ suma średnich niedoborów jest mniejsza niż $1/100$. W istocie z (9) w wersji dla samego prostokąta (bez dodatku $B$) i z (12) jest ona co najwyżej $1.5 n (V/U)^2 VH\le H^2e^{-H/4}$. Zatem z prawdopodobieństwem co najmniej $0.99$ każda z tych liter ma wykładnik $r$. Wówczas ich łączna faza wynosi zero modulo $2\pi$. W drugiej grupie iloczyn faz dwóch sprzężonych liter o wykładnikach $M_i,M_j$ to $e^{i(M_i-M_j)\theta}$. Z symetrii przy zamianie liter w każdej parze możemy zastąpić go kosinusem, również po ustaleniu wykładników pierwszej grupy. Ponieważ $r\le H^5$, suma strat od jedności jest co najwyżej

$$
 \sum_{T>V}(1.0001r/T)^2\le 5H^{11}/V < 1/100.
$$

Tutaj znów zastosowano ograniczenie ogona z §6.1. Na dopełnieniu tego zdarzenia wkład do średniej jest co najmniej $-0.01$. Dostajemy $F_0>F_0^+/2$. Z (19) i liczby partycji rozmiaru $d$ nie większej od $2^d$ względna reszta (18) jest najwyżej $2\sum_{d\ge1}(2H^{16}e^{-0.93H})^d<1/2$.

### 6.3. Duża szerokość i pionowe paski

Niech teraz $r>H^5$. Dla $d=|\nu|\le J$ mnożymy $F_\nu$ przez $e_K(Y)^B$ i stosujemy $B$ razy regułę Pieriego. Każdy pionowy pasek ma $K$ pól i dodaje najwyżej jedno pole w wierszu. W całym procesie wiersze poniżej pierwszych $p$ mają długość najwyżej $J+B<r$. Wybory w górze i na dole są więc niezależne po ustaleniu liczby pól na dole na każdym etapie. Wszystkie końcowe partycje mieszczą się między prostokątami z lematu (11), zatem **każdy wyraz rozwinięcia jest dodatni**. To samo dotyczy startu od $F_0$ i zwiększenia $d$ spośród $B$ rozmiarów pasków z $K$ na $K+1$, gdyż łączny przyrost wynosi wtedy $BK+d\le BK+J$.

Do porównań używamy następujących oszacowań, w których $e_k^+=e_k(|Y|)$ i $e_k=e_k(Y)$.

$$
 e_k^+/2\le e_k\le e_k^+,\qquad
 e_{K+1}/e_K\le 2/K,\qquad
 e_{K-b}^+/e_K^+\le (10^4K^2)^b\quad(0\le b\le K).
\tag{20}
$$

W $e_k$ po pogrupowaniu podzbiorów wybierających dokładnie jedną literę z pary pojawiają się czynniki $\cos\theta$. Ich iloczyn przekracza $1/2$ z $\sum_{T>Z}|\theta|^2\le 5\log Z/Z$, przez (2). Dalej $(K+1)e_{K+1}^+\le e_K^+\sum |Y_j|\le e_K^+$. Wreszcie co najmniej $2K$ liter w $Y$ ma $T\le100K$ z (2) i (10). Przy dopełnianiu podzbioru rozmiaru $j-1$ do $j\le K$ mamy co najmniej $K$ takich dostępnych liter, każdą wagi co najmniej $(100K)^{-2}$. Każdy wynik liczymy $j$ razy, co daje ostatnią nierówność przez przemnożenie.

**Wkład z małym końcowym kształtem.** Oznaczmy przez $\eta$ końcową partycję poniżej pierwszych $p$ wierszy. Ustalmy końcowe kształty góry i dołu oraz wektor $b_1,\ldots,b_B$ liczby pól dołożonych na dole. Liczba możliwych dróg jest iloczynem dwóch liczb dróg z przyrostami $K-b_j$ na górze i $b_j$ na dole. Obie liczby są niezmiennicze przy permutacji etapów, bo są współczynnikami w iloczynach przemiennych funkcji elementarnych, odpowiednio od pustej partycji i od $\nu$. Wysokość góry nie przeszkadza, gdyż po ustaleniu jej końcowego kształtu żaden pośredni nie jest od niego większy.

Jeśli $|\eta|\le J$, to najwyżej $J-d$ pozycji ma $b_j>0$. Spośród wszystkich permutacji wektora przynajmniej ułamek

$$
 \prod_{j=0}^{d-1}\frac{B-(J-d)-j}{B-j}\ \ge\ 2^{-d}
$$

ma pierwsze $d$ pozycji zerowych (dla mniejszej liczby niezerowych pozycji ułamek może być większy). Zachowujemy drogi, w których pierwszych $d$ pasków omija dół. Można je wstrzyknąć w rozwinięcie $F_0 e_{K+1}^d e_K^{B-d}$. W pierwszych $d$ krokach zachowujemy całą górę i budujemy na dole $\nu$ po jednym polu w ustalonym dopuszczalnym porządku. Dalej kopiujemy pozostałe kroki. Obraz zachowuje końcowy kształt i pozwala odczytać drogę wyjściową. Po podzieleniu przez $F_0e_K^B$ część z $|\eta|\le J$ w $F_\nu/F_0$ nie przekracza

$$
 (2e_{K+1}/e_K)^d\le(4/K)^d.
\tag{21}
$$

**Wkład z dużym końcowym kształtem.** Niech $u=|\eta|-d$. Dla ustalonych $\nu,\eta$ jest co najwyżej $B^u$ dolnych dróg, bo każdemu nowemu polu przypisujemy numer etapu. Przy ustalonej dolnej drodze suma po górnych drogach na modułach nie przekracza

$$
 F_\eta^+\prod_{j=1}^B e_{K-b_j}^+.
$$

Istotnie w tym ostatnim iloczynie zaczynamy już z gotowym dołem $\eta$ i zatrzymujemy wyłącznie paski w górze. Są dopuszczalne, bo $\eta_1<r$. W tej granicy potrzebna jest dodatniość tylko na modułach. Po podzieleniu przez $F_0 e_K^B$, z (11), (19) i (20), suma dla tych dwóch kształtów jest najwyżej

$$
 e^{20H^3}2^B (10^4 BK^2)^u e^{-0.93H(d+u)}.
\tag{22}
$$

### 6.4. Suma wszystkich błędów

Sumujemy względem dodatniego $F_0$ w (18). Dla $1\le d\le J$ część (21) wnosi najwyżej $\sum_{d\ge1}(8H^{16}/K)^d<1/10$ po uwzględnieniu współczynników na $X$. Dla (22) jest najwyżej $2^d 2^{d+u}$ par kształtów. Przy $d>J$ używamy od razu (19) i (11), co można uwzględnić w tej samej sumie przy $u=0$. Zatem pozostała względna strata jest co najwyżej

$$
 e^{20H^3}2^B
 \sum_{d+u>J,\ d,u\ge0}
 (4H^{16})^d (2\cdot10^4 BK^2)^u\,e^{-0.93H(d+u)}
 \ \le\
 e^{20H^3+B\log 2}\sum_{m>J}(m+1)e^{-0.08Hm}<1/10.
\tag{23}
$$

Dla $H\ge300$ obie podstawy przed wykładnikiem są najwyżej $H^{44}$, a $44\log H\le0.85H$. Ponadto $20H^3+B\log 2\le0.01HJ$. Dla $m>J$ można wchłonąć czynnik przed sumą do wykładnika, a następnie użyć $m+1\le 2^m$ i $0.07H\ge 21$. W szczególności pełna suma w (18) jest większa niż $0.8F_0$.

To zamyka przypadek $H\ge300$. Łącząc (1), małe rzędy z §1, (11) i (18) otrzymujemy ścisłą dodatniość dla wszystkich wskazanych par. Dla $n=0$ niezależnie mamy $D(0,r)=\beta_0^r$.

## 7. Zakres wniosku i kontrola

* Teza używa przesunięcia $n$ w ciągu $\beta$, odpowiadającego $2n$ w ciągu $b$. Niebieska część mapy tego projektu dowodu oznacza znak $D(n,r)$.
* W §6 pierwotnej noty czynnik $D(n-1,2n-1)$ spełnia $2n-1=2(n-1)+1$. Jest objęty zapasem dwóch rzędów. Również $D(\lceil r/2\rceil-1,r)$ mieści się w tym zapasie. Dowód omija (9)–(10) tamtej noty dla celu dotyczącego $D$. Nie rozstrzyga wszystkich tamtejszych znaków ani przeskoku do dowolnie dużego $r$ przy ustalonym $n$.
* Do niezależnej recenzji szczególnie nadają się nierówność (7) dla kształtu nieprostokątnego, minimalna wysokość po zmianie dwóch wag, suma obu stron (15), współrzędny porządek w (9) oraz porównanie dróg w (21)–(22).
* [Testy pomocnicze](check_schur.py) sprawdzają skończone tożsamości i nierówności w małych modelach. [Kontrola stałych](check_constants.py) używa arytmetyki wymiernej i oszacowań reszty szeregu dla logarytmu. Redukcje do końców przedziałów oraz monotoniczności wykazano w tekście. Polecenia i wyniki są w [opisie PR](README.md).

### Odniesienia do standardowych narzędzi

Oprócz dwóch prac o zerach wskazanych w §1 używamy klasycznych wyników o funkcjach Schura (I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, rozdz. I, §§3, 5, 9), korespondencji RSK (W. Fulton, *Young Tableaux*, rozdziały o korespondencji RSK i konstrukcji reprezentacji Schura) oraz nierówności FKG (C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, *Correlation inequalities on some partially ordered sets*, 1971). Tożsamość różniczkową potrzebną w (7) wyprowadzono w §2.3 bezpośrednio z wyznaczników. Związek (8) z malejącym zdarzeniem dla macierzy geometrycznych występuje również w [pracy projektu o ograniczeniach liniowych](../linear-bounds/PL/main.tex), w części o oszacowaniu fazy.
