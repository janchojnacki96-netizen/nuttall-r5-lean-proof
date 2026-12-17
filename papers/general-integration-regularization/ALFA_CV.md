# Alfa CV · większy z dwóch progów, także przy ich zbiegu

17 grudnia 2026 · [Punkty 2, 4, 5 i 8](STATUS.md#kolejnosc) · [Skok](ALFA_XXXVIII.md) · [Kontur](ALFA_CIV.md) · [Przykłady](ALFA_CVI.md)

**Projekt twierdzenia.** Przyjmijmy obie klasy z XCIX, każdą z osobna, $k_c=1-2/\pi\le k<1/2$ i $C_*=0$. Oznacza to $\Gamma=\infty$ przy $k=k_c$, a dla $k>k_c$ warunek $\Gamma\ge1/\sigma_z$. Piszmy $T=\log r$, $W=\log T$ oraz $E_r=kT(m_f(r)-2r)/(2r)$. Niech $J(r)=kT(X_f(r)-2r)/(2r)$ z **dokładnego** równania (38.4), tu dla rozmiaru $r$ bez ograniczenia parzystości. Wtedy
$$
 \boxed{E_r=\max\{M(r),J(r)\}+O(W/T),\qquad
 \frac1{J(r)}=W+\log W+1+\log k+O(\log W/W).}
\tag{105.1}
$$
W szczególności (100.1) obejmuje też $k=k_c$. Mocniejszy wzór (105.4) poniżej wykorzystuje dokładne działania. Zależności analityczne to XX.2 i XXIII w zakresie [CI](ALFA_CI.md), XXXIV–XXXVIII, XLI, LIII, LXXIX, XC–XCIII i [CIV](ALFA_CIV.md). Nie twierdzimy, że błąd w (105.1) wystarcza do ustalenia całkowitego minimum.

## 1. Które progi trzeba zachować

Ustalamy $r$ i wszystkie podziały przed zmianą $q$. Przy $k=k_c$ bierzemy początek z CIV §1, przy $k>k_c$ mały stały domknięty przedział wokół $\sigma_z$ we wnętrzu $(0,1)$ w zmiennej $x_i=u_i/T$. W drugim przypadku poszerzamy go nieco na potrzeby definicji, wciąż we wnętrzu. W pierwszej klasie XCIII rozdrabniamy grupy do $U_r=o(T)$ jak w XCIII §1 z $r$ w miejscu $q$, z $w_n\le r^{-2}$ dalej. W klasie (91.5) stosujemy podział przy $1/r$ na zakresie potrzebnym dla kart. Nie naruszamy granic grup stałych na tym zakresie. Na kartach są dokładnie dwa rodzaje grup z XCII §1. Przy $k>k_c$ powyżej $\sigma_z+\delta$ stałe grupy z kosztem $\ge r^{1+\delta'}$ wolno zostawić bez dzielenia jak w C. Stałe przy odcięciach mają zapas wobec maksymalizatorów. Przy $k_c$ poza zatrzymanym początkiem działa (104.1).

Do równania (89.3) zachowujemy indeksy z $b'_i=kTD_i/(2r x_i)\le B$ dla dostatecznie dużego stałego $B$. Indeksy o większym koszcie mają ubytek $\gtrsim q x_i/T$ w wykładniku. Na $r\le q\le r+A r/T$ z ustalonym $A>0$ oznaczmy
$$
 \begin{aligned}
 P_r(q)&=\max\left(\{0\}\cup\left\{
 C_q\left(\frac{u_i}{\log q},\frac{k(\log q)^2 D_i}{2qu_i},0\right)\right\}_i\right),\\
 C_r(q)&=kL(q,0)(1-r/q).
 \end{aligned}
\tag{105.2}
$$
Tu $C_q$ jest progiem z **podzielonym** kosztem (89.3). Dla $k>k_c$ można użyć równoważnie (80.2) z niepodzielonym kosztem. Próg pomocniczy 0 nie jest siodłem.

Dla $k>k_c$ możliwość dodatniego profilu poza wskazanym przedziałem wyklucza C §1. Na kartach oddalonych od tego przedziału albo działa ścisła ujemność (77.1) przy $C=0$ i $\theta=0$ na zwartym zakresie poniżej $\sigma_z$, albo duży koszt powyżej. Przy $\theta\to0$ lewy koniec konturu C §2 obsługuje CIV §4. Przy granicy czasu dodatniej korzystamy ze ścisłego (77.2) i C §2. Przy $k=k_c$ dla każdego ustalonego $\delta>0$ położenia $x_i\ge\delta$ wypadają z konkurencji przez $\Gamma=\infty$ oraz $vR_k\le P$. Wobec tego w obu przypadkach każdy maksymalizator o progu $\gtrsim 1/W$ leży z zapasem wewnątrz zachowanego zakresu, z wyjątkiem możliwego zbliżania się do $x=0$ przy $k_c$.

**Dokładność zmiany podziału.** W zachowanym zakresie $v_x\asymp x$ i $x/v_x$ ma ograniczoną pochodną aż do 0. Przy rozdrobnieniu jednej grupy $|\Delta u|\le C$, a minimalny nowy koszt różni się od starego o $r^{o(1)}$ przez (91.3). Przy (78.3) korzystamy też z porównania na końcu XCI. W obu kierunkach porównujemy tylko dodatnich kandydatów i część o minimalnym koszcie. Na zwartym zakresie oddzielonym od 0 zmiana profilu kosztuje $O(1/T)+r^{-1+o(1)}$. Blisko 0 przy $k_c$ mamy $R_k(x)=O(x)$, więc dla dodatniego kandydata $kTD_i/(2r)=O(x_i^2)$. Ponieważ $u_i\ge u_{\min}>0$, punkty starego i nowego podziału są porównywalne w zmiennej $x$. Zmiana czynnika $1/v_x$ kosztuje najwyżej $C|\Delta x|/x^2$ przed pomnożeniem przez ten koszt. Zmiana samego minimalnego kosztu wnosi $r^{-1+o(1)}$ także po podzieleniu przez $x$. W rezultacie zmiana maksimum z zerem to $O(1/T)$. Jeżeli po jednej stronie nie ma dodatnich wartości, stosujemy tylko porównanie od drugiej strony. Nie zastępujemy tu $o(1)$ z (99.2) mocniejszym błędem bez uzasadnienia.

Z analityczności w (89.2)–(89.4), $L=T+O(W)$ i ograniczenia podzielonego kosztu wynika jednostajnie
$$
 P_r(q)=M(r)+O(W/T),\qquad
 |P_r(q)-P_r(q')|\le K|\log(q/q')|.
\tag{105.3}
$$
Dla drugiej nierówności różniczkujemy poszczególne progi. Mamy $\partial_{\log q} L=L/(1+L)$ przy czasie 0, pochodne obu argumentów w (105.2) są ograniczone, a pochodna lewej strony (89.3) po $C$ jest oddzielona od zera. Potem bierzemy maksimum po tym samym zbiorze. Na zwartym przedziale przy $\sigma_z$ stosujemy ten sam argument z (79.2).

## 2. Dwa równania skalarne

Niech $q_S$ będzie jedynym rozwiązaniem $C_r(q_S)=P_r(q_S)$ na powyższym przedziale. Przy $P_r(r)=0$ bierzemy $q_S=r$. Istnienie i jednoznaczność wynikają z (105.3), $M(r)\to0$ i $\partial_q C_r=(k+o(1))T/r$. Definiujemy $q_J=X_f(r)/2$, $q_0=\max(q_S,q_J)$. Istnienie $q_J$ i wzór na $1/J(r)$ w (105.1) wynikają z XXXVIII §2, bo $e^{-1}=kL(q_J,0)$ dla $e=\varepsilon(q_J,0)$, $L/T=1+O(W/T)$ oraz $q_J/r=1+O(1/(TW))$. Przy $p_*(r)\in\{r-1,r\}$ właściwej parzystości mamy $X_f(p_*)=2q_J+O(1)$ przez (38.5). Wystarczy wykazać dla pewnego $\delta>0$
$$
 \boxed{\quad m_f(r)=2q_0+O(r^{1-\delta}/T).\quad}
\tag{105.4}
$$
Rzeczywiście $kT(q_S/r-1)=P_r(q_S)(T/L(q_S,0))(q_S/r)$, więc (105.3) daje (105.1).

Ustalmy $\Delta=r^{-\delta}$ z $\delta$ dostatecznie małym dla selekcji XCII §1 i LXXXVI §2, w szczególności $0<\delta<1/40$. Zmniejszenia wykładnika mogą zależeć od ustalonych danych. Wszystkie rozpatrywane poziomy w otoczeniu $q_0$ mają $C_r\gtrsim 1/W$ przez $q_0\ge q_J$.

## 3. Zapas po stronie dodatniości

Weźmy $q_+=\lceil q_0+\Delta r/T\rceil$. Mamy $C_r(q_+)-P_r(q_+)\ge c\Delta$. Dla każdego $p\le r$ w paśmie (36.1) wartość $C$ przy $\theta=0$ jest co najmniej $C_r(q_+)$. W (89.3) odpowiada temu
$$
 q_+\Re F_{*,i}-D_i\le-c q_+ x_i\Delta/T
                 \le-c' q_+\Delta/T^2.
\tag{105.5}
$$
Kiedy $x_i$ pozostaje oddzielone od 0, pierwszy ubytek jest rzędu $q_+\Delta/T$ lub większy. Przy $\theta$ małym osłona utrzymuje się dla tych samych $q,p,i$. Różniczkujemy dokładne działanie podzielone przez $x_i$ przy stałych $q,p,u_i$. Błędy od $L_\theta/L$, zmiany $\sigma$ i zmiany $C$ są $O(1/T)$ w znormalizowanej funkcji. Na zwartym przedziale przy $\sigma_z$ stosujemy (77.2). Przy $k_c$ granica pochodnej $g_\theta(0,C,0,0)=-(1+C)/k$ z (89.2) jest ściśle ujemna także dla $C=0$. Dla granicy $\theta_\infty\in(0,1)$ blisko $x=0$ korzystamy z $g(0,C,\theta_\infty,0)=(1-1/h-C)/(kh)<0$, a dalej z (77.2) lub dużych kosztów. W razie potrzeby dobieramy mniejsze $\rho_0$ dla podciągu z $\theta_\infty$ blisko 1, pominięte grupy wtedy i tak usuwa (104.1). Na $[0,1/2]$ wystarcza jeden wybór stałych.

Wykładnik w (105.5) pochłania $O(q^a\log q)$, $a<1/2$, i $q^{o(1)}$. Dla pozostałych części mamy osłony CIV, C i XC. Skok może wystąpić przy $\theta=O(T^{-2})$. Przez (38.5) $\mathcal H(p,q_+)\le-c(\Delta r/T)W$ w całym wymaganym paśmie, więc (38.3) i (37.6) usuwają go w wariacji. Wszędzie poza pasmem stosujemy (34.2) z XXXV, ustalając dostatecznie duże $c_+$ w (36.1). Przy $\theta\to1$ działa XXXVIII §4, gdzie $qs\to\infty$. Z ciągłości od dodatniego ogona i przejścia do $SR_r$ z XXI §1 mamy $m_f(r)\le2q_+$.

## 4. Dolna granica, gdy skok jest wyraźnie późniejszy

Jeżeli $C_r(q_0)-P_r(q_0)>\Delta$, to $q_0=q_J$. Bierzemy $p=p_*(r)$, $m=\lfloor X_f(p)-r^{-1/20}\rfloor$. Zmiana $q$ jest $O(1)$, a zmiana $C_r-P_r$ to $O(T/r)=o(\Delta)$. Osłona (105.5) z połową zapasu działa dla tego rozmiaru. Na $[1/2,1)$ skok znika, a przy $\theta=1/2$ iloraz względem odniesienia to $1+o(1)$. Na $[0,1/2]$ mamy więc dodatni podpisany wyznacznik odniesienia przez ciągłość i (101.2). W (38.6) wolno zostawić jedynie skok, bo wariacja wszystkich dodatkowych kart jest mniejsza od dowolnej potęgi $1/q$. Przy czasie 0 mamy znak ujemny przez (38.5)–(38.7). To wyklucza $m_f(r)\le m$. Przy tym samym zapasie również górny poziom z (38.7) zachowuje osłonę kart, zatem w tym przypadku pozostaje dokładniejsze (38.7).

## 5. Dolna granica przy dominacji wag albo prawie równych progach

Pozostaje $0\le C_r(q_0)-P_r(q_0)\le\Delta$. W szczególności $P_r(q_0)\gtrsim1/W$. Ustawiamy $q_-=\lfloor q_0-K_0\Delta r/T\rfloor$ z dostatecznie dużą **stałą** $K_0$. Wybieramy czas jak w XCII §1 w środkowej połowie $[\Delta,2\Delta]$ i po ewentualnym przesunięciu z XCII §3 oznaczamy go przez $\theta_*$. Zbiory odrzucone mają miarę $o(\Delta)$ dla przyjętego $\delta$ przez (89.6), (80.6) i LXXXVI §2. Zmiana $q$ modyfikuje wartość maksimum przy zerze o $O(K_0\Delta/T)$, a zmiana czasu o $O(\Delta)$ ze stałą niezależną od $K_0$. Natomiast $C_r$ zmniejsza się o $(k+o(1))K_0\Delta$. Wobec tego dla zwycięskiego progu $C_*$ przy tym czasie (tu symbol lokalny) mamy
$$
 C_*\ge kL(q_-,\theta_*)(1-r/q_-)+c\Delta,\qquad
 p=\lfloor q_-(1-C_*/(kL(q_-,\theta_*)))\rfloor\le r .
$$
Ponadto $C_*=C_r(q_0)+O(\Delta)$ i $p=r+O(\Delta r/T)$. Pomocnicza wartość 0 nie wygrywa. Przy $k_c$ z $R_k(x)=x/2+O(x^2)$ wynika $x_*\gtrsim1/W$ oraz $x_*\to0$. Przy $k>k_c$ mamy $x_*\to\sigma_z$ z C §1. Oba przypadki dają $T x_*\to\infty$.

**Skok wciąż może być obecny.** Tutaj $\Delta\ll T^{-2}$, więc nie wolno twierdzić, że miara skoku znika. Dla $q=q_-$ i wybranego $p$ mamy przez (38.5)
$$
 \mathcal H(p,q)\le K\Delta rW/T,\qquad
 d_0(p,q)\le K'\Delta W/T+O(T/r)=o(\Delta).
$$
Pierwsza osłona wynika z $\mathcal H(r,q_0)\le0$ i ograniczeń pochodnych w paśmie, druga z (38.4), bo logarytm prefaktora jest $O(T)$. Przy każdym czasie z obu okien XCIII §3 mamy $\theta\ge\Delta/2$. Na dużej rzeczywistej półosi (38.3) odejmuje co najmniej $u\Delta/4$. Na ograniczonej części od $w_0$ działa stała strata z XXXVIII §1. Z (37.6) po scałkowaniu wynika wariacja $\le\exp(-c q\Delta)$, także gdy obydwa progi w zerze są dokładnie równe. To pozwala rozdzielić oba mechanizmy bez założenia przerwy między progami.

**Dwa czasy.** Dla $k_c$ rozwinięcie (89.7) pozostaje prawdziwe przy $C\to0$, ponieważ $g_\theta(0,0,0,0)=-1/k$, a $\partial_\theta\Im F_*\sim-2\sigma/k$ z (89.2). Dla $k>k_c$ stosujemy (81.2) ze ścisłym znakiem z (77.2) na karcie wewnętrznej. Z XCII i XCIII §3 po zaokrągleniu $p$ mamy te same luki między grupami, błąd potęgowy amplitudy oraz kontrolę jej pochodnej w oknie. Na karcie końca pomniejszenie prędkości do $q x_*/L$ jest dopuszczalne, bo $x_*\gtrsim1/W$. Dla pierwszego rodzaju grup ruch w oknie $q^{-1+1/32}$ daje co najmniej $c q^{1/32}/(TW)$ wobec $O(q^{o(1)}+\log q)$, dla drugiego w oknie $q^{a-1}\log^3 q$ co najmniej $c q^a T^2/W$ wobec $O(q^a T)$. Stąd (93.3) i obrót z kosztem $O(1/T)=o(\beta)$, $\beta\asymp x_*$. Przez (101.3) otrzymujemy przeciwne znaki ilorazu. Dla obu czasów używamy tej samej definicji macierzy odniesienia, rzeczywistej, ciągłej i nieosobliwej. Jeden $T_{p,2q_-}$ jest ujemny. Dziedziczenie z XXI §1 daje $m_f(r)>2q_-$. To kończy argument za (105.4).

**Co pozostaje do sprawdzenia.** Dowód używa wcześniejszych osłon dla całych dróg i wyboru czasu, nie tylko rozwinięć w siodle. Szczególnej uwagi wymagają wspólna deformacja po połączeniu grup z XCII, §3 CIV i jednostajność (105.5). Wzory nie obejmują dowolnego podciągu z $M\to0$ przy dodatnim $\limsup M$ ani wykładniczo gęstych grup bez dodatkowych założeń.
