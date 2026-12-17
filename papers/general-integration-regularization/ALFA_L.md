# Alfa L · zaokrąglenie przy zbliżeniu progów

17 grudnia 2026 · [Punkty 4 i 7](STATUS.md) · [Wspólna macierz](ALFA_XLVII.md) · [Testy](check_alfa_l.py)

**Projekt dowodu.** Przyjmujemy [XLVII](ALFA_XLVII.md), w szczególności (47.5) wraz z kontrolą błędów. Rozpatrujemy ustaloną sumę skończoną i wykładniki $k=k(r)$ w przedziale z tamtej notatki. W tej pracy zakładamy

$$
|X_J(r,k)-X_b(r,k)|\le K
\tag{50.1}
$$

z dowolnym stałym $K$. Według (47.8) jest to obszar blisko ruchomego przecięcia. W nim oba wkłady mogą wpływać na to samo zaokrąglenie.

## 1. Reguła z fazą i parzystością

Piszmy $X=X_J(r,k)$, $B=\log(a_J/a_1)$, $Y=\pi/B$, $e_0=e(X/2)$,
$\Theta_0=\Theta_J(r,X/2,0)$ w notacji (47.4) z argumentami w kolejności $(p,q,\theta)$. Niech

$$
\tau_0=\frac{(\Theta_0-\pi)\bmod 2\pi}{2B}\in[0,Y),\qquad
\Delta=\operatorname{dist}(\Theta_0,\pi+2\pi\mathbb Z).
$$

Wybieramy $p_*\in\{r-1,r\}$ o $(-1)^{p_*}\sigma=-1$ jak w XXXVIII. Oznaczmy

$$
W=\max\{X+1-2\tau_0,\ X_b(p_*,k)\}.
$$

Istnieją stałe $C_0,C_1$ zależne od sumy i $K$ takie, że dla $\Delta\ge C_0 e_0$ i dużych $r$

$$
\boxed{ W-\eta<m_{f_k}(r)\le\lceil W+\eta\rceil,\qquad
\eta=C_1\left(e_0+\frac{1}{(1+(\Delta/e_0)^2)\log(1/e_0)}\right). }
\tag{50.2}
$$

W szczególności poza odległością $\eta$ od liczb całkowitych mamy dokładnie $\lceil W\rceil$. Przy $\Delta$ oddzielonym od zera wystarcza $\eta=O(e_0)$. Zawsze w zakresie (50.2) zostają najwyżej dwie sąsiednie możliwości. W obliczeniu $W$ istotna jest zamiana $r$ na $p_*$ tylko przy progu skoku. Dla małego $\Delta$ podajemy niżej osobny test, także przy $\Delta=0$.

## 2. Test lokalny, w tym przy trafieniu w nieparzystą wielokrotność pi

Weźmy dowolne stałe $A_0>0$ i całkowite $m$ z $|m-X|\le A_0$. Ustalmy

$$
q=m/2,\quad e=e(q),\quad a=m-X,\quad l=r-p,\quad l_*=r-p_*,\quad
\theta=y/(qe),\quad \Theta_m=\Theta_J(r,q,0).
$$

Wystarczy rozpatrywać $0\le l\le L_0$ dla dostatecznie dużego stałego $L_0=L_0(F,K,A_0)\ge3$. Niech $Z_l=\exp H_b(r-l,q)$ oraz

$$
\begin{gathered}
u_\Omega=(\Theta_m-\Omega)/(2B),\quad\Omega\in\pi+2\pi\mathbb Z,\qquad
R=\frac{2|\cos(\Theta_m/2)|}{B e},\quad E=1+R^2,\\
N_l=(a+2l)^2+R^2-1,\\
P_l=\min_{\Omega}\left\{(a+2l+2\max(0,u_\Omega))^2+
\frac4{e^2}\min(0,u_\Omega)^2-1\right\},\\
D_*=\frac{N_{l_*}-Z_{l_*}N_{l_*+1}}{E(1+Z_{l_*})}.
\end{gathered}
\tag{50.3}
$$

Do rozstrzygnięcia nierówności w otoczeniu zera wystarczą $-1\le u_\Omega\le A_0+2$, bo pozostałe wyrazy przekraczają 1 dla dużego $r$. Zatem liczba badanych trafień jest ograniczona niezależnie od rzędu.

**Twierdzenie L.1.** Dla odpowiedniej stałej $C$ i wszystkich dużych $r$ zachodzą implikacje

$$
\begin{aligned}
\min(D_*,P_0,\ldots,P_{L_0})>C e
 &\ \Longrightarrow\ m_{f_k}(r)\le m,\\
\min(D_*,P_0,\ldots,P_{L_0})<-C e
 &\ \Longrightarrow\ m_{f_k}(r)>m .
\end{aligned}
\tag{50.4}
$$

Wewnątrz pasa błędu nie rozstrzygamy znaku. Minima $P_l$ badają możliwość ujemnego testu poza bardzo krótkim odcinkiem od zera. W $D_*$ drugi składnik wykorzystuje **następny** indeks $l_*+1$. Poniżej wyprowadzamy tę zmianę z dopełnienia Schura.

## 3. Rozdzielenie dwóch zakresów czasu

Używamy tylko $0\le\theta\le1/2$ i pasma (36.1), bo pozostałe rozmiary i czasy obsługuje XLVII §1. Z (50.1) i (38.5) dla ograniczonych $l$ mamy $s=1-p/q\sim e/\log(1/e)$, $Z_l\le e^{-C_2}$ dla pewnego $C_2$ (ujemny wykładnik oznacza potęgę małego parametru). Ponadto

$$
 Z_{l+1}/Z_l=s^2(1+o(1)),\quad
 H_J=-Be(a+2l+2y)+O(e^2),\quad
 \Theta_J(r-l,q,0)=\Theta_m+O(e^2),
\tag{50.5}
$$

gdzie rozwinięcie $H_J$ dotyczy ograniczonych $y$. Pierwszy wzór wynika z pełnej pochodnej po $p$ w (38.5), drugi z XLI §4, trzeci z $\partial_p\Theta_J=O(e^2)$ tamże. Mamy także $\partial_y\Theta_J=-2B+O(e)$ dla ograniczonych $l,y$, $\Theta_m=\Theta_0-Be_0 a+O(e_0^2)$.

Zwiększmy $L_0$ tak, by $Z_{L_0}\le e^6$ i $|z|\le\exp(-10Be)$ dla $l\ge L_0$ przez (50.5), monotoniczność (38.5) i (47.4). Tu $z=\exp(H_J+i\Theta_J)$. Dla $\theta\le1/2$ mamy $\beta_s\le3Be$, zatem $Q(z)\gtrsim e^2$ przez $|1+z|\ge1-|z|$. Drugi wyraz (47.5) jest $O(e^6)$. Odtąd $l$ jest ograniczone.

**Warstwa przy zerze.** Niech $u_*$ oznacza maksimum z (38.2) przy $\theta=0$ dla danego $p,q$, a $v=q u_*\theta$. Ustalamy dużą stałą $M$. W obszarze $0\le v\le M\log(1/e)$ mamy

$$
y=e v/u_*=O(e^2),\qquad
Z_\theta=Z_l\exp(-v)(1+O(e)).
\tag{50.6}
$$

Uzasadniamy drugie oszacowanie dla masy z (38.6). Na oknie $|u-u_*|\le q^{-2/5}$ przesunięcie $-\rho=-\theta/(1-\theta)$ w (37.5) wnosi $-qu\rho=-v+O(q^{-2/5}(1+v)^2)$ w wykładniku. Ucięcie po przesunięciu zachowuje cały odcinek długości $q^{-1/2}$, bo $\rho=o(e^2)$ i drugi koniec jest w odległości porównywalnej z $e^2$. W (38.3) zmiana $q(D_\theta-D_0)$ jest co do modułu $O(qe\theta)=O(e^2)$ przez analityczne współczynniki (36.3) przy stałym $s$ i $L(\theta)-L(0)=O(\theta)$. Pozostałe czynniki zmieniają się względnie o $O_{\log}(\theta)$ jak w XXXVIII §3. Błędy potęgowe w $q$ są mniejsze od każdej ustalonej potęgi $e$, również po podzieleniu przez $\exp(-v)$ w badanym zakresie. To daje (50.6).

Gdy $v\ge M\log(1/e)$, (38.3) na oknie daje zanik co najmniej $\exp(-v/4)$ względem osłony w zerze, z ewentualną stałą potęgą $\log q$. Jeśli skok znika, wkład jest zerowy. Wybieramy $M$ tak, by cały składnik skoku w (47.5) był $O(e^6)$ w tym drugim zakresie. Przy dużych $y$ wystarcza teraz (47.4), tak jak dla dużego $l$.

**Dwa kwadraty w warstwie.** Z prawej gałęzi w XLVII §2 mamy $h(w_+)=B e/2+O(e^2)$, bo $w_+=A+i\xi_*^2$, $\xi_*=B e+O(e^2)$ i $h=\xi_*/\sqrt{2b+\xi_*^2}$ w górnej karcie. Znak wynika z dojścia pionowo z góry. Mamy $h(u_*)=1+O(s)$, a więc

$$
t_+^2=1-2Be+O(e^2).
$$

Wstawiamy to do $Q(z)=(1-|z|)^2+4|z|\cos^2(\Theta_J/2)-\beta_s^2 |z|^2$. Różnica faz względem $\Theta_m$ jest $O(e^2)$ przez (50.5)–(50.6). Koszt zmiany kwadratu cosinusa po podzieleniu przez $(Be)^2$ to $O(e R+e^2)$. Stąd w całej warstwie

$$
\frac{Q(z)}{(Be)^2}=N_l+O(e E),\qquad
\frac{Q(t_+^2z)}{(Be)^2}=N_{l+1}+O(e E).
\tag{50.7}
$$

Po podzieleniu ilorazu wyznaczników z (47.5) przez $(Be)^2 E(1+Z_l\exp(-v))$ zostaje

$$
\frac{N_l+(-1)^p\sigma Z_l\exp(-v)N_{l+1}}
 {E(1+Z_l\exp(-v))}+O(e).
\tag{50.8}
$$

Główny wyraz jest funkcją ułamkowo liniową w $\exp(-v)\in[0,1]$. Do kontroli znaku wystarczają dwa końce.

## 4. Test poza warstwą i dowód (50.4)

Dla ograniczonych $l,y$ ewentualny niedodatni test poza warstwą wymaga $|\Theta_J-\Omega|=O(e)$ przez pierwszy kwadrat w (47.5). Wówczas po podzieleniu przez $(Be)^2$ otrzymujemy

$$
(a+2l+2y)^2+\left(\frac{\Theta_J-\Omega}{Be}\right)^2-1+O(e).
$$

Gdy $u_\Omega\ge0$, mamy $y=u_\Omega+O(e)$, a druga współrzędna może zostać wyzerowana przez zmianę $y$ o $O(e)$. Jeśli punkt trafienia wypadnie przed początkiem drugiego zakresu, używamy samego początku $y=M e\log(1/e)/u_*=O(e^2)$. Wtedy $u_\Omega=O(e^2)$, bo błąd fazy w zerze jest $O(e^2)$, a pochodna po $y$ jest oddzielona od zera. Pozostały błąd drugiej współrzędnej jest $O(e)$. Gdy $u_\Omega<0$, możliwe są tylko $|u_\Omega|=O(e)$ i $y=O(e)$. Faza maleje, więc najmniejszy kwadrat drugiej współrzędnej wynosi $(2u_\Omega/e)^2+O(e)$, osiągalny z tą dokładnością na początku drugiego zakresu. Pierwszy kwadrat zmienia się o $O(e)$. To daje obie implikacje z $P_l$ dla drugiego zakresu, również gdy najbliższa faza jest tuż za brzegiem.

Jeżeli $P_l>C e$, to $N_l/E$ ma dodatni zapas co najmniej $c C e$ dla dużych $r$ i odpowiednio dużego $C$. Dla $R$ dużego wystarcza $N_l/E\ge1/2$. Przy ograniczonym $R$ bierzemy najbliższą $\Omega$. Wtedy $u_\Omega=O(e)$, $R^2=(2u_\Omega/e)^2+O(e^2)$, więc $N_l\ge P_l-O(e)$. Dla $l=L_0+1$ sam pierwszy kwadrat wystarcza.

W (50.8) korzystny znak skoku daje teraz ścisłą dodatniość. Przy $l=l_*$ wystarczy $D_*>Ce$ przez kontrolę końców. To ostatnie ograniczenie wymusza też $Z_{l_*}=O(1/e)$, bo $N_{l_*+1}/E\gtrsim e$ i $N_{l_*}/E$ jest ograniczone. Przy dalszych niekorzystnych znakach $l\ge l_*+2$ mamy $Z_l=O(e^3)$ przez (50.5). Wystarcza już pierwszy wyraz. W ten sposób przy dużym $C$ wszystkie testy są ściśle dodatnie. Odwrotnie, przy $D_*<-Ce$ bierzemy $v=0$ i $l=l_*$. Przy $P_l<-Ce$ wybieramy punkt drugiego zakresu jak wyżej. W obu przypadkach istnieje ściśle ujemny test. [XXI §1](ALFA_XXI.md) kończy dowód (50.4).

## 5. Dowód (50.2)

Rozważamy tylko $m=\lceil W+\eta\rceil$ i $m=\lfloor W-\eta\rfloor$. Możemy ustalić $A_0$ zależne od $K,Y$, bo $X_b(p_*,k)-X_b(r,k)=O(1)$ i $\eta=o(1)$. Przy dostatecznie dużym $C_0$ w warunku $\Delta\ge C_0 e_0$ zachodzą trzy fakty.

1. Pierwsza nieujemna wartość $u_\Omega$ to $\tau_0+O(e)$, bez przeskoczenia przez zero. Ujemne wartości mają $4(u_\Omega/e)^2$ dowolnie duże przez dobór $C_0$.
2. Dla $l=l_*,l_*+1$ mamy $N_l/E=1+O(1/E)$ i $E\asymp 1+(\Delta/e_0)^2$. Możemy zapewnić $N_l/E\ge1/2$.
3. Z (47.3) mamy $\log Z_{l_*}=-(m-X_b(p_*,k))(\log(1/e_0)+O(\log\log(1/e_0)))$ przez twierdzenie o wartości średniej.

Dla górnego $m$ pierwszy kwadrat w $P_l$ dla każdego nieujemnego trafienia ma podstawę co najmniej $1+\eta-O(e)$. Dla testu $D_*$ wystarcza porównać $-\log Z_{l_*}$ z $\log(N_{l_*+1}/N_{l_*})=O(1/E)$ i dodać zapas rzędu $e$. Rzeczywiście $D_*$ ma wtedy znak tej różnicy, a moduł porównywalny z mniejszą z 1 i wartości bezwzględnej różnicy. Wybór dużego $C_1$ daje pierwszy wiersz (50.4).

Dla dolnego $m$, gdy maksimum w $W$ wyznacza skok, ten sam rachunek z odwrotnym znakiem daje $D_*<-Ce$. Gdy maksimum wyznacza siodło, dla $l=0$ i pierwszego trafienia mamy $-\eta-O(e)<a+2u_\Omega\le1-\eta+O(e)$. Zatem $P_0<-Ce$ przy odpowiednim $C_1$. To dowodzi (50.2).

**Do audytu.** Istotne miejsca to względny błąd (50.6), gałąź pierwiastka w (50.7), pochodna fazy na prawym brzegu oraz dobór stałych dla dużych $l,y$. [Skrypt](check_alfa_l.py) sprawdza rachunek modelowy, łącznie z przypadkami obu znaków skoku. Brakuje efektywnych stałych dla konkretnych rzędów, rozstrzygnięcia równości i kontroli liczby trafień w pas błędu przy zmiennym $k$.
