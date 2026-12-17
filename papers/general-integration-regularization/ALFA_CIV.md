# Alfa CIV · kontur w punkcie krytycznym i kontrola dwóch połączeń

17 grudnia 2026 · [Punkty 2 i 8](STATUS.md#kolejnosc) · [Brzeg](ALFA_XC.md) · [Wnętrze](ALFA_C.md) · [Jądro](ALFA_CI.md) · [Porównanie progów](ALFA_CV.md) · [Test przy końcu](check_alfa_cvi.py)

**Projekt lematu.** Piszemy $k_c=1-2/\pi$, $T=\log r$, $q=r+O(r/T)$, $p,m=2q$ całkowite w paśmie (36.1), $C=kL(1-p/q)$, $S=(1-\theta)C$. Rozpatrujemy obie klasy z XCIX. Przy $k=k_c$ zniknięcie $C_*$ oznacza $\Gamma=\infty$ przez (89.5) i (99.6). W tym przypadku można równocześnie zachować skok (37.1) pełnej funkcji oraz karty (90.4) aż do $C\asymp1/\log T$. Nie używamy ścisłej nierówności $P(1-k)<1$ ani dolnego ograniczenia $S$ przez dodatnią stałą. Lemat zależy od osłon skalarnego siodła XLI i XXXVII oraz (101.2).

## 1. Usunięcie dalekich grup na osi

Przy $\theta\le\theta_c<1$ wybieramy stałe z XLI §§1–2, w tym $h_0,h_*,V_*$, a następnie dostatecznie małe $\rho_0>0$. Zatrzymujemy pierwszą wagę i **całe stałe grupy** o $u_n\le\rho_0 T$. Ten wybór nie zależy od $\theta,p,q$ na rozważanym przedziale. W szczególności nie zmienia się przy porównywaniu znaków. Ogon przenosimy w $w$ na $K+\varepsilon^5$ i odpowiednio przesunięte piony jak w XXXVII §1, w $x$ zostajemy na dodatniej osi bez interpolacji.

W (99.5) bierzemy $\gamma$ tak duże, by $(\gamma-1)\rho_0>4$. Dla $Y=\exp(L(\theta+(1-\theta)x)^k)$, $|Y|\le e^{2T}$, mamy dla każdej grupy ogona
$$
 K e^{u_n}|Y|\le\tfrac12 e^{\gamma u_n},\qquad
 \sum_{u_n>\rho_0 T}|e^{-A_nY}B_n(A_nY)|\le \exp(-r^{2}).
\tag{104.1}
$$
Na osi odpowiada temu odcinek ograniczonej długości, gdyż $L\sim T$ i $1-\theta$ jest oddzielone od 0. Dalej na osi stosujemy pierwotne wyrazy. Po sumowaniu modułów wystarcza $\exp(-cY)$ przez XXXV. Dla $Y>e^{2T}$ mamy $x\le C(1+\log Y)^{1/k}$, więc $q|\Re w|x+O(\log Y+T)\le cY/2$ na tej drodze. Całkowalność z zapasem wynika przez zmianę zmiennej na $\log Y$. W skończonej części drogi $D$ jest ograniczona z góry, na pionie z (36.4) wystarcza $\exp(O(q))|v|^{-2qs}$ z $qs\to\infty$. Otrzymujemy wariację $O(\exp(-r^{3/2}))$. Zamianę drogi robimy w momentach przed normalizacją, jak w XXXVII.

## 2. Przywrócenie skoku całej funkcji

Dla sumy zatrzymanej stosujemy (36.6) z tą samą interpolacją dla wszystkich wyrazów. Na dysku przy $X_c$ i pod wykresem (37.2), **włącznie z parabolą**, mamy $|\theta+(1-\theta)x|^k\le1-c_0$ dla pewnego $c_0>2\rho_0$ po zmniejszeniu $\rho_0$. Każdy zatrzymany parametr ma $\log(a_j/a_1)\le2\rho_0T$ dla dużych $r$. Wielomianowa liczba i wzrost współczynników dają osłonę $\exp(q^{1-\xi})$, $\xi>0$. Wystarcza w (36.7) i XXXVII §§2–4, gdzie ubytki na drogach są co najmniej odwrotnymi potęgami logarytmu po podzieleniu wykładnika przez $q$. Na prawo od $X_c$ pierwsza waga daje $M^\circ$ i błąd z XLI. Pozostałe dają karty z §3. W części od 0 do $X_c$ używamy paraboli z XXXVII zamiast rzeczywistego odcinka XC §1.

W samym skoku przy $\theta/(1-\theta)<B\varepsilon^2$ i $X_b\le x\le0$ mamy $|Y|\le\exp(O(L\varepsilon^{2k}))=q^{o(1)}$ na obu brzegach. Wstawiamy **pełne** $h_+$ w (37.1). Różnicę ogranicza (104.1), również dla zespolonych $Y$. Koszt $N_0^{-1}e^{c(t+(T_0-t)x)^k}$ jest wielomianowy, a na rzeczywistym promieniu $u\ge w_0$ mamy $e^{qux}\le1$ i (36.3) przy dużym $u$. Błąd pozostaje $O(\exp(-r^{3/2}))$ w wariacji. W szczególności nie trzeba kontrolować pierwszego niezerowego współczynnika Taylorowskiego zmiennych obcięć. Dla rzeczywistego skoku mamy (35.2), a z (99.4) na całym krótkim odcinku $|h_+|\le\exp(q^{o(1)})$. Zatem (37.5)–(37.6) i osłona pozostałej części działają bez zmiany. Błąd $(T_0 q^{-1/2})^k$ jest $O(q^{-1/10})$ także przy $k=k_c$.

## 3. Sprawdzenie (90.2) i (90.3) przy $C\downarrow0$

Używamy definicji $C_u,S_u,U,y,A,w_*$ z XC, $\sigma=u/L\le 2\rho_0$ i $y\gtrsim 1/L$. Stałe mogą zależeć od $\theta_c$. W (89.1) jedynym dodatkowym parametrem jest $h=1-\theta\ge1-\theta_c$. Analityczność na mniejszym otoczeniu z XLI daje (90.1) wraz z pochodnymi, bo różnica z granicą znika też przy $\sigma=0$. Dotyczy to ograniczonego $C\ge0$. Na początkowym pionie $a+\varepsilon^6+iv$ zachowujemy interpolację. W części nad końcem dekomponujemy całkę w $x$ przed deformacją dokładnie w stałym $x_\natural=1-h_*+ih_*$. Część do tego punktu, z pionem w $X_c$, zostaje na pierwotnej drodze w $w$. Jej łącznik ma na końcach odpowiednio ubytek $c\varepsilon$ przez (36.7) i stały ubytek przez $-v h_*$. Na odcinku pośrednim korzystamy z liniowości $\Re(wx)$ i osłony $\exp(q^{1-\xi})$. Na poziomym dojściu do $A+\varepsilon^6$ od prawej działa $\partial_{\Re w}(D+X_c\Re w)<-h_0/2$ przy końcu. Tylko część od $x_\natural$ zmienia drogę w $w$, w obszarze $\Im w\ge b$ omijającym biegun. Po tej zmianie jej krótki łącznik do (31.4) ma zapas $c h_*$ po zmniejszeniu $\rho_0$ jak w XC §3. To uzasadnia rozdzielenie także wtedy, gdy $a+D_*-\kappa(v-b)<0$. Nigdzie na tej ujemnej części nie stosujemy (36.7).

W skośnej części piszmy $D_*/y^2=\kappa+O(y^2+\varepsilon)$, $z=(v-b)/y^2$ i $W=z+i\kappa(z-1)$. Z $\varphi'(A+i\xi^2)=\xi D(\xi^2)$ z (89.1), $D(0)=1+O(\varepsilon)$, po całkowaniu dostajemy wyraz $\frac{2i}{3}W^{3/2}$ po podzieleniu fazy przez $y^3$. Z $-C_u$ pochodzi $\kappa(z-1)$ w części rzeczywistej. Błąd z dwiema pochodnymi jest $O_R(y^2+\varepsilon)$, bo $W$ omija 0 na $[0,R]$. Druga pochodna głównej części rzeczywistej to
$$
 -\tfrac12\Im\frac{(1+i\kappa)^2}{\sqrt W}<0 .
$$
Dla małego stałego $\kappa>0$ argument ilorazu należy do $[\tfrac32\arctan\kappa,2\arctan\kappa+\pi/4]\subset(0,\pi)$. Kierunek w $w$ to $i(1+i\kappa)$, więc pierwiastek z $(1+i\kappa)^2 S_u''$ w (90.4) ma wybór z dodatnią częścią rzeczywistą. Po zmianie zmiennej w (31.4) drugi pierwiastek jest kontynuacją od osi, gdyż argument $w(H'-H'')$ pozostaje oddzielony od ujemnej półosi i po uwzględnieniu kierunku kwadratowy spadek jest ścisły.

Dalej $\xi/y$ w (89.1) jest analityczne i przy $1/L=0$ rzeczywiste. Różnica $\varphi(w_*)-C_u(w_*)+C_u(A)$ dzieli się analitycznie przez $y^3$ przez kartę i (90.1). Przy $1/L=0$ ten iloraz jest czysto urojony. Stąd $|U+\Re C_u(A)|\le K\varepsilon y^3$. Na pionie przy $\tau=v-b$ mamy $|\Im C_u'|\le K\varepsilon y$. Razem z (101.1) daje to dla $\tau\ge R y^2$
$$
 \Re S_u(a+iv)-U\le
 \varepsilon\tau^{3/2}\big(-c_V+K R^{-1/2}+K R^{-3/2}\big).
\tag{104.2}
$$
Wybieramy $V_*$ przed $R$, następnie zmniejszamy $\rho_0$. Na powrocie poziomym przy $\tau=Ry^2$ mamy $\Re\varphi'\ge c\sqrt\tau$ z pierwiastka w sektorze $|\Re(w-A)|\le 2\kappa\tau$, a $|C_u'|\le2y$. Zwiększenie $R$ wystarcza. Poniżej końca w XC §4 używa się $y\gtrsim\varepsilon$ i $\varepsilon^6=o(y^3)$, powyżej $V_*$ używa się osłony XLI §2. Żadna z tych części nie wymaga $S$ oddzielonego od 0. Po przemnożeniu przez $q$ na początku (104.2) uzyskujemy ubytek co najmniej $c q/L^4$ względem siodła. Koszty $O(q^a\log q)$, $a<1/2$, albo $q^{o(1)}$ z XCIII są mniejsze. W oknach i przy odcięciach stosujemy XC §§4–5 z tą samą kolejnością całkowania. To kończy kontrolę nowego przypadku.

## 4. Połączenie dróg w C §2 dla $k>k_c$

Dla porównania zachowujemy tamtą macierz **pełną**. Przy $\theta\to0$ niech $z_L,z_H$ mają tę samą rzeczywistą współrzędną odpowiadającą $U_-$ i wysokości $P-\delta,P+H$ z C §2. Oznaczmy przez $I_J(z_1,z_2)$ całkę danej części szeregu na takim pionie przy ustalonym $w$, przed normalizacją. W dowodzie pozostawiamy całkę do $z_H$, dodajemy $I_{\rm all}(z_H,z_L)$ i idziemy od $z_L$ w prawo. Po deformacji skończonej części $J$ z $u_n\le d_* L$ wraz z pierwszą wagą początek daje $I_J(z_L,z_H)$. Mamy dokładnie
$$
 I_{\rm all}(z_H,z_L)+I_J(z_L,z_H)=I_{J^c}(z_H,z_L).
$$
Całki są legalne przez (99.3) na tym stałym dla danego $q$ odcinku. Zachowujemy tę samą drogę w $w$ aż do skasowania, bez szacowania tych dwóch składników osobno. Na pozostałym pionie $\log|Y|\le(1-d_*-\delta_1)L$ i $(\gamma-1)d_*>1-d_*$. W (99.5) ujemny wyraz dominuje z zapasem, a $\gamma d_*>1$ wystarcza do pochłonięcia normalizacji. Z kolei przy $z_H$ dla $J$ mamy $\Re(z+u_n)\le-cL$, więc lewy koniec leży poza każdym stałym oknem. Przy $\theta$ oddzielonym od 0 działa początek C §2 bez tego połączenia. To sprawdza orientację i kolejność rozdzielenia szeregu w C. Przy $\theta\to1$ w obu przypadkach używamy osobnej redukcji XXXVIII §4 dla pełnej funkcji.

**Kontrola skończona.** [Skrypt](check_alfa_cvi.py) korzysta z dokładnego potencjału z [testu XC](check_alfa_lxxxix_xc.py) dla $k_c$, $L=400,1600,6400$, $C=0,1/\log L,2/\log L$ i $\theta=0,0.04,0.5$. Dla każdego z trzech położeń $2/L,0.003,0.006$ porównuje dwie kwadratury oraz spadki na części skośnej i na pionie. Przypadek $C=0$ sprawdza samo przedłużenie lokalne poza pasmo (36.1).
