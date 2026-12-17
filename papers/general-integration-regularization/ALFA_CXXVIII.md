# Alfa CXXVIII · oddzielenie częstości przy nieregularnych kosztach

17 grudnia 2026 · [Założenia](ALFA_CXXVII.md) · [Powrót do znaku](ALFA_CXXIX.md) · [Test](check_alfa_cxxvii.py)

**Cel.** Przy $a=1$ w CXXVII musimy uzyskać dużą wartość dokładnej masy górnej dla pewnego rzeczywistego czasu. Nie istnieje tu założona z góry funkcja gładka interpolująca koszty.

## 1. Ruchome prostokąty

Definiujemy $I(\theta,a)$ jako dokładną sumę mas na prostokątach (122.1) wyznaczonych **przy aktualnych parametrach**, dla stałej listy $|x_i-s|\le h$, z wykładnikami $-D_i$ i znakami $\epsilon_i$. Używamy stałych $h_1,h_2,\kappa$. Drogi są parametryzowane po stałych przedziałach $t_1,t_2$. Dla zespolonego $\theta$ przedłużamy analitycznie tę formułę lokalną, włącznie z siodłami, jakobianem i $C_a$. Nie przedłużamy w ten sposób wyznacznika całej funkcji.

Dokładnie jak w CXXIII §2, lecz bez zmiany dróg, mamy
$$
 I(\theta,a)=q^{-1/2}\sum_i\epsilon_i A_i(\theta,a)e^{h_i(\theta)}.
$$
Na stałym małym zespolonym otoczeniu $I$ funkcje $A_i,1/A_i$ są ograniczone z dwiema pochodnymi po $\theta$. Istotnie po wyłączeniu pełnego działania w siodle pozostają dwie formy kwadratowe z ograniczonymi analitycznymi mnożnikami, o ściśle ujemnych częściach rzeczywistych po normalizacji odpowiednio przez $R$ i $q$. Zapas z LIII przechodzi na stałą małą grubość zespoloną przez ciągłość. Jakobian z $dy/du$ po podzieleniu przez $1/T$ jest analityczną jednostką. Dowód granicy przez dwie całki Gaussa jest jednostajny, a pochodne wynikają z Cauchy'ego na mniejszym otoczeniu. To sprawdzenie na **stałej** grubości jest potrzebne, nawet jeśli samej sumy będziemy używać tylko na grubości $O(1/T)$.

## 2. Prostowanie pochodnej po położeniu wagi

Niech $\theta_0,*$ będą z (127.4). Przy $a=1$ oznaczmy $F(x,\theta)=\mathcal P(x,\theta)/q$. Pochodna $\partial_\theta F_x(x_*,\theta)$ ma na małym odcinku wokół $\theta_0$ granicę $i\Phi_{x\theta}(s,\theta)$ z (95.1) z błędem $o(1)$ i moduł oddzielony od zera. Jej część rzeczywista jest $O(1/T)$ przez (79.2), również z ustaloną liczbą pochodnych. Dla $|t|\le t_0$ z małym **stałym** $t_0>0$ rozwiązujemy
$$
 F_x(x_*,\theta(t))=F_x(x_*,\theta_0)+it,\qquad \theta(0)=\theta_0 .
 \tag{128.1}
$$
Na mocy twierdzenia o funkcji odwrotnej na wspólnej karcie mamy ograniczone pochodne $\theta(t)$ do każdego ustalonego rzędu. Przy rzeczywistym $t$ dostajemy
$$
 |\theta(t)-\theta_0|\le C|t|,\qquad |\Im\theta(t)|\le C|t|/T .
$$
Dla drugiej osłony porównujemy z punktem na rzeczywistej osi, w którym zgadza się część urojona (128.1). Różnica części rzeczywistych wynosi $O(|t|/T)$, a odwrotność ma ograniczoną pochodną.

Na tej krzywej niech $P_i(t)=h_i(\theta(t))-h_*(\theta(t))$, $\Delta_i=x_i-x_*$. Wówczas po zmniejszeniu $t_0$
$$
 \begin{aligned}
 \Re P_i(t)&\le-c_4 R\Delta_i^2,\\
 P_i'(t)&=iq\Delta_i+O(q\Delta_i^2),\qquad
 |P_i''(t)|+|P_i'''(t)|\le C q\Delta_i^2 .
 \end{aligned}\tag{128.2}
$$
W pierwszym wierszu wyraz liniowy w różnicy od $t=0$ ma część rzeczywistą 0 przez (128.1). Przy rzeczywistym czasie $\partial_\theta\Re F_{xx}=O(1/T)$, na odcinku pionowym używamy ograniczenia pochodnej zespolonej i $|\Im\theta(t)|\le C|t|/T$. Zmiana reszty kwadratowej w części rzeczywistej kosztuje więc $O(|t|R\Delta_i^2)$. Stosujemy (127.4). Pozostałe osłony wynikają z analityczności i (128.1). Zmniejszając $h$ z góry zapewniamy $|P_i'|\ge q|\Delta_i|/2$ dla $i\ne *$.

## 3. Koszt rozdzielenia

Znormalizujmy sumę przez
$$
 U(\theta)=\frac{\sqrt q I(\theta,1)}{A_*(\theta,1)e^{h_*(\theta)}}.
$$
Weźmy gładkie $\chi\ge0$ o nośniku zwartym w $(-t_0,t_0)$ i całce 1. Dla $i\ne *$ dwukrotne całkowanie przez części przy użyciu $(e^{P_i})'=P_i'e^{P_i}$ daje
$$
 \left|\int\chi(t)\frac{A_i}{A_*}(\theta(t),1)e^{P_i(t)}dt\right|
 \le\frac{C}{(q|\Delta_i|)^2}.
 \tag{128.3}
$$
Używamy całej pochodnej zespolonej w mianowniku. Z (128.2) odwrotność $P_i'$ i jej dwie pochodne są $O(1/(q|\Delta_i|))$, zaś $|e^{P_i}|\le1$. Nie różniczkujemy osobno szybko zmieniającego się modułu.

Ustalmy dowolnie małe stałe $\zeta>0$. Na krzywej wkład wszystkich $D_i>\zeta R$ jest wykładniczo mały przy dużym $q$. Gdyby nie było stałej ujemnej luki po podzieleniu przez $R$, na podciągu mielibyśmy $\Re P_i/R\to0$, a więc $x_i-x_*\to0$ przez (128.2). Na tej krzywej $\Re\mathcal P_x=O(R)$, zatem $D_i/R=D_*/R+o(1)\to0$ z CXXVII §1. To sprzeczność. Liczba indeksów jest wielomianowa w $q$.

Wśród pozostałych znajduje się $*$ i dla każdej pary z (127.1) mamy
$$
 q|x_i-x_j|=R|u_i-u_j|\ge\frac{c_0R}{1+\zeta R}\ge\frac{c_0}{2\zeta}
$$
dla dużych $q$. Po uporządkowaniu w obie strony od $*$ suma (128.3) jest najwyżej $C'\zeta^2\sum_{j\ge1}j^{-2}$. Stała w (128.3) nie zależy od $\zeta$. Najpierw wysyłamy $q$ do nieskończoności, potem $\zeta$ do 0. Dostajemy
$$
 \int\chi(t) U(\theta(t))dt=\epsilon_*+o(1).\tag{128.4}
$$
Stąd gdzieś na krzywej $|U|\ge1/2$. W szczególności nie liczymy liczby wszystkich bliskich par.

## 4. Powrót na rzeczywistą oś

Na prostokącie $\Re\theta\in I$, $|\Im\theta|\le b_0/T$ z dostatecznie małym stałym $b_0$ mamy
$$
 \log^+|U(\theta)|=o(R)
 \tag{128.5}
$$
w sensie jednostajnej osłony górnej. Dla $x_i<s$ korzystamy z $\Re\mathcal P_x/R\ge c_5>0$, zachowanej po ruchu pionowym przy małym $b_0$, oraz $x_*\to s$, $D_*/R\to0$. Przy $x_i\ge s$ i $x_i-s\to0$ wystarcza $\Re\mathcal P_x=O(R)$. Powyżej $s$ o ustaloną stałą koszt przekracza $q^{1+\xi}$ z pewnym $\xi>0$. Osłony są jednostajne przy wyborach z §2 i dla $0\le\delta\le\delta_1$ przez ten sam argument zwartości co w (127.3). Liczba wyrazów wnosi $O(T)$ w logarytmie. Wybieramy $\delta\to0$ tak wolno, by również prawa strona (128.5) była $o(\delta R)$. W tym wyborze używamy osłony wspólnej dla wszystkich możliwych zwycięzców, zanim wybierzemy $\theta_0$ w (127.4).

Zmniejszamy $t_0$ z góry, aby krzywa była na wysokości najwyżej $b_0/(4T)$ i w zakresie $|\Re\theta-\theta_b|<d/3$. Gdyby na rzeczywistej osi $|\theta-\theta_b|\le 2d/5$ zachodziło $|U|\le\exp(-c_6\delta R)$ dla ustalonego $c_6>0$, w półdysku o promieniu $b_0/(2T)$ wokół rzutu punktu z (128.4) majoranta CXX §2 dawałaby $\log|U|\le-c_7\delta R$. Istotnie w punkcie o wysokości do połowy promienia udział średnicy jest oddzielony od zera. To przeczy (128.4).

W tym centralnym zakresie $H_*(\theta)\gtrsim\delta$ po odpowiednim ustaleniu tempa $\delta$. Dla jasności, porównujemy $\Re\mathcal P(x_*,\theta)/R-D_*/R$ z $\Re\mathcal P(s,\theta)/R$. Zapas wynika z (127.3) w $\theta_0$ i dodatniej dolnej granicy pochodnej. Jeśli $x_*\le s$, to $s-x_*+D_*/R=o(\delta)$. Jeśli $x_*>s$, mamy $x_*-s=o(\delta)$ przez spowolnienie $\delta$ względem największego dodatniego $x_i-s$ na karcie z $D_i\le R$, który jest $o(1)$ niezależnie od wyboru czasu. Wtedy również $D_*/R=o(\delta)$. To ostatnie spowolnienie można włączyć do poprzedniego wyboru. Na $|\theta-\theta_b|\le2d/5$ mamy $1-P(\theta)\ge9/25$. Biorąc dostatecznie małe $c_6$ i wracając od $U$ do $I$, uzyskujemy
$$
 \max_{\theta\in I}|I(\theta,1)|\to\infty .
$$
To jest odpowiednik (123.6) bez równomiernej siatki.
