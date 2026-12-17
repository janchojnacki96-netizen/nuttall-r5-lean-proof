# Alfa XCV · ruch utrzymujący wysokość i nachylenie działania

17 grudnia 2026 · [Punkty 2 i 5](STATUS.md#kolejnosc) · [Skupienie](ALFA_XCIV.md) · [Znak](ALFA_XCVI.md) · [Test](check_alfa_xciv_xcvi.py)

**Cel.** Przy $N$ z (94.3) zachować wszystkie względne moduły w pierwszym przybliżeniu, a rozdzielić fazy. W całym rachunku współrzędną indeksu jest $x=u/\log Q$ z **nieruchomym** $Q$. W szczególności podczas różniczkowania nie poruszamy wag.

## 1. Dwie różne pochodne

Niech $q=Qe^\lambda$, $T=\log Q$. W (52.6) wstawiamy $\sigma=xT/L(q,\theta)$, $X=((1-\sigma)^{1/k}-\theta)/(1-\theta)$. Oznaczamy
$$
 J_\lambda=e^\lambda\frac{kT}2\Re F_*,\qquad
 P_\lambda=e^\lambda\Im F_* .
$$
Indeks $\lambda$ przy funkcji oznacza parametr. Przy zerze mamy dokładnie $J$ z XCIV. Dla małych $\lambda$ granice z ustaloną liczbą pochodnych wynoszą $e^\lambda G(x,C,\theta)$ i $e^\lambda\Phi(x,\theta)$ z dokładnością do składnika niezależnego od $x$ w fazie. Z $B'(X)=2il$ w granicy LII oraz $X_x=-Z^d/(kh)$ dostajemy
$$
 \Phi_x=-2l Z^d/(kh),\qquad \Phi_{x\theta}=\Phi_x l^2/h .
\tag{95.1}
$$
Tutaj $h=1-\theta$, $d=1-k$, $Z=(1-x)^{1/k}$. Dla $\Phi$ używamy jednej lokalnej gałęzi na całym prostokącie. Niezależność $\Phi_x$ od $C$ wynika z $p/q\to1$. Współczynniki zbieżności dla $J_\lambda$ wynikają z usunięcia $1/L$ w (52.6) oraz $L/T\to1$, również z pochodnymi po $\lambda,\theta$.

Na maksimum granicznym $G=0$, $C=B(x,0,\theta)$, przy stałym $C$ w pochodnej $H_x$ z (85.3) mamy
$$
 G_{x\theta}+G_{xC}H=vH_x,\qquad H=G_\theta/v .
$$
Potrzebujemy równocześnie
$$
 H_x\ne0,\qquad
 \mathcal L=G_x l^2/h-vH_x\ne0 .
\tag{95.2}
$$
Przy maksimum wewnętrznym $G_x=0$ i działa LXXXV §2. Przy maksimum obciętym $x=1/\Gamma$ jest stałe. Obie funkcje po podstawieniu $C=B(x,0,\theta)$ są rzeczywiście analityczne dla $0<\theta<Z$. Nie znikają tożsamościowo. Dla $a=Z-\theta\downarrow0$, z $l_x/l\sim -Z'/(2a)$ jak w LXXXV mamy
$$
 G_x\sim P Z^d Z' l/(2ha),\qquad
 vH_x\sim 3P Z^d Z' l/(4ha^2),\qquad l^2/h\sim 1/(2a).
$$
W pierwszym rachunku pochodna $-v_x C$ jest mniejsza o czynnik $O(1/v)$, podobnie jak w drugim pochodna składnika z $C$ po uwzględnieniu stałego $C$ podczas różniczkowania. Dwa wyrazy w $\mathcal L$ mają zatem stosunek dążący do $1/3$. Możemy wybrać dowolnie mały **stały** przedział $I$ z XCIV z obiema nierównościami ścisłymi i jednostajnymi. Nie wolno najpierw dokonać wyboru w (94.1), a potem odrzucić wybranego czasu. Warunki nakładamy na cały przedział przed tym wyborem.

## 2. Krzywa parametrów

Niech $(x_0,\theta_0,C_0)$ będą danymi z (94.2). Dla ciągłego $\lambda$ dobieramy $C(\lambda),\theta(\lambda)$ przez dwa warunki
$$
 J_\lambda(x_0,C(\lambda),\theta(\lambda))=b_0,\qquad
 \partial_x J_\lambda(x_0,C(\lambda),\theta(\lambda))
             =\partial_x J_0(x_0,C_0,\theta_0).
\tag{95.3}
$$
W tym wzorze $b_0$ jest kosztem wygrywającego indeksu w notacji XCIV, niezwiązanym ze stałą w $e^{b_0t^k}$. Pierwsze równanie ma pochodną po $C$ o granicy $-v$. Po eliminacji $C$ drugie ma pochodną po $\theta$ o granicy $vH_x$. Są oddzielone od 0 na mocy (95.2). Przez (85.2) każdy ciąg punktów początkowych ma dalszy podciąg z granicą we wskazanym zbiorze, $b_0\to0$. Twierdzenie o funkcji uwikłanej daje zatem wspólny promień i ograniczone pochodne do dowolnego ustalonego rzędu. W granicy w $\lambda=0$ mamy
$$
 C'=H\theta',\qquad \theta'=-G_x/(vH_x),\qquad
 \frac d{d\lambda}\partial_x P_\lambda
 \ \longrightarrow\ \Phi_x\left(1-\frac{l^2 G_x}{h v H_x}\right)\ne0.
\tag{95.4}
$$
Prawa strona jest liczona w punkcie granicznym podciągu. Na małym prostokącie wokół odpowiedniego miejsca ma stały znak. Dalej piszemy $J_\lambda(x),P_\lambda(x)$ po podstawieniu tej krzywej.

Z obu równań (95.3) i jednostajnej osłony trzecich pochodnych wynika
$$
 |J_\lambda(x)-J_0(x)|\le C|\lambda|(x-x_0)^2,\quad
 |\partial_\lambda J_\lambda(x)|\le C(x-x_0)^2 .
\tag{95.5}
$$
Zatem (94.2) zachowuje połowę zapasu dla małych $|\lambda|$. Przez (95.4) dla $|x_i-x_0|,|x_j-x_0|\le W$ fazy $\psi_i=Q P_\lambda(x_i)$ spełniają
$$
 |\psi_i'-\psi_j'|\ge cQ|x_i-x_j|,\qquad
 |\psi_i''-\psi_j''|\le C Q|x_i-x_j|.
\tag{95.6}
$$

## 3. Suma zespolona zamiast najsilniejszego składnika

Niech $\ell=Q^{-4\epsilon}$ z $\epsilon$ z XCIV. Dla $0\le\lambda\le\ell$ weźmy niezerowe zespolone amplitudy $a_i(\lambda)$ w przedziale $|x_i-x_0|\le W$, z
$$
 |a_i'|\le C Q^{2\epsilon}|a_i|.
$$
Mogą mieć różne znaki i dowolne proporcje. Niech $S_2=\sum_i|a_i(0)|^2$. Wtedy
$$
 \frac1\ell\int_0^\ell\left|\sum_i a_i(\lambda)e^{i\psi_i(\lambda)}\right|^2d\lambda
 =(1+o(1))S_2 .
\tag{95.7}
$$
Istotnie człony diagonalne zmieniają się względnie o $O(Q^{-2\epsilon})$. W pozostałych całkach stosujemy jedno całkowanie przez części z dzielnikiem $i(\psi_i'-\psi_j')$. Z (95.6) po podzieleniu przez długość wkład pary ma moduł co najwyżej
$$
 C\,|a_i(0)a_j(0)|/(\ell Q |x_i-x_j|).
$$
Ponieważ $2|a_i a_j|\le |a_i|^2+|a_j|^2$, wystarcza suma w **jednym wierszu**. Z uporządkowania i odstępu z XCIV wynosi ona po uwzględnieniu $\ell Q$ najwyżej $C Q^{\rho-1+4\epsilon}\log Q=o(1)$. Stąd (95.7). Istnieje więc $\lambda$ z sumą modułu $\ge \sqrt{S_2}/2$, przy sumie modułów składników najwyżej $2\sqrt{N S_2}$. Całkowanie dotyczy tylko skalarnych modeli z rzeczywistym $q,p$, jeszcze przed wyborem całkowitego poziomu. W [XCVI](ALFA_XCVI.md) sprawdzamy cenę zaokrąglenia.
