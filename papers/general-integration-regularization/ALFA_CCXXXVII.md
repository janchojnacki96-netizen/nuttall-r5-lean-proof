# Alfa CCXXXVII · C6, obliczalny początek testu CLXII

17 grudnia 2026 · [Plan](PLAN_ABC_PO_CXCVIII.md) · [Dane](ALFA_CCXXXIII.md) · [Lokalne nierówności](ALFA_CCXXXI.md) · [Test rachunkowy](check_alfa_c6.py)

**Wynik w zakresie planu, projekt dowodu do audytu.** Dla skończonych danych [CCXXXIII](ALFA_CCXXXIII.md), w pasie (50.1), przy $|m-X_J|\le A_0$ i zejściu ze znanego $SR_r(g_{m+1})$, wystarczą następujące stałe. Po zaokrągleniu $K,A_0$ w górę do dostępnych całkowitych osłon przyjmujemy
$$
 \boxed{L_0=\max\{4A_0+26,\ 3(K+A_0)+9\},\qquad D=8A_0+52.} \tag{237.1}
$$
Algorytm §4 wyznacza z danych $F,I,K,A_0$ wystarczające $r_0$. Od tego rzędu wszystkie rozmiary $p<r-L_0$ przechodzą automatycznie. Dla $r-L_0\le p<r$ wystarcza pierwszy niezerowy wyraz wśród pochodnych rzędów 0–5 w zerze, a przy $p=r$ wystarczają dwa ustalone punkty $v=0,1$ oraz **co najwyżej cztery końcowe porównania w minimach wewnętrznych** po sprawdzeniu modelu. Okno czasu kończy się w $D/h$. Dla przykładu $K=A_0=1$ daje $L_0=30$, $D=60$.

Jest to konstrukcja matematyczna progu. Nie obliczono tutaj liczbowego $r_0$ dla przykładowego jądra. Osobną sprawą są lokalizacja minimów, porównania z modelem i rozpoznawanie dokładnej równości (C4–C5). Używamy wcześniejszych tożsamości geometrycznych i macierzowych projektu, zwłaszcza XVIII–XXV. Niezależna kontrola tych argumentów pozostaje otwarta.

## 1. Sprowadzenie do małych parametrów

Oznaczmy $T_h=\log(1/h)$ i $s_r=1-r/q$. Wszystkie reszty poniżej liczymy regułami Z, T, W z CCXXXIII. Dla $H_b=\log Z$ z (38.4), po wyjęciu potęg $s,h,q,L$ z prefaktora pozostaje dodatnia analityczna jednostka. W szczególności $u_*^{-1}/s$, $-D_0''(u_*)/s^3$ i $\kappa(u_*)/s^2$ mają niezerowe granice z CCXXXV §4 i (36.9). Otrzymujemy z (38.2)
$$
 q^{-1}H_b=2h-2s(\log(1/s)+1)+O_*((s+h)^2)+O_*(X/q).
$$
Ostatni koszt w tym wzorze dotyczy $h/(8T_h)\le s\le 2C_s h$. Przy stałym $p$ mamy $q\partial_q h=-h/(1+L(0))$, $q\partial_q s=1-s$. Przy stałym $q$ mamy $q\partial_p s=-1$. Różniczkowanie regularnych czynników przez T, a jawnych potęg wprost, daje
$$
 \partial_p H_b=2\log(1/s)+O_*(h+s+1/(qs)),\qquad
 \partial_m H_b=-\log(1/s)+O_*(h+s+1/(qs)).
$$
W drugim wzorze użyto pochodnej po $m=2q$ przy stałym $p$. Różniczkujemy analityczną resztę **przed** ograniczeniem jej modułu. Na całym wskazanym przedziale można przez W wymusić $\partial_p H_b\ge T_h$ oraz $-2T_h\le\partial_m H_b\le-T_h/2$, bo $T_h-\log(2C_s)\le\log(1/s)\le T_h+\log(8T_h)$.

Przy $p=r$ i $s=h/(2T_h),2h/T_h$ znaki $H_b$ są odpowiednio dodatni i ujemny. Po podzieleniu przez $2qh$ granice to $1/2,-1$, z błędami ograniczonymi przez $C((1+\log T_h)/T_h+h+X/(qh))$. Wybieramy próg W dający błąd $<1/4$. Oba równania na końce mają jedno rozwiązanie w $r<q<2r$ przez monotoniczność, a pochodna zapewnia jednoznaczność $X_b$ pomiędzy nimi. Przesunięcie $m$ o co najwyżej $K+A_0$ od $X_b$ zmienia $s$ o najwyżej $2(K+A_0)/r$ i względnie zmienia $h/T_h$ o co najwyżej $4(K+A_0)/r$ po zwiększeniu progu. Wymuszamy pierwszą zmianę mniejszą niż $h/(16T_h)$ i drugą mniejszą niż $1/8$ na $[r/2,2r]$ przez osłony $h$ z CCXXXIII. Wtedy na całym odcinku
$$
 h/(4T_h)\le s_r\le 4h/T_h,\qquad q\ge r,\qquad m\ge2r+4 .
$$
Ostatni warunek uzyskujemy zwiększając próg do $q h/(4T_h)>2$. Dla $s_r\le s\le C_s h$, $l=r-p$, dostajemy
$$
 Z(p,q)\le h^{l-3(K+A_0)} \tag{237.2}
$$
przez całkowanie obu osłon pochodnych, z $\sup T_{h'}\le3T_h/2$ na krótkim odcinku. Zwiększamy próg także do $s_r+(L_0+1)/q<C_s h$.

## 2. Osłony ostatniej wagi

Niech $H_j$ oznacza logarytm modułu z XLI §4, $\delta_p=-s$, $c_*=1+\pi(k-1)/2$. Z karty $w=A+i\xi^2$ w XVIII i T po wstawieniu $\delta_p=\varepsilon x$ mamy dla $x$ na stałym przedziale
$$
 U_j=2 B_j\varepsilon(\delta_p-\varepsilon-\tfrac\pi2(k-1)(1-\theta)\varepsilon)+O_*(\varepsilon^3).
$$
W $\mathcal Z_j$ wyłączamy $\varepsilon^2g'(w_{*,j})$ i $\varepsilon S_j''(w_{*,j})$. Oba czynniki mają niezerowe granice, podobnie stosunek amplitud z (41.2). Korekta $H_j-qU_j$ jest więc $O_*(X)$ i ma w zmiennych $x,\theta$ pochodne ograniczone przez $O_*(1+X)$ na $\theta\le\theta_1$. Przy $\theta=0$ rozwiązujemy równanie $H_j=0$ względem $\delta_p/h$ przy stałym $q$. Po podzieleniu przez $qh^2$ pochodna względem tej zmiennej ma granicę $2B_j$, a pominięty prefaktor i jego pochodna są $\le C X/(qh^2)$. Stosujemy T do samego $U_j/h^2$ i twierdzenie o wartości średniej do prefaktora. Z (25.5) otrzymujemy
$$
 \delta_j^0=c_*h+b_{k,B_j}h^2+O_*(h^3),\quad
 b_{k,B_j}=(k-1)(\pi/2-2\log 2)-\frac{\pi k(k-1)}2(\log 2-B_j/2).
$$
Wystarczy rozwinąć w otoczeniu $|x-c_*|\le1$ i wymusić $CX/(qh^2)<h^2$ przez W. Przy stałym $p=r$ pochodna $\partial_m H_J=-Bh+O_*(h^2+X/(qh))$. Analogicznie jak przy $X_b$ końce $p/q-1=h(c_*\pm1)$ znajdują się w $[r/2,2r]$ dla $q$, a znaki są przeciwne. Daje to właściwą gałąź $X_J$. Koszty $O_*(1/q)$ przy przesunięciu o $A_0$ włączamy do $O_*(h^3)$ przez W. Zatem
$$
 |H_J(r,q,0)|\le 2BA_0h,\qquad
 \delta_r=c_*h+b_{k,B}h^2+O_*(h^3),\qquad c_*=O_*(1/T_h).
$$
Ostatnia osłona wynika z granic na $s_r$ w §1. Dla $2\le j<J$ różnica $b_{k,B_j}-b_{k,B}$ jest co najmniej $\pi k_-(1-k_+)(B-B_j)/4>0$. Wymuszamy łączny błąd mniejszy od połowy tej luki razy $h^2$, a następnie $U_j(r,q,0)\le-c_j h^3$ przez dodatnią dolną granicę $\partial_{\delta_p}U_j\ge B_j h$ i $X/q=o(h^3)$ z W. Przy $J=2$ pomijamy cały test luki.

Dla $\theta\le\theta_1$, $s\le C_s h$ mamy $\partial_\theta\varepsilon=\varepsilon L/((1+L)(1-\theta))$. Przy stałych $p,q$ stosujemy T do reszty w zmiennej $x=-s/\varepsilon$, dla której $|\partial_\theta x|\le C_s/(1-\theta_1)$. Dostajemy
$$
 \partial_p H_j=2B_j\varepsilon+O_*(\varepsilon^2+X/(q\varepsilon)),\quad
 \partial_\theta H_j=
 \frac{2B_j q\varepsilon^2}{1-\theta}
 \left(-s/\varepsilon-2-\tfrac\pi2(k-1)(1-\theta)+O_*(\varepsilon+X/(q\varepsilon^2))\right).
$$
Nawias bez reszty jest najwyżej $-2+\pi(1-k_-)/2<-1/2$ dla $k_-$ bliskiego $k_c$. Aby objąć również szersze $I$, używamy $|c_*|<1/4$ po W z §1, co daje granicę $-3/4$. Wymuszamy moduł reszty $<1/4$. Wtedy $\partial_p H_j\ge B_j h$, $\partial_\theta H_j\le-B_j q h^2$. Dla wcześniejszych wag przenosimy w ten sposób spadek $q h^3$ na cały zakres, jeszcze raz pochłaniając koszt prefaktora. Dla ostatniej, przy $\rho=Bh$, otrzymujemy
$$
 H_J(p,q,\theta)\le \rho(2A_0-l-y),\qquad y=qh\theta . \tag{237.3}
$$
Po wymuszeniu $2BA_0h<\log 2$ otrzymujemy $|z_J|\le2$, $q U_J\le C X$. Dla $\theta\ge1/2$ wkład okien zespolonych zanika z obliczalnym spadkiem w wykładniku $\ge Bqh^2/4$, skok znika dokładnie przez $d<1$ z CCXXXV.

**Znak odniesienia.** Dla tych samych $p,q,k$ w $\theta=\theta_1$ mamy ścisły znak z CCXXXIV. W $1/2\le\theta\le\theta_1$ wymuszamy odległość ilorazu od 1 mniejszą od $1/2$ przez CCXXXV i CCXXXVI. Macierz odniesienia po podpisaniu jest rzeczywista, ciągła w $\theta$ (stałe $N$ w CCXXXV) i nieosobliwa na $[0,\theta_1]$. Zatem ma dodatni podpisany wyznacznik wszędzie. W zamrożonym modelu nieosobliwość z CCXXXVI dla rzeczywistych $v$ daje ten sam znak od $v=0$. Nie zakładamy znaku ilorazu przy $v=0$ dla pełnej macierzy.

## 3. Wstawienie do (231.1)

Na $0\le\theta\le1/2$ mamy $\varepsilon\le2h$. Z T w XVIII §3 i XLVII §2 otrzymujemy $\beta_s=B\varepsilon(1+O_*(\varepsilon))$, $t_+^2=1+O_*(\varepsilon)$, stąd $\beta_s\le3\rho$ i $|t_+^2|\le2$. Dla $y\ge1$ mamy $qu_*\theta/4\ge1/(8 C_s h^2)$ przez $u_*\ge1/(2s)$ dla parametrów w zerze. Z (235.2) i (237.2) po wymuszeniu $C<h^{-3}$ i $\exp(-1/(8C_sh^2))<h^{3(K+A_0)+9}$ dostajemy
$$
 Z_\theta\le h^{l-M},\quad M=3(K+A_0)+3,\qquad
 Z_\theta\le h^6\quad(y\ge1).
$$
Z (237.3) można wziąć w CCXXXI §4 $H=2A_0+1$, $c=1/2$, $c_b=1$, $Y=1$. Daje to (237.1). Dla $l>L_0$ lub $v\ge D/h$ działa (233.1) i ścisły zapas CCXXXI §4. Dla pozostałych rozmiarów przy zerze $\tau=T(u_*)\ge1/h$ przez $s/h\le 4/T_h+L_0/(qh)$ oraz $T(u_*)/u_*\to1$ z T. Przyjmujemy $M_1=M$.

**Część rzeczywista przesunięcia.** W karcie CLXII §3 $a_K=2(h+s)+O_*(h^2)$, $b=2+O_*(h^2)$. Z (19.2), $\Re I(2i)=1/2$ i (25.5) mamy
$$
 \Im D_{\rm loc}(0)=2h+s+O_*(h^2),\qquad
 \Im C_J'(w_*)=B(1-k)(\pi/2)h^2+O_*(h^3).
$$
Dokładniej pierwszy wyraz to $a_K/2+h$ z kosztem $O_*(h^2)$, drugi otrzymujemy różniczkując $h w\int_0^B H'(z_j)\,dj$. Z $\xi D_{\rm loc}(\xi^2)=C_J'(w_*)$ i $\Re\xi=Bh+O_*(h^2)$ po podzieleniu przez $B h^2$ dostajemy
$$
 \frac{\Re\zeta}{2Bh^2}=1+c_*+s/h+O_*(h),\qquad
 \frac{\Im\zeta}{2Bh}=1+O_*(h).
$$
W tym miejscu mamy nawet $c_*+s/h=O_*(h+L_0/(qh))$ z §2. Wymuszamy błędy ilorazów względem 1 mniejsze niż $1/2$. W szczególności $h\rho\le\Re\zeta\le3h\rho$. W zamrożonym modelu $\varepsilon=h$. Wymuszamy $\beta_s/\rho\in[1/2,2]$, $|\log(t_+^2)|<1/100$ stosując małą gałąź, oraz
$$
 |\log|z_J||+|\log|t_+^2||+3BhD<1/12.
$$
Tutaj $|\log|z_J||\le Bh(2A_0+3L_0)$ przez górną granicę $\partial_p H_J\le3Bh$ w zerze. Wystarcza to dla obu $0.9\le R_j\le1.1$ na $[0,D/h]$. Czynnik łączący iloraz z wyznacznikiem jest dodatni i gładki, bo mianownik pochodzi ze skończonej drogi. Osłony na resztę i pięć pochodnych dostarcza (236.2).

## 4. Algorytm wyznaczania rzędu

W każdym kroku zapisujemy próg w zmiennej $X=\log q$ i bierzemy maksimum z poprzednimi. W warunkach zawierających $r/2\le q\le 2r$ wymagamy początku od $r/2$. Nie używamy podciągów ani testu znaku rosnących wyznaczników przy szukaniu stałych.

| Krok | Operacje i wynik |
|---|---|
| 1 | [CCXXXIII §§1–2](ALFA_CCXXXIII.md). Wyznaczyć indeks, osłony współczynników i przedział $I$. Z $K,A_0$ policzyć (237.1), $M$ i (236.2). |
| 2 | [CCXXXIV §1](ALFA_CCXXXIV.md). Wyznaczyć $R_t,\delta_t,C_0,R_p,K_p,\lambda_0,E$. Dla nich [CCXXXIII §3](ALFA_CCXXXIII.md) daje karty i $V_0,C_\infty$. |
| 3 | CCXXXIV §§2–3. Kolejno dobrać $V_2,b_*,K_0$, potem $V_1,M_0,\theta_1,C_s$. Zastosować [CCXXXVI §1](ALFA_CCXXXVI.md) z $v=0$ dla dwóch pełnych dróg. |
| 4 | §§1–2 powyżej. Policzyć osłony T dla $-s/\varepsilon\in[-2C_s,0]$ i lokalnych przedziałów progów. Wymusić zapasy dla $X_b,X_J$, wcześniejszych wag, (237.2) i (237.3). |
| 5 | [CCXXXV](ALFA_CCXXXV.md). Wybrać prostokąt, wysokość, obcięcie, kierunki i okna. CCXXXVI §§1–2 z $v=0$ daje osłonę ruchomą. Dodać (233.1) i pierwszą część §3. Maksimum dotychczasowych progów oznaczyć $X_{\rm out}$. |
| 6 | Dla $l\le L_0$ zastosować drugą część §3 i CCXXXVI z $D$ z (237.1). Najpierw policzyć koszt $q^{C'}$ poza oknami, potem wymusić odpowiednią dokładność CCXXXV przez W. Maksimum z progami kroku 5 oznaczyć $X_{\rm in}$. |

Zapisujemy $Q_{\rm out}=2^{2\lceil X_{\rm out}\rceil+2}$ i analogicznie $Q_{\rm in}$, używając wymiernych górnych ograniczeń. Obie liczby są **wynikami** poprzednich kroków. Wybieramy $n_*$ przez końcowe nierówności [CCXXXI §4](ALFA_CCXXXI.md) przy $h=1/n_*$, z $a=\min(1/5,k_-/2)/2$, $M_1=M$. Wystarczy podwajać $n_*$ z rosnącą precyzją i wymuszać ścisłe nierówności. Z dowolnym całkowitym $A_1>\max(1,a_1)$ zwracamy
$$
 \boxed{r_0=2\max\{Q_{\rm out},Q_{\rm in},
 A_1 n_*\,2^{2\lceil n_*/k_-\rceil+2}\}.} \tag{237.4}
$$
Użyliśmy $2\log 2>1$. Można zwrócić zapis potęgowy. Dla $r\ge r_0$ spełnione są wszystkie nierówności (231.1), dodatkowy warunek rozdzielenia (231.2) i hipotezy (231.3). Nie trzeba zakładać znanych liczbowo początków XLVII ani CXIII. Lokalne wnioski [CCXXXI §§1–3](ALFA_CCXXXI.md), zejście [CLIII](ALFA_CLIII.md) i kryterium [LXVII](ALFA_LXVII.md) dają tezę. Dla $p<r$ wystarcza pierwsza część dowodu CLIII oparta na (141.2), bo wyższy poziom ma już żądane znaki do $r$. Test niższych rozmiarów nie wymaga szukania ich wewnętrznych minimów. Przy rozmiarze $r$ sprawdzenie modelu oraz lokalizacja punktów mogą wymagać dodatkowych operacji.

**Granice wniosku.** Warunek (50.1), okno $A_0$, znany sukces wyższego poziomu i zadeklarowana reprezentacja danych są istotne. Próg (237.4) nie wskazuje najniższego użytecznego rzędu. Przy współczynnikach danych wyłącznie przez przybliżenia nie wnioskujemy automatycznie pierwszego niezerowego indeksu. [Skrypt](check_alfa_c6.py) kontroluje rachunek i końcową część algorytmu, nie implementuje wszystkich pokryć i osłon konturowych.

## 5. Sprawdzenie rachunku

Dla $F(v)=e^{-e^v}+e^{-4e^v}$, $I=[1/3,2/5]$, $K=A_0=1$, mamy $n=1$, $B=\log4$, $M=9$, $\alpha=1/12$. [Skrypt](check_alfa_c6.py) metodą podwajania z wymiernymi osłonami dostaje $n_*=262144$. Przy $A_1=2$ trzeci wyraz maksimum w (237.4) ma postać $524288\cdot 2^{1572866}$. Pokazuje to koszt konserwatywnych marginesów już w samym końcowym kroku. Pozostałe dwa wyrazy muszą zostać policzone osobno przed podaniem liczbowego $r_0$.

Test obejmuje 1681 par szerokości, 46 sprawdzeń końcowych osłon, 80 testów zaokrąglenia na przykładowych progach, 349524 słowa etykiet w rozwinięciu Fredholma i 21 współczynników Leibniza. Dodatkowo sprawdza numerycznie 18 tożsamości całkowych dla nowego prostokąta i pionu z (235.1), także przy punkcie rozgałęzienia wewnątrz ujemnego odcinka. Osobno w 72 próbach obliczono parametry siodła z równań końców i karty przez kwadraturę po prawym półokręgu. Przy $w=a+b e^{it}$ miarą średniej jest $e^{it/2}\,dt/(\pi\sqrt{2\cos t})$ dla $-\pi/2<t<\pi/2$. Zastosowano $t=\pi(1-u^2)/2$ w górze i odbicie w dole. Porównano $\Re\zeta/(2Bh^2)$ z $1+c_*+s/h$ przy $h$ od $10^{-3}$ do $10^{-6}$ oraz $\Im\zeta/(2Bh)$ z 1. Próby sprawdzają składowe wzorów, bez założenia (50.1). Ich wynik nie zastępuje jednostajnych osłon §§1–4.
