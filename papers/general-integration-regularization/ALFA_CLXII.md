# Alfa CLXII · pięć pochodnych na brzegu i najwyżej cztery minima wewnętrzne

17 grudnia 2026 · C · [Rozwinięcie](ALFA_CXIII.md) · [Monotoniczność](ALFA_CXIV.md) · [Zejście](ALFA_CLIII.md)

**Projekt kryterium w (50.1).** Przyjmujemy dane CXIV i schodzimy z poziomu $m+1$ o znanym $SR_r$ do $|m-X_J|\le A_0$. Dla każdego dostatecznie dużego $r$ wystarczy następująca lista końcowych porównań, także przy remisach.

- Dla $r-L_0\le p<r$ badamy znak pierwszej niezerowej pochodnej $T_{p,m}^{(j)}(0)$ wśród $0\le j\le5$. Musi być dodatni. Mniejsze rozmiary przechodzą automatycznie.
- Dla $p=r$ wymagamy nieujemności przy $v=0,1$ oraz w co najwyżej dwóch lokalnych minimach na $(0,1)$ wskazanych poniżej. Poza tym odcinkiem potrzebne są najwyżej dwa dalsze porównania w wewnętrznych minimach po wstępnym sprawdzeniu modelu.

Liczby dotyczą końcowych testów dokładnego wyznacznika. Wyznaczenie przedziałów monotoniczności, znajdowanie zer i porównania pomocnicze z modelem są osobnymi operacjami. Nie ma gwarancji rozpoznania zera w arytmetyce przybliżonej.

## 1. Brzeg

Na $[0,1]$ piszemy $\mathcal F$ jak w (113.1). Przy $\delta(0)\le\pi/4$ z (114.2) funkcja $e^{\tau v}\mathcal L\mathcal F/V$ ma ściśle dodatnią pochodną również przy zerze, bo $\tau H+H'>0$. Gdyby zerowały się wszystkie pochodne od 0 do 5, to $\mathcal L\mathcal F$ i jej pochodna znikałyby w zerze, co jest niemożliwe. Przy $\delta(0)>\pi/4$ z CXIV §3 albo wartość jest różna od zera, albo $\lambda<0$ i $(\partial_v+\tau)\mathcal F(0)>0$. Przejście do $T_{p,m}$ zachowuje rząd i znak pierwszego niezerowego wyrazu przez dodatni czynnik odniesienia i dodatnią skalę czasu. Stosujemy CLIII dla niższych rozmiarów.

Wystarczają momenty z CXLII o indeksach od $m-2r+2-5$ do $m$, gdyż $m-2r\to\infty$. W macierzy podpisanego wyznacznika po wyłączeniu znaków wierszy i kolumn wstawiamy wielomiany $\sum_{j=0}^5(-1)^j a_{m-i-l-j}t^j/j!$ i liczymy wyznacznik modulo $t^6$. Dla rozmiaru $r$ przy $\delta(0)>\pi/4$ wystarcza na tym odcinku test w zerze z CXIV §3. W przeciwnym przypadku $\mathcal F'$ ma najwyżej cztery różne zera, więc najwyżej dwa przejścia z minusa na plus. Zera bez zmiany znaku nie są potrzebne.

## 2. Wybór najwyżej dwóch późniejszych minimów

Dla $p=r$ używamy $a=m-X_J$ jak w L. W $[1,D/e]$ rozważamy składowe $\delta(v)\le\pi/4$ z CXIV. Na ich końcach poza $1,D/e$ znak jest dodatni z zapasem. W $D/e$ mamy ścisły znak po zwiększeniu $D$ jak w CXIV §1. Punkt 1 badamy osobno. Poza składowymi znak jest dodatni. Niech $G=A_1+\lambda e^{-\tau v}A_2$ i $b$ będzie jego minimum na danej domkniętej składowej. Z (113.1) przy $b>q^{-\alpha}$ pomijamy ją, przy $b<-q^{-\alpha}$ odrzucamy poziom. Na pozostałych składowych obie funkcje $G,\mathcal F$ mają drugą pochodną $\ge c e^2$ przez CXIV §2. Jeżeli dokładne minimum wypada na końcu, było już zbadane. W przeciwnym razie w jedynym punkcie wewnętrznym $v_*$ z $\mathcal F'=0$ zachodzi
$$
 |\mathcal F(v_*)|\le 2q^{-\alpha}.
$$
To wynika z porównania minimów, niezależnie od położenia minimum modelu.

Z (113.1) i zaniku skoku mamy $\sin\phi(v_*)=O(e^2)$. Istotnie w pochodnej $A_1$ składnik z $\sin\phi$ ma współczynnik rzędu $e$, a pozostała część jest
$$
 O(e^2)\left|\cos\phi+(1-\beta_s^2)|z|e^{-v_*\Re\zeta}\right|.
$$
Najpierw dostajemy $\sin\phi=O(e)$, więc $\cos\phi=-1+O(e^2)$, a nawias jest $O(e)$. Drugi przebieg daje żądaną osłonę. Zatem przy $R=|z|e^{-v_*\Re\zeta}=1+O(e)$ mamy
$$
 (1-R)^2=\beta_s^2 R^2+O(e^4),\qquad
 \log R=\pm Be+O(e^2).
$$

## 3. Dlaczego tylko dwie składowe mogą wymagać porównania

Na przecięciu $k\to k_c$, $s=o(e)$, zatem dla końca łuku $A=a_K+ib$ mamy $a_K=2e+o(e)$, $b=2+O(e^2)$. Piszmy $D_{\rm loc}$ dla $D$ w karcie XVIII §1. Z XXIV §1 dla dodatniego $a_K$ i $\Re I(2i)=1/2$ z XXIV §2 wynika
$$
 \Im D_{\rm loc}(0)=\sqrt{2b}
 \left(\frac{2}{|A|}\frac{a_K}{a_K^2+b^2}
       +e\Re I(ib)\right)+O(e^2)=2e+o(e).
$$
Istotnie dzielimy pochodną $\Re\varphi(A+i t)$ po $t$ przez $-\sqrt t$ i przechodzimy do $t\downarrow0$, korzystając z $\varphi'(A+i t)=\sqrt t\,D_{\rm loc}(t)$. W XVIII §1 z $C(w)=e w\int_0^B H'(z_j)\,dj$ oraz $H'(z_j)=1+(1-k)e(\log w-j)+O(e^2)$ z pochodnymi dostajemy
$$
 \Im C'(w_+)=B(1-k)P e^2+o(e^2)=Be^2+o(e^2).
$$
Z równania $\xi D_{\rm loc}(\xi^2)=C'(w_+)$ i $\xi=Be+O(e^2)$ mamy $\Im\xi=-Be^2+o(e^2)$. Stąd
$$
 \Re\zeta=\Re(i\xi\sqrt{2b+\xi^2})=2Be^2+o(e^2).
$$
Łącząc $\log|z|=-Be a+O(e^2)$ z (50.5) i $\log R=\pm Be+O(e^2)$ dostajemy
$$
 a+2e v_*=\pm1+o(1).\tag{162.1}
$$
Na dwóch różnych składowych fazy środki są oddalone o $2\pi/\Im\zeta$, a każdy rozważany punkt ma odległość fazową $O(e^2)$ od środka modulo $2\pi$. Zatem dwie różne składowe dają różnicę w $2e v_*$ co najmniej $2\pi/B+o(1)$. Na każdą z dwóch wartości w (162.1) przypada najwyżej jedna składowa. Przy $B<\pi$ zostaje nawet najwyżej jedna łącznie. Oszacowanie jest dla ustalonego $B$.

W konsekwencji rozmiar $r$ wymaga najwyżej czterech końcowych porównań w minimach wewnętrznych oraz dwóch w ustalonych punktach. Z [CLXI](ALFA_CLXI.md) wynika, że wszystkich testów wewnętrznych nie można po prostu zastąpić znakami w zerze. Nie twierdzimy, że cztery są konieczne.
