# Alfa CLXXIII · siodło przy zanikającym zapasie kąta

17 grudnia 2026 · B · [Droga](ALFA_CLXXII.md) · [Wariacja](ALFA_CLXXIV.md)

Na poziomach CLXXII wybieramy mały przedział $h>0$ oddzielony od zera. Dla $z$ bliskiego $1-e^{-2h}$ oraz $\ell=Z_j/c^2$ bliskiego 1 mamy $\mu=\ell-z$ w zwartym podprzedziale $(0,\infty)$. Definiujemy
$$
 g(X)=T-D\ell^k-\log N+L c^{2k}(z+(1-\theta)X)^k,\qquad
 S=F-e^g.
$$
Korzystamy z dodatniej gałęzi w otoczeniu rzeczywistego $\mu$. Rozwiązujemy dokładne (166.1). W granicy układ ma postać
$$
 2/v^2+X=0,\qquad (z+X)^k-\ell^k=0 .
$$
Jakobian po $v,X$ jest odwracalny w punkcie $(i\sqrt{2/\mu},\mu)$. Rozwinięcia z CLXXII i $D/W\to\infty$ dają zbieżność z pochodnymi na stałym otoczeniu. Jednoznaczne lokalne rozwiązanie $(v_*,X_*)$ zbiega więc do tej pary z pochodnymi po $\ell,z,h$. Gałąź $\log v$ przedłużamy lokalnie od prawej. Z drugiego równania i $g'/D\to k\ell^{k-1}$ w siodle mamy
$$
 \Im X_* = O(1/D)=o(\tau),\qquad e^{g(X_*)}=v_*/g'(X_*).
$$
Pierwsze oszacowanie zachowuje jedną pochodną. Wystarczy zapisać $\Im g(X_*)$ jako $\Im X_*$ razy średnia $\Re g'$ na pionie i użyć $\Im g=\arg v_*-\arg g'$.

## 1. Którędy przechodzi pion

Nie wolno wprost zaniedbać $O(c^2)$ względem $\tau$. Piszemy $v_*=a+it$. Z nieparzystości $R_0$ pochodna części bez logarytmu ma na osi urojonej rzeczywistą wartość. Zatem z części urojonej $F_v=0$ otrzymujemy
$$
 0=2\tau/t-4a/t^3+\Im X_*+
 O(\varepsilon+\tau a^2+c^2|a|+a^2).
$$
Współczynnik $a$ jest oddzielony od zera. Najpierw $a=O(\tau)$, a po podzieleniu przez $\tau$ mamy
$$
 a/\tau=1/\mu+o(1).\tag{173.1}
$$
Granica zachowuje jedną pochodną. Istotnie wstawiamy $a=\tau A$ przed podzieleniem. Reszty z nieparzystego szeregu po podzieleniu są $O(c^2 A)$ z pochodnymi na ograniczonym zakresie, $\varepsilon/\tau$ i $1/(D\tau)$ znikają z pochodnymi, a pochodna równania po $A$ ma niezerową granicę. W szczególności pion jest po prawej stronie.

## 2. Wysokość i jej pochodne

Wartość w siodle oznaczamy $S_*$. W (172.2) wkład od $\Im X_*$ do $\Re F$ jest $O(1/D)$, tyle samo wystarcza dla $e^g$. Z (173.1) wynika
$$
 \Re S_*/\tau\longrightarrow 2h+\log(\ell-z)\quad\text{w }C^1 .
\tag{173.2}
$$
W szczególności przy $\ell=1$ istnieje lokalny pierwiastek $z_*(h)\to1-e^{-2h}$ w $C^1$. Ponieważ $\tau$ nie zależy od $\ell,z$, dostajemy $-\Re\partial_z S_*,\Re\partial_\ell S_*\sim\tau/\mu$. Przez stacjonarność
$$
 \partial_\ell S_*=\frac{D k\ell^{k-1}v_*}{g'(X_*)}\to i\sqrt{2/\mu},
 \qquad
 \partial_z S_*=\partial_z F-v_*\,\frac{\partial_z g}{g'}\to-i\sqrt{2/\mu}.
$$
Tu $\partial_z F=o(1)$ przy stałych $v,X$ z (36.3) i $\partial_z\theta=c^2$. Pierwsza zbieżność ma też jedną pochodną. Na pierwiastku granicą łuku CLXX jest więc $i\sqrt2 e^h$. Jego część urojona ściśle rośnie. Dla $q$ z CLXXII odwrotna zmiana $h$ przy zaokrągleniu jest $O(TU^2/r)$.

## 3. Kąt potrzebny do całki

Mamy $\arg g'(X_*)=O(1/D)$, bo $\Im X_*=O(1/D)$ i $g''/g'$ jest ograniczone. Z (173.1) dostajemy
$$
 \pi/2-\Im g(X_*)\asymp\tau,\qquad
 \Re e^{g(X_*)}\asymp\tau/D.
$$
Zapas jest mały, ale większy od $1/D$ przez (172.1). Nie daje on jednostajnie dodatniego cosinusa na całym przesuniętym prostokącie z CLXVI. Lewą część trzeba oszacować oddzielnie.
