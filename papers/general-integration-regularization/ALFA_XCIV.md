# Alfa XCIV · skupienie konkurentów blisko maksimum bez sumowania po parach

17 grudnia 2026 · [Punkty 2 i 5](STATUS.md#kolejnosc) · [Dane](ALFA_LXXXV.md) · [Ruch poziomu](ALFA_XCV.md)

**Problem.** W (85.5) odrzuciliśmy wszystkie prawie równe pary progów. Koszt zawierał kwadrat liczby punktów. Teraz zachowamy całe otoczenie maksimum. Potrzebne jest ograniczenie jego średnicy, a następnie kontrola wzajemnego kasowania faz. Poniższe dwa kroki są skalarne.

## 1. Sytuacja z LXXXV

Utrzymujemy (85.1), $s_*=\min(\sigma_k,1/\Gamma)$ i $C_*=\max(0,R_k(s_*))>0$. Przy $\Gamma=0$ używamy $1/\Gamma=\infty$. Na małym przedziale czasów $I$ wybieramy maksimum z (85.2) oraz prostokąt z (85.3). Zapiszmy $s=s(\theta)$ dla jego położenia. Możemy przyjąć dowolnie małe dodatnie czasy. Dla $Q\to\infty$ piszemy $T=\log Q$, $x_i=u_i/T$, $b_i=kT D_i/(2Q)$, bez dzielenia przez $x_i$ jak w LXXXV. Niech
$$
 J(x,C,\theta)=(T/L)G_Q(xT/L,C,\theta),\qquad
 J(x_i,C_i(\theta),\theta)=b_i .
$$
Na prostokącie mamy $J_C<-c_1<0$. Zatem $C_i'=H_Q(x_i,C_i,\theta)$ z $H_Q=-J_\theta/J_C$. W granicy $H=G_\theta/v$. Po zmniejszeniu przedziału i prostokąta mamy $|\partial_x H_Q|\ge c_2>0$ ze stałym znakiem, gdyż (85.3) zachodzi. Utrzymujemy tylko prostokąt obejmujący wszystkich potencjalnych zwycięzców z zapasem. Pozostałe wartości mają stałą stratę jak w LXXXV §1. Wyboru dokonujemy przed ustaleniem $Q$.

## 2. Czas o kontrolowanej zmianie nachylenia

Niech $F(\theta)=\max_i C_i(\theta)$ na tym prostokącie. Pochodne pierwsze i drugie poszczególnych funkcji są ograniczone jedną stałą $K$, niezależnie od liczby indeksów. Stąd $V(\theta)=F(\theta)+K\theta^2/2$ jest wypukła, a przyrost jej prawostronnej pochodnej na $I$ jest ograniczony. Istnieje punkt $\theta_0$ w środkowej połowie $I$ i stała $A$ niezależna od $Q$ takie, że
$$
 |F(\theta_0+t)-F(\theta_0)-F'(\theta_0)t|\le A t^2
 \qquad(|t|\le |I|/8).
\tag{94.1}
$$
Dla dowodu weźmy dodatnią miarę $\mu$ będącą drugą pochodną $V$ w sensie rozkładów. Ma ograniczoną masę. Zbiór punktów środkowej połowy, w których dla jakiegoś $0<a\le |I|/8$ przedział $(\theta-a,\theta+a)$ ma masę $>Ma$, ma długość co najwyżej $6\mu(I)/M$. Istotnie dla zwartego podzbioru bierzemy skończone podpokrycie, wybieramy kolejno najdłuższy przedział i usuwamy przecinające go. Potrojenia rozłącznych wybranych przedziałów pokrywają zbiór. Ograniczenie przechodzi na cały zbiór, który jest otwarty względem rozważanego odcinka. Wybieramy $M$ odpowiednio duże. Poza zbiorem nie ma atomu w punkcie, a przyrosty pochodnej na obu stronach są $O(M|t|)$, co po całkowaniu daje (94.1). W razie potrzeby skracamy zakres $t$ o stały czynnik.

Niech $i=0$ oznacza indeks wygrywający w $\theta_0$, $\Delta_i=F(\theta_0)-C_i(\theta_0)$. Każdy maksymalizator ma pochodną $F'(\theta_0)$. Porównanie dolnej stycznej z błędem $K t^2/2$ dla $C_i$ z (94.1) przy $t=\pm\sqrt{\Delta_i}$ daje
$$
 |C_i'-C_0'|\le C\sqrt{\Delta_i},\qquad
 |x_i-x_0|\le C'\sqrt{\Delta_i}.
$$
Druga nierówność wynika z (85.4) i $|\partial_x H_Q|\ge c_2$. Dla większych $\Delta_i$ wystarcza zwiększyć stałą. W szczególności indeks wygrywający jest jeden. Na jego poziomie $C_0=F(\theta_0)$ mamy więc
$$
 \frac{2Q}{kT}\big(J(x_i,C_0,\theta_0)-b_i\big)
 \le -c\,\frac QT(x_i-x_0)^2 .
\tag{94.2}
$$
W tym argumencie nie ograniczamy liczby konkurentów. To jest strata względem jednego wybranego maksimum.

## 3. Wybór szerokości

Załóżmy, że na prostokącie odległości między $x_i$ są co najmniej $Q^{-\rho}$ dla pewnego $1/2<\rho<1$. Z (85.1) wystarcza $\tau s(\theta_0)<\rho$ z zapasem na całym przedziale. Jeżeli $\Gamma\sigma_k\le1$ i $\tau\sigma_k=1$, korzystamy ze ścisłego $s(\theta)<\sigma_k$ dla $\theta>0$ i wybieramy prostokąt oraz $\rho$ po wybraniu środka przedziału. Nie wybieramy $\rho$ na podstawie późniejszego punktu z (94.1).

Niech $0<\epsilon<(1-\rho)/12$, $W=Q^{-1/2+\epsilon}$. Poza $|x_i-x_0|\le W$ strata z (94.2) wynosi co najmniej $c Q^{2\epsilon}/T$. Wewnątrz mamy
$$
 N\le 1+2W Q^\rho=O(Q^{\rho-1/2+\epsilon}).
\tag{94.3}
$$
Dalszy krok wymaga zachowania (94.2) podczas zmiany $Q$ i kontroli faz w tym wąskim przedziale. Sama liczność (94.3) nie wyklucza zera sumy.
