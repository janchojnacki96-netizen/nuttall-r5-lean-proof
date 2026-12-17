# Alfa XLV · poprawka do wystarczającej liczby całkowań przy jednej wadze

17 grudnia 2026 · [G07](STATUS.md) · [Geometria](ALFA_XXXIX.md) · [Dowód bazowy](ALFA_XL.md) · [Kontrole](check_alfa_xliv_xlvi.py)

**Twierdzenie XLV.1 · projekt dowodu.** Przy wszystkich założeniach [XL.1](ALFA_XL.md), w szczególności dla $f(t)=\exp(-\exp(t^2))$, niech $\rho_0>0$ rozwiązuje $\log\rho_0+1+\rho_0=0$ i niech

$$
H_* =4(1+\rho_0)\log(1+1/\rho_0)=7.79415563\ldots
$$

Dla każdego stałego $H_0>H_*$ i wszystkich dostatecznie dużych $r$ mamy

$$
\boxed{m_f(r)\le
\left\lceil r-\frac r{k\log r}\left(1-\frac{H_0}{2\log\log r}\right)\right\rceil.}
\tag{45.1}
$$

W (40.2) strata w nawiasie mogła być dowolnie małą stałą. Tu maleje z $r$. Stała $H_*$ jest progiem dla określonej osłony Taylora. Brak dowodu, że to drugi wyraz rzeczywistego minimum. Dolna granica na $m_f$ pozostaje z [XXVII](ALFA_XXVII.md).

## 1. Węższy zakres

Utrzymujemy notację [XXXIX](ALFA_XXXIX.md), w szczególności $\lambda=p/q$, $2q=m$, $h=2+2\varepsilon-\lambda$. Poza (39.1) potrzebujemy teraz

$$
h=o(\varepsilon),\quad B=\log(1/\varepsilon)\to\infty,\quad
h B/\varepsilon\longrightarrow H\in(0,\infty].
\tag{45.2}
$$

Równania (39.2) nadal działają. W odwzorowaniu prostokąta $\log(1/h)\sim B$ i $\varepsilon^2 B=o(h)$. W konsekwencji

$$
R=2+O(\varepsilon B),\qquad D_1\sim h,\qquad
b^2\sim8h,\qquad d=-a/R\to1,\qquad\omega^2=b^2/R^2\sim2h.
$$

W (39.3)–(39.6) zamiast $\varepsilon=O(b^2)$ wystarcza $\varepsilon=O(b^2 B)$. Rzeczywiście $\varepsilon B=o(b)$, więc po podzieleniu $w\varphi'$ przez $b$ na skali końca wyraz $\varepsilon wH_1$ znika również po wyłączeniu pierwiastka. Na skali pośredniej o promieniu $t\gg b$ koszt pochodnej $O(\varepsilon(1+\log(t/b)))=o(t)$ daje po całkowaniu $o(t^2)$. Reszta ze wzoru (39.3) ma współczynnik $\varepsilon^2 B/b=o(h)$. Działa to samo składanie łuku i radialnych wyjść co w XXXIX §3, łącznie z osłonami długości w pierścieniach.

## 2. Zmiana wykładnika wzdłuż drogi

Dla $\gamma=2(\lambda-1)+\varepsilon^2$, $r_1=1+\varepsilon\log 2$, $r_0=r_1-\varepsilon^2$ niech

$$
E_i(w)=D(w)+\gamma\left(\log\frac{\gamma}{r_i|w|}-1\right)
+2\varepsilon+\varepsilon^2\log(|w|/R),\quad i=0,1 .
$$

W końcu $A=a+ib$ jak w XXXIX §5

$$
E_i(A)=-2h+o(h),\qquad E_i(w)-E_i(A)=\Re(J(w)-J(A)),\quad J=2G-2\lambda\log w.
\tag{45.3}
$$

Błędy $\varepsilon b$ i $(\gamma-R)^2=O(\varepsilon^2 B^2)$ pozostają $o(h)$. Piszmy $z=w/R$ (to $s$ w XXXIX), $t=|z+d|$ i $P(z)=\sqrt{1+2dz+z^2}$. Z (39.8) na częściach ograniczonych

$$
wJ'=2(P-z-d)+2\varepsilon w\log\frac{1+z+P}{2z}
-\varepsilon R(1+d)+o(h).
\tag{45.4}
$$

**Blisko końca.** Przy $t=O(\omega)$ całka względem $dw/w$ z wyrazów od drugiego ma koszt $O(\varepsilon b B)+o(h)=o(h)$. Pierwszy wyraz po całkowaniu ma część rzeczywistą $\le o(h)$ przez przeskalowanie (39.4) i (30.8), identycznie jak w XXXIX §4.

**Skala pośrednia.** Gdy $t/\omega\to\infty$ na części ograniczonej, całka z pierwszego wyrazu ma część rzeczywistą

$$
-\frac{\omega^2}{d}\log(t/\omega)+O(\omega^2).
\tag{45.5}
$$

Wynika to z rozwinięcia $2(P-z-d)=\omega^2/(z+d)+O(\omega^4/t^3)$ od promienia $M\omega$ i całkowania jak w XXXIX §4. Gdy ponadto $t\to0$, całka z dalszych wyrazów ma koszt $O(\varepsilon t(1+|\log t|))+o(h)$ przez sumowanie po pierścieniach. Jest to $o(h\log(t/\omega))$. Dla $t\le\sqrt\omega$ wystarcza $B t(1+|\log t|)=o(1)$, a dla $t\ge\sqrt\omega$ korzystamy z $\log(t/\omega)\gtrsim B$.

**Część zewnętrzna.** Gdy $z\to z_*\ne-1$ na części ograniczonej, (45.5) wynosi $-(1+o(1))h B$, gdyż $2\log(1/\omega)\sim B$. Pozostała całka po podzieleniu przez $\varepsilon$ ma część rzeczywistą dążącą do

$$
F(z_*)=4\Re\left((1+z_*)\log\frac{1+z_*}{z_*}\right).
\tag{45.6}
$$

Istotnie $P\to1+z$ na wybranym arkuszu. Graniczna różniczka to $4(\log((1+z)/z)-1/z)\,dz$, a funkcja pierwotna znika w $-1$. Logarytm kontynuujemy z dodatniej półosi, dla górnego łuku ma część urojoną w $[-\pi,0]$. Przejście do granicy uzasadnia osłona $C(1+|\log(t+\omega)|)$ dla członu logarytmicznego i długość $O(t)$ w każdym pierścieniu. Na dolnym łuku używamy sprzężenia.

Dla $|w|\to\infty$ ten sam wzór obowiązuje z $F(\infty)=4$. Po odjęciu $1/(a-w)$ pod całką w XXXIX §4 dostajemy teraz $J'=O(\varepsilon+b^2)$ na dużym stałym okręgu, więc $|J'|\le C(\varepsilon+b^2)/|w|^2$ na zewnątrz przez zasadę maksimum. Po podzieleniu przez $\varepsilon$ można zatem najpierw obciąć promień przy dużej stałej, a potem przejść z nią do nieskończoności.

## 3. Maksimum

Graniczne wyjście to $z=-v$, $v>1$, gdzie $F/4=(v-1)\log(1+1/(v-1))\le1$. Na górnym łuku

$$
z=\rho e^{i\phi}=x+iy,\qquad \log\rho+1+x=0,\qquad 0\le\phi<\pi .
$$

Piszmy $1+1/z=M e^{-i\alpha}$ z $0\le\alpha\le\pi$. Przez $dz/d\phi=iz(1+\bar z)/(1+x)$ mamy

$$
\frac14\frac{dF}{d\phi}
=-\frac{y(1+\log M)-(x+\rho^2)\alpha}{1+x}
=-\frac{y(1+\log M-\alpha\cot\alpha)}{1+x}
$$

we wnętrzu. Dla $M\ge1$ pochodna jest ujemna, bo $\sin\alpha-\alpha\cos\alpha>0$. Ten fragment jest początkowym przedziałem, gdyż $M\ge1$ wtedy i tylko wtedy, gdy $x\ge-1/2$, a $dx/d\phi=-y/(1+x)<0$. Dla $M<1$ mamy $F/4=(1+x)\log M+y\alpha\le\pi y$. Na $[-1,-1/2]$ funkcja $y^2=e^{-2(1+x)}-x^2$ rośnie, gdyż $-x\ge e^{-2(1+x)}$ przez wklęsłość $\log(-x)+2(1+x)$ i wartości na końcach. Zatem $\pi y\le\pi\sqrt{e^{-1}-1/4}<1.1$, podczas gdy $F(\rho_0)/4>(1+\rho_0)^2>1.5$ przez $\rho_0>1/4$. Stąd maksimum wynosi $H_*=F(\rho_0)$.

Z §2, przez rozważenie wszystkich ciągów punktów na łuku i wyjściach, otrzymujemy

$$
\begin{aligned}
0<H<\infty&:\quad \lim_{\varepsilon\to0}\left(\sup_w E_i(w)/\varepsilon\right)=\max(0,H_*-H),\\
H>H_*&:\quad \sup_w E_i(w)\le -2h+o(h).
\end{aligned}
\tag{45.7}
$$

W pierwszej linii granica jest po ciągu (45.2), a supremum po całej drodze przy danych parametrach. Do dolnego oszacowania wystarczą koniec i przecięcie z osią dodatnią. Druga linia obejmuje $H=\infty$. Na zewnętrznej części strata jest wówczas rzędu $h B$, a w pobliżu końca używamy dokładności $o(h)$ z §2. Gdy $H<H_*$, w punkcie przecięcia z dodatnią osią osłona rośnie wykładniczo. Takie zachowanie majoranty samo nie wymusza wzrostu błędu ani zmiany znaku wyznacznika.

## 4. Przejście do minimum

Przy $H>H_*$ odzyskujemy (39.9). Podajemy pozostałe zmiany względem [XL §§1–3](ALFA_XL.md).

1. W (40.3) koszt poza $2\varepsilon$ wynosi $O(\varepsilon/L+L/q)=o(h)$ przy $1/L\le k\varepsilon$ i $\varepsilon\gtrsim1/\log q$. W (40.4) nadal $b^4=o(h)$, $q\varepsilon^2\to\infty$.
2. Przy $\rho=\pi-\arg w\to0$ na ograniczonej części górnej drogi i w krótkiej rurze $\rho\gtrsim b\gg\varepsilon$. Na łuku $|w-a|=O(\rho)$ przez (39.4)–(39.5) i kierunek $\pi/4$, na wyjściu $|w|\ge R$ z dokładnością do szerokości rury. Stąd $\sigma=\log|w|+O(1/L)\ge\log2-O(\rho+\varepsilon B)$. Teraz $\rho^2/\varepsilon\gtrsim1/B$ i $\rho+\varepsilon B=o(\rho^2/\varepsilon)$. Wystarcza to do $\Re z(x_b)<\sigma$ w XL §2, chociaż odstęp może maleć. Dalej $y_b\sim\rho/\varepsilon\to\infty$, a (40.5) na górze daje po pomnożeniu przez $\varepsilon$ spadek $\gtrsim\rho^2\gtrsim h$. Działa ta sama wypukłość na łączniku. Pozostałe spadki na pionie nadal pochłaniają każdą potęgę $\log q$.
3. W XL §3 mamy $b^{-1}=O(\sqrt{B/\varepsilon})$, więc $b^{-1}(1+|\log b|)=o(\log q)$, a $q b^{18}\to\infty$. Wszystkie długości, szerokości i potęgi $b$ w osłonach operatorów mogą pozostać bez zmiany. Otrzymujemy niezerowość jak w XL.

Na koniec niech $m$ będzie prawą stroną (45.1), $q=m/2$, $p\le r$. Poza $\lambda\to2$, $\varepsilon\to0$ działają przypadki XL §4. W tym ostatnim zakresie

$$
\lambda-2\le\frac{2}{k\log r}
\left(1-\frac{H_0}{2\log\log r}\right)+O((\log r)^{-2}).
$$

Gdy $\theta$ pozostaje oddzielone od zera, $h\gtrsim\varepsilon$ przez $\varepsilon=1/(kL(1-\theta))$, więc działa XL. Przy $\theta\to0$ mamy $L=\log r+O(\log\log r)$, $B\sim\log\log r$ i $\liminf h B/\varepsilon\ge H_0$. Każdy podciąg ma dalszy podciąg z (39.1) albo (45.2) z $H\ge H_0$. Wyklucza to ciąg zer. Znak z ogona i XXI §1 dają (45.1).

**Do audytu.** Najważniejsze są wybór arkusza w (45.4) na wyjściu, kontrola błędu $o(h)$ przy końcu i osłony macierzowe XL §3. Próg początkowy nie jest efektywny. W szczególności (45.1) nie służy do obliczania minimów dla małych $r$.
