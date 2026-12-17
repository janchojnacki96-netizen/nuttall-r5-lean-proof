# Alfa CLXXX · jawne odcięcie półosi dla ustalonych r i m

17 grudnia 2026 · C · [Test znaku](ALFA_LXVII.md) · [Eliminacja](ALFA_CLXXXI.md) · [Obliczenia](check_alfa_clxxx.py)

**Lemat dla sum skończonych.** Przy $0<k\le1$ i danych XXXIV, dla każdej ustalonej pary $r\ge1,m\ge0$ podajemy skończony wybór $t_0$ gwarantujący $T_{p,m}(t)>0$ dla $t\ge t_0$ i $1\le p\le r$. Nie wymaga to (34.2) ani oszacowań macierzowych. Cena rośnie szybko z rozmiarem.

Rozpisujemy wielomiany na jednomiany, pisząc
$$
 f(t)=\sum_j C_j\exp(\nu_j B(t)-a_j e^{B(t)}),\qquad B(t)=b_0 t^k .
$$
Numer 1 ma najmniejsze $a$ i wśród nich największe $\nu$. Jego $C_1>0$ przez dodatniość na ogonie. Niech
$$
 u=B(t),\quad A=a_1 e^u,\quad \beta=B'(t),\quad
 d=\beta\sqrt A,\quad \alpha=\beta A,\quad \delta=A^{-1/2},\quad
 L=C_1 e^{\nu_1 u-A},\quad M=\max(1,\max_j|\nu_j|).
$$
Dla $|z|\le1$ rozważamy
$$
 G(z)=e^{\sqrt A z}\alpha^m g_m(t+z/d)/L.
$$

## 1. Sprowadzenie do Gaussa

Dla $m\ge1$ całkujemy z wagą $y^{m-1}/(m-1)!$ na $[0,\infty)$ funkcję
$$
 H(z,y)=e^{\sqrt A z} f(t+(z+\delta y)/d)/L
$$
przez podstawienie $y=\alpha s$ w całce $I^m$. Dla $m=0$ bierzemy wartość przy $y=0$. Niech $Y_0\ge1$ będzie ustalone. Wymagamy $ku\ge2,\ \delta\le1/100,\ \delta Y_0\le1,\ A\ge 8M$. Dla $w=t+(z+\delta y)/d$ przy $0\le y\le Y_0$ mamy
$$
 |w/t-1|\le2\delta/(ku),\quad |B(w)-u|\le4\delta,\quad
 \Re e^{B(w)}\ge e^u/2 .
$$
Na całym odcinku od $t$ do $w$ zachodzi
$$
 \left|\frac{(a_1e^{B})''(w)}{d^2}-1\right|
 \le 30\delta+4/(ku).
$$
Istotnie iloraz to $e^{B(w)-u}((w/t)^{2k-2}+(k-1)(w/t)^{k-2}/(ku))$. Potęgi o wykładnikach z $[-2,0]$ mają pochodną o module poniżej 3 na tym dysku. Z Taylora z resztą całkową logarytm pierwszego składnika $H$ różni się od $-y-z^2/2$ o co najwyżej
$$
 E=4M\delta+60\delta+8/(ku)+2\delta Y_0.
$$
Ostatni koszt pochodzi z zamiany $(z+\delta y)^2$ na $z^2$. Suma modułów stosunków pozostałych składników do pierwszego jest co najwyżej
$$
 S(u)=\sum_{j>1}|C_j/C_1|\exp\big((\nu_j-\nu_1)u+
 4|\nu_j-\nu_1|\delta-(a_j-a_1)e^u/2\big).
$$
Wybieramy $u$ tak duże, by dla każdego $a_j>a_1$ zachodziło $(a_j-a_1)e^u/2>|\nu_j-\nu_1|$. Wtedy $S$ maleje do 0, także przy powtarzającym się $a_1$. Przy $E,S\le1$ błąd $H$ względem $e^{-y-z^2/2}$ jest $\le5(E+S)e^{-y}$.

## 2. Duże przesunięcia

Przy rzeczywistym $x\ge t$ i $w=x+z/d$ mamy $|B(w)-B(x)|\le2\delta$ i $|B'(w)/B'(x)-1|\le2\delta$ przez $k\le1$. Zatem
$$
 \Re(a_j e^{B(w)} B'(w))\ge\tfrac34 a_1 e^{B(x)} B'(x)\ge 3\alpha/4 .
$$
Ostatni krok wynika z $(a_1e^B)''(x)>0$ dla $kB(x)\ge2$. Ponadto $|\nu_j B'(w)|\le 2M\beta\le\alpha/4$. Logarytm modułu każdego składnika maleje więc po $y$ z pochodną $\le-1/2$. Przy $y=0$ suma modułów jest $\le2 e^{3/2}<10$ przez §1. Uzyskujemy całkowalną majorantę $10 e^{-y/2}$, która uzasadnia też holomorficzność całki na dysku i jej zgodność z rzeczywistym $g_m$.

W konsekwencji
$$
 \|G-e^{-z^2/2}\|_\infty\le 5(E+S)+
 12\cdot 2^m e^{-Y_0/2}\sum_{l=0}^{m-1}(Y_0/2)^l/l! .\tag{180.1}
$$
Suma pusta to 0. Dla $m>0$ całka z majoranty ogona wynika z kolejnych całkowań przez części.

## 3. Wybór liczb i znak

Wybieramy $0<\epsilon<1$ z
$$
 p!\,p\,(3(2r)!)^{p-1}(2r)!\epsilon
 <\tfrac12\prod_{j=0}^{p-1} j!\qquad(1\le p\le r).
$$
Najpierw zwiększamy $Y_0$ do ogona $<\epsilon/2$, potem $u$ do spełnienia warunków powyżej i $5(E+S)<\epsilon/2$. Wszystkie osłony działają dalej, więc $t_0=(u/b_0)^{1/k}$ wystarcza. Przez wzór Cauchy'ego błąd każdej pochodnej do rzędu $2r-2$ jest $\le(2r)!\epsilon$. W rozwinięciu wyznacznika po permutacjach teleskopowanie iloczynów daje dokładnie powyższą osłonę błędu.

Podpisany wyznacznik pochodnych $e^{-z^2/2}$ w 0 wynosi $\prod_{j=0}^{p-1}j!$. Wystarczy pomnożyć jądro $e^{-(z+w)^2/2}$ przez $e^{z^2/2}e^{w^2/2}$, co daje dwie trójkątne operacje z przekątną 1. Dla $e^{-zw}$ macierz jest diagonalna z wpisami $(-1)^j j!$. Podobne operacje usuwają $e^{\sqrt A z}$ z $G$ przy użyciu czynnika w obu zmiennych. Pozostałe skale $\alpha^m/L$ i $1/d$ są dodatnie. Stąd znak $T_{p,m}$ jest ścisły na całym wskazanym ogonie.

**Co jest efektywne.** Dla skończonej zapisanej listy z rozpoznanym wyrazem wiodącym można szukać ścisłych osłon z arytmetyką przedziałową. To próg w czasie dla zadanych $r,m$. Nie jest to próg rzędu, od którego automatycznie działa (50.2) lub CLXII.
