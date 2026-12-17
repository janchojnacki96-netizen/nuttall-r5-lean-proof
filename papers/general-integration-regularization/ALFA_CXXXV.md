# Alfa CXXXV · wersja lematu z kwadratowym wzrostem poza osią

17 grudnia 2026 · [Teza](ALFA_CXXXIV.md) · [Ograniczony skalar](ALFA_CXX.md) · [Mały skalar](ALFA_CXXX.md) · [Zastosowanie](ALFA_CXXXVI.md)

**Przyczyna zmiany.** Przy maksimum wewnętrznym ubytek w odległości $d$ od niego ma rząd $Rd^2$. Zespolona zmiana czasu może dodać $O(R|z|d)$. Po maksymalizacji zostaje $O(R|z|^2)$, więc na stałym dysku osłona $e^{o(R)}$ z CXX nie jest zagwarantowana.

## 1. Lemat

Przyjmujemy funkcjonały z CXXX §1 z tym samym założeniem o pochodnej fazy i jej ilorazie różnicowym co w CXX. Założenie o normie zastępujemy przez
$$
 \limsup_{R\to\infty} R^{-1}\log M(a)\le K a^2
 \quad(0<a<a_1),\qquad M(a)=\sup_{|z|\le a}\|I_z\| ,
 \tag{135.1}
$$
ze stałym $K\ge0$. Stosujemy zapis $S(t)=\sup_{|z|\le t}|I_z(1)|$ i $w_0$ dla środka stałego dysku testów. Wówczas zachodzą obie implikacje na każdym stałym rzeczywistym odcinku wokół 0.

- Z $|I_z(1)|\le1$ na odcinku wynika (120.1).
- Z $|I_z(1)|\le e^{-\epsilon R}$ na odcinku przy stałym $\epsilon>0$ wynika (130.4).

**Dowód.** Stała $C$ w (120.3) zależy od dysku w zmiennej testu i osłony ilorazu. Jest wspólna dla wszystkich dostatecznie małych $a$. Ustalamy duże $A$ tak, aby dla kroku $\Delta=A/R$ współczynnik rekurencji był $\le1/3$ dla dużych $R$. Następnie wybieramy $a$ dostatecznie małe. Z (135.1) mamy $M(a)\le\exp((K+1)a^2R)$ dla dużych $R$ przy tym ustalonym $a$.

W pierwszym przypadku majoranta harmoniczna z CXX §2 daje na $|z|\le a/2$
$$
 |I_z(1)|\le\exp(C_0(K+1)a R|\Im z|),
$$
bo współczynnik przy $|\Im z|$ w mierze harmonicznej półokręgu jest ograniczony przez $C_0/a$. Wybieramy $a$ tak małe, by $C_0(K+1)aA<\log(6/5)$ i $(K+1)a^2<a\log(3)/(8A)$. Od $t=\Delta$ iterujemy (120.3) przez $j=\lfloor aR/(4A)\rfloor$ kroków. Ostatni wyraz jest $o(1)$, a suma skalarna jest co najwyżej
$$
 \sum_{l\ge0}3^{-l}(6/5)^{l+1}=2.
$$
Stąd w wersji rekurencji dla różnicy przy $t=0$ granica górna błędu w normie wynosi co najwyżej $2C/A$. Wolno teraz wysłać $A$ do nieskończoności. Nie zmieniamy przy tym dysku testów ani funkcjonału w zerze.

W drugim przypadku na $|z|\le a/2$ miara harmoniczna średnicy wynosi co najmniej pewne $c_0>0$ niezależne od $a$. Stąd $S(a/2)\le\exp((-c_0\epsilon+(K+1)a^2)R)$. Zmniejszamy $a$ tak, by wykładnik był co najwyżej $-c_0\epsilon R/2$, zachowując poprzednie ograniczenie od ostatniego wyrazu. Iterujemy od $t=0$. Suma i ostatni wyraz maleją wykładniczo z pewną stałą dodatnią, co kończy dowód.

## 2. Zastosowanie do punktu maksymalnego

Korzystamy z (131.2)–(131.5) w pobliżu rzeczywistego punktu $x_0$ oddalonego od 0 i 1. Wystarczy, że dla prawdziwej części wykładnika w środku ruchu
$$
 R^{-1}\Re(\mathcal P(x,0)-\mathcal P(x_0,0))
       \le -b(x-x_0)^2+o(1),\qquad b>0.\tag{135.2}
$$
Drugi argument oznacza teraz $z=T(\theta-\theta_0)$. Zakładamy też $\partial_z\partial_x\mathcal P=O(R)$ z (95.1), bez wymogu $G_x>0$. Wtedy na $|z|\le a$ po odjęciu $\mathcal P(x_0,z)$ dostajemy
$$
 -b(x-x_0)^2+C a |x-x_0|+o(1)\le C^2a^2/(4b)+o(1)
$$
w skali $R$. Koszt $D_i$ jest nieujemny, a liczba grup rośnie najwyżej wielomianowo w $q$. Z (131.5) dostajemy (135.1) dla $I_z(g)=e^{-\mathcal P(x_0,z)}\Lambda(Wg)$ na dysku w $x$. Pochodna fazy w $x_0$ jest $o(1)$ po tej normalizacji, jej iloraz różnicowy jest oddzielony od zera przez (95.1) jak w CXXXI §3.

Dla nieruchomych prostokątów z CXXXIII §3 w zmiennej testu $w$ wystarcza zamiast odjęcia $\mathcal P(x_0,z)$ usunięcie obrotu $R b_0(w_0)z$ przy $\Re\mathcal P(x_0,0)=o(R)$ i $w_0=2i\cosh v(x_0,\theta_0)$. Istotnie $\partial_z\mathcal P(x_0,z)=R b_0(w_0)+o(R)$ przez stacjonarność jak w CXXIV §3. W (122.5) zapas $O(q/T^2)=o(R)$ nie zmienia (135.1). Dla grup stosujemy (78.5) przed sumowaniem. Przy rzeczywistym $z$ usunięty obrót nie zmienia modułu. W tych dwóch zastosowaniach różne są zarówno dziedziny testów, jak i punkty normalizacji.
