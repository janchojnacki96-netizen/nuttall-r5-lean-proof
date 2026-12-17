# Alfa CCX · kiedy porównanie jednego momentu rozstrzyga całą półoś

17 grudnia 2026 · [C4–C5](PLAN_ABC_PO_CXCVIII.md) · [Monotoniczność](ALFA_CC.md) · [Moment](ALFA_CCIV.md) · [Certyfikaty](check_alfa_ccx.py)

**Wynik.** Dla każdego wymiernego $a>0$ porównanie $R(a)$ z liczbą wymierną można zakodować w teście pierwszej całki, zarówno w zerze, jak i w minimum wewnętrznym, już dla rzędu dwa. Używamy jednej wagi i wielomianu stopnia dwa lub trzy. Poniżej podajemy dokładny zakres przekształcenia porównań i cztery certyfikowane minima.

Niech $s=Ae^t$, $f(t)=e^{-s}P(s)$, $u=s-a$ i
$$
 R=R(a)=\int_0^\infty\frac{e^{-v}}{a+v}\,dv,\qquad
 B=1-a+a^2R,\qquad C=2-a+a^2-a^3R.
$$
Liczby $B,C$ są całkami z tym samym jądrem i licznikami $v^2,v^3$, zatem są dodatnie. Mamy
$$
 N=a+1-a(a+2)R=\frac1{a+2}\int_0^\infty
 \frac{v(v-2)^2e^{-v}}{a+v}\,dv>0 .\tag{210.1}
$$
Przez bezpośrednie różniczkowanie
$$
 T_{2,0}=s e^{-2s}Q,\quad Q=P^2-P(P'+sP'')+s(P')^2,\qquad
 T_{2,1}=f^2+g_1 f' .
$$
W $Q$ pochodne są po $s$, w ostatnim wzorze po $t$. Przy $P(a)=1$, $P'(a)=0$ otrzymujemy $e^{2a}T_{2,1}=1-a e^a g_1$ w $s=a$.

## 1. Brzeg dla dowolnego a

Bierzemy $A=a$, $P=1+c u^2$, $c>1/(2a)$. Mamy
$$
 Q=1-2ac-4cu+(2c+2ac^2)u^2+c^2u^4 .
$$
Znak przechodzi dokładnie raz z minusa na plus na $u>0$ przez regułę znaków Kartezjusza i znaki końcowe. Z (200.1)
$$
 m_f(2)=1\ \Longleftrightarrow\
 1-a(R+cB)\ge0\ \Longleftrightarrow\
 c\le c_*(a):=\frac{1/a-R}{B}.\tag{210.2}
$$
Przy $c>c_*$ mamy $m_f(2)\ge2$. Próg jest wewnątrz badanego zakresu, gdyż $c_*-1/(2a)=N/(2aB)>0$. Równość daje dopuszczalne zero brzegowe. Poniżej progu znak jest ścisły.

## 2. Styk we wnętrzu dla dowolnego a

Teraz $P=1+u^2/(2a)+d u^3$, $d>0$. Przy $a<1$ wymagamy dodatkowo $d<1/(2a)$. Mamy
$$
 \begin{split}
 Q={}&-(6ad+2/a)u+(3/(2a)-9d)u^2+4du^3\\
 &+(3ad^2-d/(2a)+1/(4a^2))u^4+(d/a)u^5+d^2u^6 .
 \end{split}
$$
Współczynnik przy $u^4$ jest dodatni przez warunek na $d$ dla $a<1$, dla $a\ge1$ przez ujemny wyróżnik trójmianu w $d$. Zatem po prawej od zera $Q$ ma dokładnie jedno przejście z minusa na plus. W $u=0$ przechodzi z plusa na minus z niezerową pochodną. Wybieramy wymierne $0<A<a$ dostatecznie blisko $a$, by $P,Q>0$ na $[A,a)$ w zmiennej $s$. Dla wymiernego $d$ można to wykonać przez połowienie i sprawdzenie wielomianów $P,Q/(-u)$ na domkniętym odcinku. Po prawej $P$ jest dodatni.

Testujemy wyłącznie minimum ilorazu $T_{2,1}/f$ w $t=\log(a/A)>0$. Z (200.1)
$$
 m_f(2)=1\ \Longleftrightarrow\
 1-a\big(R+B/(2a)+d C\big)\ge0
 \ \Longleftrightarrow\
 d\le d_*(a):=\frac{N}{2aC}.\tag{210.3}
$$
Znów po przekroczeniu progu mamy $m_f(2)\ge2$. Próg jest dodatni, a dla $a<1$ leży poniżej $1/(2a)$, bo $C-N=(a-1)^2+a(a+1)(2-a)R>0$ w tym zakresie. Przy $d=d_*(a)$ mamy dokładnie podwójne zero wewnętrzne przez prostotę zera $Q$ i (200.1). Jest dopuszczalne dla ostatniego rozmiaru.

**Zakres redukcji.** Dla wymiernego kandydata $q$ podstawiamy $q$ zamiast $R$ we wzorze na $c_*$ albo $d_*$. W dostatecznie małym otoczeniu $R$ wszystkie nierówności dopuszczalności są ścisłe i mianowniki dodatnie. Obie funkcje kandydata są ściśle malejące. Dla $c_*$ wynika to z pochodnej $-1/B^2$. Dla $d_*$ licznik pochodnej po pominięciu dodatniego mianownika to $-a(a+2)(2-a+a^2)+a^3(a+1)=-4a$. Zatem sukces na poziomie 1 oznacza $q\ge R$, a styk oznacza $q=R$. Dla dowolnego $q$ uruchamiamy równocześnie rozdzielanie przedziałów dla $R,q$ i szukanie przedziału obejmującego oba, na którym powyższe otwarte warunki są spełnione. Jedna z prób się powiedzie także przy równości. Jest to redukcja do testu słabej nierówności, a w przypadku równości do rozpoznania styku. Sama odpowiedź o minimum równym 1 nie odróżnia styku od ścisłego sukcesu.

## 3. Cztery minima z wymiernymi parametrami

W obu przykładach $A=1$. Dla pierwszego bierzemy $a=1$, $1/2<c<1$, dla drugiego $a=2$, $0<d<1/20$. W drugim $P\ge1$ dla $u\ge-1$ i $Q(-v)>0$ przy $0<v\le1$, bo ujemne składniki $-4dv^3-dv^5/2$ mają razem moduł $\le(9/2)dv<v$. Zatem wybór $A$ jest wspólny dla całego przedziału. W tabeli $p$ oznacza **licznik parametru**.

| parametr | $p$ | $m_f(2)$ dla $p/10^{50}$ | $m_f(2)$ dla $(p+1)/10^{50}$ |
|---|---|---|---|
| $c$ | 67687502817870086844136127504172485846471200668367 | 1 | 2 |
| $d$ | 02464708796615496391285787466330259645608460311871 | 1 | 2 |

[Skrypt](check_alfa_ccx.py) umieszcza próg ściśle między parametrami. Całkę $R$ obcina w 160, na $[0,160]$ używa wielomianu Taylora stopnia 660 dla $e^{-v}$ z błędem całki co najwyżej $160^{662}/(a\,662!)$. Ogon ma osłonę $(2/5)^{160}/a$. Całki z $v^j/(a+v)$ oblicza przez dzielenie wielomianów, logarytm przez szereg z dodatnią resztą ograniczoną geometrycznie. To rachunek wymierny.

Pozostaje dowieść sukcesu przy dwóch całkowaniach. Dla obu rodzin $Q\ge1$ przy $s\ge6$ bezpośrednio ze wzorów. Dla drugiej wystarcza $u\ge4$ i dolna osłona $-1.6u+0.3u^2+0.05u^4$. Z (196.2) wszystkie wyższe poziomy są więc tam dodatnie. Dla $s\ge1$ funkcje $f,g_1,g_2$ oraz moduły ich pochodnych po parametrze są $\le100$ przez całkowanie majoranty $e^{-x}(1+x)^3$, z $\log(x/s)/x\le1$ przy drugiej całce. W obu rodzinach $P\ge1$.

Na samym progu $T_{2,1}\ge0$. Dla $s\le6$ w (196.2) dla $T_{2,2}$ ograniczamy całkę do $x\in[6,7]$ i wewnętrzną dla $T_{2,1}(x)$ do $y\in[8,9]$, w zmiennych wykładniczych. Dostajemy dolną osłonę przez całkę z
$$
 g_1(s)\,\frac{f(x)g_2(x)}{g_1(x)^2}\,
 \frac{T_{2,0}(y)g_1(y)}{f(y)^2}\,\frac{dx}{x}\frac{dy}{y},
$$
gdzie argument oznacza teraz zmienną wykładniczą. Mamy $g_1(s)\ge e^{-8}/8$, $f(x)\ge e^{-7}$, $g_2(x)\ge e^{-9}/81$ przez całkowanie na $[8,9]$ z $\log(8/7)\ge1/8$, $T_{2,0}(y)\ge e^{-18}$ i $g_1(y)\ge e^{-10}/10$. Wynik jest większy niż
$$
 (3^{52}\cdot8\cdot81\cdot10\cdot100^4\cdot7\cdot9)^{-1}>10^{-40}.
$$
Ponieważ $T_{2,2}=g_1^2-fg_2$, zmiana parametru do $10^{-46}$ zmienia go co najwyżej o $4\cdot100^2\cdot10^{-46}<10^{-40}$. To wystarcza dla obu prawych końców z tabeli. Lewy poziom w każdym wierszu wynika z (210.2) lub (210.3) i porażki na poziomie zero.

**Co pozostaje.** Dokładne porównania $R(a)=q$ występują w realnych testach całej półosi nawet dla dodatnich wielomianów na badanej dziedzinie. Powyższe redukcje nie dowodzą nierozstrzygalności, nie zakładają niewymierności $R(a)$ i nie rozstrzygają wszystkich równości dla danych wymiernych.
