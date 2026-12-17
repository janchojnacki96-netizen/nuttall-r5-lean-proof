# Alfa CII · prosta osobliwości dla szeregu po zgrupowaniu

17 grudnia 2026 · [Punkty 2, 4 i 5](STATUS.md#kolejnosc) · [Dane](ALFA_LXXVIII.md) · [Przesuwanie pochodnych](ALFA_XCI.md) · [Wniosek](ALFA_CIII.md) · [Test](check_alfa_cii.py)

**Twierdzenie o szeregu.** Przyjmijmy obie klasy z [XCIX §§1–2](ALFA_XCIX.md), każdą z osobna. W klasie (91.5) używamy stałych grup (99.1). W klasie (80.1) zakładamy $-\log w_n/u_n\to\infty$ i (78.2) lub (78.3). Niech
$$
 g(Y)=P_1(Y)e^{-a_1Y}+\sum_n e^{-A_nY} B_n(A_nY),
 \qquad R=\liminf_n D_n/A_n\in[0,\infty].
\tag{102.1}
$$
Szereg po grupach jest normalnie zbieżny w $\Re Y>-R$. Jeżeli $R<\infty$, **w żadnym punkcie prostej $\Re Y=-R$ nie ma przedłużenia holomorficznego z tej półpłaszczyzny**. Przy $R=\infty$ funkcja jest całkowita. Wartość $R$ uwzględnia kasowanie dowolnie bliskich wag. Dowód poniżej nie korzysta z asymptotyki wyznaczników ani z ogólnego twierdzenia lukowego.

## 1. Pojedyncza grupa po wielu różniczkowaniach

Niech $E_n=E_n^*$ z (78.2) albo (78.3), zatem $\log E_n=-D_n+O(1+\log A_n)$. Na każdym zwartym zbiorze zmiennej $Y$ mamy
$$
 |B_n(A_nY)|\le E_n\exp(o(A_n)).
$$
Wynika to z (78.4), bo $N_n\le A_n^\eta$ z pewnym $\eta<1/2$, $\delta_n=\max(w_n,e^{-u_n^2})=o(1)$, a w (78.3) bierzemy $N_n=d_0+1$. Dowodzi to zbieżności z tezy przez wielomianową liczność XXXV. Odtąd niech $R<\infty$.

Dla $m$ całkowitego dodatniego piszemy
$$
 (-\partial_Y)^m(e^{-A_nY}B_n(A_nY))
 =A_n^m e^{-A_nY} Q_{n,m}(A_nY),\qquad Q_{n,m}=(1-\partial_z)^m B_n .
$$
Z (78.4) przez różniczkowanie szeregu i sumę dwumianową na każdym ustalonym $|Y|\le K$ mamy
$$
 |Q_{n,m}(A_nY)|\le E_n\exp\left(
 O\big(N_n(1+\log(N_n+1)+u_n^2)\big)+4\delta_n(KA_n+m)\right).
\tag{102.2}
$$
Stałe są niezależne od $m$. Przy $A_n\asymp A$, $m\asymp A$ logarytm kosztu jest $o(A)$ w obu klasach. Przy (80.1) z superwykładniczo małą szerokością w zmiennej $u_n$ jest nawet $O(A^\xi)$ dla ustalonego $\eta<\xi<1/2$.

Ustalmy $Y_0$ i $A_n/A\in[1/2,2]$, $m\asymp A$. Rozpatrzmy pierwsze $N_n$ pochodnych $Q_{n,m}$ w $z_0=A_nY_0$ z normą maksimum $J$. Dla (78.2) zachodzi
$$
 J(Q_{n,m},z_0)\ \ge\
 E_n\exp\big(-C N_n\log(2+A)-Cw_n A\big).
\tag{102.3}
$$
W bazie kolejnych operatorów $\partial_z+h_j$ z XCI §1 macierz różniczkowania to $D=-\operatorname{diag}(h_j)+S$, gdzie $S$ jest przesunięciem z jedynkami nad przekątną i węzły liczymy z krotnościami. Wpisy $(I-D)^{-1}$ na przekątnej i powyżej są iloczynami liczb $1/(1+h_j)\le1$. Wartości bezwzględne wpisów $(I-D)^{-m}$ są więc ograniczone przez wpisy
$$
 (I-S)^{-m}=\sum_{j<N_n}{m+j-1\choose j} S^j.
$$
Obie zmiany bazy kosztują razem co najwyżej $(1+w_n)^{2N_n}$. Aby odzyskać dane $B_n$ w zerze, stosujemy następnie (91.1) na odcinku $-z_0$. Ponieważ $E_n\le J(B_n,0)$, otrzymujemy (102.3). Żaden mianownik nie zawiera różnicy dwóch węzłów tej samej grupy.

Dla (78.3) nie tworzymy macierzy o rozmiarze liczby wag. W bazie $z$ niech $P(z)=\sum_{j\in n}P_j(z/A_n)$. Jej największy współczynnik co do modułu to $E_n$. Dla $w_n\le A^{-D}$ przy każdym ustalonym $D$ i dużym $A$, na $|z|\le KA$ pochodne do rzędu $d_0$ różnicy
$$
 Q_{n,m}(z)-(1-\partial_z)^mP(z)
$$
są $O(E_n w_n(1+A)^{C_{d_0}})$. Istotnie w każdym wyrazie po wyłączeniu $e^{-h_jz}$ mamy sumę po $l\le d_0$ z czynnikami $(-1)^l{m\choose l}(1+h_j)^{m-l}$ przy pochodnej wielomianu. Różnica czynnika $(1+h_j)^{m-l}e^{-h_jz}$ od 1 jest $O(Aw_n)$, a suma modułów współczynników danego stopnia nie przekracza $E_n$. Dla $P$ powyższy dowód (102.3) działa z $N_n=d_0+1$, $w_n=0$. Stąd w tej opcji $J(Q_{n,m},z_0)\ge E_n(1+A)^{-C}$ przy rozpatrywaniu tylko $d_0+1$ pochodnych. Wykorzystaliśmy tu zgodność znaków i szybkość zaniku szerokości.

## 2. Co wymuszałaby regularność w jednym punkcie

Przypuśćmy, że $g$ przedłuża się przez $-R+i\tau$. Weźmy $Y_0=1-R+i\tau$. Domknięty dysk o środku $Y_0$ i promieniu 1 mieści się w sumie półpłaszczyzny i otoczenia przedłużenia. Jest zatem miejsce na dysk o promieniu $1+2\epsilon$ z $\epsilon>0$. Wybieramy $A=A_n\to\infty$ na podciągu $D_n=RA+o(A)$. Dla $|\zeta|\le1$ badamy
$$
 W_m(\zeta)=e^A A^{-m}(-\partial_Y)^m g(Y_0+\zeta/A).
$$
Oszacowanie Cauchy'ego z promieniem $1+\epsilon$ i $\log m!=m\log m-m+O(\log m)$ daje dla $t=m/A$
$$
 A^{-1}\log|W_m|\le 1+t\log t-t-t\log(1+\epsilon)+o(1).
$$
Dla pewnych $c>0,\lambda>0$ mamy zatem $|W_m|\le e^{-3cA}$ równomiernie przy $|t-1|\le\lambda$.

Możemy ograniczyć sumę do **całych** grup $1/2\le a_i'=A_i/A\le2$. Dla jasności w dalszych wzorach $a_i'$ jest ilorazem środków. Przez (102.2), $\log E_i\le-RA_i+o(A_i)$ w sensie górnej osłony oraz $\Re Y_0=1-R$, logarytm modułu wyrazu jest co najwyżej
$$
 A(1+t\log a_i'-a_i')+o(A_i+m)+a_i'.
$$
Dla $a_i'\notin[1/2,2]$ pierwszy składnik jest $\le-c_0(A+A_i)$ po zmniejszeniu $\lambda$. Błąd ma dowolnie mały współczynnik od pewnego $i$ jednostajnie w $m$. Skończenie wiele wcześniejszych grup, w tym pierwsza waga, daje $e^{-m\log A+O(m+\log m+A)}$ bezpośrednio. Sumując przez XXXV i zmniejszając $c$ dostajemy dla sumy na paśmie
$$
 \sup_{|\zeta|\le1}\left|\sum_i W_{i,m}(\zeta)\right|\le e^{-2cA},
 \qquad W_{i,m}=e^{A-m\log A} A_i^m e^{-A_iY_0-a_i'\zeta}
 Q_{i,m}(A_iY_0+a_i'\zeta).
\tag{102.4}
$$
Wolno różniczkować, gdyż dla każdego ustalonego $m$ robimy to wewnątrz półpłaszczyzny normalnej zbieżności. Dalej pokażemy sprzeczność dwiema drogami, zależnie od liczby wag i odstępów.

## 3. Dowolne odstępy przy (91.5)

Bierzemy $m$ najbliższe $A$. W paśmie łączny rząd układu $N=A^{o(1)}$. Funkcje $W_{i,m}$ są sumami wielomianów stopnia $\le d_0$ razy wykładniki o parametrach $a_j/A$ ograniczonych przez 3. W (102.4) pierwsze $N$ pochodnych w zerze są ograniczone przez $N!e^{-2cA}$. Oddzielenie wybranej grupy $n$ od reszty jest co najmniej $A^{-O(1)}$ przez (99.1), także dla jej lewego sąsiada. Z (91.2) wynika
$$
 J(W_{n,m},0)\le e^{-2cA+A^{o(1)}}.
$$
Usunięcie $e^{-\zeta}$ kosztuje najwyżej $2^{N_n}$. Tymczasem $a_n'=1$, $e^{A-A\Re Y_0}E_n=e^{o(A)}$, więc (102.3) daje dolną granicę $e^{-o(A)}$. To sprzeczność. Ten argument działa również wtedy, gdy podziały wewnątrz grupy byłyby numerycznie źle uwarunkowane.

## 4. Rozdzielone środki, również przy nieograniczonej liczbie zgodnych wag

Przy (80.1) w paśmie mamy $A^{o(1)}$ grup i $|\log a_i'-\log a_j'|\ge A^{-o(1)}$ dla $i\ne j$. Zdefiniujmy
$$
 L_i(m)= A+m\log a_i'-A_i\Re Y_0+\log E_i .
$$
Dla wybranego $n$ zachodzi $L_n(m)=o(A)$ niezależnie od $m$. Odrzućmy całkowite $m$ z $|m/A-1|\le\lambda$, dla których choć jedna para spełnia $|L_i(m)-L_j(m)|\le A^{3/4}$. Każda para wyklucza co najwyżej $1+2A^{3/4}/|\log(a_i'/a_j')|$ liczb całkowitych, razem $A^{3/4+o(1)}$. Zostaje dopuszczalne $m$. Niech $i$ maksymalizuje $L_i(m)$. Dla tego indeksu (102.3) i wariant ze zgodnymi znakami dają
$$
 \sup_{|\zeta|\le1}|W_{i,m}(\zeta)|\ge \exp(L_i(m)-O(A^\xi))
$$
dla pewnego $\xi<1/2$ większego niż wykładnik liczności w (78.2). Przechodzimy od pochodnych do supremum przez Cauchy'ego, płacąc najwyżej $N_i!\,C^{N_i}$ za zmianę skali i wykładnik $e^{-a_i'\zeta}$. Pozostałe wyrazy mają łączną osłonę $\exp(L_i(m)-A^{3/4}+O(A^\xi)+o(\log A))$ z (102.2). W punkcie największego modułu wybranego wyrazu otrzymujemy sprzeczność z (102.4), bo $L_i(m)\ge L_n(m)=o(A)$. Dowodzi to tezy.

**Zakres.** W §3 potrzebujemy małej całkowitej liczby danych na paśmie, w §4 małej liczby rozdzielonych środków. Nie używamy samej wielomianowej liczności XXXV jako zastępstwa dla którejkolwiek z tych przesłanek. [Test](check_alfa_cii.py) sprawdza rachunek pochodnych, odwrotną macierz trójkątną oraz rozdzielenie w skończonym przykładzie.
