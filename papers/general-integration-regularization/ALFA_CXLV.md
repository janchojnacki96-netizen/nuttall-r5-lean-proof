# Alfa CXLV · jeden maksymalizator w granicy wystarcza

17 grudnia 2026 · A i D · [Twierdzenie](ALFA_CXLIV.md) · [Lemat](ALFA_CXXXV.md) · [Interpolacja](ALFA_CXXXII.md)

## 1. Osłona słabsza od kwadratowej

W obu implikacjach CXXXV wystarczy
$$
 \limsup_{R\to\infty}R^{-1}\log M(a)\le a\,\omega(a),\qquad
 \omega(a)\to0\quad(a\downarrow0).\tag{145.1}
$$
Przez $M(a)$ rozumiemy tu normę z (135.1). Istotnie w dowodzie CXXXV zastępujemy $(K+1)a^2$ przez $a(\omega(a)+a)$, po zwiększeniu $\omega$ do części nieujemnej. Po ustaleniu kroku $A/R$ wybieramy $a$ z $C_0(\omega(a)+a)A<\log(6/5)$ i $\omega(a)+a<\log(3)/(8A)$. Dla wykładniczej małości skalaru wystarczy ponadto $a(\omega(a)+a)<c_0\epsilon/2$. Wszystkie stałe dotyczą **ustalonego** dysku testów.

Źródłem takiej osłony będzie rodzina wykładników o wysokościach $H_i$ w skali $R$ z $\max H_i=o(1)$ oraz z warunkiem na każdym podciągu
$$
 H_i\to0\quad\Longrightarrow\quad x_i\to x_0
 .\tag{145.2}
$$
Jeśli zmiana po usunięciu wspólnego wykładnika kosztuje najwyżej $Ca|x_i-x_0|+o(1)$ dla $|z|\le a$, to dla dowolnego $\xi>0$ poza $|x_i-x_0|<\xi$ występuje stała strata zależna od $\xi$. Dla dość małego $a$ pozostaje połowa straty. W środku dostajemy $Ca\xi+o(1)$. Najpierw bierzemy granicę górną po rzędach, potem zmniejszamy $a$, w końcu $\xi$. Nie korzystamy z modułu ciągłości maksymalizatora.

## 2. Duża masa na odcinku przy stałym parametrze C

Ustalmy $0<6\eta<c-B_k$ i $q$ z CXXI przy $c$. Odtąd $T=\log q$, $R=q/T$, $x_i=u_i/T$. Zmiana skali z CXLIV wynosi $o(1)$ dla położeń i ograniczonych kosztów znormalizowanych. Wybieramy $\theta_0$ z jedynym zwycięzcą $(x_0,b_0)$ i $C_0=B(x_0,b_0,\theta_0)>c-\eta$. Na małej stałej karcie wokół $x_0$ używamy (131.2)–(131.5). Karty zewnętrzne mają ścisły ubytek z LXXIX oraz jedyności w granicy. W szczególności nie wymagamy $G_x>0$.

Przy $z=T(\theta-\theta_0)$ i stałym $C=C_0-\delta$ piszemy $\mathcal P_i(z)=qF_*(x_i,C,\theta)$, z $\sigma=x_iT/L$. Dopuszczamy dowolny ciąg $\delta\ge0$ dążący do zera. Wybieramy indeks $*$ maksymalizujący $\Re\mathcal P_i(0)-D_i$ na karcie. Przez (79.2) i zbieżność zbiorów zachodzi (145.2) dla $H_i=(\Re\mathcal P_i(0)-D_i)/R$. W szczególności $x_*\to x_0$. Dla funkcjonału
$$
 I_z(g)=e^{D_*-\mathcal P_*(z)}\Lambda(Wg)
$$
z (131.3)–(131.4) mamy (145.1) przez (131.5) i $\partial_z\partial_x\mathcal P=O(R)$ z (95.1). Iloraz różnicowy pochodnej fazy względem $x_*$ ma jednostajny zapas na małym dysku przez (95.1). Można trzymać dysk wokół $x_0$, bo $x_*$ leży w jego środkowej połowie. W dowodzie CXX dzielenie przez $x-x_*$ kosztuje wtedy najwyżej stały czynnik przez zasadę maksimum.

W (132.3) pomijamy pierwszą potęgę i zerujemy wszystkie pozostałe grupy karty z $D_i\le q$. Przez (144.1) na nieco większym przedziale stopień jest $o(R/T)$, mianowniki i odwrotności na prostokącie wybranej grupy kosztują $e^{O(T)}$ na czynnik. CXXXII §2 daje $\|PH\|\le e^{o(R)}$ i wkład $e^{D_*}b_{*,l}$ o module co najmniej 1. Grupy z $D_i>q$ kosztują po normalizacji $e^{-q+O(R)}$ łącznie. Zatem $\log\|I_0\|=o(R)$, a przez §1
$$
 \log\max_{-1\le z\le1}|I_z(1)|=o(R).\tag{145.3}
$$
Do górnej osłony na całym rzeczywistym odcinku używamy (79.2), bo zmiana rzeczywistej części działania przy stałym $C$ kosztuje $O(R/T)$. Do dolnej wystarczy dowolnie mały stały odcinek. Wielkość $D_*$ może być rzędu $R$.

## 3. Wybór wysokości bez różniczkowania maksimum

Trzeba uniknąć błędnego wnioskowania $o(R)=o(\delta R)$. Aby wybrać powoli malejące podniesienie, najpierw sprawdzimy (145.3) dla małego stałego podniesienia. Dla małych **stałych** $\delta$ położenia bliskie maksimum są w odległości $\rho(\delta)\to0$ od $x_0$, ale to samo nie daje dowolnie małej straty przy ustalonym $\delta$. Używamy drugiej implikacji §1 bezpośrednio na stałym dysku testów. Ustalamy jeden duży krok $A/R$ z (120.3) i tak małe $\xi$, by $2C\xi$ spełniało oba ograniczenia na $\omega(a)+a$ w §1. Na zewnątrz $\xi$ mamy stałą stratę przy $\delta=0$, a więc również przy wszystkich dostatecznie małych stałych $\delta$ przez ciągłość. Normalizujemy w każdym przypadku rzeczywistym zwycięzcą przy $z=0$. Mamy wtedy dla małych $a$ osłonę $2C\xi a+o(1)$ w skali $R$, a $\log\|I_0\|=o(R)$ przez tę samą interpolację. Dla każdego $\epsilon>0$ zmniejszamy $a$ dalej, by $2C\xi a<c_0\epsilon/4$. Iteracja daje sprzeczność ze stratą $\epsilon R$. Tak więc (145.3) działa również dla wszystkich tych stałych $\delta$. Jedyność zwycięzcy przy zmienionym $C$ nie jest potrzebna.

Przy stałym małym $\delta>0$ grupa przybliżająca $(x_0,b_0)$ daje wysokość $\ge c_1\delta$ w skali $R$, bo $G_C=-v$. Wybieramy $z_1\in[-1,1]$ z (145.3). Dokładna masa (131.4) bez normalizacji ma tam moduł $\ge\exp(c_1\delta R/2)$ dla dużych rzędów. Teraz dla $|z-z_1|\le2$ wprowadzamy
$$
 C(z,t)=C_0+\delta((z-z_1)^2-t),\qquad -1\le t\le1 .
$$
Dla $t=1,z=z_1$ mamy dokładnie poprzednią masę. Przy $t=-1$ oraz dla $|z-z_1|\ge3/2$ wszystkie wysokości są $\le-c_2\delta$ przez (79.2) i graniczne maksimum przy $C_0$. Osłona (131.5) wystarcza. Przechodzimy do $\delta\to0$ schodkowo jak w CXXXVI §4, zachowując obie nierówności dla masy. Z ciągłości wybieramy $t$ z maksimum modułu równym $\cosh(v(x_0,\theta_0))/|K_0|$ i punkt maksimum oddzielony od końców.

Zamrażamy drogę w tym punkcie. Na stałym dysku przyrostu $z$ mamy $\partial_z\lambda=O(\delta/T+1/T^2)$, więc działa (124.2). Po usunięciu obrotu z $w_0=2i\cosh v(x_0,\theta_0)$ stacjonarność i (95.1) dają zmianę wysokości $\le Ca|x_i-x_0|+o(1)$. W środku działa (145.2), ponieważ $\delta\to0$. Używamy osłony boków z [CXLVI](ALFA_CXLVI.md), (122.5) i (78.5). Wariacja spełnia (145.1), a skalar jest ograniczony na rzeczywistym odcinku. Pierwsza implikacja §1 daje (124.3). Zapas $C_0>c-\eta$, (79.4) i CXXV–CXXVI dają $m_f(r)>2q$. Zmniejszamy $\eta$ i stosujemy (79.1) jak w CXXXIX §3.

## 4. Gdy wygrywa gęsta podstawa CXLIV §3

Wtedy $x_0=s,b_0=0$. Normalizujemy przez $e^{-\mathcal P(s,z)}$ zamiast przez wybrany indeks. Przy stałym $C_0-\delta$ maksimum wysokości może się przesunąć na grupy $L$ na prawo od $s$, więc potrzebna jest inna kontrola. Na małej karcie $\Re\mathcal P_x/R$ jest dodatnia i ograniczona dla rzeczywistych danych. W punkcie $C_0$ wszystkie graniczne grupy z $x>s$ mają wysokość co najwyżej zero. Po odjęciu wysokości w $s$ zmiana przy obniżeniu $C$ wynosi najwyżej $K\delta |x-s|$ przez gładkość $v$. Z (145.2) wynika zatem, że nadwyżka największej wysokości nad wysokością w $s$ jest $\le o(\delta)$ w granicy górnej po rzędach.

Dla uniknięcia straty w iteracji zmieniamy sposób uzyskania dolnej osłony. Wybieramy przy każdym stałym $\delta$ dalszy podciąg z granicą nadwyżki. Jeśli jest dodatnia, zwycięzca leży w $L$ i jest oddzielony od $s$ o stałą zależną od $\delta$. W iloczynie zerujemy wówczas tylko pozostałe grupy $L$ z $D_i\le q$. Na grupach $D$ po normalizacji zwycięzcą mamy stałą stratę, pochłaniającą $e^{o(R)}$ testu. Interpolacja wymaga odstępów wyłącznie w $L$. Stosujemy §3 z normalizacją zwycięzcą.

Jeśli nadwyżka ma granicę zero, używamy normalizacji w $s$. Stosujemy CXXXII z dowolnym małym stałym $\xi'>0$, wybierając grupę $D$ w $(s-2\xi',s-\xi')$. W iloczynie zerujemy wszystkie pozostałe grupy obu list do $s-\beta\xi'$ z $D_i\le q$. To kosztuje $e^{o(R)}$ przez (134.1), (144.1) i izolację wybranej grupy. Blisko $s$ działa pierwsza potęga z (132.3), gdyż po normalizacji mamy osłonę $e^{o(R)}$. Powyżej $s+\beta\xi'$ dla $D$ koszt dominuje, ale dla $L$ nie musiałby. Dlatego w iloczynie zerujemy również **wszystkie** grupy $L$ powyżej $s-\beta\xi'$ z $D_i\le q$, co nadal mieści się w (144.1). Po $\xi'\downarrow0$ mamy $\log\|I_0\|=o(R)$. Obowiązuje argument ustalonego kroku z §3, bo dla małych $\delta$ poza pierwotnym $\xi$ jest stała strata. W obu przypadkach uzyskujemy dużą masę przy stałym $\delta$. Argument przez podciągi daje ją dla wszystkich dużych rzędów na badanym ciągu. Pozostałe kroki §3 są bez zmian.
