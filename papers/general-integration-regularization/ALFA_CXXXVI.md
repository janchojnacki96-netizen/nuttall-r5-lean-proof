# Alfa CXXXVI · oba położenia maksimum i obie granice

17 grudnia 2026 · [Kryterium](ALFA_CXXXIV.md) · [Wzrost kwadratowy](ALFA_CXXXV.md) · [Test interpolacyjny](ALFA_CXXXII.md) · [Przypadki brzegowe](ALFA_CXXXVII.md)

**Cel.** Niech $C_*>B_k$. Dla każdego ustalonego małego $0<6\eta<C_*-B_k$ bierzemy $q,T,R$ z CXXI z $C_*$ w miejscu $c$. Dowodzimy $m_f(r)>2q$ dla nieograniczenie wielu $r$, a przy (134.4) dla wszystkich dostatecznie dużych $r$. W obu częściach zachowujemy warunek izolacji CXXXIV dla wybieranej grupy.

## 1. Maksimum ograniczone kosztem, $s_*=1/\Gamma<\sigma_k$

Przy (134.4) jesteśmy w sytuacji CXXX, z jednym osłabieniem. W (132.3) w iloczynie po grupach uwzględniamy tylko te z $D_i\le q$. Wystarcza (134.1) przy $\beta\xi$, ponieważ stopień bez pierwszej potęgi to $o(q/T^2)=o(R/T)$, a każdy czynnik kosztuje w logarytmie $O(T)$. Na lokalnej karcie grupy z $D_i>q$ dają łącznie po normalizacji co najwyżej $\exp(-q+O(R))$ przez (131.5), (132.4) i (132.5) przy ustalonym $\xi$. Nie potrzeba odstępów tych grup od siebie. Stosujemy CXXXII–CXXXIII. Różnica w liczeniu nie dotyczy (133.1), gdzie wykorzystujemy wzrost XXXV i uwzględniamy wszystkie grupy karty.

Dla samej granicy górnej wybieramy podciąg grup $i_j$ realizujący $\Gamma$. Dla ustalonego małego $\xi>0$ i każdej z grup $i_j$ bierzemy
$$
 r_j(\xi)=\left\lfloor\exp\left(\frac{u_{i_j}}{s_*-3\xi/2}\right)\right\rfloor.
$$
Dostajemy $s_*-2\xi<x_{i_j}<s_*-\xi$ i $D_{i_j}=o(R)$ dla dużych $j$. Konstrukcja CXXXII z ograniczeniem kosztu z pierwszego akapitu daje
$$
 R^{-1}\log\|I_0\|\ge-2C_1\xi-K\xi\log(\rho/\xi)-o_\xi(1)
$$
jednostajnie po $0\le\delta\le\delta_1$. Dla $\xi_l\downarrow0$ wybieramy kolejno tak duże $j(l)$, by pozostały błąd był mniejszy od $\xi_l$, wybrany koszt był $\le\xi_l R$, a rzędy rosły. Na tym jednym ciągu (132.1) zachodzi przez (130.4). Działa też (127.3) przed doborem $\delta$, bo $x_{i_{j(l)}}\to s_*$, $D_{i_{j(l)}}/R\to0$ i osłona od góry nie wymaga podciągu w (134.4). Teraz, dopiero po ustaleniu ciągu, dobieramy $\delta$ jak w CXXXIII §2. Dalej stosujemy CXXXIII bez zmiany.

## 2. Maksimum wewnętrzne, $s_*=\sigma_k\le1/\Gamma$

Bierzemy mały stały dodatni czas $\theta_b$ i wokół niego przedział $I=[\theta_b-d,\theta_b+d]$ taki, że dla $\theta\in I$
$$
 x_b(\theta)=\sigma(\theta)<s_*,
 \qquad C_b(\theta)=B(x_b(\theta),0,\theta)>C_*-\eta .
$$
Jest to gałąź z (60.3), z jednoznacznym, niezdegenerowanym maksimum. Bierzemy $P(\theta), C_a(\theta), \lambda_a$ jak w CXXVII §1 z tym nowym $C_b$. Wybieramy małą stałą kartę $|x-x_b(\theta_b)|\le h$ z prawym końcem **ściśle poniżej** $s_*$. Najpierw ustalamy dyski i długości prostokątów z CXXXIII §1, następnie $h$, potem ewentualnie zmniejszamy $d$ tak, aby $|x_b(\theta)-x_b(\theta_b)|<h/4$. Lokalna analityczność oraz (95.1) zachodzą na nieco większych dyskach. Poza kartą występuje stały ubytek w skali $R$ na obszarach wewnętrznych przez jedyność z LX i zwartość, na końcach przez LXXIX §2 i dwa ścisłe warunki z (44.2) w sensie LIII §1. Możemy tu zmniejszyć stałą $\delta_1>0$. Wysokość bez kosztu na karcie ma osłonę $O(\delta_1)R+o(R)$ od góry.

Najpierw ustalamy **stałe** $0<\delta\le\delta_1$, $a=1$. Niech $x_0=x_0(\delta)$ maksymalizuje na karcie
$$
 G(x,C_b(\theta_b)-\delta,\theta_b).
$$
Przy $\delta=0$ mamy $G=v(B-C_b)$ oraz $G_{xx}=v B_{xx}<0$ w maksimum. Dlatego dla małego $\delta$ zachodzi $x_0=x_b(\theta_b)+O(\delta)$, maksimum jest wewnętrzne i ma ścisłą ujemną drugą pochodną na całej małej karcie. Jego wartość jest co najmniej $v(x_b(\theta_b),\theta_b)\delta$. Z (79.2) wynika (135.2) dla $\theta=\theta_b+z/T$ w $z=0$.

## 3. Odzyskanie masy przy stałym podniesieniu

Potrzebna jest jedna grupa $*$ z $x_*\to x_0$, $D_*/R\to0$. Przy (134.4) wybieramy ostatni środek podciągu poniżej $x_0 T$. Wtedy $D_*\le q^{x_0/s_*+o(1)}$ i $x_0/s_*<1$. Dla granicy górnej bez (134.4) wybieramy grupy $i_j$ realizujące $\Gamma$ oraz $r_j=\lfloor\exp(u_{i_j}/x_0)\rfloor$. Działa ta sama osłona, bo $\Gamma\le1/s_*$. W obu sytuacjach mamy (134.2).

Stosujemy (131.2)–(131.5) z normalizacją $e^{-\mathcal P(x_0,\theta)}$. Nie używamy dodatniego znaku $\Re\mathcal P_x$, lecz (135.2) i drugiej części (131.1). Cała karta leży po lewej stronie $s_*-\xi$ dla pewnego stałego $\xi>0$. Zatem w (132.3) możemy pominąć pierwszą potęgę, a w iloczynie umieścić **wszystkie** pozostałe grupy karty z $D_i\le q$. Stopień jest $o(R/T)$ przez (134.1). Każdy czynnik kosztuje $e^{O(T)}$ na dysku, a jego odwrotność na prostokącie $\mathcal B$ ma tę samą osłonę przez (134.2). Interpolacja CXXXII §2 daje $\|PH\|\le e^{o(R)}$. Wybrana grupa daje dokładnie
$$
 e^{\mathcal P(x_*,\theta_b)-\mathcal P(x_0,\theta_b)} b_{*,l}
$$
o module $\ge e^{-o(R)}$ przez $x_*\to x_0$, (79.2) i koszt. Grupy nieuwzględnione w iloczynie poza wybraną dają w sumie $\le e^{-q+O(R)}$ przez (131.5). Stąd $\log\|I_0\|=o(R)$. Z CXXXV §2 oraz drugiej implikacji §1 na stałym małym odcinku w $z$ dostajemy
$$
 \max_{|z|\le a_0,\ z\in\mathbb R}|I(\theta_b+z/T,1)|
       \ge \exp(c_1\delta R-o_\delta(R)),\qquad c_1>0 .
 \tag{136.1}
$$
Tu $I$ to (131.4) bez normalizacji. W (136.1) wykorzystaliśmy zmianę części rzeczywistej $\mathcal P(x_0,\theta)$ na rzeczywistym odcinku o $O(R/T)$ przez (79.2).

## 4. Powrót do znaku

Przy $a=-1$ na $I$ oraz przy dowolnym $a$ dla $|\theta-\theta_b|\ge 3d/4$ mamy $C_a(\theta)\ge C_b(\theta)+\delta$. Z (79.2) i $v$ oddzielonego od zera na karcie wynika dla sumy (131.4) górna osłona $\exp(-c_2\delta R+o_\delta(R))$ przez (131.5). Dobieramy teraz $\delta\to0$ schodkowo. Dla każdej kolejnej stałej $\delta_l\downarrow0$ bierzemy próg, powyżej którego obie osłony gwarantują odpowiednio moduł większy od $l$ i mniejszy od $1/l$. Przy (134.4) zwiększamy progi ściśle i stosujemy $\delta_l$ aż do następnego progu. Dla granicy górnej wybieramy po jednym rosnącym rzędzie z odpowiedniego ciągu w §3 dla każdego $l$. Nie wymagamy, by (136.1) działało jednostajnie dla wszystkich $\delta$.

Stosujemy (129.1) z $v=v(x_b(\theta),\theta)$, $w(\theta)=2i\cosh v$ i odpowiadającym $K_0$. W punkcie $\widehat\theta$ z (129.1) nowym środkiem jest $x_0'=x_b(\widehat\theta)$, niezależnie od tego, który składnik ma największy moduł. Przez $\delta\to0$ i niezdegenerowane maksimum na zwartej rodzinie mamy (135.2) z $x_0'$ i $\Re\mathcal P(x_0',\widehat\theta)=o(R)$. Dla $z=T(\theta-\widehat\theta)$ zamrażamy prostokąty. Porównanie (133.1) działa jednostajnie, ponieważ górna osłona wysokości bez kosztu to $o(R)$, a na bokach jest stały ubytek w skali $R$. Po usunięciu obrotu wykorzystujemy CXXXV §2 i **pierwszą** implikację §1 dla $w$. Dostajemy (124.3) z błędem $o(1)$ w module masy. Dysk w $w$ jest stały co do promienia, środek może się przesuwać w zwartej rodzinie.

Na całej karcie maksimum rzeczywistych działań po odjęciu kosztów jest $\le o(R)$ również po zaokrągleniu. To daje (79.4). Poza kartą pozostaje zapas z §2. Wybór $p'\le r$ jest możliwy przez $C_b>C_*-\eta$. Stosujemy CXXV–CXXVI, jak w CXXXIII §3. To daje $m_f(r)>2q$ na wymaganych rzędach. Przejście $\eta\downarrow0$ daje (134.3), a przy (134.4) także granicę dolną $C_*$. Wraz z CXXXIV §2 kończy to przypadek $C_*>B_k$.

**Miejsca kontroli.** Nowe zastosowanie nie korzysta z (94.1) ani z rozdzielania sąsiednich faz. Istotne są osłony z (131.5), stała luka do $s_*$ przy ustalonym $\eta$ i dodatnim czasie, dwa różne użycia CXXXV oraz kolejność doboru $\delta$ i rzędów.
