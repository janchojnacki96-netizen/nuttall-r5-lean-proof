# Alfa CCXXVIII · ile argumentów może dać dokładne równości momentów

17 grudnia 2026 · [C4 i C5](PLAN_ABC_PO_CXCVIII.md) · [Momenty](ALFA_CCXXII.md) · [Pierwsza całka](ALFA_CCIV.md) · [Zera wewnętrzne](ALFA_CCXXIX.md)

**Wynik arytmetyczny.** Niech $a_1,\ldots,a_N$ będą różnymi dodatnimi liczbami algebraicznymi, $d=\dim_{\mathbb Q}\operatorname{span}\{\log a_i\}$, $M\ge1$. Dla $a>0$ oznaczmy
$$
 R_j(a)=\frac{e^a}{(j-1)!}\int_a^\infty e^{-u}\log^{j-1}(u/a)\,\frac{du}{u},
 \qquad
 h_M(a)=M-\operatorname{trdeg}_{\overline{\mathbb Q}}
             \overline{\mathbb Q}(R_1(a),\ldots,R_M(a)).
$$
Wówczas
$$
 \boxed{\quad\sum_{i=1}^N h_M(a_i)\le M+d.\quad} \tag{228.1}
$$
Na całej grupie dodatnich argumentów algebraicznych o randze multiplikatywnej $d<\infty$ w najwyżej $M+d$ punktach może wystąpić choć jedna nietrywialna relacja wielomianowa o współczynnikach algebraicznych pomiędzy pierwszymi $M$ momentami. Twierdzenie ogranicza liczbę wyjątkowych **argumentów**, niezależnie od liczby wyznaczników i wielomianów, które sprawdzamy w każdym punkcie. Dowód używa twierdzenia Siegela–Szydłowskiego. Nie zakładamy przestępności stałej Gompertza.

## 1. Niezależność funkcji pomocniczych

Niech $\delta=z\,d/dz$ oraz
$$
 E_i=e^{-a_i z},\qquad U_{i,j}(z)=\sum_{n\ge1}\frac{(-a_i z)^n}{n!\,n^j}.
$$
Mamy $\delta U_{i,1}=E_i-1$ oraz $\delta U_{i,j}=U_{i,j-1}$ dla $j>1$. Bierzemy bazę $\lambda_1,\ldots,\lambda_b$ grupy addytywnej generowanej nad $\mathbb Z$ przez $a_i$. To skończenie generowana grupa bez torsji. W polu $K=\mathbb C(z,X_1,\ldots,X_b)$, $X_l=e^{-\lambda_l z}$, każda $E_i$ jest innym niestałym jednomianem Laurenta. Zmienne $X_l$ są algebraicznie niezależne nad $\mathbb C(z)$, bo po usunięciu mianowników i zebraniu wyrazów pozostają różne rzeczywiste wykładniki. Na dodatniej osi składnik o największym wykładniku z niezerowym współczynnikiem wielomianowym dominuje.

W $K$ żadna niezerowa stała kombinacja $1,E_1-1,\ldots,E_N-1$ nie jest $\delta H$. Aby to sprawdzić, rozwijamy wymierne $H$ formalnie w iterowanym polu szeregów Laurenta w $X_l$ nad $\mathbb C(z)$. Różniczkowanie działa współczynnikowo, bo $\delta X_l=-\lambda_l z X_l$. Przy jednomianie $E_i$ współczynnik $p\in\mathbb C(z)$ musiałby spełniać $z p'-a_i z p=c_i$. Dla $c_i\ne0$ biegun w zerze daje nieusuwalny wyraz biegunowy, a funkcja regularna daje w zerze 0. Po wykluczeniu tych współczynników wyraz stały wymaga $z p'=c_0$, więc również $c_0=0$.

**Krok indukcyjny.** W dowolnym z używanych pól $K_0$ załóżmy, że $1,f_1,\ldots,f_N$ są liniowo niezależne modulo $\delta K_0$ nad $\mathbb C$. Dołączmy konkretne funkcje $y_i$ z $\delta y_i=f_i$. Wszystkie pola są polami funkcji meromorficznych na wspólnym obszarze, ze stałymi dokładnie $\mathbb C$.

1. Jeżeli wcześniejsze $y_1,\ldots,y_{l-1}$ są algebraicznie niezależne, a $y_l$ jest algebraiczne nad powstałym polem, znormalizowany ślad $h$ z rozszerzenia przez $y_l$ spełnia $\delta h=f_l$. Ślad komutuje z różniczkowaniem, gdyż w charakterystyce 0 pochodna przedłuża się jednoznacznie na rozszerzenie algebraiczne, co wynika z różniczkowania wielomianu minimalnego.
2. Dla $i<l$ formalna pochodna $\partial_{y_i}$ komutuje z $\delta$, gdyż $f_i$ należą do $K_0$. Wobec tego $\partial_{y_i}h$ jest stałą. Stąd $h=h_0+\sum_{i<l} c_i y_i$, $h_0\in K_0$, wbrew założeniu. Przez indukcję wszystkie $y_i$ są algebraicznie niezależne.
3. Jeżeli teraz $\delta h=c+\sum_i b_i y_i$, to $\delta\partial_{y_i}h=b_i$. Nie ma w nowym polu pierwotnej niezerowej stałej. Gdyby $\delta w=1$, powyższe różniczkowanie po wszystkich $y_i$ dałoby $w=w_0+\sum c_i y_i$, wbrew niezależności $1,f_i$. Zatem $b_i=0$, a potem $c=0$.

Krok wolno więc powtarzać dla $U_{i,1},\ldots,U_{i,M}$ poziomami. Łączny stopień przestępności nad $\mathbb C(z)$ wynosi $b+NM$. Nad $\overline{\mathbb Q}(z)$ wynik jest taki sam, bo zależności wykładniczych są zadane całkowitymi potęgami.

## 2. Przejście do wartości i koszt stałych całkowania

Wektor $1,X_l,E_i,U_{i,j}$ tworzy układ liniowy o współczynnikach w $\overline{\mathbb Q}(z)$, z jedynym możliwym skończonym biegunem w 0. Są to funkcje $E$ w ścisłym sensie. Poza wykładniczym mianownikiem od liczb algebraicznych wystarcza $\operatorname{lcm}(1,\ldots,n)^M$, również rosnący co najwyżej wykładniczo. Dla przykładu $\operatorname{lcm}(1,\ldots,2n)$ dzieli $\binom{2n}n\operatorname{lcm}(1,\ldots,n)$ przez porównanie wykładników pierwszych, a iteracja na potęgach 2 wystarcza. Sprzężenia współczynników przy $z^n/n!$ mają osłonę wykładniczą.

Stosujemy [twierdzenie 1 w pracy Adamczewskiego i Rivoala, s. 697](https://adamczewski.perso.math.cnrs.fr/E-functions.pdf) w punkcie $z=1$. Zatem wartości mają stopień przestępności $b+NM$. W szczególności $NM$ liczb $U_{i,j}(1)$ jest algebraicznie niezależnych nad polem $K_*=\overline{\mathbb Q}(X_1(1),\ldots,X_b(1))$.

Niech $D=a\,d/da$, $W_j=e^{-a}R_j(a)$, $V_j=U_{i,j}(1)$ przy $a_i=a$ oraz $W_0=e^{-a}$. Mamy $D W_j=-W_{j-1}$, $D V_1=e^{-a}-1$, $D V_j=V_{j-1}$ dla $j>1$. Zatem z pewnymi wspólnymi stałymi $c_0=1,c_1,\ldots,c_M$ dla wszystkich $a>0$
$$
 W_j(a)-(-1)^j V_j(a)
 =\sum_{l=0}^j c_{j-l}\frac{(-\log a)^l}{l!} .\tag{228.2}
$$
Istotnie dla $j=1$ pochodna po $\log a$ wynosi $-1$, a dalej każda pochodna jest przeciwnością poprzedniej różnicy. Nie trzeba określać natury żadnej ze stałych.

Wszystkie wartości $U_{i,j}(1)$ należą do pola generowanego nad $K_*$ przez $R_j(a_i)$, $M$ stałych i $d$ logarytmów z bazy. Jego stopień przestępności nad $K_*$ jest co najwyżej $\sum_i(M-h_M(a_i))+M+d$. Porównanie z $NM$ dowodzi (228.1). Również **łączny** ubytek stopnia przestępności rodziny $R_j(a_i)$ nad $K_*$ wynosi co najwyżej $M+d$. Wniosek dla nieskończonej grupy wynika przez zastosowanie do każdego skończonego podzbioru.

## 3. Zastosowania w C4 i C5

- Dla $a=2^n$, $n\in\mathbb Z$, w całej rodzinie mamy najwyżej dwa argumenty z algebraicznym $R_1$ i najwyżej trzy argumenty z jakąkolwiek nietrywialną relacją między $R_1,R_2$. Zera formalnego wielomianu zerowego rozpoznajemy wcześniej.
- Dla **dowolnych** różnych dodatnich algebraicznych argumentów, bez ograniczenia rangi, $d\le N$. W najwyżej dwóch punktach obie liczby $R_1,R_2$ mogą być algebraiczne. Istotnie $2N\le2+N$ dla listy takich punktów. W szczególności dotyczy to jednoczesnych równości $A_j+B_jR_1=0$ i (222.7) przy $B_j E\ne0$. Stałe są tu obliczane w tym samym algebraicznym argumencie. Nie wnioskujemy, że każdy punkt krytyczny drugiej całki jest algebraiczny.
- Dla wymiernych $a=u/v>0$ o $u,v\le H$ wystarcza $d\le\pi(H)$, gdzie $\pi(H)$ liczy liczby pierwsze do $H$. Dla dowolnej skończonej listy pytań brzegowych z (222.5)–(222.7) do poziomu $M$ podstawiamy $a$ i najpierw sprawdzamy tożsamość wielomianu w symbolach $R_j$. Pozostałe wartości liczymy przedziałowo z rosnącą precyzją równolegle. **Procedura kończy się z co najwyżej $M+\pi(H)$ niewyjaśnionymi argumentami** po usunięciu wszystkich argumentów, dla których wyjaśniono cały zestaw. Gdy ograniczenie przekracza rozmiar listy, nie gwarantuje żadnej eliminacji. Otwartą listę wolno dalej zmniejszać.
- W punktach algebraicznych w (204.2) i (222.7) można stosować ten sam rachunek do dowolnej skończonej listy testów i pochodnych. W (197.2) także wystarczy wielomian w $R_1,\ldots,R_M$ po usunięciu wspólnego czynnika wykładniczego. Dla ujemnych potęg całkujemy tożsamość $D(e^{-a}a^{-l})=-l e^{-a}a^{-l}-e^{-a}a^{1-l}$ dla $l\ge1$. Zostaje skończona kombinacja potęg całkowitych, $e^{-a}$ i jego kolejnych całek.

## 4. Co daje skończona liczba wyjątków

Dla **ustalonej** grupy $\mathcal A$ skończonej rangi z (228.1) i **ustalonego** $M$ istnieje jeden program rozstrzygający znak dowolnego wielomianu o rzeczywistych algebraicznych współczynnikach w $R_1(a),\ldots,R_M(a)$, dla $a$ zadanej dokładnie jako liczba algebraiczna z obietnicą $a\in\mathcal A$. Jest to wniosek o istnieniu programu, bez konstrukcji jego skończonej części zależnej od $\mathcal A,M$.

Istotnie wystarcza zakodować skończoną listę wyjątkowych argumentów oraz dla każdego z nich skończoną bazę Gröbnera ideału relacji nad ciałem rzeczywistych liczb algebraicznych. Aby zobaczyć skończoność, ustalmy porządek jednomianów według stopnia i następnie leksykograficznie. Wykładniki jednomianów wiodących niezerowych elementów ideału mają skończenie wiele elementów minimalnych w porządku współrzędnym. Inaczej z nieskończonego ciągu różnych minimów można kolejno dla każdej współrzędnej wybrać nieskończony podciąg niemalejący, co dałoby dwa porównywalne minima. Dla każdego minimalnego wykładnika wybieramy jeden wielomian z tym wyrazem wiodącym. Dzielenie przez wybraną listę rozpoznaje przynależność do ideału, bo niezerowa zredukowana reszta nie może do niego należeć. Wszystkie dane tej listy mają skończony zapis.

Poza wyjątkami wystarczy sprawdzić, czy wszystkie współczynniki są zerowe. Po wykluczeniu równości przybliżenia przedziałowe ustalają znak. W szczególności istnieje taki program jednocześnie dla wszystkich $2^n$ przy stałym $M$, bez ograniczenia stopnia wielomianu. Dowód nie wskazuje ani listy wyjątków, ani ich baz. Nie wyprowadza z generatorów grupy i $M$ programu, który można obecnie uruchomić. W (197.2) przy $a\downarrow0$ potrzebny poziom rośnie bez ograniczenia, więc nie wolno w tym zastosowaniu ustalić $M$ z góry.

**Ograniczenie.** Przy $a=1,M=1$ oszacowanie dopuszcza jeden wyjątek. Nie rozstrzyga osobno $R_1(1)=q$ dla zmiennego wymiernego $q$. [CCXXI](ALFA_CCXXI.md) koduje taki test w minimum. Nie można korzystać z twierdzenia Siegela–Szydłowskiego wprost dla $R_j$, pomijając stałe z (228.2). Dalszy test obejmujący również niealgebraiczne punkty styku podaje [CCXXIX](ALFA_CCXXIX.md).
