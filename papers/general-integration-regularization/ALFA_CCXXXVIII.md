# Alfa CCXXXVIII · jak rozpoznać dokładne zera mimo obecności momentów

17 grudnia 2026 · [Plan C4–C5](PLAN_ABC_PO_CXCVIII.md) · [Kryterium](ALFA_LXVII.md) · [Obliczenia](check_alfa_c45.py) · [Dowolny rząd](ALFA_CCXXXIX.md)

**Wynik.** Dla jednej wagi, $k=1$ i wymiernego wielomianu Laurenta podajemy test całej półosi, który kończy się również przy wielokrotnych zerach wynikających ze wspólnego czynnika wszystkich współczynników momentów. Działa na każdym poziomie. Pozostaje jawny warunek dotyczący zer po podzieleniu przez ten czynnik. W §3 pokazujemy minimum 1 przy rzeczywistym styku rzędu 2 na brzegu lub we wnętrzu. Pierwsza całka nie przechodzi testu (195.1).

## 1. Wyjęcie czynników niezależnych od wartości momentów

Niech $s=Ae^t$, $A\in\mathbb Q_{>0}$, $D=s\partial_s$, $f(t)=e^{-s}P(s)>0$, $P\in\mathbb Q[s,s^{-1}]$. Dodatnią racjonalną skalę czasu można usunąć przez przeskalowanie całek i pochodnych. Stosujemy oznaczenia $R_i$ z [CCXXII](ALFA_CCXXII.md), w szczególności $R_0=1$, $DR_i=sR_i-R_{i-1}$.

Dla dodatnich potęg $s$ całkujemy jak w [CCIV](ALFA_CCIV.md). Dla $l\ge1$ mamy
$$
 I(e^{-s}s^{-l})=\frac{e^{-s}s^{-l}-I(e^{-s}s^{1-l})}{l}.
$$
Stąd na każdym poziomie $g_m=I^mf$ po wyjęciu $e^{-s}$ jest sumą wielomianu Laurenta i wymiernej kombinacji $R_1,\ldots,R_m$. W wyznaczniku $T_{p,m}$ z (67.1) wyłączamy $e^{-ps}$ i usuwamy mianowniki dodatnią potęgą $s$. Otrzymujemy
$$
 s^b e^{ps} T_{p,m}=\sum_\alpha c_\alpha(s) R(s)^\alpha
 = C(s)\,V(s,R(s)),\qquad C=\operatorname{monic\,gcd}_{c_\alpha\ne0} c_\alpha.
 \tag{238.1}
$$
Tu $R=(R_1,\ldots,R_m)$ traktujemy przy obliczaniu współczynników jako symbole. Lista nie jest pusta przez dodatni ogon [CLXXX](ALFA_CLXXX.md). Do wyjęcia $C$ nie trzeba zakładać algebraicznej niezależności momentów.

Obliczamy wszystkie rzeczywiste pierwiastki $C$ na $[A,\infty)$ i ich krotności przez arytmetykę wielomianów wymiernych. Dla $p<r$ każdy taki pierwiastek w otwartym wnętrzu już daje odmowę na poziomie $m$. Przy $p=r$ trzeba sprawdzić także krotności reszty. W $A$ decyduje znak z prawej.

## 2. Ścisłe kryterium zakończenia i jego wzmocnienie

Dla ustalonego $m$ wystarczy następująca obietnica dla każdego $p\le r$. Funkcja $v(s)=V(s,R(s))$ nie znika w $A$ ani w dodatnich pierwiastkach $C$ większych od $A$, a jej pozostałe zera na półosi są proste. Wtedy wszystkie krotności, znaki i decyzja o poziomie są obliczalne. Obietnicę można potwierdzić podczas działania algorytmu.

Wybieramy wymierne $B>A$ za odcięciem CLXXX i wszystkimi dodatnimi pierwiastkami $C$. Wartości $v,v'$ na $[A,B]$ są obliczalne przedziałowo z dowolną dokładnością, np. z [CCII](ALFA_CCII.md) i równań dla $R_j$. Izolujemy pierwiastki $C$ w przedziałach, gdzie $v$ ma ustalony ścisły znak. Tak samo zabezpieczamy lewy koniec. Resztę pokrywamy skończonym podziałem o wymiernych końcach, na każdym kawałku potwierdzając ścisły znak $v$ albo ścisły znak $v'$ i niezerowe wartości $v$ na końcach. Drugi typ daje dokładnie jedno proste zero przy przeciwnych znakach i zero pierwiastków w przeciwnym przypadku. Taki podział istnieje przez zwartość i prostotę zer. Można wyliczać podziały i dokładności równolegle, omijając końce trafiające w zera. Wystarczą teraz parzystości, ścisłość niższych rozmiarów i dodatni ogon. Jeżeli szukamy tylko minimum, równolegle szukamy odmów przez ujemne minory wartości z CCII. Wystarczy, by metoda dodatnia zadziałała na poziomie minimum. Nie potrzeba obietnicy na wszystkich poziomach odrzuconych.

**Wariant z osłonami.** Można też potwierdzić znak $v$ bez podziału, podstawiając wymierne osłony za poszczególne momenty. Dla wyrażenia afinicznego sprawdzamy dwa końce przedziału. Dla wyższych potęg wystarczy np. rozpisać wielomian w bazie Bernsteina na pudełku i potwierdzić ścisły znak wszystkich współczynników. Dla stopnia $n$ na $[0,1]$ funkcje $\binom{n}{j}x^j(1-x)^{n-j}$ są nieujemne i sumują się do 1. Po zmianie skali i wymnożeniu baz dostajemy to samo w kilku zmiennych. Ten warunek jest wystarczający.

## 3. Jedna rodzina, oba rodzaje styku

Dla każdego wymiernego $99/100\le A\le1$ przyjmujemy
$$
 \begin{split}
 H(s)&=s^2+2s+8+9/s+2^{-26}(s-1)^8,\\
 P(s)&=s^3+6s+8+9/s+2^{-26}s(s-1)^7(s-9),\\
 g(t)&=e^{-s}\big(H(s)-R_1(s)\big),\qquad f(t)=e^{-s}P(s).
 \end{split} \tag{238.2}
$$
Z równania $DR_1=sR_1-1$ wynika $-Dg=f$, a z zaniku $g=If$. Wyraz stały w szeregu Laurenta $f$ przy $s=0$ wynosi $8-9=-1$. Dla pochodnej $D$ szeregu Laurenta wynosiłby 0. Także wielomian w $t=\log(s/A)$ z (195.1) nie pomoże. Najwyższy dodatni stopień w $t$ musiałby mieć współczynnik po uwzględnieniu $e^{-s}$ o pochodnej 0, więc stały i przez zanik równy 0.

**Dokładne świadectwo.** Dla $s>0$ mamy
$$
 \frac1{s+1}<R_1(s)=\int_0^\infty \frac{e^{-w}}{s+w}\,dw<\frac1s
$$
przez ścisłą wypukłość i średnią 1 oraz przez oszacowanie punktowe. Funkcje $U_p=s^p e^{ps}T_p(g)$ są afiniczne w $R_1$, gdyż wszystkie pochodne dodatniego rzędu są już elementarne. Poniżej podajemy testy na całym $s\ge99/100$. W dwóch ostatnich wierszach dzielimy **przed** obliczeniem znaku.

| Wyrażenie | Podstawienie za $R_1$ | Liczba zer po podziale | Znak w 1 |
|---|---|---:|:---:|
| $sP$ | brak | 0 | $+$ |
| $U_2$ | $1/(s+1)$ | 0 | $+$ |
| $U_2$ | $1/s$ | 0 | $+$ |
| $U_3/(s-1)^2$ | $1/(s+1)$ | 0 | $+$ |
| $U_3/(s-1)^2$ | $1/s$ | 0 | $+$ |

[Skrypt](check_alfa_c45.py) odtwarza tabelę w arytmetyce wymiernej. Sprawdza dodatniość mianowników i liczbę pierwiastków liczników, także dokładną podzielność obu współczynników $U_3$. Ich moniczny wspólny dzielnik to $s^2(s-1)^2$. Zatem $T_2(g)>0$, a $T_3(g)$ ma dokładnie jedno zero, krotności dwa, i poza nim jest dodatni. Znak $g$ wynika z $f>0$. Na poziomie zerowym w $s=22$ dostajemy
$$
 22^3 e^{66}T_3(f)\big|_{s=22}
 =-\frac{11329053445547112640651587590421198029733}{295147905179352825856}<0 .
$$
Stąd dla całego przedziału
$$
 \boxed{m_f(3)=1,\qquad t_*=\log(1/A).} \tag{238.3}
$$
Przy $A=1$ mamy dokładne zero brzegowe. Przy $A<1$ mamy dokładny styk wewnętrzny, także gdy czas styku jest przestępny. Ta sama procedura sprawdza dowolne $A$ w przedziale bez ograniczenia mianownika.

## 4. Granica tego testu

Jeśli po wyjęciu $C$ w punkcie algebraicznym $\alpha$ mamy $v(\alpha)=a+bR_1(\alpha)$, $b\ne0$, zerowanie wymaga nadal porównania $R_1(\alpha)=-a/b$. W szczególności oba testy [CCXXI](ALFA_CCXXI.md) nie znikają dzięki (238.1). W wyższych całkach pozostaje także możliwość wielokrotnego zera $v$ poza punktami algebraicznymi. [CCXXXIX](ALFA_CCXXXIX.md) daje konstrukcję dla nieograniczonych rzędów, a [CCXL](ALFA_CCXL.md) ogranicza liczbę wyjątkowych parametrów dla ogólnych danych CLXXX.
