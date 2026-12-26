# Λ.H5. Kontrola dowodu przez mosty Browna

26 grudnia 2026 · [VIIb](LAMBDA_VIIb.md) · [poprzedni audyt VII](AUDYT_VII.md)

**Werdykt.** Sprawdziłem cały argument VIIb, od ilorazu alternant do przejścia do alfabetu nieskończonego. Nie znalazłem luki w dowodzie dodatniości dla $0\le n\le12\,363\,153\,437\,037$ i $r\ge1$. Weryfikacja jest wewnętrzna i analityczna. Nie powtarza obliczeń zer Platta i Trudgiana, a testy wymierne kontrolują wybrane oszacowania. Osobna nota [VIIc](LAMBDA_VIIc.md) korzysta z oszacowania VIIb (1) i wzmacnia próg.

## 1. Alternanty i grupy trajektorii

Po dopisaniu zer do partycji ostatnie dwa wykładniki wynoszą 1 i 0, a dla $i\le n$ mamy $\alpha_i=2+\mu_i+n-i$. Dlatego

$$
\det A_X=(\prod x_i^2)s_\mu(X)\prod_{i<j\le n}(x_i-x_j),\quad
\det A_Y=2y\sinh v.
$$

Wszystkie czynniki są dodatnie dla różnych malejących $x_i$ i $0<v<\log(\min X/y)$. W ilorazie pozostaje stała $1/[(\prod x_i^2)s_\mu(X)]$ razy funkcja Schura i wszystkie czynniki między grupami. Przy $v=0$ korzystamy z granicy tego wyrażenia. Dzięki temu nie dzielimy przez zerowy wyznacznik pary. Przypadek powtórzeń w $X$ dostajemy przez ciągłość już po skróceniu alternant. Dołączenie $Z$ daje dodatnią mieszaninę, której wagi przy porównaniu są wyznaczone przez mianownik w (1).

Dla ruchów Browna wyznacznik jąder przejścia daje gęstość końców przy przeżyciu w komorze z usuwaniem na brzegu, przed normalizacją. Rozdzielenie czynników gaussowskich opisano m.in. w [McCorvie, wzór (8)](https://mccorvie.org/files/karlinmcgregor.pdf#page=4). Dzielenie przez iloczyn gęstości dla konkretnych punktów końcowych daje prawdopodobieństwo dla mostów. Wykładnik mieszany ma współczynnik 1 przy czasie i wariancji równych 1. Zdarzenie rozłączności całego układu implikuje oba zdarzenia wewnątrz grup, a te dwa są niezależne. Przy dzieleniu trzech prawdopodobieństw skracają się wszystkie czynniki z kwadratami współrzędnych oraz gęstości diagonalne. Uzyskany iloraz ma więc dokładnie interpretację warunkową wymaganą w (2).

## 2. Porządek przy porównaniu par

Środek pary ma końce $1/2,\log y$. Odstęp ma końce $1,2v$ i współczynnik wariancji 2. Niezależność tych procesów wynika z gaussowskości oraz zerowych kowariancji krzyżowych dla **każdych dwóch** chwil, bo wyjściowe mosty mają tę samą kowariancję. Warunkowanie na dodatniość odstępu nie zmienia rozkładu środka. Analogicznie niezależna jest górna grupa po jej własnym warunkowaniu.

Po pominięciu dodatniej stałej jądro zabitego ruchu ma postać $e^{-(x^2+z^2)/(4t)}\sinh(xz/(2t))$. Pochodna mieszana logarytmu ma znak $\sinh w\cosh w-w$, którego pochodna $2\sinh^2w$ jest dodatnia. Przejście wstecz ma gęstość $k_s(1,x)k_{t-s}(x,z)/k_t(1,z)$ przez prawo składania. Czynnik od dalszego przebiegu mostu skraca się przy ustaleniu aktualnego położenia. Dla większego $z$ iloraz gęstości jest rosnący w $x$, a obie mają całkę 1. Wspólny kwantyl daje zatem większą wartość wcześniejszego odstępu. Iterując wstecz niezależnymi kwantylami otrzymujemy porządek na każdej skończonej siatce.

Dla ustalonego środka i górnej grupy większy odstęp podnosi wyższą ścieżkę pary. Zmniejsza to szansę utrzymania wymaganego marginesu. Sprzężenia z różnych siatek nie muszą być zgodne. Porównano prawdopodobieństwa na każdej siatce, po czym po obu stronach osobno zastosowano ciągłość miary dla zdarzeń malejących przy ustalonym marginesie. Przejście do sumy rosnącej po marginesach $1/m$ jest poprawne przez ciągłość trajektorii na zwartym przedziale. To uzasadnia kierunek monotoniczności i (1).

## 3. Kontrola liczbowa i powrót do D

[Platt i Trudgian, tw. 1](https://arxiv.org/pdf/2004.09765#page=2) podają wysokość $3\,000\,175\,332\,800$ oraz liczbę $12\,363\,153\,437\,138$. W [Hasanalizade–Shen–Wong, (1.5)](https://arxiv.org/pdf/2107.06506#page=2) należy uwzględnić korektę stałej z 9.3675 na 9.4925 wskazaną przez [Bellotti–Wong, przypis 1](https://arxiv.org/pdf/2412.15470#page=2). Nadal $0.1038\cdot30+0.2573\cdot4+9.4925<14$. Wartość 14 wystarcza w obydwu wierszach VIIb. Również osobne oszacowanie Bellotti–Wong w twierdzeniu 1.1 jest wystarczające.

Niezależne obliczenie orientacyjne z precyzją 60 cyfr dało poniższe wartości. Rozstrzygające zaokrąglenia sprawdziłem też przez uruchomienie [testu wymiernego](check_lambda_VIIb.py) wraz z jego definicjami szeregu logarytmu i wzoru Machina.

| $H$ | $G(H-20)-14$ | $G'(H)$ | $G'(2H+1)$ |
|---:|---:|---:|---:|
| 3 000 000 000 000 | 12 362 403 019 560,6671 | 4,279956 | 4,390274 |
| 3 000 175 332 800 | 12 363 153 437 036,6250 | 4,279965 | 4,390283 |

Przy całkowaniu przez części błąd na $(3,U]$ jest ograniczony przez $28/(T-U)^2$, a do 3 wystarcza $12/(T-U)^2$. Najgorszy współczynnik w (4) wynosi $1.03(4.28+40/20)/(16-1.03)<0.4321$. Po odjęciu od $0.9\cdot3.13/2$ słabszej granicy $0.433$ pozostaje $0.9755>0.97$. Warunkowy rozkład różnicy w kształcie $(b+d,b)$ jest jednostajny na $d+1$ punktach o kroku 2, więc wymagane prawdopodobieństwo co najmniej $1/20$ jest zachowane, także gdy $d$ nie dzieli się przez 20.

Na pasie jednostkowym liczba par jest co najwyżej liczbą zer w przedziale wysokości o długości 2. Iloraz sąsiednich oszacowań wykładniczych wynosi mniej niż $1/2$. W dalszej części $12H^2/(10^{40}-4)<10^{-10}$. Otrzymujemy globalnie $\sum\epsilon_j<1/50000$, dające stratę mniejszą niż $800/49999$ w (4) z VII. Warunkowanie na kształtach pozostałych par jest dokładnie tym z [audytu VII §2](AUDYT_VII.md). Liczba dodatnich liter, stała przy przejściu do granicy, gwarantuje ścisłą dodatniość. Wzór na prostokąt ma czynnik $4^{nr}\beta_0^{-r}>0$.

Uruchomienie `python -B check_lambda_VIIb.py` przeszło, w tym 747 prób algebraicznych. Osobny rachunek w VIIc wymaga dodatkowych przesłanek liczbowych.
