# Alfa LXXI · wykluczenie czwartego poziomu przez Todę i test wypukły

17 grudnia 2026 · [Punkt 1](STATUS.md#kolejnosc) · [Słaby znak](ALFA_LXVII.md) · [Okno czasu](ALFA_LXX.md) · [Kontrole](check_alfa_lxx_lxxii.py)

**Projekt twierdzenia.** Klasa XL.1, stałe $k$ całkowite, $U=\lceil m_0+2/B_0\rceil$ z (65.2)–(65.3). Przyjmujemy argumenty do (70.5), w tym lokalizację z LXX §4. Dla parzystych $k$ i dostatecznie dużego $r$ mamy
$$
 \boxed{U-2\le m_f(r)\le U.}
\tag{71.1}
$$
Na poziomie $U-1$ wystarczy jeden test wypukły w rozmiarze $r$. Po nim zostaje najwyżej para sąsiednich możliwości. [LXXIV](ALFA_LXXIV.md) zawęża wybór do pary już na podstawie danych w zerze. Na poziomie $U-2$ wystarczają dwa testy, w rozmiarach $r-1,r$. Dla nieparzystych $k$ pozostaje (65.3), z testem w rozmiarze $r$ na skończonej liczbie przedziałów zależnej tylko od $k$. Są to testy **dokładnych funkcji**, których kształt wynika z asymptotyki. Nie wyznaczamy progu początkowego ani nie zakładamy, że arytmetyka o ustalonej precyzji odróżnia zero od liczby bardzo małej.

## 1. Parzyste potęgi i ostatni przedział

Ustalamy $p,m$ z (70.5). Kładziemy
$$
 s=v\Re T_*,\quad R_z=|Z|,\quad y=\arg Z,\quad
 a_*=-\Im T_*/\Re T_* .
$$
Dla parzystego $k$ i rozwiązania z (64.2) mamy
$$
 \Re T_*\to4,\qquad
 \Im w_*=-2\pi\varepsilon+O(\varepsilon^2),\qquad
 a_*\sim\pi\varepsilon/2,\qquad
 \delta_* \sim b^2\pi^2\varepsilon^2/64.
\tag{71.2}
$$
Istotnie $x_*=-1-\varepsilon(\log 2+i\pi)+O(\varepsilon^2)$, błąd w $W(x)=-2/x+O(\varepsilon)$ jest rzeczywisty na osi z pochodną $O(\varepsilon)$. Ponadto $T'(w)\to1$ przy 2, a $1-\beta^2=16 b^2(\Im w_*)^2/(d_++d_-)^4$ z $d_\pm\to4$. Zatem $\delta_*/a_*^2\to0$, ale $\sqrt{\delta_*}/a_*^2\to\infty$ przez $b\asymp\sqrt{\varepsilon/B}$.

Weźmy $m=U-3$ i $p=r-1$. Z (70.4) mamy dla $s_0=\log(a_* R_z)$
$$
 \log R_z\ge B_0+\log B_0-O(1),\qquad s_0\to\infty,\qquad s_0\le (1+o(1))B.
$$
Załóżmy wzdłuż ciągu takich rzędów $SR_r$. Wtedy $T_{r-1,m}$ jest dodatni we wnętrzu i logarytmicznie wklęsły przez (67.1)–(67.3). Na skali $s=s_0+u$ po usunięciu dodatniej stałej i wykładnika liniowego z (70.5) dostajemy
$$
 e^{-b^2v^2/8}
 \left[1+2e^{-u}\frac{\cos(y_0+a_*u)}{a_*}
       +\frac{\delta_*}{a_*^2}e^{-2u}+O_{\log}(q^{-1/5})\right],
 \qquad y_0=y+a_*s_0 .
\tag{71.3}
$$
Całe wyrażenie musi być dodatnie i logarytmicznie wklęsłe. Czynnik z kwadratem dąży do 1 jednostajnie w całym oknie, bo $b^2 B^2\to0$. Każdy ustalony zwarty przedział w $u$ mieści się w oknie dla dużych $r$.

Rozpatrzmy podciąg z granicą $c$ ilorazu $\cos y_0/a_*$ na rozszerzonej prostej.

- Dla $c=-\infty$ już wartość przy $u=0$ staje się ujemna.
- Dla $c=+\infty$ przesuwamy $u=\log(\cos y_0/a_*)+z$. Przesunięcie jest co najwyżej $B+O(1)$ i nadal działa (71.3). Względna zmiana cosinusa wynosi $o(1)$ dla ograniczonych $z$, gdyż $\log x/x\to0$. Granicą jest $1+2e^{-z}$. Narusza (67.3) w punktach $-1,0,1$, gdyż iloczyn skrajnych wartości przewyższa kwadrat środkowej.
- Dla skończonego $c$ przyjmujemy dalszy podciąg z $\sin y_0\to\sigma=\pm1$. Granicą jest $H(u)=1+2e^{-u}(c-\sigma u)$. Dla $\sigma=-1$ jest ujemna przy dostatecznie ujemnym ustalonym $u$. Dla $\sigma=1$ w $u=c+1$ ma ścisłe minimum. Jeżeli jest ujemne, sprzeczność jest natychmiastowa. Jeżeli jest nieujemne, obie wartości odległe o 1 są większe, co przeczy (67.3) również przy minimum równym 0.

Każda nierówność Tody była stosowana przed przejściem do granicy. Wystarczy zbieżność wartości w trzech punktach. Otrzymujemy $m_f(r)>U-3$ przez dziedziczenie po całkowaniu. Górna granica jest z LXV. To dowodzi (71.1). Właśnie tu potrzebny jest **mniejszy** rozmiar $r-1$, ponieważ dla $T_r$ warunek $SR_r$ nie daje logarytmicznej wklęsłości.

## 2. Dokładna funkcja do minimalizacji

Dla każdej badanej pary $p,m$ definiujemy z danych przy zerowym czasie
$$
 \mathcal A_{p,m}(s)=
 \exp\left(s-\alpha_p v+b^2v^2/8\right)
 T_{p,m}(vT_0/q),\qquad
 v=s/\Re T_*,\qquad 0\le s\le 20B\Re T_* .
\tag{71.4}
$$
Współczynnik $\alpha_p$ jest z (70.3). Nie wymaga znajomości wyznacznika odniesienia. Czynnik z przodu jest dodatni. Z (70.5), po podzieleniu przez stałą $C_p R_z>0$ niezależną od $s$, mamy z dwiema pochodnymi
$$
 \frac{\mathcal A_{p,m}(s)}{C_p R_z}
 =R_z^{-1}e^s+2\cos(y+a_*s)+\delta_*R_z e^{-s}
       + O_{\log}(q^{-1/5}).
\tag{71.5}
$$
Wzmocnienie reszty przez $e^s$ i $R_z^{\pm1}$ kosztuje jedynie potęgę $\log q$. Druga pochodna prawej strony jest co najmniej
$$
 2\sqrt{\delta_*}-2a_*^2-O_{\log}(q^{-1/5})>0
$$
przez (71.2). To ścisła wypukłość **na całym przedziale**. Pominięcie małego członu kwadratowego z (64.7) przed tym krokiem pozbawiłoby nas tej osłony.

Minimum jest w lewym końcu przy nieujemnej pochodnej początkowej, w prawym przy niedodatniej końcowej, a w innym przypadku w jedynym zerze pochodnej. Znak pochodnej można obliczać bez dzielenia przez wyznacznik. Po usunięciu dodatniego czynnika w zmiennej $v$ jest to znak
$$
 (T_0/q)T'_{p,m}(vT_0/q)
 +(\Re T_*-\alpha_p+b^2v/4)T_{p,m}(vT_0/q).
$$
W wyznaczniku pochodnej zmienia się tylko ostatni wiersz.

## 3. Reguła wyboru dla parzystych k

Na poziomie $m=U-1$ wszystkie $p<r$ mają ścisły znak przez LXX §4. Dla $p=r$ wystarczy słaby znak. Zatem

1. Jeśli minimum $\mathcal A_{r,U-1}$ jest ujemne, mamy $m_f(r)=U$.
2. Jeśli jest nieujemne, mamy $m_f(r)\in\{U-2,U-1\}$. Na poziomie $U-2$ wystarczy zbadać $\mathcal A_{r-1,U-2}$ i $\mathcal A_{r,U-2}$.

W drugim kroku wybieramy $U-2$ dokładnie wtedy, gdy oba minima są nieujemne i ewentualne zero pierwszego jest w $s=0$. W przeciwnym razie wybieramy $U-1$. Istotnie (67.1) wymaga ścisłego znaku rzędu $r-1$ we wnętrzu, a na brzegu działa ciągłość. Ścisła wypukłość wyklucza drugie minimum. Poza oknem oraz dla niższych rozmiarów stosujemy LXX §4. Sam wzór modelowy (71.5) nie rozstrzyga znaku wewnątrz pasa błędu.

## 4. Potęgi nieparzyste

Jeżeli (65.3) daje dwie możliwości, niższą jest $m=U-1\ge m_0-C_k/B_0$. Wystarczy $p=r$. Mamy $R_z\le e^{2C_k}$ dla dużych $r$ z (70.4), $a_*\to-\tan(\phi/2)\ne0$. Za $s=2C_k+4$ iloraz (70.2) jest dodatni. Tam, gdzie $\cos(y+a_*s)\ge0$, (71.5) jest dodatnie przez $R_z^{-1}\ge e^{-2C_k}$. Na każdym domkniętym odcinku z cosinusem niedodatnim druga pochodna (71.5) jest co najmniej $e^{-2C_k}-O_{\log}(q^{-1/5})>0$. Wystarczy zatem na $[0,2C_k+4]$ skończona, ograniczona przez stałą zależną od $k$ liczba testów wypukłych. Tak jak poprzednio minimum zerowe jest dopuszczalne w rozmiarze $r$.

**Ograniczenia.** Test redukuje nieskończenie wiele czasów do końców i ewentualnych pojedynczych zer pochodnej. Używa rzeczywistych wyznaczników i dokładnego parametru z analizy odniesienia. Nie jest jeszcze algorytmem z gwarancją zakończenia przy dokładnym trafieniu w zero. Nie wolno stosować (71.1) jako skończonego certyfikatu dla rzędu 552. [LXXII](ALFA_LXXII.md) wyjaśnia, kiedy wystarcza sam znak fazy.
