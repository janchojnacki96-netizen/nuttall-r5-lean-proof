# Alfa CI · od danych skalarnych do znaku dwóch skupień

17 grudnia 2026 · [Punkty 2 i 8](STATUS.md#kolejnosc) · [XX.2](ALFA_XX.md) · [XXIII](ALFA_XXIII.md) · [Test momentów](check_alfa_ci.py)

**Zakres audytu.** Sprawdzamy zastosowanie (23.3) w [XC](ALFA_XC.md), [XCIII](ALFA_XCIII.md) i [C](ALFA_C.md). Zapisujemy wprost założenia jednostajności z XXIII §1 i wyprowadzamy oszacowanie reszty w (93.4) niezależne od stopnia szeregu wyznacznikowego. Nie wnioskujemy o małej normie operatora z samego znaku fazy. Oddzielny model w §4 sprawdza normalizację, nie stanowi dowodu zbieżności dla zmiennej wagi.

## 1. Dane dotyczą jednej macierzy

Przy $H=\log q$, $\theta\le\theta_c<1$ i (36.1) używamy następujących danych.

| Zastosowanie | Co jest w $M^\circ$ na $\Sigma$ | Skąd amplituda |
|---|---|---|
| XC oraz dolna granica XCIII przy brzegu | tylko pierwsza transformata po (36.6) | (41.2) z $B_1=0$ |
| C §2, $k>1-2/\pi$ | transformata pełnej sumy od $X_c$ wraz z interpolacją | (36.8) |
| [CIV](ALFA_CIV.md), $k=1-2/\pi$ | tylko pierwsza transformata po (36.6) | (41.2) z $B_1=0$ |

We wszystkich trzech wierszach $V_1=V[0]$ i ten sam $f_0$ z (36.8). W pierwszym i trzecim wierszu (41.2) stosujemy do pojedynczej wagi. Do osłony nie potrzeba jej dodatniości na całej półosi. Wiodący współczynnik jest dodatni przez dominację pierwszej wagi w nieskończoności. W drugim wierszu wymagane jest $P(1-k)<1$ i osłona pozostałych wag z XXXVI §4. Interpolacja jest rzeczywista i w każdej z tych macierzy dotyczy dokładnie jej własnej sumy. Transformata od dodatniego punktu jest całkowita w $w$ przez zanik na osi. Bieguny dodane w (36.6) leżą w 0, poza stałym otoczeniem $K$. Gałęzie logarytmów wybieramy od prawej. Na wspólnym stałym otoczeniu $H'(z_0)=1+O(1/H)$, $H''(z_0)=O(1/H)$ w oznaczeniu funkcji z (36.1), a $|w|$ jest ograniczone z obu stron dodatnimi stałymi. Stąd $f_0,1/f_0$ są ograniczone, a w rurze $h=c\varepsilon$ mamy $\eta_q=O_{\log}(q^{-1/5})=o(h)$ i dodatniość dokładnej amplitudy w punkcie rzeczywistym.

W XX §3 stosujemy **łącznie** geometrię z XXIII §1. Na środkowym fragmencie wykresu w XIX §2 wzór $\varphi'=TM$ daje pochodne obu przedłużeń na stałych otoczeniach przez całki na stałym obwodzie. Nachylenie i krzywizna są ograniczone przez równanie uwikłane. Przy końcach współczynnik po wyłączeniu pierwiastka jest analityczną jednostką, a styczna ma skończone nachylenie przez XXXVI §2. Zatem graf jest jednostajnie Lipschitzowski, co daje też osłonę długości przez cięciwę. Przy $s\ge0$, $s=O(\varepsilon)$ mamy $a=2(\varepsilon+s)+O(\varepsilon^2)$. Na wyjściu $w=a+i(b+\tau)$ czynnik $T=i\sqrt{\tau(2b+\tau)}$ w XXIV §1 daje
$$
 \frac{d}{d\tau}\Re\varphi(a+i(b+\tau))
 \le -c_V\varepsilon\sqrt{\tau},\qquad 0\le\tau\le V-b.
\tag{101.1}
$$
Istotny jest dodatni dolny kres $\Re I(iv)$ na ustalonym odcinku. Błąd ma czynnik $\sqrt{\tau}$. Po scałkowaniu i przejściu do granicy po podzieleniu przez $\tau^{3/2}$ dostajemy też zapas kąta $c\varepsilon$ w karcie. Nie potrzeba $s/\varepsilon$ oddzielonego od zera.

## 2. Kontrola odwracalności i wyjść

W rozkładzie z XX §3 macierze czterech sektorów spełniają po kolei $A_1=A_4U$, $A_1=A_2L$, $A_2=A_3J_1$, $A_3=A_4L$, z $U=U(1)$ i $L=L(1)$. Na cięciu $B_A J_1 B_A^{-1}=\operatorname{diag}(-i,i)$ kasuje zmianę czwartej potęgi. Użyte wzory to [DLMF 9.2.12](https://dlmf.nist.gov/9.2.E12) i [9.7.5–6](https://dlmf.nist.gov/9.7#ii). W dolnej karcie zerujemy fazę w $\bar A$. Różnica $\ell-\bar\ell=2\pi i p/q$ daje czynnik $(-1)^p$ w **obu** skrajnych macierzach normalizacji i ich iloczyn jest 1. Nie wolno natomiast zastąpić fazą sprzężoną tylko jednego z wykładników w (20.3) bez tego znaku.

Bierzemy $d=H^{-8},\ \rho=H^{-10}$. Przy $\chi,h\ge c/H$ błąd dopasowania na okręgach to $O(H^{20}/q)$ z (20.4). Wystarczyłaby nawet norma $O(\rho^{-2})$ z XX. Dla oszacowania (23.3) używamy mocniejszej (23.1). W (23.2) odjęcie jądra o stałym przesunięciu kosztuje w obu całkach Schura najwyżej stałą, bo $\int_\mathbb R\rho/(|x|+\rho)^2\,dx=2$. Części węzłowe po zmianie skali mają stałe kąty, również przy $\chi\downarrow0$, bo wyjście i brzegi soczewki pozostają rozdzielone o co najmniej $\pi/3-o(1)$. Na krzywych środkowych można korzystać z ograniczeń wszystkich stałych rzędów pochodnych przez przedłużenia analityczne powyżej. To uzasadnia osłony drugich pochodnych przesuniętych wykresów. Norma operatora mnożenia przez błąd i projekcji jest $o(1)$, więc jednorodne równanie ma tylko wiersz zerowy. Wystarcza odwracalność bloku $p$.

Przez $\mathcal E(s)N(s)e_1=0$ na wyjściu pod całką w XXIII §4 zostaje iloraz różnicowy pierwszej kolumny. Stąd w (23.3) można wziąć punkty po obu stronach wyjścia, na nim i na jego końcu. Dla każdej ustalonej liczby pochodnych otrzymujemy
$$
 K_q-K_*=O_{\log}(q^{-1/5}),\qquad K_q=O_{\log}(1)
 \quad\text{przy odległości obu argumentów od }K\text{ co najmniej }d.
\tag{101.2}
$$
Na drogach XC najniższe przesunięcie $\varepsilon^6$ przewyższa $d$, a przy siodle odległość wynosi co najmniej $c y^2\gtrsim H^{-2}$. Skośny odcinek przy $v=b$ ma jeszcze przesunięcie $\asymp y^2$, przy zmianie znaku przesunięcia wysokość jest już $\gtrsim y^2$ ponad końcem. W XXXVII wystarcza $\varepsilon^5$, a w LIII na zwartej karcie siodła są oddzielone od $K$. To sprawdza potrzebne pary mieszane.

## 3. Jednostajna reszta w (93.4)

Rozważmy dwie miary na dyskach o promieniach $d_q=O_{\log}(q^{-1/2})$ wokół $w_*,\bar w_*$, o wariacjach $O_{\log}(1)$ i sprzężonych masach $m,\bar m$. Niech reszta miary ma wariację $O_N(q^{-N})$ dla każdego $N$. Na tych dyskach i odcinkach do środków zakładamy (101.2). Wystarczy $K_*(w_*,w_*)m=Z+O_{\log}(q^{-\delta})$ dla pewnego $\delta>0$, $|Z|\le 2$. Wtedy
$$
 \frac{\det M}{\det M^\circ}=
 |1+Z|^2-\beta^2|Z|^2+O_{\log}(q^{-\min(\delta,1/5)}),
 \qquad
 \beta=\frac{2\sqrt{d_+d_-}}{d_++d_-},\quad d_\pm=|w_*-a\mp ib|.
\tag{101.3}
$$

W wyrazie rzędu $n$ szeregu z XX §4 pozostawiamy po jednym wierszu dla każdego obecnego dysku. Od innych wierszy z tego samego dysku odejmujemy wiersz zachowany. Dla $j$ punktów w dyskach i $l$ w reszcie, $n=j+l$, z nierówności Hadamarda i wariacji otrzymujemy po sumie wyborów osłonę
$$
 \frac{n^{n/2}}{j!\,l!}\,A_q^j B_q^l d_q^{\max(0,j-2)},
 \qquad A_q=O_{\log}(1),\quad B_q=O_N(q^{-N}).
$$
Stałe z różnic włączono do $A_q$. Wystarczy $n^{n/2}/(j!\,l!)\le(2e)^n$. Sumując dwa szeregi geometryczne dostajemy dla $l\ge1$ błąd mniejszy od każdej potęgi, dla $l=0,j\ge3$ błąd $O_{\log}(q^{-1/2})$. Dwa punkty w tym samym dysku też dają czynnik $d_q$. Dla pozostałych wyrazów przenosimy argumenty do środków i używamy (101.2). Część mieszana ma mnożnik
$$
 1-\frac{K_*(w_*,\bar w_*)^2}{|K_*(w_*,w_*)|^2}=1-\beta^2.
$$
Rzeczywiście $g(\bar w)=-\overline{g(w)}$, $4\Re g=\log(d_+/d_-)$ oraz $d_-^2-d_+^2=4b\Im w$. Podstawienie do (20.3) z modelem z XVIII daje iloraz modułów $\beta$. Czynniki Szegő skracają się. To dowodzi (101.3) także przy $\beta\downarrow0$. W zastosowaniu $\beta\gtrsim H^{-1}$, więc błąd jest $o(\beta^2)$. Dla argumentu $\pi$ i $\log |Z|=o(\beta)$ pierwszy kwadrat jest $o(\beta^2)$, przy argumencie 0 cały wynik jest dodatni.

## 4. Kontrola z dokładnych momentów

Rozpatrzmy osobny model $m=2q$ całkowite, $p<q$, waga $e^{qw}w^{-m}$ na dodatnio zorientowanym okręgu wokół 0. Momenty to $M_j=q^{m-1-j}/(m-1-j)!$ dla $0\le j<m$. Dla $n<q$ bierzemy
$$
 P_n(w)=\sum_{j=0}^n {n\choose j}(-1)^{n-j}
        \frac{(m-1-j)!}{(m-1-n)!}q^{j-n}w^j.
$$
Po pomnożeniu przez $w^t$ i scałkowaniu dostajemy czynnik $q^{m-1-n-t}/(m-1-n)!$ razy $n$-tą różnicę w zerze wielomianu $(m-1-j)^{\underline{t}}$ w $j$. Daje to zero dla $t<n$ i $h_n=(-1)^n n!q^{m-1-2n}/(m-1-n)!$ dla $t=n$. Zatem $S_0=-P_{p-1}/h_{p-1}$ i możemy wyliczyć jądro bez rozwiązywania problemu brzegowego.

Dla $V=2\log w-w$, $a=2(1-p/q)$, $b=\sqrt{4-a^2}$ mamy $\varphi'=T/w$, co sprawdza rozwinięcie w nieskończoności i usuwalność bieguna $G'$ w 0 po wyborze $T(0)=-2$. Na $w=a+ib\cosh v$ faza od górnego końca to
$$
 \varphi(w)=-\int_0^v\frac{b^2\sinh^2 t}{a+ib\cosh t}\,dt .
$$
Dla $N_w=\exp(-q(\varphi+V)/2)$ mnożnik na przekątnej to $N_w^2$, dla pary mieszanej $(-1)^p|N_w|^2$. [Skrypt](check_alfa_ci.py) sprawdza dokładnie momenty dla $3\le q\le18$ i numerycznie ilorazy do modelu $f_0=1$ dla $q=32,64,128,256$, $p=3q/4$ i $3q/4+1$, $v=0.6,1.1$. Przy $q=256$ największy błąd względny na przekątnej wyniósł poniżej $0.029$, a w parze mieszanej poniżej $0.0026$. Przy nieparzystym $p$ pominięcie okresu odwraca znak. Te próby nie kontrolują błędu asymptotycznego w ogólnym przypadku.
