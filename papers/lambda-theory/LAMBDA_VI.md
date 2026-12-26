# Lambda VI. Które kolumny D(n,r) muszą wykryć pierwszą parę?

26 grudnia 2026 · Λ.F4–F9, H4, H6 · dowód do audytu

Przenosimy eliminację z [IV §4](LAMBDA_IV.md) bezpośrednio na siatkę $D(n,r)$. Konwencja jak w [PR #248, §1](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/54b2afb71e8406d96db9785479433765a9cb75b8/papers/clpec-right-edge-2n/Klin_Schura.md). Kolumna oznacza stałe $n$, w górę rośnie $r$. Nie korzystamy z oszacowań klina z tej pracy.

**Twierdzenie 1.** Następujące warunki są równoważne.

1. RH.
2. Dla każdej ustalonej kolumny $n\ge1$ zbiór $r\ge1$ z $D(n,r)D(n,r+1)\le0$ ma gęstość naturalną zero.
3. Dla każdego $N$ istnieją dowolnie długie przedziały kolejnych liczb całkowitych $r\ge1$, na których każda z kolumn $1,\ldots,N$ zachowuje stały ścisły znak. Znaki mogą zależeć od kolumny i przedziału.

Zatem wystarczyłoby nawet wykazać, że **zmiany znaku i zera są rzadkie** w każdej ustalonej kolumnie w sensie punktu 2. Przedziały w punkcie 3 muszą być wspólne dla pierwszych $N$ kolumn. Wyniki dla $r\le n\log n$ przy rosnącym $n$ nie dają tej przesłanki.

## 1. Normalizacja i dualność

Niech $F$ będzie jak w IV, $\beta_j=\int_0^\infty \Theta(x)x^{2j}dx/(2j)!$ dla $j\ge0$, zera dla $j<0$. Mamy

$$
F(s)=\sum_{j\ge0}e_j s^j=\prod_a (1+a s)^{m_a},\qquad
e_j=\beta_j/\beta_0,\qquad a=-1/p
$$

dla różnych zer $p$ funkcji $F$, z krotnościami $m_a$. Rzeczywiste $a$ są dodatnie. Istotnie (5) z II daje $\int_{\mathbb R}\Theta(x)e^{2vx}dx=\pi^{-v/2-1/4}(v-1/2)\Gamma(v/2+5/4)\zeta(v+1/2)/4=\xi(1/2+v)/4$ początkowo dla $\Re v>1/2$, następnie przez przedłużenie. Bierzemy $v=\sqrt{s}/2$ i korzystamy z parzystości. W szczególności $\beta_0=\xi(1/2)/8$.

Połóżmy $\sum h_j z^j=1/F(-z)$ przy zerze, $e_j=h_j=0$ dla $j<0$. Wtedy

$$
D(n,r)/\beta_0^r=\det[e_{n+j-i}]_{i,j<r}
=\det[h_{r+j-i}]_{i,j<n}
=(-1)^{\binom n2}\det[h_{r-n+1+i+j}]_{i,j<n}.
\tag{1}
$$

Druga równość wynika ze wzoru Jacobiego dla minorów odwrotności. W macierzy górnotrójkątnej $[(-1)^{j-i}e_{j-i}]$ rozmiaru $n+r$ wybieramy pierwsze $r$ wierszy i ostatnie $r$ kolumn. Odwrotność ma wpisy $h_{j-i}$, a znak dopełnienia $(-1)^{rn}$ znosi znaki wyłączone z wierszy i kolumn. Ostatni krok odwraca wiersze.

Dla $n=0$ zawsze $D(0,r)=\beta_0^r>0$ przez trójkątność. Przy RH wszystkie $D(n,r)>0$. Dla skończonych iloczynów w $F$ macierz $[e_{j-i}]$ jest iloczynem czynników z jedynkami na przekątnej i $a>0$ nad nią. Każdy minor czynnika jest nieujemny, ponieważ jedynie przyporządkowanie zachowujące porządek może dać niezerowy składnik. W formule Cauchy’ego–Bineta wystarczy przesuwać cały zestaw $r$ indeksów o 1 w pierwszych $n$ czynnikach, potem pozostawić na miejscu. Wkład jest dodatni niezależnie od dalszych czynników, których jest nieskończenie wiele przez IV §1. Granica zachowuje dolne ograniczenie. To dowodzi 1 ⇒ 2. Dla ustalonego $N$ suma skończonej liczby zbiorów gęstości zero ma gęstość zero, więc jej dopełnienie ma dowolnie długie bloki. Stąd 2 ⇒ 3.

## 2. Które kolumny są już dodatnie na ogonie?

Załóżmy istnienie nierzeczywistych $a$ i niech $\rho$ będzie największym ich modułem. Maksimum istnieje przez $\sum m_a|a|<\infty$. Oznaczmy

$$
A=\sum_{a\in\mathbb R,\ a>\rho} m_a,\qquad
B=\sum_{a\in\mathbb R,\ a=\rho}m_a,\qquad d=A+B.
$$

**Twierdzenie 2.** Dla $1\le n\le A$ mamy $D(n,r)>0$ dla wszystkich dostatecznie dużych $r$. W kolumnach $A+1,\ldots,A+B+1$ w każdym dostatecznie długim bloku na ogonie pojawia się co najmniej jedno $D(n,r)D(n,r+1)\le0$. Bez remisu ($B=0$) wystarcza zatem jedna kolumna $A+1$.

**Część dodatnia.** Wybieramy $0<\sigma<\rho$, by nie było modułów w $[\sigma,\rho)$. Odjęcie części głównych i nierówność Cauchy’ego na okręgu $|z|=1/\sigma$ dają

$$
h_k=\sum_{|a|\ge\rho} a^k P_a(k)+O(\sigma^k),\qquad
\deg P_a=m_a-1,\qquad
[k^{m_a-1}]P_a=\frac{\prod_{b\ne a}(1-b/a)^{-m_b}}{(m_a-1)!}.
\tag{2}
$$

Tu $[k^l]$ oznacza współczynnik wielomianu. Iloczyn istnieje i jest niezerowy przez sumowalność. Dla rzeczywistego $a>\rho$ znak współczynnika to $(-1)^{\sum_{b>a,\ b\in\mathbb R}m_b}$. Pary sprzężone dają dodatnie czynniki.

Dla Hankela z (1) przy $k=r-n+1$ rozkładamy każdy blok $(a^{k+i+j}P_a(k+i+j))$ jako $V_a B_a V_a^{\mathsf T}$ z $(V_a)_{i,l}=a^i i^l$ i $(B_a)_{l,h}=a^k P_a^{(l+h)}(k)/(l!h!)$ dla $0\le l,h<m_a$, z $0^0=1$. Dla reszty dodajemy blok jednostkowych kolumn i macierz $O(\sigma^k)$ rozmiaru $n$. Jak w IV §3, dwukrotna formuła Cauchy’ego–Bineta wybiera wiodąco $n$ największych modułów liczonych z krotnościami. Dla $n\le A$ są to dodatnie $a$. Każdy inny wybór liczebności jest wykładniczo mniejszy. Przy pobraniu $l$ miejsc z bloku $a$ najwyższy stopień $l(m_a-l)$ daje wyłącznie minor początkowy rozmiaru $l$ po obu stronach. Jego znak wiodący to znak współczynnika z (2) do potęgi $l$ razy $(-1)^{\binom l2}$, z wyznacznika silni opadających w IV §3. Minor z kolumn $V_a$ wchodzi w kwadracie. Jest niezerowy, bo zerowanie $(X\partial_X)^j$ wielomianu w $a\ne0$ dla $j<l$ wymusza pierwiastek o krotności co najmniej $l$. Wcześniejsze bloki są pełne, więc łączny znak $(-1)^{\binom n2}$ skraca się w (1).

**Konkretny zakres.** Z [Platt–Trudgian, tw. 1](https://arxiv.org/pdf/2004.09765) wynika bez przyjmowania RH, że dla

$$
1\le n\le 12\,363\,153\,437\,138
$$

istnieje wspólny skończony próg $r_0$, od którego $D(n,r)>0$ dla wszystkich tych $n$. Istotnie dla zweryfikowanych zer z dodatnią częścią urojoną $|\rho_{\zeta}-1/2|\le 3\,000\,175\,332\,800$, a dla ewentualnych zer poza prostą moduł jest większy. Tym samym wymienione zmienne $a$ ściśle poprzedzają pierwszą parę. Bierzemy maksimum skończenie wielu progów. Nie wyliczamy $r_0$ ani nie wnioskujemy o luce między tym ogonem a znanymi małymi $r$.

## 3. Dowód detekcji na siatce

Niech $E$ będzie przesunięciem o 1 do przodu. Filtr

$$
P(E)=\prod_{a\in\mathbb R,\ a\ge\rho}(E-a)^{m_a}
$$

stopnia $d$ usuwa wszystkie rzeczywiste bloki w (2), gdyż po wyjęciu $a^k$ każdy czynnik działa jak $a$ razy różnica. Dla nierzeczywistego $a$ o module $\rho$ najwyższy współczynnik zostaje przemnożony przez $P(a)\ne0$. Dzieląc $P(E)h_k$ przez $\rho^k k^l$, gdzie $l$ jest największym stopniem pozostałych bloków na tym okręgu, dostajemy

$$
S_k+o(1),\qquad S_k=\sum_{j=1}^J c_j z_j^k,\qquad
|z_j|=1,\quad z_j\ne1.
$$

Punkty są różne, $c_j\ne0$, suma jest rzeczywista. Na **każdym** bloku długości $L$ średnie $S$ i $S^2$ różnią się od $0$ i $V=\sum|c_j|^2$ odpowiednio o co najwyżej

$$
\frac{2}{L}\sum_j\frac{|c_j|}{|1-z_j|},
\qquad
\frac{2}{L}\sum_{i\ne j}\frac{|c_i c_j|}{|1-z_i\bar z_j|}.
$$

Wynika to z sum geometrycznych i $S^2=|S|^2$. Niech $M=\sum |c_j|$. Dobieramy $L$, by błędy były mniejsze niż $V/(4M)$ i $V/4$. Nierówność $|S|\ge S^2/M$ po uśrednieniu daje co najmniej $3V/(4M)$, więc średnie obu części dodatniej i ujemnej wynoszą co najmniej $V/(4M)$. W każdym takim bloku daleko na ogonie $P(E)h$ przyjmuje oba znaki. W $d+2$ kolejnych blokach długości $L$ można wskazać $d+2$ wartości o naprzemiennych znakach.

**Lemat dyskretny.** Niech $f_0,\ldots,f_d$ będą rzeczywiste na przedziale całkowitym $I$. Załóżmy, że dla $1\le n\le d+1$ wszystkie kolejne wyznaczniki $\det[f_j(k+i)]_{0\le i,j<n}$ mają ścisły stały znak dla tych $k$, dla których wiersze mieszczą się w $I$. Wtedy żadna kombinacja liniowa nie ma więcej niż $d$ zmian znaku po pominięciu zer.

Dla $d=0$ to definicja. Dzielimy funkcje przez $f_0$ o stałym znaku i zastępujemy $f_j/f_0$, $j\ge1$, różnicami w przód. Wyznacznik nowych funkcji rozmiaru $n$ jest starym rozmiaru $n+1$ podzielonym przez $\prod_{i=0}^n f_0(k+i)$, przez odjęcie poprzednich wierszy od dołu. Hipoteza indukcyjna działa na przedziale krótszym o jeden. Jeżeli po podzieleniu byłyby $d+2$ naprzemienne wartości, suma różnic na każdym z $d+1$ odcinków między nimi miałaby naprzemienny znak. Daje to co najmniej $d$ zmian znaku w różnicach, sprzecznie z indukcją.

Stosujemy lemat do $f_j(k)=h_{k+j}$. Każdy potrzebny wyznacznik rozmiaru $n$ to według (1) dodatnia skala razy $(-1)^{\binom n2}D(n,k+n-1)$. Indeks $k+n-1$ należy do $I$. Filtr jest kombinacją tych funkcji, więc na żadnym dostatecznie odległym bloku długości $(d+2)L$ wszystkie kolumny do $d+1$ nie mogą mieć stałych ścisłych znaków. Pierwsze $A$ są już dodatnie. Dostajemy tezę twierdzenia 2 i sprzeczność z punktem 3 twierdzenia 1 (z długiego bloku można usunąć dowolny ustalony początek).

**Czego brakuje.** Kryterium wymaga dowodu rzadkości zdarzeń w punkcie 2 dla dowolnego ustalonego $n$ lub wspólnych bloków z punktu 3. Część dodatnia twierdzenia 2 wymaga przewagi modułów rzeczywistych. Zakładanie jej dla wszystkich $n$ zamykałoby problem w przesłance.

## 4. Jedna pierwsza czwórka zer dzeta

Załóżmy, że na pierwszym okręgu $|a|=\rho$ są dokładnie dwa różne punkty $a,\bar a$ i obydwa są nierzeczywiste, z jednakową krotnością $m$. Przy $n=A+1$, $k=r-A$, zachodzi

$$
\frac{D(n,r)}
{\beta_0^r (\rho\prod_{b>\rho,\ b\in\mathbb R} b^{m_b})^k k^{m-1}}
=2\Re(C e^{ik\theta})+o(1),\qquad
\theta=\arg a,\quad C\ne0.
$$

W rozwinięciu z §2 wszystkie wcześniejsze bloki są pełne, więc ich wyznaczniki po usunięciu wykładników są stałe i niezerowe. Pozostaje jedno miejsce. Wybór kolumny i wiersza o indeksie 0 z jednego z dwóch ostatnich bloków daje dokładnie dwa najwyższe wyrazy. Ich współczynniki są niezerowe przez ten sam argument o wielokrotnościach węzłów, działający również nad liczbami zespolonymi. Są wzajemnie sprzężone. Wszystkie pozostałe wkłady są niższego stopnia lub wykładniczo mniejsze.

**W tej jednej kolumnie dolna gęstość ściśle ujemnych wyznaczników wynosi co najmniej $1/4$.** Przy niewymiernym $\theta/(2\pi)$ gęstość wynosi dokładnie $1/2$. Istotnie średnia każdej niezerowej całkowitej potęgi $e^{ik\theta}$ dąży do zera przez sumę geometryczną. Aproksymacja funkcji ciągłych wielomianami trygonometrycznymi, a następnie wskaźników łuków ciągłymi ograniczeniami z dołu i góry daje równomierny rozkład. Zmniejszając otoczenia obu miejsc zerowych kosinusa usuwamy wpływ $o(1)$. Przy kącie wymiernym mamy wielokąt foremny o $q\ge3$ wierzchołkach. W otwartym ujemnym półokręgu jest co najmniej $\lfloor(q-1)/2\rfloor$ wierzchołków. Każda z tych klas reszt daje ujemny znak na ogonie, a $\lfloor(q-1)/2\rfloor/q\ge1/4$. Analogiczny wniosek dotyczy dodatniego znaku. Przy bardzo małym kącie początkowy odcinek jednego znaku może jednak być bardzo długi.

Model wymierny w [check_lambda_VI.py](check_lambda_VI.py) ilustruje oba mechanizmy, w tym remis i powtórzenia. Test nie korzysta z danych zer dzeta.
