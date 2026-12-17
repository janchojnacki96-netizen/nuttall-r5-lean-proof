# Alfa CXCVII · dowolny skok minimum przy jednej wadze i stopniu jeden

17 grudnia 2026 · C · [Propagacja](ALFA_CXCVI.md) · [Przykłady](ALFA_CXCVIII.md)

**Twierdzenie.** Dla każdego ustalonego $r\ge2$ i każdej liczby całkowitej $M\ge0$ istnieje dodatnia wymierna waga $a$ taka, że przy
$$
 x=r-\tfrac32,\quad N=r,\quad
 f_a(t)=e^{-Nt}(x+a e^t)\exp(-a e^t)
$$
zachodzi
$$
 \boxed{m_{f_a}(1)=\cdots=m_{f_a}(r-1)=0,\qquad m_{f_a}(r)=M.}\tag{197.1}
$$
Można znaleźć taką wagę algorytmicznie. Przy ustalonym $r$ pozostają stałe $k=b_0=1$, $c=-r$, liczba wag oraz stopień wielomianu. Zmieniamy wyłącznie $a$, również w liniowym czynniku. Wynik dotyczy całej półosi i nie korzysta z oszacowań XX.2 ani XXIII.

Dokładniej istnieje ciąg progów $s_0>s_1>\ldots>0$ malejący do zera. Po przyjęciu $s_{-1}=\infty$ mamy dla każdego rzeczywistego $a>0$
$$
 m_{f_a}(r)=M\quad\Longleftrightarrow\quad s_M\le a<s_{M-1}.\tag{197.2}
$$
Dla każdego ustalonego $M$ próg $s_M$ jest jedynym dodatnim zerem $T_{r,M}(0)$ jako funkcji $a$. Równość na lewym końcu jest dopuszczona. Samo obliczanie progów z dowolną dokładnością nie jest gwarancją rozpoznania równości z dowolną zadaną liczbą.

## 1. Wielomian wyznaczający pierwszy próg

Pracujemy na całej prostej, $s=ae^t$. Piszemy $x^{\underline j}=x(x-1)\cdots(x-j+1)$ i
$$
 C_p(x,s)=\sum_{j=0}^p\binom pj x^{\underline j}s^{p-j}.
$$
Dla $p\ge1$ mamy dokładnie
$$
 T_{p,0}(t)=e^{-pNt-ps}s^{p(p-1)/2}
 \left(\prod_{j=0}^{p-1} j!\right) C_p(x,s).\tag{197.3}
$$
Czynnik $e^{-Nt}$ usuwa się przez trójkątną kongruencję. Rozwijając $(x+s)e^{-s}$ w szereg otrzymujemy momenty funkcjonału $L((x-z)\,\cdot\,)$, gdzie $L(P)=\sum_{l\ge0}(-s)^l P(l)/l!$, ponieważ pochodna po $t$ mnoży wyraz o numerze $l$ przez $l$. Wielomiany moniczne $C_j(z,s)$ mają funkcję tworzącą $e^{su}(1+u)^z$ ze współczynnikami $C_j/j!$. Zastosowanie $L$ do iloczynu dwóch takich funkcji daje $e^{-s-suv}$. W bazie monicznej macierz momentów $L$ jest zatem diagonalna z wpisami $e^{-s}j!(-s)^j$.

Mnożenie wyrażeń momentowych przez $x-z$ zmienia wyznacznik przez czynnik $C_p(x,s)$. Istotnie do $p$ wierszy momentów z kolumnami $1,z,\ldots,z^p$ dopisujemy wiersz $1,x,\ldots,x^p$. Po podzieleniu przez pierwotny wyznacznik dostajemy moniczny wielomian ortogonalny do stopni $<p$ przez powtórzenie wiersza. Zastępując kolejne kolumny od prawej przez $x$ razy poprzednia minus bieżąca, otrzymujemy ten sam iloraz wyznaczników, bo oba znaki $(-1)^p$ się skracają. Podpisanie wyznacznika usuwa znaki z przekątnej. To dowodzi (197.3).

Dla $p<r$ wszystkie współczynniki $C_p$ są dodatnie. W $C_r$ tylko wyraz stały jest ujemny. Jest dokładnie jedno dodatnie proste zero $s_0$, przed nim znak jest ujemny. Niższe rozmiary przechodzą już przy $m=0$ na każdym przesunięciu półosi.

## 2. Ogon przy stałym m

Dla $m\ge1$ piszemy $g_m(t)=\int_0^\infty w^{m-1} f_a(t+w)\,dw/(m-1)!$. Przy $s\to\infty$ na dysku $|z|\le1$ mamy
$$
 e^{\sqrt{s}z}s^m g_m(t+z/\sqrt{s})/f_a(t)\ \longrightarrow\ e^{-z^2/2}.
$$
Dla $m=0$ wystarcza rozwinięcie wykładniczej. Dla $m\ge1$ podstawiamy $w=y/s$. W wykładniku zostaje $\sqrt{s}z-s(e^{z/\sqrt{s}+y/s}-1)\to-z^2/2-y$. Czynnik $e^{-N(z/\sqrt{s}+y/s)}(x+s e^{z/\sqrt{s}+y/s})/(x+s)$ jest ograniczony i dąży do 1. Dla dużego $s$ mamy $\Re e^{z/\sqrt{s}}\ge1/2$ i $\sqrt{s}\Re z-s(\Re e^{z/\sqrt{s}}-1)\le C$, więc majoranta z wagą to $C_m y^{m-1}e^{-y/2}$. Z pochodnych w zerze jak w CXCVI otrzymujemy
$$
 T_{p,m}(t)\sim f_a(t)^p s^{-mp+p(p-1)/2}\prod_{j<p}j!,
$$
gdzie iloczyn zaczyna się w 0. Stąd zanik ilorazu w (196.2) oraz ścisły znak daleko po prawej.

## 3. Znak daleko po lewej i wszystkie progi

Dla $0\le l\le r-1$ mamy $N-l>0$. Przy ustalonym $m$ i $t\to-\infty$ po wyłączeniu $e^{-Nt}$ z $g_m$ pierwsze współczynniki to
$$
 e^{Nt}g_m(t)=
 \sum_{l=0}^{r-1}\frac{(-1)^l(x-l)}{l!(N-l)^m}s^l+o(s^{r-1}).\tag{197.4}
$$
Zachowujemy dowolną ustaloną liczbę pochodnych po $t$. Rzeczywiście rozwijamy $h(y)=(x+y)e^{-y}$ i jego pochodne $(y\partial_y)^j h$ do stopnia $r-1$. Po odjęciu wielomianu reszta przez $y^{r-1}$ jest ograniczona na dodatniej półosi i znika w zerze. Podstawiamy $y=s e^w$ i dla $m\ge1$ stosujemy zbieżność z majorantą $C_m w^{m-1}e^{-(N-r+1)w}$. Współczynniki dostajemy przez dokładne całkowanie.

W macierzy po usunięciu $e^{-Nt}$ wielomian z (197.4) daje sumę macierzy rzędu jeden z wektorami $(1,l,\ldots,l^{r-1})$. Pierwszy wyraz wyznacznika rozmiaru $r$ używa wszystkich $l=0,\ldots,r-1$ i kwadratu ich Vandermonde'a. Z $j$ kolumnami reszt pozostałe kolumny muszą używać różnych $l$, więc wykładnik jest co najmniej $j(r-1)+(r-j)(r-j-1)/2\ge r(r-1)/2$, z małym $o$ dla $j>0$. Po podpisaniu zostaje znak iloczynu $x-l$, czyli ujemny dla każdego ustalonego $m$.

Stosując (196.2) kolejno po poziomach na całej prostej dostajemy ścisłość niższych rozmiarów oraz dokładnie jedno proste zero najwyższego na każdym poziomie. Zero przesuwa się ściśle w lewo. Ponieważ $f_a(t)=a^N f_1(t+\log a)$ i całkowanie komutuje z przesunięciem, zera w zmiennej $s$ są wspólne dla wszystkich $a$. Oznaczamy je przez $s_m$. Otrzymaliśmy już (197.2) na wszystkich niepustych przedziałach między progami i (197.1) przez gęstość liczb wymiernych.

## 4. Progi maleją do zera

Podajemy osobny argument, żeby nie używać asymptotyki przy jednoczesnym wzroście rozmiaru. Ustalamy $s=a>0$, $t=0$, $n=m-1\to\infty$. W $g_m(0)$ normalizujemy do prawdopodobieństwa wagę
$$
 e^{\phi(w)}(x+s e^w),\quad
 \phi(w)=n\log w-Nw-s e^w,\quad w>0.
$$
Niech $u$ będzie jedynym maksimum $\phi$. Z $n/u=N+s e^u$ mamy $u\sim\log n$. Dla każdego ustalonego całkowitego $j\ge1$
$$
 \mathbb E|\sqrt n(u/w-1)|^j\longrightarrow0.\tag{197.5}
$$
Istotnie stała normalizacji jest $\gtrsim e^{\phi(u)}(x+s e^u)\sqrt{u/n}$ przez całkowanie na $|w-u|\le\sqrt{u/n}$. Na $|w-u|\le1$ mamy $-\phi''\asymp n/u$, więc wkład do momentu jest $O_j(u^{-j/2})$ przez podstawienie $(w-u)\sqrt{n/u}$. Przy $w\ge u/2$, $|w-u|>1$ wklęsłość daje spadek co najmniej $c(n/u)|w-u|$, co pochłania $e^{|w-u|}$ od czynnika liniowego i potęgi $n$. Przy $v=w/u<1/2$ mamy $\phi(w)-\phi(u)\le n(\log v+1-v)\le n(-c_0+\tfrac1{10}\log v)$ dla pewnego $c_0>0$ przez styczną do $e^w$ w $u$. To pochłania $v^{-j}$ po całkowaniu.

Kładziemy $d=\sqrt n/u$. Do dowolnego ustalonego stopnia rozwinięcie
$$
 e^{\sqrt n z}\,g_m(z/d)/g_m(0)
$$
ma współczynniki równe wartościom oczekiwanym współczynników $e^{\sqrt n z}(1-zu/(\sqrt n w))^n$. Wynika to z pochodnych całki z dolnym końcem $t$ i jądrem $(w-t)^n$, dla rzędów $\le n$. Logarytm ostatniego szeregu ma wyraz liniowy $\sqrt n(1-u/w)z$, kwadratowy $-(u/w)^2 z^2/2$ i dla $l\ge3$ współczynniki $-n^{1-l/2}(u/w)^l/l$. Przez (197.5) współczynniki po ponownym potęgowaniu i uśrednieniu zbiegają do współczynników $e^{-z^2/2}$, gdyż każdy jest ustalonym wielomianem tych danych. Zatem $T_{r,m}(0)>0$ dla wszystkich dostatecznie dużych $m$. Ponieważ $a>0$ było dowolne, $s_m\downarrow0$.

**Konsekwencja.** Nie ma skończonego górnego ograniczenia na $m_f(r)$ zależnego tylko od $r,k,b_0,c$, liczby wag i stopnia w tej klasie. Nawet przy ustalonym $r$ przyrost $m_f(r)-m_f(r-1)$ jest nieograniczony po funkcjach. Nie jest to stwierdzenie o nieograniczonych przyrostach przy rosnącym $r$ dla jednej ustalonej funkcji. Ograniczenia na parametry poszczególnych jąder, np. na $a$ z dołu, mogą zmieniać odpowiedź.
