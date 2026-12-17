# Alfa CCXXIX · test styku bez wyznaczania punktów krytycznych

17 grudnia 2026 · [C4–C5 i C7](PLAN_ABC_PO_CXCVIII.md) · [Kryterium](ALFA_LXVII.md) · [Ogon](ALFA_CLXXX.md) · [Weryfikator](check_alfa_c_228_232.js)

**Twierdzenie o redukcji.** Dla skończonych danych wymiernych CLXXX, $0<k=u/v\le1$ i obiecanej dodatniości wystarcza jeden rodzaj dodatkowej operacji. Jest nim test równości z zerem wielomianu wymiernego w skończonej liście liczb (229.1) na prostokątach o wymiernych wierzchołkach. Na ich brzegach przed wykonaniem testu znamy ściśle dodatnią dolną granicę modułu mianownika. Nie używamy wyroczni do lokalizacji zer, porządkowania punktów ani ewaluacji w ich nieznanych położeniach. Ten model jest alternatywą dla CLXXXI. Nie wykazujemy rozstrzygalności nowej operacji z samych przybliżeń.

## 1. Sprowadzenie do funkcji całkowitej

Ustalamy $p\le r,m\ge0$. Przy $t=z^v$ niech $G_0(z)=F(z^u)$, $G_j(0)=g_j(0)$,
$$
 G_j(z)=G_j(0)-v\int_0^z w^{v-1}G_{j-1}(w)\,dw .
$$
Są to całkowite funkcje rzeczywiste na osi, a dla $z\ge0$ mamy $G_j(z)=g_j(z^v)$. Wpis pochodnej rzędu $l$ dostajemy z $G_m$ przez $l$ zastosowań $D=(v z^{v-1})^{-1}\partial_z$. Mnożymy go przez $z^{vl}$. Otrzymujemy funkcje całkowite przez rekurencję $J_0=G_m$, $J_{l+1}=z J_l'/v-lJ_l$. Stąd
$$
 W(z)=\epsilon_p\det[J_{i+j}(z)]_{0\le i,j<p}
     = z^{vp(p-1)}T_{p,m}(z^v)\qquad(z>0).
$$
Funkcja $W$ ma znany dodatni znak na $z\ge b$ dla dostatecznie dużego całkowitego $b$ z CLXXX. Sztuczne zera w 0 zostawiamy. Funkcje $W,W'$ na dowolnym zwartym dysku są efektywnie obliczalne. Stałe początkowe przybliżamy z [CCII §2](ALFA_CCII.md), kolejne funkcje przez całkowanie szeregów na odcinkach. Osłonę na podwojonym dysku daje wzór dla $G_0$ z sumy modułów i rekurencja $\max |G_j|\le |G_j(0)|+R^v\max |G_{j-1}|$ na promieniu $R$. Nierówność Cauchy'ego daje efektywne reszty także po ustalonej liczbie pochodnych.

## 2. Zastąpienie całego odcinka jednym wielomianem

Szukamy prostokąta $\Omega=[-h,b]\times[-d,d]$ w płaszczyźnie zespolonej, $h,d>0$ wymierne, z $|W|\ge\delta>0$ na brzegu. Wystarczą próby $h=d=1/n$ z równoległym dzieleniem boków i zwiększaniem precyzji. Na stałym większym prostokącie jest tylko skończenie wiele zer, $W(b)>0$, więc wszystkie dostatecznie wąskie próby są dopuszczalne. Zera na ujemnej części osi są nieszkodliwe. Można je później odrzucić bez decyzji o znaku w zerze.

Liczymy dla dodatniej orientacji
$$
 s_l=\frac{1}{2\pi i}\int_{\partial\Omega} z^l\frac{W'(z)}{W(z)}\,dz ,
 \qquad 0\le l\le n_0,\qquad n_0=s_0 .\tag{229.1}
$$
Najpierw obliczamy tylko $s_0$ z błędem $<1/4$ i zaokrąglamy. Z twierdzenia o resztach każda liczba jest sumą $l$-tych potęg zer w prostokącie z krotnościami, bo przy zerze rzędu $j$ pochodna logarytmiczna ma resztę $j$. Przy $l=0$ jest to ich całkowita liczba. Symetria daje liczby rzeczywiste. Dolna granica na $|W|$ i osłony pochodnych dają efektywną kwadraturę.

Z tożsamości Newtona $c_0=1$, $jc_j=-\sum_{l=1}^j c_{j-l}s_l$ otrzymujemy moniczny wielomian
$$
 P(X)=X^{n_0}+c_1 X^{n_0-1}+\cdots+c_{n_0}.
$$
To dokładny iloczyn czynników $X-\alpha$ po wszystkich tych zerach. Przy $n_0=0$ bierzemy 1. Współczynniki są zadane przez skończone wyrażenia, bez zaokrąglania pozostałych momentów. Na dodatniej osi $P$ i $W$ mają te same zera z krotnościami, a po prawej od nich oba są dodatnie. Mają więc te same znaki w każdym dodatnim punkcie. Na potrzeby C4 po odjęciu $vp(p-1)$ od krotności zera $P$ w 0 poznajemy rząd w zmiennej $z$. Dzieląc go przez $v$, dostajemy pierwszy wykładnik w czasie. Znak pierwszego wyrazu można odczytać z $P$ od prawej strony zera.

## 3. Zliczenie wyłącznie dodatnich pierwiastków

Obliczamy moniczne $G^{[j]}=\gcd(P,P',\ldots,P^{(j)})$ do $j=n_0$, zaczynając od $G^{[0]}=P$. Dla każdego $j\ge1$ iloraz $H_j=G^{[j-1]}/G^{[j]}$ ma dokładnie po jednym czynniku dla zer krotności co najmniej $j$. Piszemy $N_j$ dla liczby jego dodatnich rzeczywistych zer i $N_{n_0+1}=0$. Gdy $n_0=0$, wszystkie $N_j=0$.

Dla monicznego bezkwadratowego $H$ stopnia $n>0$ używamy macierzy mnożenia $C$ przez $X$ modulo $H$ w bazie potęgowej. Zdefiniujmy
$$
 K_l=(\operatorname{tr}C^{i+j+l})_{0\le i,j<n},\qquad l=1,2.
$$
Wtedy liczba dodatnich zer wynosi
$$
 N_+(H)=\frac{\operatorname{sig}K_1+\operatorname{sig}K_2}{2},\tag{229.2}
$$
gdzie sygnatura to liczba dodatnich wartości własnych minus liczba ujemnych. Przy $H=1$ wynikiem jest 0. Jest to [metoda form Hermite’a](https://mathweb.ucsd.edu/~njw/Teaching/Math271C/Lecture_11.pdf). Dla kompletności forma na wielomianie $V$ stopnia $<n$ wynosi $\sum_{\alpha:H(\alpha)=0}\alpha^l V(\alpha)^2$. Ewaluacje rzeczywiste i po jednej zespolonej z każdej pary są niezależnymi współrzędnymi rzeczywistymi przez interpolację. Para sprzężona wnosi $2\Re(\alpha^l V(\alpha)^2)$ o sygnaturze 0. Zero na brzegu również nic nie wnosi. Ujemny pierwiastek daje $-1$ i $+1$, dodatni daje dwie jedynki, skąd (229.2).

Sygnaturę liczymy symetryczną eliminacją. Gdy diagonalne wpisy są zerowe, ale wpis $ij$ jest niezerowy, suma odpowiadających wektorów daje niezerowy pivot. Gdy cała reszta znika, wkład wynosi 0. Kolejne dzielenia wykonujemy dopiero po stwierdzeniu niezerowości mianownika. Każde pytanie o zero po sprowadzeniu do wspólnego mianownika dotyczy wielomianu w (229.1). Dla liczby niezerowej kończy się liczenie znaku przedziałami. To samo dotyczy algorytmu Euklidesa dla wielomianów.

## 4. Test dokładny i przypadki bez dodatkowej operacji

Z (67.1) dostajemy regułę, osobno dla każdego rozmiaru,
$$
 \begin{array}{ll}
 p<r &: N_1=0,\\
 p=r &: \displaystyle\sum_{j\ {\rm nieparzyste}}(N_j-N_{j+1})=0.
 \end{array}\tag{229.3}
$$
Dolny wiersz wyklucza dokładnie pierwiastki nieparzystej krotności. Przy znanym dodatnim ogonie każdy taki pierwiastek wymusza ujemny odcinek. Dla niższego rozmiaru nawet podwójne zero we wnętrzu wyklucza sukces. Gdy potrzebne jest tylko rozróżnienie styku i zmiany znaku, można zamiast liczenia sygnatur izolować rzeczywiste pierwiastki bezkwadratowych $H_j$ metodą Sturma nad tym samym uporządkowanym ciałem. Nie potrzeba żadnych dodatkowych porównań w tych pierwiastkach.

Dla wymiernego wejścia bez wyroczni można użyć krótszej próby. Jeśli $P(0)\ne0$ i $\gcd(P,P')=1$, wystarczy obliczyć $K_1,K_2$ dla $P$. Obie macierze są nieosobliwe przez interpolację. Ich bezwładność można potwierdzić przez przedziały z rosnącą precyzją, np. szukając wymiernej kongruencji o niezerowych minorach wiodących i sprawdzając je przedziałowo. Taka kongruencja istnieje przez diagonalizację i otwartość. Gdy z góry wykazano krotność zera w 0, najpierw dzielimy $P$ przez tę znaną potęgę. Można też zacieśniać prostokąt, eliminując wielokrotne zera nierzeczywiste i ujemne. Przy znanym rzędzie brzegowym i samych prostych zerach dodatnich jedna z tych prób musi się zakończyć. W przypadku ogólnym nie wolno zakładać nieosobliwości.

**Dokładne minimum w modelu porównań (229.1).** Bierzemy przedział [CCIX](ALFA_CCIX.md) o szerokości co najwyżej $r-1$. Przez dziedziczenie stosujemy podział całkowity na połowy, najwyżej $\lceil\log_2 r\rceil$ decyzji (229.3) o całych poziomach. Przy $r=1$ od razu zwracamy 0. Świadectwo [CCIII](ALFA_CCIII.md) zapisuje oba sąsiednie wyniki lub odsyła do ścisłych świadków użytych przy wyznaczeniu przedziału. Nie potrzeba progu z CLXII. Koszt obliczeń na jednym poziomie nie jest ograniczony tą liczbą decyzji.

**Co pozostało.** Dla danych wymiernych to wystarczająca redukcja do jawnych stałych z całek po znanych drogach. Nie dowodzi, że dokładne zerowanie wielomianów w (229.1) jest rozstrzygalne. Nie dowodzi też równoważności tego problemu z pytaniem o sam pierwszy moment.
