# Alfa CXCIII · niecałkowita potęga dla liczności mniejszej niż liniowa

17 grudnia 2026 · A · [Wersja rzadka](ALFA_CLXXXIX.md) · [Bloki](ALFA_CLXXVI.md) · [Test](check_alfa_clxxxix.py)

**Twierdzenie analityczne.** Utrzymujemy XXXV. W [CIII](ALFA_CIII.md) §2 wystarczała liczność w paśmie $o(X/\log X)$. Usuwamy z tego warunku logarytm. Wystarczy
$$
 n(X)=\#\{j:a_j\le X\}=o(X).\tag{193.1}
$$
Wówczas dla każdego $k>0$ z $2k\notin\mathbb Z$ zachodzi (35.2). Dopuszczamy dowolne odstępy, znaki i wielomiany o wspólnie ograniczonych stopniach. Dowód wykorzystuje filtr CLXXXIX z nowym podziałem. Poniższe grupy służą wyłącznie badaniu przedłużenia analitycznego. Nie zmieniamy podziału w (176.3) ani (190.1).

Warunek (193.1) jest równoważny liczności $o(X)$ w $[X/3,3X]$ przez sumowanie dyadyczne. Przykład $a_j=j\sqrt{\log(j+1)}$ spełnia (193.1) i nie spełnia (103.2). Istotnie liczba wag do $X$ jest równoważna $X/\sqrt{\log X}$ przez podstawienie obu granic z dowolnym względnym zapasem. Wagi theta spełniały już poprzedni warunek.

## 1. Cięcia o małym koszcie

Powtarzamy każdą wagę $1+d_0$ razy. Dla $X=2^j$ i liczby powtórzonych węzłów $N_X$ w $[X/8,8X]$ wybieramy całkowite $L_X\to\infty$ z $(1+N_X)\log(2L_X)=o(X)$. Na przykład bierzemy część całkowitą $\exp(\sqrt{X/(1+N_X)})$ ograniczoną z góry przez $X$. W $[X,2X)$ dzielimy oś na $L_X$ równych komórek i w środkowej połowie każdej wybieramy jedno cięcie $b$ poza węzłami z
$$
 \sum_{X/8\le a_i\le 8X}^{\rm powt.}
 \log^+(X/|b-a_i|)=o(X)\tag{193.2}
$$
jednostajnie. Średnia każdego wyrazu jest $\le\log(4L_X)+1$ przez całkowanie logarytmu. Łączymy listy cięć bez dodawania sztywnych granic dyadycznych. Niepuste przedziały między kolejnymi cięciami dają grupy. Dla grupy o pierwszej wadze $A$ wszystkie jej wagi to $A(1+o(1))$, oba końce są w odległości $o(A)$ od $A$. Na obu cięciach (193.2) obowiązuje dla listy wszystkich grup o początkach w $[A/2,2A]$ po zmianie skali z $X$ na $A$, bo koszt tej zmiany to $O(n(3A))$. Początek skończony traktujemy osobno.

## 2. Dane w zmiennej przeskalowanej

Dla sumy grupy $G_A$ połóżmy $B_A(z)=e^z G_A(z/A)$, $m_A$ liczbę węzłów grupy z powtórzeniami, $D_A=(-\log J(B_A,0))_+$ z $J$ z (91.1). Używamy pochodnych, bez dzielenia przez silnie. Mamy $\log^+ J(B_A,0)=o(A)$, bo przy pochodnych do $m_A$ czynniki od wielomianów są co najwyżej wielomianowe w $A,m_A$, a przesunięcia wykładników mają moduł poniżej 1. Z (91.1) na dowolnym ustalonym zwartym zbiorze $Y$ mamy
$$
 |G_A(Y)|\le \exp(-A\Re Y-D_A+o(A)).
$$
Istotnie w przesunięciu $|w|\le CA$ koszt w logarytmie od sumy do $m_A-1$ wynosi $O(m_A\log(2+CA/m_A))=o(A)$, przez osłonę silni. Odchylenie wykładników daje $o(A)$, również przy ruchu odwrotnym. Zatem dla $s=-\liminf D_A/A$ mamy zbieżność normalną przy $\Re Y>s$ i tożsamość z pierwotną funkcją przy $\Re Y>0$.

## 3. Odcięcie sąsiadów z kosztem mniejszym niż wykładniczy

Niech $N=o(A)$ będzie całkowitą liczbą danych środkowej listy $[A/2,2A]$ z §1. W zmiennej $z=AY$ mamy wykładniki $h_i=a_i/A$ w stałym przedziale. Istnieje wielomian $P$ stopnia $<N$ równy 1 na węzłach grupy $A$ i 0 na pozostałych, z wszystkimi wymaganymi wyższymi pochodnymi równymi zero i sumą modułów współczynników $\le\exp(o(A))$.

Stosujemy metodę CLXXVI §3. Współczynnik Newtona dla dowolnego początkowego odcinka jest całką z odwrotności odpowiedniego iloczynu różnic, podzieloną przez $2\pi i$, na prostokącie z pionami na dwóch cięciach podzielonych przez $A$ i wysokościami $\pm 1$. Na pionach stosujemy (193.2), na pozostałych bokach odległości są co najmniej 1. Koszt przeliczenia iloczynów Newtona na współczynniki to $e^{O(N)}$. Operator $P(-\partial_z)$ odcina więc grupę także po dowolnej liczbie różniczkowań. Do odzyskania jej pierwszych $m_A$ pochodnych wystarcza $2N$ początkowych pochodnych sumy.

## 4. Filtr i cofnięcie

Gdy $s$ jest skończone, zakładamy przedłużenie jak w CLXXXIX §2 i bierzemy ten sam ciąg $A$, $Y_0=s+\delta+iy$, $m=\lfloor\delta A\rfloor$. Teraz mierzymy $(-\partial_z)^{m+j}$ przy $z=AY_0$, $0\le j<2N$. Osłona Cauchy'ego to
$$
 C(m+j)!/(2\delta A)^{m+j}=\exp(-\delta A(1+\log2)+o(A)).
$$
Dla grupy z początkiem $B$ spoza listy w regule Leibniza z CLXXXIX otrzymujemy przy $M=m+j$
$$
 (M+1)\exp(-(\delta-o(1))B)\max(B/A,M/(AL_0))^M .
$$
Dla skończonego początku wystarczy stały mnożnik. Dzięki dzieleniu przez $A^{m+j}$ wykładnik podzielony przez $A$ ma ten sam ścisły ubytek jak w CLXXXIX, bo $M/A\to\delta$ jednostajnie. Dla $B/A\ge2$ zachowujemy dodatkowy zanik $e^{-cB}$ na sumowanie, dla $B/A\le1/2$ liczba grup wynosi $O(A)$. Zatem po odcięciu z §3 pierwsze $m_A$ pochodnych przefiltrowanej grupy mają moduły $\le e^{-(\delta+c_1)A}$ przy pewnym $c_1>0$.

W bazie (91.1) macierz $-\partial_z$ ma teraz przekątną $\ge1$ i nadprzekątną $-1$. Każdy element odwrotności ma moduł $\le1$. W potędze $m$ odwrotności wpis w odległości $l$ od przekątnej ma moduł $\le\binom{m+l-1}l$ przez liczenie niemalejących dróg. Norma maksimum jest więc najwyżej $\binom{m+m_A}{m_A}=\exp(o(A))$. Zmiany bazy kosztują $e^{O(m_A)}$. Cofamy ruch od $AY_0$ do 0 dla $G_A(z/A)$ z kosztem $\exp(A\Re Y_0+o(A))$ przez §2. Przemnożenie przez $e^z$ w zerze kosztuje najwyżej $2^{m_A}$. Otrzymalibyśmy
$$
 J(B_A,0)\le \exp((s-c_1)A+o(A)),
$$
sprzecznie z wyborem grup. Każdy punkt skończonej prostej jest więc osobliwy. Obrót z CLXXXIX §4, w tym przypadek $s=-\infty$, kończy dowód.

## 5. Skutek dla A i kontrola na theta

Przy (193.1) na każdym zwartym przedziale $J\subset(0,1)$ mamy liczność $O(r^{\max J})$, zatem (176.1). Dla nieskończonej sumy z XXXV przy $0<k<1/2$ projekt (177.1) i [CLXXXVIII](ALFA_CLXXXVIII.md) dają teraz na całym ciągu
$$
 E_r=M_{\rm bl}(r)+o(1).\tag{193.3}
$$
W odróżnieniu od twierdzenia o potędze ten wniosek korzysta z wejść macierzowych. Dla pełnej theta $a_j=\pi j^2$, $P_j(Y)=2a_j^2Y^2-3a_jY$. W (176.3) dokładnie
$$
 \Lambda_B(x-\xi_B)=\sum_{j\in B}(3/T-2/T)=\#B/T
$$
przy liczeniu różnych wag. Zatem $D_B\le\log T$ i istnieją bloki ze środkami zbiegającymi do $\sigma_k$ przez $2\log(j+1)-2\log j\to0$. Dostajemy ponownie współczynnik $\mathcal C(k)$ z LIV. Nie jest to nowa wartość dla theta. Nowy argument o (35.2) działa również dla innych dodatnich sum o tej liczności, bez znanych wzorów na pochodne w zerze. Nie obejmuje symetrii przy $k=1/2,1$ ani wszystkich ciągów dopuszczonych w (176.1).
