# Alfa CVII · graniczna gęstość bez okresowości znaków

17 grudnia 2026 · [Punkty 2 i 5](STATUS.md#kolejnosc) · [Dane skalarne](ALFA_XCVII.md) · [Przejście do znaku](ALFA_CVIII.md)

**Problem.** W (97.1) okresowość służyła do wybrania jednej częstości z niezerowym współczynnikiem. Tu dopuszczamy np. dowolne znaki $d_n\in\{-1,1\}$, także o dowolnie długich nieregularnych fragmentach. Wystarczy uzyskać dolną granicę sumy rzędu stałego po wyłączeniu wspólnego czynnika $q^{-1/2}$, dużo słabszą od (98.2). Żeby wystarczyła do kontroli wyznacznika, potrzebny jest odrębny rachunek z CVIII.

**Założenia.** Niech $0<k<1/2$, $\Gamma>0$, $s=1/\Gamma<\sigma_k$ oraz $c=R_k(s)>0$. Używamy
$$
 f(t)=e^{-Y}+\sum_{n\ge2}d_ne^{-n}\exp(-n^{1/\Gamma}Y),
 \qquad Y=e^{t^k},\quad d_n\in[-1,1].
\tag{107.1}
$$
Istnieje stały skończony zbiór $\mathcal D\subset[-1,1]$ i ciąg $b_n\in\mathcal D$ z $d_n-b_n\to0$. W każdym bloku $B$ kolejnych wyrazów od pewnego miejsca jest $b_n\ne0$, dla pewnego stałego $B$. W szczególności nie wymagamy tempa zbieżności do tego zbioru. Funkcja jest dodatnia przez $\sum_{n\ge2}e^{-n}<1$. W dowodzie pozostawiamy $d_n$ jako mnożnik. Koszt w działaniu wynosi $n$ również przy $d_n=0$.

## 1. Pasmo faz przy ustalonym środku

Ustalamy $0<6\eta<c-B_k$ i $Q=r+(c-3\eta)r/(k\log r)$, $T_0=\log Q$. Na razie $q$ jest rzeczywiste. Dopuszczamy
$$
 |\log(q/Q)|\le \delta/T_0,\qquad 0<\delta<\eta/(4k).
$$
Przez $T=\log q$ i $I$ oznaczamy parametry XCVII §1. Bierzemy stały domknięty podprzedział $I_1$ dodatniej długości we wnętrzu $I$, z $C_b>c-\eta$ i (95.2) z zapasem. W (97.3) mamy rozwiązania $C(q,\theta)$, $a(q,\theta)$ i rzeczywisty środek $N_*(q,\theta)=qa/T^2$. Niech $\omega(q,\theta)=\psi'(N_*)$ z (97.5), w jednej wspólnej gałęzi fazy.

Poza zbieżnością z pochodnymi po $\theta$ zachodzi
$$
 \partial_T\log N_*=1+o(1),\quad
 \partial_\theta\log N_*=O(1),\quad
 \partial_T\omega=O(1),\quad
 T^{-1}\partial_\theta\omega=R'(\theta)+o(1).
\tag{107.2}
$$
Rzeczywiście $L+\log L=T-\log(k a_1(1-\theta))$, więc $L/T$ jest analityczną funkcją $1/T,(\log T)/T,\theta$ w otoczeniu parametrów granicznych przez równanie uwikłane. To samo dotyczy $x_*,C,a,\omega/T$ przez (97.3) i (97.5). Pochodne po $T$ każdej z tych czterech funkcji są $O((\log T)/T^2)$, również po ustalonej liczbie pochodnych po czasie. Tutaj $R$ oznacza funkcję z (97.5). Z (95.2) mamy $|R'|\ge c_0>0$.

Dla dowolnego całkowitego $N$ w obrazie $N_*(q,\theta)$ przy $\theta\in I_1$ i $|\log(q/Q)|\le\delta/(2T_0)$ możemy więc utrzymać **dokładnie** $N_*=N$. Zaczynając od dowolnej takiej pary, zmieniamy $\theta$ w obie strony o $c_1/T_0$ i jednocześnie $T$ według równania środka. Pochodna $dT/d\theta$ jest ograniczona, więc przy małym stałym $c_1$ pozostajemy w pełnym paśmie. Pochodna $d\omega/d\theta=T(R'(\theta)+o(1))$ wzdłuż tej drogi ma moduł $\gtrsim T$. Uzyskujemy wokół każdej początkowej fazy przedział $[\omega_0-\lambda,\omega_0+\lambda]$ dla pewnej wspólnej stałej $\lambda>0$, którą zmniejszamy poniżej $\pi/4$. Na tym przedziale $T,\theta$ jako funkcje $\omega$ mają pierwsze dwie pochodne $O(1/T)$ przez (107.2) i równania analityczne. Zbiór dopuszczalnych środków początkowych to wszystkie liczby całkowite w jednym przedziale, bo obraz prostokąta jest spójny. Jego długość jest co najmniej $c_2 Q/T_0^3$ przez zmianę samego $q$.

## 2. Suma bez przybliżania fazy kwadratowej

Oznaczmy przez $A(n)$ mnożnik z XCVIII §1, przez $H,\psi$ funkcje z XCVII §1. Na każdym z otrzymanych przedziałów przy stałym $N$ definiujemy, z $J_N=\lfloor T_0^2\sqrt N\rfloor$,
$$
 \begin{aligned}
 a_j(\omega)&=\frac{A(N+j)}{A(N)}
 \exp\big(H(N+j)+i[\psi(N+j)-\psi(N)-\omega j]\big),\\
 S_N(\omega)&=\sum_{|j|\le J_N} d_{N+j}e^{i\omega j}a_j(\omega).
 \end{aligned}
\tag{107.3}
$$
Wszystkie parametry w $a_j$ odpowiadają tej samej parze $q,\theta$ przy $N_*=N$. Mamy $a_0=1$, a dla $l=0,1,2$
$$
 |\partial_\omega^l a_j|\le C(1+j^2/N)^2 e^{-c_3j^2/N},\qquad
 a_j(\omega)\to1\quad\text{dla każdego ustalonego }j .
\tag{107.4}
$$
Aby to sprawdzić, zapisujemy resztę fazy w (107.3) jako $j^2\int_0^1(1-t)(H''+i\psi'')(N+tj)\,dt$. Wyrazy stały i liniowy znikają identycznie także przy różniczkowaniu po $\omega$. Na oknie $H''\le-c_4/N$, $H''=O(1/N)$ oraz $\psi''=O(T/N)$ z (97.4) i dowodu (98.1). Ich pochodne rzędu 1 i 2 po $\omega$ są $O(1/N)$, bo na drodze $N$ jest stałe, $q=NT^2/a$ i każda pierwsza lub druga pochodna parametrów $T,\theta$ kosztuje $O(1/T)$. Współczynnik $A$ po wyłączeniu $q^{-1/2}$ oraz jego odwrotność mają ograniczone pochodne na zwartej karcie z (61.4). Daje to (107.4).

**Teza o sumie.** Istnieje $\epsilon>0$ takie, że dla każdego dostatecznie dużego $r$ na przynajmniej jednym z powyższych przedziałów
$$
 \max_{|\omega-\omega_0|\le\lambda}|S_N(\omega)|\ge\epsilon.
\tag{107.5}
$$
Maksymalizujemy także po dopuszczalnych parach początkowych w sensie istnienia jednego przedziału. Nie podajemy efektywnej wartości $\epsilon$.

## 3. Gdyby wszystkie sumy były małe

Przypuśćmy przeciwnie, że na ciągu $r\to\infty$ supremum po wszystkich przedziałach dąży do zera. Wybierzmy dowolne dopuszczalne środki $N$ i pary początkowe na tym ciągu. Po przejściu do podciągu $\omega_0$ modulo $2\pi$ ma granicę $\omega_\infty$, a dla każdego $j\in\mathbb Z$ wyrazy $b_{N+j}$ stabilizują się do $b_j^*$ z $\mathcal D$. To samo w sensie zbieżności dotyczy $d_{N+j}$. Ciąg obustronny $b^*$ ma w każdym bloku długości $B$ wyraz niezerowy.

Dla dowolnej gładkiej funkcji $\chi$ o nośniku zwartym wewnątrz łuku promienia $\lambda$ wokół $\omega_\infty$ całkujemy (107.3) przeciw $\chi$, przesuwając przedział o wielokrotność $2\pi$. Dwa całkowania przez części dają przez (107.4) osłonę $C_\chi/(1+j^2)$ dla wkładu $j$, jednostajnie w $N$. Dla każdego ustalonego $j$ mnożnik $a_j$ dąży do 1. Wynika stąd
$$
 \sum_{j\in\mathbb Z} b_j^*\int e^{ij\omega}\chi(\omega)\,d\omega=0.
\tag{107.6}
$$
Zatem szereg Fouriera w sensie dystrybucji znika na całym otwartym łuku. Nie zakładamy zbieżności punktowej tego szeregu.

## 4. Dlaczego skończony zbiór wartości wymusza okres

Ustalmy dowolny otwarty łuk $U$. Rodzina wszystkich ciągów obustronnych z $\mathcal D$ spełniających (107.6) na $U$ jest zwarta dla zbieżności współrzędnych i niezmiennicza względem przesunięć w obu kierunkach. Zwartość wynika z wyboru przekątniowego i sumowalności współczynników testu, niezmienniczość z mnożenia testu przez $e^{\pm i\omega}$.

W tej rodzinie cała przeszłość $j<0$ jednoznacznie ustala $b_0$. Istotnie różnica dwóch ciągów o wspólnej przeszłości ma dystrybucję $D=\sum_{j\ge0}c_j e^{ij\omega}$ znikającą na $U$. Dla $|z|\ne1$ rozważmy
$$
 \frac1{2\pi}\left\langle D,\frac{1}{1-ze^{-i\omega}}\right\rangle .
$$
Parowanie jest liniowe bez sprzężenia. Wewnątrz dysku otrzymujemy $\sum_{j\ge0}c_j z^j$, na zewnątrz 0, przez rozwinięcia geometryczne. Wokół dowolnego wewnętrznego punktu łuku obie funkcje łączą się analitycznie. Wystarczy pomnożyć jądro przez gładką funkcję równą 0 wokół punktu i 1 poza $U$, co nie zmienia parowania i usuwa osobliwość. Holomorficzność wynika przez różniczkowanie gładkiego testu lub przez jednostajną sumowalność po dwóch całkowaniach przez części. Zatem wszystkie $c_j=0$.

Ze zwartości i skończoności $\mathcal D$ istnieje skończone $m$ takie, że ostatnie $m$ symboli ustala następny. Inaczej pary zgodne na coraz dłuższych blokach przeszłości, różne w 0, miałyby granicę przeczącą jednoznaczności. Moglibyśmy ustalić dwie różne wartości w 0 na podciągu. Wobec niezmienniczości przesunięć kolejne bloki długości $m$ przechodzą jeden w drugi deterministycznie. W skończonym zbiorze stanów każda obustronna orbita leży na cyklu, gdyż każdy jej stan ma dowolnie długą przeszłość. Okres jest co najwyżej $\#(\mathcal D)^m$.

Wybieramy skończenie wiele łuków $U$ tak, by każdy łuk promienia $\lambda$ zawierał jeden z nich. Dla wszystkich możliwych granic $b^*$ istnieje wobec tego jeden wspólny okres $L$, np. silnia największego z ograniczeń. Na założonym ciągu od pewnego miejsca dla **każdego** dopuszczalnego całkowitego środka $N$ mamy $b_{N+L}=b_N$. W przeciwnym razie wybieramy naruszające środki i przechodzimy do granicy jak w §3, zachowując nierówność w skończonym zbiorze. Na całym spójnym przedziale środków mamy więc jeden wzorzec okresowy, a na podciągu jeden ustalony wzorzec względem reszt modulo $L$. Jest niezerowy przez warunek bloków.

## 5. Sprzeczność przez wybór środka

Wybierzmy $j_0$ z niezerowym współczynnikiem $\sum_{a=0}^{L-1}b_a e^{2\pi i j_0 a/L}$ tego wzorca. Przy $q=Q$ i $\theta$ w środkowej połowie $I_1$ funkcja $\omega$ przebiega przedział długości $\gtrsim T_0$ przez (107.2). Wybieramy $\omega=2\pi(l+j_0/L)$ jak w (97.6). Zaokrąglamy $N_*$ do najbliższego całkowitego $N$, korygując $T$ o $O(1/N)$ przy stałym czasie przez (107.2). Kąt zmienia się o $O(1/N)$, a nowy środek jest we wnętrzu przedziału z §1 w odległości $\gtrsim Q/T_0^3$ od obu końców przez zapas w $q$. Każda obustronna granica w tym środku jest przesunięciem ustalonego wzorca. Jej dystrybucja nie znika wokół $2\pi j_0/L$. Wynika to bezpośrednio z rozwinięcia gładkiego testu w szereg Fouriera, bo współczynniki okresowe dają sumę mas punktowych w kątach $2\pi j/L$ o wagach proporcjonalnych do odpowiednich sum skończonych. Przesunięcie tylko obraca niezerowy współczynnik. Sprzeczność z (107.6) dowodzi (107.5).

**Granica argumentu.** Dla dowolnego ograniczonego ciągu rzeczywistego zwartość nie daje skończonej pamięci. Dowód wymaga także gładkiej zależności położenia $N_*$ od $q,\theta$. Nie wnioskujemy stąd o wszystkich układach z $\tau/\Gamma=1$.
