# Alfa CLXXXVIII · znak przy jednoczesnym kontakcie końca i wnętrza

17 grudnia 2026 · A · [Wybór](ALFA_CLXXXVII.md) · [Test modelu](check_alfa_clxxxviii.py)

**Projekt twierdzenia.** Przy wszystkich wejściach analitycznych CLXXVII, XC–XCIII i (101.2) z CLXXIX można usunąć warunek wykluczający trwały styk. Przy (176.1) otrzymujemy na każdym ciągu $M_{\rm bl}\to B_k>0$ dla nieskończonego szeregu
$$
 E_r=M_{\rm bl}(r)+o(1).\tag{188.1}
$$
Razem z (177.1) daje to pełny profil przy (176.1) dla $k<k_c$, a dla $k_c\le k<1/2$ przy (35.2) lub dodatniej granicy dolnej profilu. Obejmuje to dowolne znaki w tej klasie. Nadal pozostaje kwestia gęstości poza (176.1).

## 1. Wielkość interakcji

Oznaczmy przez $Z$ górną masę końca razy przekątną modelu jak w (90.4), przez $\beta$ parametr (101.3). Z CLXXXVII §4 przy $p-p_e\le b_*+A+O(1)$ w badanym oknie mamy $|Z|\le 2$, $\beta\sim x/k$, $T\beta\to\infty$. Oznaczamy przez $J$ górny funkcjonał wewnętrzny w fizycznej współrzędnej po zaokrągleniu, z uwzględnieniem dokładnego mnożnika przejścia. Dolny funkcjonał jest sprzężony. Niech $\mathcal D_i$ będzie ilorazem Fredholma dla samych dwóch wewnętrznych dysków, a $\mathcal D$ dla całości. Przy ograniczonej normie $J$ mamy
$$
 \mathcal D=(|1+Z|^2-\beta^2|Z|^2)\mathcal D_i+
 O\left(\|J\|(\beta |1+Z|+\beta^2)\right)+o(\beta^2).\tag{188.2}
$$
Stała może zależeć od ustalonej górnej osłony normy. W szczególności $\mathcal D_i=1+O(\|J\|)$.

Najpierw zastępujemy dwie miary końca punktami z błędem $o(\beta^2)$. Używamy XCIII §3, CI §3 oraz teleskopowania na dyskach wewnętrznych z CXXVI. Dla jasności, przy $j$ punktach końca i $n$ wewnętrznych dzielimy wiersze i kolumny końca przez stałą potęgę $T$, tak by wpisy były ograniczone także w normie na dyskach wewnętrznych. Dla $j\ge3$ odejmujemy wiersze w każdej z dwóch grup jak w CI. Po przywróceniu skali i scałkowaniu otrzymujemy osłonę
$$
 \frac{(j+n)^{(j+n)/2}}{j!\,n!}\,C^{j+n} T^{Cj}
 (q^{-c_1})^{(j-2)_+}
$$
z pewnym $c_1>0$. Czynnik z silni jest najwyżej $(2e)^{j+n}/(j+n)^{(j+n)/2}$. Suma dla $j\ge3$ jest więc potęgowo mała. Przy $j\le2$ do zamiany na punkty i modelowe wpisy końca wystarcza analogicznie potęgowa dokładność (92.5), Gaussa i (101.2). Dodatkowe punkty spoza obu kart mają wariację mniejszą od każdej potęgi i kosztują po potędze $T$. Dyski wewnętrzne mają stały zapas holomorficzności, a argumenty końca pozostają od nich oddzielone. Przy przesunięciu wyjścia jądra korzystamy z własności pierwszej kolumny z CI.

W obu punktach końca normalizujemy wiersze i kolumny przez pierwiastki modelowych przekątnych, przenosząc przekątne do mas. Blok z identycznością ma na przekątnej $1+Z,1+\bar Z$, poza nią wpisy $O(\beta)$ i wyznacznik $|1+Z|^2-\beta^2|Z|^2$. Wpisy mieszane po normalizacji są $O(\sqrt\beta)$ na całych dyskach. Istotnie w (20.3) iloraz odległości do końców jest rzędu $\beta^2$ lub $\beta^{-2}$, więc licznik z $\sinh$ kosztuje $O(\beta^{-1/2})$. Odwrotność pierwiastka przekątnej daje $O(\beta)$ przez XC §5. Mnożniki skalarne są ograniczone z odwrotnościami.

Dla każdego stopnia wewnętrznego dołączamy oba wiersze końca z identycznością tylko w ich bloku. Rozwinięcie bez wpisów mieszanych daje iloczyn w (188.2). Użycie po jednym wpisie w obu kierunkach daje czynnik $O(\beta)$ razy jeden wpis bloku z identycznością. Po dwa wpisy w obu kierunkach dają $O(\beta^2)$. Liczba wyborów jest wielomianowa w $n$, a pozostałe minory mają normę co najwyżej $C^n n^{n/2}$. W każdym wyrazie mieszanym $n\ge1$. Po zastosowaniu funkcjonałów i podzieleniu przez $n!$ otrzymujemy (188.2). Ten rachunek nie dzieli przez wyznacznik bloku końca.

## 2. Drugie maksimum osiąga M

W maksimum z CLXXXVII §4 stosujemy (186.4), (125.2)–(125.5) i (126.2). Wybieramy $p',q'$ przez połówkę kroku. Po zmianie czasu o $Y/q$ na każdym ustalonym ograniczonym przedziale norma $J$ pozostaje ograniczona, a sam iloraz $\mathcal D_i$ przyjmuje oba znaki z ustalonym zapasem. Dokładniej dla dowolnych ustalonych początków przedziałów długości większej niż $2\pi/(2\sinh v_0)$ możemy wybrać czasy dające każdy z tych znaków. Graniczna prędkość fazy wewnętrznej to $-2\sinh v_0$. Zapas i graniczną osłonę normy można wybrać niezależne od początku takiego przedziału. Dla każdego ustalonego zakresu najpierw stosujemy (186.4) do testu pomnożonego przez (125.2), a potem oceniamy mnożnik w $w_0$, gdzie zmiana czasu ma moduł graniczny 1. Dyski testów po przeniesieniu mogą być nieco większe.

Ustalamy dużą stałą $K$. Jeśli $|Z|<1/2$ w środku, $|1+Z|\ge K\beta$ w całym ustalonym zakresie dla dużych rzędów. W przeciwnym razie w dwóch rozłącznych przedziałach czasu $Y$ powyższej długości, z przerwą $C K$ przy dostatecznie dużym $C$, przynajmniej jeden w całości spełnia $|1+Z|\ge K\beta$. Istotnie z (89.7), (92.5) i (93.3) na tej skali
$$
 \partial_Y\arg Z=-(2+o(1))\beta,\qquad
 \partial_Y\log|Z|=O(\beta/T)+O_{\log}(q^{-2/3}).
$$
Cały obrót dąży do zera przy ustalonym $K$. Warunek $|1+Z|<K\beta$ zawęża argument do odległości $O(K\beta)$ od jednego nieparzystego wielokrotnego $\pi$. Nie może zatem zajść na obu przedziałach. W razie zmiany $q$ o $1/2$ model $Z$ wyliczamy od nowa i nie nakładamy żadnego warunku na jego fazę początkową.

Na wybranym przedziale czynnik końca w (188.2) jest $\ge(1-4/K^2)|1+Z|^2$. Po podzieleniu przez tę ostatnią skalę błąd wynosi $O(1/K)+o(1)$. Ustalamy $K$ przed przejściem granicznym, tak by nie wyczerpać zapasu $\mathcal D_i$. Wybieramy oba znaki w tym samym przedziale przy tych samych całkowitych rozmiarach.

## 3. Drugie maksimum jest poniżej M

Zostajemy przy całkowitym $q$. Bierzemy $p$ najbliższe $p_e(\theta_*)+b_*$. Różnica do rzeczywistego rozmiaru wynosi najwyżej $1/2$. Aby zachować zapas w logarytmie modułu końca, używamy **ruchu czasu przy stałym rozmiarze**. W $\theta_*$ mamy $|\log|Z||=O(\beta)$, więc z (93.3) wartość 0 uzyskujemy w odległości $O(T/q)$, a fazy $0,\pi$ w dalszej odległości $O(1/(q\beta))$. W tych czasach $\log|Z|=O(1/T)=o(\beta)$. Zmiana $p_e$ jest $O(1)$, a kara $3q^\alpha y^2=o(1)$ w $P_2$, przy stałych niezależnych od $A$. Zatem $P_2-p\ge A-O(1)$ w obu czasach. Przez (186.5) norma $J$ wynosi najwyżej $C M\exp(-c_0 A)$. Stały czynnik $C$ uwzględnia przejście na nieco większy dysk fizyczny i błąd boków. Wybieramy $A$ dostatecznie duże przed całym rozumowaniem.

Przy fazie $\pi$ zachodzi $|1+Z|=o(\beta)$, więc (188.2) daje wartość ujemną z zapasem rzędu $\beta^2$. Przy fazie 0 wartość jest dodatnia z zapasem stałym. Użycie samego błędu $o(1)$ w pierwszym z tych dwóch punktów nie wystarczyłoby.

## 4. Powrót do minimum

Wszystkie wybrane rozmiary są $\le r$ przez $C\to B_k$ i wybór $q$, a liczba całkowań jest $\ge2q$. Przy obu czasach jednej próby mamy to samo rzeczywiste odniesienie z pierwszej wagi XC §1, ciągłe i odwracalne między nimi. Jeden podpisany wyznacznik jest ujemny. Stąd $m_f(r)>2q$, $\liminf E_r\ge B_k-3\eta$. Zmniejszamy $\eta$ i używamy (177.1). Wraz z przypadkami CLXXIX i wyborem dalszych podciągów daje to (188.1).

**Do audytu.** Istotne są przejście od wykresu z załamaniami do (186.4), kolejność wyboru promieni i rzędów w CLXXXVII §3 oraz jednostajna osłona mieszana (188.2). Wniosek opiera się na wcześniejszych projektach XX.2, XXIII, LII–LIII i XC–XCIII.
