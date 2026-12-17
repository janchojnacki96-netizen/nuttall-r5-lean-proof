# Ogólna teoria deficytu · stan badań

**17 grudnia 2026 · po [Alfie CCL](ALFA_CCL.md) · [Plan B](PLAN_ABC_PO_CXCVIII.md) · [Archiwum A](ARCHIWUM_A.md) · [Punkty 1–8](#kolejnosc) · [Porównanie i audyt](AUDYT_1_8.md) · [Pełny plan G00–G11](README.md) · [PR #241](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/241)**

**B1–B8 opracowano warunkowo.** [CCXLVII](ALFA_CCXLVII.md) sprawdza pełną fazę i wielomiany. [CCXLVIII](ALFA_CCXLVIII.md) uwzględnia koszt bliski całemu działaniu. [CCXLIX](ALFA_CCXLIX.md) daje projekt (249.1) przy $M_d,c\to0$ i (91.5), [CCL](ALFA_CCL.md) podaje zakres większej liczności przy (190.1) i przedział asymptotyczny. [Test](check_alfa_ccl.py) obejmuje rachunki skalarne.

C4 i C5 pozostają otwarte w [dyskusji do przyszłej pracy](DYSKUSJA_C.md). [CCXXXII §5](ALFA_CCXXXII.md) łączy metody dla małych i dużych rzędów w C7 przy określonych operacjach. Dla dowolnych danych wymiernych CLXXX nadal brakuje decyzji w przypadkach dokładnych zer.

**C4–C5 · dalsze poziomy i równoważność.** [CCXLII](ALFA_CCXLII.md) daje wspólny błąd (242.1). [CCXLIII](ALFA_CCXLIII.md) podaje [certyfikator wielu poziomów](certify_alfa_ccxliii.py) dla jednej wagi z potęgami całkowitymi i dowód (243.3). Dla $s=e^t/2$ i $f=e^{-s}(1+s^{10})$ otrzymano $m_f(3)=m_f(4)=3$, $m_f(5)=4$. [CCXLIV](ALFA_CCXLIV.md) i [CCXLV](ALFA_CCXLV.md) dają projekt równoważności decyzji o pierwszej całce przy $k=1$ z (244.1). [CCXLVI](ALFA_CCXLVI.md) daje (246.2)–(246.3). W najwyżej jednym dodatnim punkcie algebraicznym oba pierwsze momenty mogą być algebraiczne. (246.4) jest nieudowodnionym warunkiem wystarczającym dla jednej wagi.

**C4–C5 · dokładne styki w nowych rodzinach.** [CCXXXVIII](ALFA_CCXXXVIII.md) wyłącza wspólny czynnik współczynników momentów i daje certyfikat minimum 1 na całym przedziale $99/100\le A\le1$. [CCXXXIX](ALFA_CCXXXIX.md) konstruuje jedną wagę z dowolnym minimum $M\ge1$ i dokładnym zerem dowolnej parzystej krotności dla każdego $r\ge3$. [CCXL](ALFA_CCXL.md) ogranicza odsetek niewyjaśnionych punktów na lokalnych siatkach przez $B\|w\|_1/H$. Pojedynczy zadany punkt może być wyjątkiem. [CCXLI](ALFA_CCXLI.md) daje [certyfikator pierwszej całki](certify_alfa_ccxli.py) i warunek zakończenia. To projekty dowodów do audytu.

**C6 · obliczalny próg rzędu, projekt do audytu.** [CCXXXVII](ALFA_CCXXXVII.md) daje (237.1) i (237.4) dla skończonych danych w (50.1). Od obliczalnego $r_0$ przy zejściu ze znanego sukcesu wystarczają pochodne rzędów 0–5 na brzegu i najwyżej cztery końcowe porównania w minimach wewnętrznych po kontroli modelu. Dla $K=A_0=1$ dostajemy $L_0=30$, $D=60$. [Skrypt](check_alfa_c6.py) weryfikuje część rachunkową. Pełny liczbowy próg przykładowego jądra nie został wyliczony.

**Certyfikat C.** W [rodzinie (197.2)](ALFA_CXCVII.md) przy $r=2,3,4,5$ [71 par ułamków](ALFA_CCXXXII.md) wyznacza minimum dla wszystkich dodatnich wymiernych wag o mianowniku do miliona. [Weryfikator](check_alfa_c_228_232.js) potwierdził 138 ścisłych znaków. [CCXXX](ALFA_CCXXX.md) daje także rozwinięcie progów dla dowolnego ustalonego $r\ge2$ i $a\to0$.

**Pozostałe dowody.** [CCXXVIII](ALFA_CCXXVIII.md) ogranicza liczbę wyjątkowych argumentów momentów. [CCXXIX](ALFA_CCXXIX.md) sprowadza styki do zerowania wielomianów w całkach po prostokącie. Żaden z tych wyników nie rozstrzyga wszystkich równości dla zadanego argumentu. [CCXXXI](ALFA_CCXXXI.md) przelicza osłony na próg. Wyprowadzenie danych wejściowych podano w [CCXXXIII](ALFA_CCXXXIII.md)–[CCXXXVII](ALFA_CCXXXVII.md).

**[Tor A w archiwum](ARCHIWUM_A.md) · 8 z 8 w zakresie planu.** [CCXXV](ALFA_CCXXV.md) kontroluje deformację (216.2) i zmianę parametrów. [CCXXVI](ALFA_CCXXVI.md) daje (226.1) przy współczynnikach 1, a [CCXXVII](ALFA_CCXXVII.md) osiąga na tych samych wagach dowolny wyższy próg do $\mathcal C(k)$ włącznie, przy dowolnie małej sumie zmian współczynników. Wnioski o minimum pozostają warunkowe względem oszacowań skalarnych, macierzowych i konturowych. Do CCXXVII przeszło lokalnie 77 skryptów i generator C++.

<details>
<summary><strong>Wyniki wcześniejszych etapów CXX–CCXXIV</strong></summary>

> **CCXV–CCXXIV · stan historyczny.** Doszły A1, A3, A4, A8, B1 i B3 w zakresie kontroli wewnętrznej i zestawienia klas. Wnioski o minimum w A i B są warunkowe. Niezależna weryfikacja pozostaje otwarta.
>
> **A.** [CCXVII](ALFA_CCXVII.md) kontroluje macierz i [CCXVIII](ALFA_CCXVIII.md) trwały styk. Przy (207.1) [CCXXIV](ALFA_CCXXIV.md) realizuje każdy dopuszczalny przedział granic częściowych profilu dodatnim szeregiem z parami. Dla $j^\delta$ poniżej $\sigma_k$ [CCXV](ALFA_CCXV.md) i [CCXVI](ALFA_CCXVI.md) proponują inny wynik niż dla skupisk o tej samej liczności.
>
> **B.** [CCXXIII](ALFA_CCXXIII.md) sprawdza (192.1) i jedną kosztowną grupę. [CCXIX](ALFA_CCXIX.md) i [CCXX](ALFA_CCXX.md) proponują (220.1) bez regularnego czasu, także w przykładzie CCXI §4.
>
> **C.** [CCXXI](ALFA_CCXXI.md) redukuje równość $R(a)=q$ do dwóch pytań o minimum i zawiera osiem certyfikatów. [CCXXII](ALFA_CCXXII.md) podaje rekurencję (222.1) i listę potrzebnych porównań na drugim poziomie. Ogólny test równości pozostaje otwarty.

> **CCVI–CCXIV · wcześniejsze 7 z 24 zadań w ówczesnym planie A–C.** Doszły A5 i A7 w zakresie profilu. Zastosowanie do minimum w A i projekty B wymagają audytu macierzy i konturów. Wyniki C są od niego niezależne.
>
> **A.** [CCVI](ALFA_CCVI.md) usuwa dodatkowe założenie o niecałkowitej potędze przy zerowym profilu. [CCVII](ALFA_CCVII.md) daje jedną listę kosztów dla wszystkich rzędów przy (207.1). [CCVIII](ALFA_CCVIII.md) wyznacza obie granice profilu z pokrycia przedziałami. [CCXIV](ALFA_CCXIV.md) bada rozproszone wagi i silnie skupione grupy poza (176.1).
>
> **B.** [CCXI](ALFA_CCXI.md)–[CCXII](ALFA_CCXII.md) podają próg dla kosztownej grupy, remis ze skokiem i projekt (212.1) dla wielu grup. [CCXIII](ALFA_CCXIII.md) obejmuje także cenę rzędu $r/T$ w (213.2). Pozostają m.in. zdegenerowane kontakty z CCXI §4.
>
> **C.** [CCIX](ALFA_CCIX.md) zawęża przedział do szerokości $r-1$ dla wszystkich wymiernych $0<k\le1$ przy danych CLXXX. [CCX](ALFA_CCX.md) daje redukcje dla brzegu i wnętrza oraz cztery certyfikowane minima. Ogólny test dokładnej równości momentów pozostaje otwarty.

> **CCV · A2.** [Oszacowania (205.1)–(205.3)](ALFA_CCV.md) sprawdzają koszt interpolacji i odzyskanie momentu przy lokalnych założeniach A1. Dla A6 wykazano przeszkodę dla projekcji dowolnych danych, bez obalenia wzoru na profil. Na tym etapie zaznaczono 5 z 24 zadań.

> **CXCIX–CCIV · wykonano C1, C2, C3 i C8 z ówczesnego planu A–C.** [CXCIX](ALFA_CXCIX.md) rozdziela trzy rodzaje danych. [CC](ALFA_CC.md) weryfikuje tożsamości i daje najwyżej $\lceil n/2\rceil$ końcowych porównań przy $n$ zmianach znaku oraz ścisłości niższych rozmiarów.
>
> [CCI](ALFA_CCI.md) dowodzi, że dla skończonych sum z CLXXX przy dowolnym ustalonym $r$ i $0<k\le1$ wystarczająco wiele całkowań daje ścisłe znaki. Nie używa (34.2). [CCII](ALFA_CCII.md) daje na wymiernych danych obliczalny przedział dla minimum o szerokości $\le2r-2$, przy $k=1$ nawet $\le r-1$. To szerokość przedziału, nie ograniczenie samego minimum.
>
> [CCIII](ALFA_CCIII.md) weryfikuje 11 minimów i dokładne styki. [CCIV](ALFA_CCIV.md) rozstrzyga czystą wagę $e^{-a e^t}$ i izoluje problem równości dla pierwszej całki z wielomianem. Otwarte są C4–C7 w pełnej ogólności, w tym efektywny próg CLXII. A i B pozostają projektami do audytu.

> **CLXXXVI–CXCVIII · wcześniejszy stan A–C.** A i B pozostają projektami dowodów zależnymi od analizy macierzowej i konturowej. Wyniki C poniżej mają osobne dowody.
>
> **A. Profil po kasowaniu.** [CLXXXVI](ALFA_CLXXXVI.md)–[CLXXXVIII](ALFA_CLXXXVIII.md) obejmują trwały styk dodatniego brzegu z wnętrzem przy (176.1). [CLXXXIX](ALFA_CLXXXIX.md) daje drugi dowód dla (91.5), a [CXCIII](ALFA_CXCIII.md) rozszerza (103.2) do liczności $n(X)=o(X)$ bez założeń o odstępach. W tej klasie projekt daje $E_r=M_{\rm bl}(r)+o(1)$ dla nieskończonych szeregów z XXXV i $0<k<1/2$. Kontrola dla theta odtwarza współczynnik z LIV.
>
> **B. Druga poprawka.** [CXC](ALFA_CXC.md)–[CXCII](ALFA_CXCII.md) dają (192.1) przy (91.5), (190.1) i $k_c\le k<1/2$. W (185.1) wolno dojść do $\gamma=1$ włącznie. Dla obu znaków liczy się koszt grupy po kasowaniu. Przykład CXCII §3 pokazuje błąd pomijania tego kosztu. To wynik asymptotyczny.
>
> **C. Minimum całkowite.** [CXCIV](ALFA_CXCIV.md)–[CXCV](ALFA_CXCV.md) rozstrzygają zera dla wymiernych danych w dwóch klasach, na poziomach zachowujących wskazaną postać. [CXCVI](ALFA_CXCVI.md) daje (196.2) i test brzegu przy jednej zmianie znaku. [CXCVII](ALFA_CXCVII.md) dowodzi, że dla każdego $r\ge2$ i $M\ge0$ istnieje funkcja z jedną wagą i wielomianem liniowym, z minimami 0 dla niższych rzędów oraz $M$ dla rzędu $r$. [CXCVIII](ALFA_CXCVIII.md) zawiera 11 certyfikatów, w tym $m_f(2)=20$ dla konkretnego jądra. To wyklucza wspólne ograniczenie górne zależne tylko od rzędu i parametrów wymienionych w CXCVII.

> **CLXIX–CLXXXV · wcześniejsze wyniki.** Wyniki asymptotyczne w A i B są projektami dowodów zależnymi od analizy macierzy i konturów. Certyfikat (183.1) w C jest od nich niezależny.
>
> **A. Kasowanie w blokach.** [CLXXVI](ALFA_CLXXVI.md) mierzy momenty całego bloku, z uwzględnieniem znaków. [CLXXVII](ALFA_CLXXVII.md) daje (177.1) przy (176.1). W [CLXXVIII](ALFA_CLXXVIII.md) jedna lista wag i modułów pozwala uzyskać wszystkie granice z przedziału $[0,\mathcal C(k)]$ na wspólnym podciągu. Na dodatnim brzegu [CLXXIX](ALFA_CLXXIX.md) pozostawia przypadek trwałego styku z całym łukiem.
>
> **B. Konkurencja wag.** [CLXIX](ALFA_CLXIX.md)–[CLXXI](ALFA_CLXXI.md) usuwają (168.1) i uwzględniają remis. [CLXXII](ALFA_CLXXII.md)–[CLXXV](ALFA_CLXXV.md) obejmują również $\lambda_r\to\infty$. W (175.1) mamy jeden wzór dla wszystkich rzędów w sensie asymptotycznym. [CLXXXIV](ALFA_CLXXXIV.md)–[CLXXXV](ALFA_CLXXXV.md) dopuszczają dodatnie współczynniki z (185.1) przy (91.5) i $k_c\le k<1/2$. Wzór nie gwarantuje dokładnego zaokrąglenia.
>
> **C. Dokładne minimum.** [CLXXX](ALFA_CLXXX.md) odcina ogon dla ustalonych $r,m$ w sumach skończonych z $0<k\le1$. [CLXXXI](ALFA_CLXXXI.md) sprowadza znak do skończonej listy dokładnych porównań. [CLXXXII](ALFA_CLXXXII.md) wyklucza uniwersalny algorytm na samych przybliżeniach dowolnych obliczalnych współczynników. [CLXXXIII](ALFA_CLXXXIII.md) certyfikuje próg $1.65956<c_*<1.65958$ i minima 1 oraz 0 dla dwóch wag przy $k=1/3,r=2$.

> **CLVI–CLXVIII · A–C.** Projekty dowodów zależne od analizy macierzy i konturów. Ustalono granice trzech uproszczeń.
>
> **A. Kasowanie.** [CLIX](ALFA_CLIX.md) daje dwie dodatnie funkcje z tymi samymi wagami i modułami współczynników oraz różnymi granicami na podciągu. W (155.1) dowolne $O(r/T)$ zamiast $o(r/T)$ nie wystarcza.
>
> **B. Tani ogon.** [CLVI](ALFA_CLVI.md)–[CLVIII](ALFA_CLVIII.md) obejmują każde stałe $b>0$ z przykładu CLII. [CLXIII](ALFA_CLXIII.md)–[CLXVIII](ALFA_CLXVIII.md) dają (167.1) dla izolowanej wagi przy każdym ustalonym $0<\lambda<\infty$ i (168.2) dla wielu dodatnich wag, powyżej $1/2$ przy (168.1). W części warstwy błąd pełnego profilu ma rząd $1/W^2$, większy od $W/T$, gdzie $T=\log r$, $W=\log T$. Pierwotne (119.1) zachowuje swoje założenia.
>
> **C. Minimum.** [CLX](ALFA_CLX.md)–[CLXI](ALFA_CLXI.md) pokazują konieczność wyjścia poza znaki w zerze także dla dwóch wag przy ruchomym $k$. [CLXII](ALFA_CLXII.md) przy zejściu w (50.1) ogranicza test niższych rozmiarów do pochodnych rzędów 0–5, a dla ostatniego daje najwyżej cztery końcowe porównania w minimach wewnętrznych po sprawdzeniu modelu.

> **CXLVIII–CLV · postęp A–C.** Wyniki asymptotyczne są projektami dowodów. Pozostaje niezależna weryfikacja XX.2, XXIII i zależnych oszacowań konturowych.
>
> **A. Profil.** [CXLVIII](ALFA_CXLVIII.md) ogranicza liczbę maksimów do dwóch w prawie każdym małym czasie. [CXLIX](ALFA_CXLIX.md) i [CL](ALFA_CL.md) pozwalają uzyskać oba znaki przy remisie. [CLI](ALFA_CLI.md) usuwa założenie o jednym maksimum przy $c>B_k$. [CLV](ALFA_CLV.md) zastępuje liczność i izolację wspólną osłoną (155.1).
>
> **B. Tempo.** [CLII](ALFA_CLII.md) daje (119.1) przy (152.1), także dla części ogonów z $D_i=0$. Przy dominującym skoku działa test (142.1) z profilem zatrzymanych grup.
>
> **C. Minimum.** [CLIII](ALFA_CLIII.md) daje dokładne kryterium zejścia o poziom przy znanym $SR_r$ wyżej. W pasie (50.1) przy założeniach CXIV tylko rozmiar $r$ wymaga szukania punktów wewnętrznych. [CLIV](ALFA_CLIV.md) pokazuje, dlaczego w ogólnej klasie analitycznej sam brzeg może zawieść.

> **CXLI–CXLVII · postęp A–D.** To projekty dowodów do niezależnego audytu. Najkrótszy samodzielny wynik to (141.1).
>
> **A. Profil.** [CXLIV](ALFA_CXLIV.md)–[CXLV](ALFA_CXLV.md) dają $E_r=M(r)+o(1)$ przy (144.1), izolacji grup, dodatnim zapasie nad $B_k$ i możliwości wyboru jednego zwycięzcy w granicy. Obejmują bloki kolejnych wag bez luk ilorazowych.
>
> **B. Zanik.** [CXLIII](ALFA_CXLIII.md) obniża wymagany koszt odcięcia z $r^{1+\delta_0}$ do $(2/k+\nu)r/\log r$. Obejmuje nowy przykład przy $\Gamma=1$ na podciągu.
>
> **C. Minimum.** [CXLI](ALFA_CXLI.md) daje dokładną tożsamość dla sąsiednich poziomów. [CXLII](ALFA_CXLII.md) redukuje dwie możliwości z (38.7) do znaku jednego wyznacznika w zerze, także przy remisie. [CXLVII](ALFA_CXLVII.md) przenosi to na podciągi z (143.1) i (147.1). Rząd początkowy nie jest efektywny.
>
> **D. Kontrola wewnętrzna.** [CXLVI](ALFA_CXLVI.md) wyodrębnia osłonę błędu na bokach z zachowaniem kosztu grupy. [Test CXLI](check_alfa_cxli.py) obejmuje 160 dokładnych tożsamości i remis, [test CXLIII](check_alfa_cxliii.py) sprawdza rachunki skalarne i momenty. Niezależna kontrola konturów i macierzy pozostaje otwarta.

> **CXX–CXL · kiedy istnieje granica przy gęstych wagach.** Dla $0<k<1/2$ śledzimy poprawkę $E_r=k\log r\,(m_f(r)-2r)/(2r)$. Poniższe wyniki to projekty dowodów zależne m.in. od XX.2, XXIII, LIII i LXXIX.
>
> **1. Wyjątki z CXVI.** Na siatce (109.1)–(109.2) przy $0<s<\sigma_k$ i $R_k(s)>0$ projekt [CXXI](ALFA_CXXI.md)–[CXXVI](ALFA_CXXVI.md) daje $E_r\to R_k(s)$ już przy (121.1). Obejmuje (116.1) bez (116.3) i mnożniki niezerowe tylko na kwadratach z dowolnymi znakami i modułem 1. Dla każdej ustalonej tolerancji od pewnego rzędu nie ma wyjątków. Nie znamy tego rzędu. Przykład [CXVII](ALFA_CXVII.md) nadal wyklucza wcześniejsze pomocnicze oszacowanie.
>
> **2. Nieregularne wagi.** [CXXVII](ALFA_CXXVII.md)–[CXXIX](ALFA_CXXIX.md) wiążą odstęp z kosztem. [CXXX](ALFA_CXXX.md)–[CXXXIII](ALFA_CXXXIII.md) używają interpolacji całych grup i obejmują także równość $\tau=\Gamma$ w drugim wierszu (96.2) przy tamtejszych założeniach.
>
> **3. Kryterium istnienia.** W klasie (78.2) oznaczamy przez $\Gamma$ dolny wykładnik kosztu, $s_*=\min(\sigma_k,1/\Gamma)$, $C_*=\max(0,R_k(s_*))$. [CXXXIV](ALFA_CXXXIV.md)–[CXXXVII](ALFA_CXXXVII.md) dają $\limsup E_r=C_*$. Dla $C_*>B_k$ przyjmujemy ograniczenie liczby wag (134.1) i izolację grup (134.2). Wtedy granica istnieje dokładnie przy (134.4). Dla $C_*=B_k$ projekt daje zbieżność bez tych dwóch warunków.
>
> **4. Co zmienia grupowanie.** [CXXXVIII](ALFA_CXXXVIII.md) porównuje trzy szeregi przy $k=1/4$. Pojedyncze wagi dają około $0{,}263706$, bliskie pary o przeciwnych znakach około $0{,}239693$, a przy rzadkich małych kosztach granica nie istnieje. To wartości poprawki $E_r$.
>
> **5. Dokładne oscylacje.** [CXXXIX](ALFA_CXXXIX.md) daje $E_r=M(r)+o(1)$ dla gęstej części o dodatnim progu ograniczonym kosztem i dodatkowych grup z lukami ilorazowymi w $u$. W trzecim przykładzie [CXL](ALFA_CXL.md) wyznacza cały przedział granic częściowych od $R_{1/4}(1/6)$ do $R_{1/4}(1/3)$, przejście przy $r\asymp n_j\log n_j$ i częstości z wagą $1/(r\log r)$.

</details>

<details>
<summary><strong>Wyniki wcześniejszych etapów do CXIX</strong></summary>

> **CX–CXIX · trzy problemy i tempo na podciągach zerowych.** To projekty dowodów do niezależnego audytu.
>
> **1. Wiele ruchomych węzłów przy $k=1$.** [CX](ALFA_CX.md)–[CXII](ALFA_CXII.md) dają $m_f(r)=M_r+O(1)$ dla zwartej rodziny ściśle dodatnich wielomianów monicznych ustalonego stopnia. Próg (110.1) używa reszty z dzielenia przez wielomian operatora. Dopuszcza dowolne zderzenia i pary sprzężone. Przy biegunie gamma jedna kopia może zniknąć, a dwie niemal zbieżne dać koszt $\sim r/2$.
>
> **2. Pas błędu (50.4).** Przy (50.1) [CXIII](ALFA_CXIII.md)–[CXIV](ALFA_CXIV.md) sprowadzają decyzję do ograniczonej liczby porównań dokładnych wyznaczników dla dużych rzędów. W pierwszym odcinku trzeba sprawdzić najwyżej cztery wewnętrzne punkty krytyczne na rozmiar. Brakuje efektywnego początku i gwarancji numerycznej decyzji przy remisie.
>
> **3. Gęste wagi.** Dla (109.1)–(109.2) z $0<s<\sigma_k$ i $c=R_k(s)>0$ przy dodatniej średniej kwadratów w sensie (116.1) [CXV](ALFA_CXV.md)–[CXVI](ALFA_CXVI.md) dają $\limsup E_r=c$. Dla każdej stałej tolerancji w $[R,2R]$ pozostaje najwyżej $O(R/\log R)$ wyjątków. (116.3) daje pełną granicę. [CXVII](ALFA_CXVII.md) pokazuje, dlaczego samo ograniczenie modułów z obu stron nie wystarcza do (107.5) na wybranym przedziale faz.
>
> **4. Zanik na podciągu.** Przy $k_c\le k<1/2$ w obu klasach XCIX [CXVIII](ALFA_CXVIII.md)–[CXIX](ALFA_CXIX.md) dają $E_r=\max(M(r),J(r))+O(\log\log r/\log r)$ przy (118.1). Dla $\Gamma>1$ warunek zachodzi od pewnego miejsca także przy oscylującym profilu. Dla $\Gamma\le1$ może działać na wybranych podciągach.
>
> **CI–CIX · stan po audycie wewnętrznym.** Dla $0<k<1/2$ badamy $E_r=k(m_f(r)-2r)\log r/(2r)$. [CI](ALFA_CI.md) sprawdza założenia XX.2 i XXIII oraz błąd w (93.4). [CIV](ALFA_CIV.md) sprawdza (90.3) i kasowanie pionów w C. Wnioski o minimum są projektami do niezależnego audytu.
>
> **Podciągi zerowe.** [CII](ALFA_CII.md) wyznacza prostą osobliwości po zgrupowaniu wag. [CIII](ALFA_CIII.md) wyprowadza (35.2) przy $2k\notin\mathbb Z$. W obu klasach XCIX projekt (103.4) daje $E_r=M(r)+o(1)$ również przy $\liminf M=0<\limsup M$. Dowód o potęgach w zerze działa nawet przy (103.2), ale sam nie daje wtedy wzoru na profil.
>
> **Gdy znika pierwsza poprawka.** W klasach XCIX przy $k_c=1-2/\pi\le k<1/2$ i $C_*=0$ projekt [CV](ALFA_CV.md) daje
> $$
>  E_r=\max\{M(r),J(r)\}+O(\log\log r/\log r),\qquad
>  J(r)=\frac{k\log r}{2r}\big(X_f(r)-2r\big).
> $$
> Próg $X_f$ pochodzi ze skoku w zerze. [CVI](ALFA_CVI.md) wyznacza przejście dla rodziny (106.1). Przy $W=\log\log r$ i zgodności stałych w (106.4) wagi wygrywają o $4\log W/W^3$ w pierwszym przybliżeniu.
>
> **Gęste środki.** Przy $\tau/\Gamma=1$ w (107.1) [CVII](ALFA_CVII.md) i [CVIII](ALFA_CVIII.md) znoszą warunek okresowości z XCVII. Dopuszczają dowolne znaki $\pm1$ przy wagach $n^{1/\Gamma}$ i koszcie $n$, gdy $1/\Gamma<\sigma_k$ i $R_k(1/\Gamma)>0$. Dowód używa skończonego zbioru wartości granicznych i warunku bloków z CVII. [CIX](ALFA_CIX.md) dopuszcza też zmienną siatkę i koszt $n\ell(\log n)$ bez granicy ilorazu kosztu przez $n$, przy warunkach (109.1) oraz jednym z dwóch warunków na mnożniki.
>
> **Wcześniejszy stan po Alfie C.** [XCIX](ALFA_XCIX.md) zawiera kryterium istnienia granicy w dwóch klasach, a [C](ALFA_C.md) opisuje kolejną skalę dla $k>k_c$.
>
> **Dodatni brzeg.** Gdy $M(r)\to B_k>0$, [XCIII](ALFA_XCIII.md) daje $E_r\to B_k$ dla wąskich grup z (80.1) i zanikiem szerokości jak w XCIII §1. [XCIX](ALFA_XCIX.md) obejmuje też dowolne odstępy w szeregu, gdy do $u=U$ mamy $\exp(o(U))$ wag. W tej klasie grupy ustala się raz regułą (99.1). W obu klasach przy $C_*>B_k$ granica istnieje dokładnie przy (99.7), przy $C_*=B_k$ zawsze.
>
> **Gęste środki.** Przy regularnych kosztach i prostych grupach [XCVI](ALFA_XCVI.md) rozszerza warunek $\tau/\Gamma<1/2$ do $\tau/\Gamma<1$ dla obciętego maksimum z dodatnią granicą. [XCVII](ALFA_XCVII.md)–[XCVIII](ALFA_XCVIII.md) obejmują równość 1 dla (97.1) z dowolnymi dopuszczalnymi współczynnikami okresowymi.
>
> **Gdy znika pierwsza poprawka.** Dla $1-2/\pi<k<1/2$ i $\Gamma\ge1/\sigma_z$ w klasach XCIX projekt [C](ALFA_C.md) daje $E_r=\max(M(r),1/\log\log r)+o(1/\log\log r)$. Przy równości (100.2) pokazuje różne stałe na drugiej skali dla tej samej wartości $\Gamma$.
>
> **Do potwierdzenia.** Kontrole skończone obejmują dokładną algebrę, przedziały wymierne i testy numeryczne. Pełne przejście od analizy konturu do znaku dla wszystkich dużych rzędów nie ma jeszcze niezależnej weryfikacji ani formalizacji Lean.
>
> **LXXVII–LXXXVIII · wcześniejsze wyniki dla $0<k<1/2$.** Oznaczamy $E_r=k(m_f(r)-2r)\log r/(2r)$. Poniżej są projekty dowodów zależne od analizy konturu w LXXIX–LXXXI. [Audyt](AUDYT_1_8.md) oddziela te przesłanki od wyników rachunkowych.
>
> **1. Jak silne jest kasowanie w grupie?** [LXXVIII](ALFA_LXXVIII.md) mierzy je liczbą $D_n$ z początkowych współczynników Taylora. Liczba wyrazów może rosnąć. Przy różnych znakach zakładamy $\limsup(\log N_n)/u_n<1/2$, przy zgodnych współczynnikach wystarcza ograniczenie liczności z XXXV. Nie ma minimalnego odstępu wewnątrz grupy. Pozostają założenia o jej szerokości i odległości od innych grup.
>
> **2. Jaka jest stała po przekroczeniu progu?** Dla par z przeciwnymi znakami w (76.1) [LXXXIII](ALFA_LXXXIII.md) daje $\lim E_r=\max(0,R_k(\min(\sigma_k,1/\gamma)))$ dla każdego $\gamma>0$. Gdy $k>1-2/\pi$ i ta granica znika, (83.2) przewiduje nadwyżkę $(2/k)r/(\log r\,\log\log r)$ także na drugim progu. Dla dodatniej granicy [LXXXVI](ALFA_LXXXVI.md)–[LXXXVIII](ALFA_LXXXVIII.md) proponują dalsze rozwinięcie z oscylacją w części zakresu.
>
> **3. Kiedy istnieje granica?** [LXXXII](ALFA_LXXXII.md) daje kryterium (82.3) w klasie oddzielonych wąskich grup, gdy $C_*>B_k$. Potrzebny i wystarczający jest odpowiednio gęsty podciąg środków o kontrolowanym koszcie kasowania. [LXXXV](ALFA_LXXXV.md) dopuszcza gęstsze środki dla prostszych grup.
>
> **Punkt 1 · jedna waga, całkowite $k\ge2$.** W klasie XL.1 projekt [LXIII](ALFA_LXIII.md)–[LXVI](ALFA_LXVI.md) daje $r-m_f(r)\sim r/(k\log r)$ i próg $m_0$ z amplitudą. Przy parzystym $k$ [LXXI](ALFA_LXXI.md) zawęża wybór z czterech do trzech poziomów. [LXXIV](ALFA_LXXIV.md) zostawia najwyżej dwa sąsiednie po sprawdzeniu znaku w zerze i fazy. Przy nieparzystym $k$ już (65.3) daje najwyżej dwa. Każdy z tych wniosków dotyczy dostatecznie dużego rzędu bez wyznaczonego progu początkowego.
>
> **Punkt 7 · powtórzenia.** Według projektu [LXXII](ALFA_LXXII.md) dla jednej wagi XL.1 przyrost minimum przy przejściu od $r$ do $r+1$ wynosi dla parzystych $k$ na przemian 0 i 2 poza zbiorem rzędów gęstości zero. Dla nieparzystych wynosi 1 z częstością 1. [LXXIII](ALFA_LXXIII.md) porównuje minima dwóch pojedynczych wag z tym samym $a_1,k$.
>
> **Punkt 2 · kiedy szereg ma tę samą poprawkę co theta.** [LX](ALFA_LX.md) dowodzi jednoznaczności maksimum elementarnie. W projektach [LXI](ALFA_LXI.md)–[LXII](ALFA_LXII.md) dla $0<k<1/2$ i przy (61.1) dla wszystkich dużych indeksów decyduje warunek $u_{j+1}/u_j\to1$, gdzie $u_j=\log(a_j/a_1)$. Przy $u_{j+1}=2^j$ i jednostkowych wielomianach współczynnik nadwyżki może nie mieć granicy mimo $m_f(r)/r\to2$. [LXXV](ALFA_LXXV.md) dopuszcza dowolny odstęp wewnątrz oddzielonych par zgodnych jednomianów tego samego stopnia. Dla rodziny (76.1) [LXXVI](ALFA_LXXVI.md) pokazuje próg kasowania przy przeciwnych znakach. Poprawkę pełnej theta otrzymujemy wtedy dokładnie dla $\gamma\sigma_k\le1$.
>
> **Status weryfikacji.** [LXVII](ALFA_LXVII.md) zawiera dokładne kryterium słabego znaku z kontrprzykładem. [LXVIII](ALFA_LXVIII.md)–[LXX](ALFA_LXX.md) to audyt wewnętrzny XX.2 i XXIII dla zbliżających się końców przy podanych założeniach geometrycznych. Oba projekty asymptotyczne zależą od analizy konturowej. Niezależny audyt i formalizacja pozostają otwarte.
>
> **G08 · wyniki skończone.** Dla kwadratu po [XLVIII](ALFA_XLVIII.md) i [LV](ALFA_LV.md) mamy m.in. $m_f(100)\ge89$, $m_f(300)\ge275$, $m_f(400)\ge368$, $m_f(500)\ge461$, $m_f(550)\ge509$ oraz $m_f(552)\ge511$. Dokładne minima i początkowy rząd obowiązywania asymptotyk pozostają otwarte.
>
> **G06–G07 · projekty dowodów do niezależnego audytu.** Dla $k=1$ [XLIX](ALFA_XLIX.md) klasyfikuje dowolny ustalony, ściśle dodatni na $[a,\infty)$ czynnik wielomianowy przy $x=ae^t$. Koszt jest ostatecznie stały albo ma współczynnik $1/2$. Przy jednym ruchomym węźle [LI](ALFA_LI.md) opisuje też przejście do kosztu zerowego. W przykładzie z §3 ta sama perturbacja daje przy $c=1$ koszt $\sim0.3r$, przy $c=0$ ostatecznie 2.
>
> **Dwa progi.** Przy $k$ bliskim $1-2/\pi$ dla ustalonej sumy skończonej z co najmniej dwiema wagami [XLVII](ALFA_XLVII.md) daje $m_{f_k}=\max(X_b,X_J)+O_F(1)$. Przy ograniczonej różnicy progów [L](ALFA_L.md) daje regułę zaokrąglenia (50.2) z wyjątkami i test (50.4) z pasem błędu.
>
> **Pełna theta i obcięcia.** Dla $k=1/4$ współczynnik nadwyżki ponad $2r$ w skali $r/\log r$ należy według (54.1) do $(2.140416,2.140424)$. Dla każdej stałej liczby składników $J\ge2$ wynosi $3\pi-8$. Dla ogólnych szeregów bez (61.1) zachowujemy [górną granicę](ALFA_XLIV.md) i warunek konieczny (62.1).
>
> **Statystyki.** [XLVI](ALFA_XLVI.md) usuwa wyjątek w [XLIII](ALFA_XLIII.md) dla analitycznych sum z XXV. Dla każdego ustalonego odstępu wag działają te same wzory przy dotychczasowych założeniach o znakach.
>
> **G08 · wynik skończony.** Dla $\exp(-\exp(t^{3/2}))$ mamy [pięć certyfikatów](ALFA_XXXVIII.md#cert) przekroczenia $2r$, w tym $m_f(101)\ge206$ i $m_f(151)\ge309$. Są to dolne granice dla pojedynczej wagi. Certyfikaty minimów pełnej theta przy $k=3/2$ nadal kończą się na 218.
>

</details>

> **[Audyt B](PLAN_ABC_PO_CXCVIII.md).** Priorytetem są deformacja CCXLVIII §2 i jednoczesny wybór progów CCXLIX §2. Dla C6 niezależnie sprawdzić konstrukcję progów w CCXXXIII–CCXXXVII.

| Przykład | Wynik i status |
|---|---|
| Dwie wagi, $k=1/3,r=2$ | [CLXXXIII](ALFA_CLXXXIII.md) daje minimum 1 przy $c=1.65$ i 0 przy $c=1.66$ przez [certyfikat](check_alfa_clxxx.py). |
| Jeden składnik z XL.1, całkowite $k\ge2$ | (63.2), (65.3), [reguła z danych w zerze](ALFA_LXXIV.md) i [reguła poza wąskimi pasami](ALFA_LXXII.md). W połowie rzędów przy parzystym $k$ sam rozmiar $r$ nie wykrywa zbyt niskiego poziomu $S_r-2$. Wszystkie częstości są asymptotyczne. |
| Dodanie drugiego składnika | W przykładzie [XXXII §4](ALFA_XXXII.md) przy $k=2$ i ustalonej dodatniej wadze dodanie drugiego składnika podwaja asymptotyczny koszt. Dla zgodnych danych (25.4) dodawanie dalszych składników zmienia koszt o najwyżej dwa całkowania od pewnego miejsca. |
| $f(t)=\exp(-\exp(t^k))$ | Dla $k=1$ koszt wynosi 0. Dla całkowitych $k\ge2$ współczynnik to 1 przez [XXXII](ALFA_XXXII.md), dla niecałkowitych $k>0$ wynosi 2 przez [XXXIV](ALFA_XXXIV.md). Dla kwadratu [LV](ALFA_LV.md) dochodzi do 552, a [LVI](ALFA_LVI.md)–[LIX](ALFA_LIX.md) zawierają projekt dokładniejszego wyniku. |
| Para i pełna theta | Dla $k>1/2$, $2k\notin\mathbb Z$ projekt [XXXVIII §5](ALFA_XXXVIII.md) daje różnicę minimów $\sim k\log r/\log\log r$ na niekorzyść pary. Dla $k=3/2,5/2,\ldots$ obie granice ilorazu wynoszą 2, a poprawki mają przeciwne znaki. |
| Skończone sumy z XXXIV przy niecałkowitym $k$ | [Wzór A](AUDYT_1_8.md) łączy skok i ostatnią wagę. Dla $k=1/4$ nadwyżka przy jednej wadze jest równoważna $8r/(\log r\,\log\log r)$, przy wielu wagach $(3\pi-8)r/\log r$. |
| Szeregi przy $0<k<1/2$ | [XXXV](ALFA_XXXV.md) daje $2r+O_f(r/\log r)$ przy (35.2). [XLI](ALFA_XLI.md) i [XLIV](ALFA_XLIV.md) wyznaczają stałą metody w pierwszym pasie i granicę z góry dla minimum nawet bez (35.2). Dla pełnej theta [LII](ALFA_LII.md)–[LIV](ALFA_LIV.md) dają zgodną dolną granicę do audytu. [LXI](ALFA_LXI.md) podaje warunek na podciąg wag, a [LXII](ALFA_LXII.md) przykład bez granicy drugiego współczynnika. |
| Szeregi z parami bliskich wag | [LXXV](ALFA_LXXV.md) określa warunek wystarczający. [LXXVI](ALFA_LXXVI.md) porównuje dwa ściśle dodatnie szeregi o identycznych parametrach zaniku i jednostkowych modułach współczynników. |
| Szeregi z grupami wag | [LXXXII](ALFA_LXXXII.md) opisuje profil, istnienie granicy i oscylacje przy lukach. [LXXXIII](ALFA_LXXXIII.md) daje dwa progi dla $k=2/5$ w (76.1), a [LXXXIV](ALFA_LXXXIV.md) pokazuje, jak rosnąca liczba zerowych momentów zmienia próg. |
| Szeregi bez zadanych grup przy (91.5) | [XCI](ALFA_XCI.md) kontroluje kasowanie, [XCIX](ALFA_XCIX.md) daje stały podział. [CIII](ALFA_CIII.md) i [CV](ALFA_CV.md) obejmują podciągi zerowe oraz drugi wyraz przy $C_*=0$. |
| Graniczna gęstość | Dla rodziny (107.1) [CVIII](ALFA_CVIII.md) rozszerza (97.2) na dowolne znaki przy stałych modułach. [CIX](ALFA_CIX.md) dopuszcza też zmienną siatkę i koszt $n\ell(\log n)$ bez granicy ilorazu kosztu przez $n$, przy warunkach (109.1) oraz jednym z dwóch warunków na mnożniki. [CXXI](ALFA_CXXI.md) obejmuje też (121.1). |
| Kilka ruchomych węzłów | [CXII](ALFA_CXII.md) daje dla pary przy zerze i pojedynczego węzła obok bieguna udział $\max(1/3,(1-\gamma)/2)$ w opisanym przykładzie. |
| Szeregi z gęstymi środkami | [XCVI](ALFA_XCVI.md) dopuszcza wielu konkurentów naraz. [XCVIII](ALFA_XCVIII.md) obejmuje m.in. wagi $n^{1/3}$ ze współczynnikami $(-1)^n e^{-n}$ dla $k=1/4$ w (97.1). |
| Gęste grupy przy (134.1)–(134.2) | [CXXXIV](ALFA_CXXXIV.md) rozszerza (99.7). [Trzy przykłady](ALFA_CXXXVIII.md) pokazują dwie różne granice i oscylacje na siatce $n^{1/3}$. |
| Pełna theta przy $k=1/2,1$ | [Porównanie §3](AUDYT_1_8.md) z warunkami wcześniejszych prac. Przy $k=1/2$ różnica kosztów pary i pełnej sumy ma warunkowo współczynnik $\sqrt2\pi$ w skali $r/(\log r\,\log\log r)$. |

> **Koniec G07** wymaga zgodnych oszacowań z obu stron oraz kontroli błędu dla rzeczywistej liczby całkowań w każdej objętej wynikiem klasie funkcji.

[Lista kroków](#kolejnosc) · [Kiedy kończymy](#koniec) · [Wyniki kontrolne](#zrodla)

**Co mierzymy?** $m_f(r)$ to najmniejsza liczba całkowań, po której wszystkie wymagane wyznaczniki do rzędu $r$ mają właściwy znak. Gdy iloraz $m_f(r)/r$ ma skończoną dodatnią granicę $C_f$, deficyt wynosi $\Delta_f(r)=C_f r-m_f(r)$. Liczba $2r-m_f(r)$ jest porównaniem z prostą $2r$, dopóki dla danej klasy nie uzasadnimy $C_f=2$.

## Mapa całego programu

**Do audytu** oznacza, że istnieje zapis dowodu. **Warunkowe** wskazuje na zależność od niewykazanych przesłanek. **Certyfikat** obejmuje podany skończony zakres. Formalizację w Lean odnotowujemy osobno.

| Etap i link do planu | Co już mamy | Czego jeszcze brakuje |
|---|---|---|
| [G00](README.md#g00) Definicje | Definicje ustalone. Dowód zachowania znaków przy całkowaniu do audytu. | Sprawdzić spójność wersji ścisłej i słabej, przypadków brzegowych oraz nieskończonego minimum. |
| [G01](README.md#g01) Modele | Modele do audytu. Gauss ma koszt zero. Dla $e^{-t}+e^{-2t}$ żaden poziom nie wystarcza już przy $r=2$. | Zebrać przykłady i obalone tezy w jeden zestaw testów. |
| [G02](README.md#g02) Kongruencja | Kongruencja i kryterium normowe do audytu. Granica dla ustalonego rzędu. | Wskazać dla każdej klasy, od jakiego miejsca osłona działa przy rosnących $r,m$. |
| [G03](README.md#g03) Momenty | Do audytu są kryterium wariancyjne rzędu 2, testy wyższych rzędów i rekurencja Tody. | Dokończyć audyt indeksów oraz przejścia od samych momentów do pochodnych przy $m\le 2r-2$. |
| [G04](README.md#g04) Istnienie | Dowód do audytu przenosi znak z ogona przy warunku na rangę. Są kontrprzykłady bez tego warunku. | Zestawić dla badanych rodzin hipotezy, zakres zastosowania i przypadki wyłączone. |
| [G05](README.md#g05) Wzrost | Konstrukcje do audytu dają m.in. $m_f(r)=2r-2$ dla klasy szeregów z G05-E1a. Inne przykłady dają wzrost ponadliniowy lub brak granicy ilorazu. | Skontrolować niezależnie współczynnik 1 z XXXII i współczynnik 2 z XXXIV–XXXV. |
| [G06](README.md#g06) Deformacje | Liniowa granica górna z G06.1 do audytu. [XXV §1](ALFA_XXV.md) podaje warunki na sumę, stopnie, zbieżność i analityczność w zerze, [XXXII](ALFA_XXXII.md) obejmuje pojedynczą wagę przy całkowitym $k\ge2$. [XXXIV](ALFA_XXXIV.md) i [XXXV](ALFA_XXXV.md) obejmują pierwszą niecałkowitą potęgę w zerze. [XLIX](ALFA_XLIX.md) obejmuje ustalone wielomiany przy $k=1$. [CX](ALFA_CX.md)–[CXII](ALFA_CXII.md) obejmują równoczesny ruch przy stałym stopniu. | Sprawdzić zależność od zwartości i ograniczenie błędu. Uniwersalna teza o różnicy do dwóch jest fałszywa. |
| **[G07](README.md#g07) Deficyt** | [XVIII](ALFA_XVIII.md)–[XXV](ALFA_XXV.md) zawierają projekt H1–H3 i porównania dwóch wag. [XXXIX](ALFA_XXXIX.md)–[LI](ALFA_LI.md) dodają znak dla jednej wagi przy całkowitym $k\ge2$, małe potęgi, wielomiany przy $k=1$ i częstości. [LIV](ALFA_LIV.md) i [LVIII](ALFA_LVIII.md)–[LIX](ALFA_LIX.md) zawierają projekty dwustronne dla dwóch głównych przykładów. [LX](ALFA_LX.md)–[LXVI](ALFA_LXVI.md) rozszerzają oba zakresy. [LXVII](ALFA_LXVII.md)–[LXXVI](ALFA_LXXVI.md) dodają kryterium znaków, wybór poziomów, częstości i wpływ bliskich par. [LXXVII](ALFA_LXXVII.md)–[LXXXVIII](ALFA_LXXXVIII.md) dodają profil grup, stałą po przekroczeniu (76.2) i kolejne wyrazy. [LXXXIX](ALFA_LXXXIX.md)–[C](ALFA_C.md) obejmują dodatni brzeg, szersze klasy rozstawu i drugą skalę zerowego profilu granicznego. [CI](ALFA_CI.md)–[CIX](ALFA_CIX.md) uzupełniają podciągi zerowe, próg krytyczny i przypadek nieokresowy. [CX](ALFA_CX.md)–[CXIX](ALFA_CXIX.md) dodają kolizje, dokładny test w pasie przejścia, gęstość wyjątków i tempo pod (118.1). [CXX](ALFA_CXX.md)–[CXL](ALFA_CXL.md) usuwają wyjątki z CXVI i rozszerzają kryterium istnienia granicy na gęste grupy. [CXLI](ALFA_CXLI.md)–[CXLVII](ALFA_CXLVII.md) dodają profil blokowy, słabsze odcięcie i test w zerze. [CLI](ALFA_CLI.md)–[CLV](ALFA_CLV.md) obejmują remisy, (152.1) i zejście. [CLVI](ALFA_CLVI.md)–[CLXVIII](ALFA_CLXVIII.md) obejmują granice profilu i drugą poprawkę. [CLXIX](ALFA_CLXIX.md)–[CLXXXV](ALFA_CLXXXV.md) dodają profil z kasowaniem, (175.1), skończony test i jego ograniczenia. [CLXXXVI](ALFA_CLXXXVI.md)–[CXCVIII](ALFA_CXCVIII.md) obejmują trwały styk, (192.1) z obiema możliwościami znaku przy (190.1), przypadek jednej zmiany znaku i konstrukcję dowolnego skoku minimum. | Niezależny audyt, zakres poza (176.1) i (190.1), dokładne porównania ogólnych momentów i efektywność CLXII. |
| [G08](README.md#g08) Minima | Certyfikaty dla theta i przykładów spoza niej, w tym (27.8), [XXXVIII §6](ALFA_XXXVIII.md#cert) oraz [XLVIII](ALFA_XLVIII.md) i [LV](ALFA_LV.md) dla pojedynczych wag. Dla $\alpha=3/2$ od 219 do 230 mamy tylko dolne granice. [CLXXXIII](ALFA_CLXXXIII.md) daje (183.1) dla dwóch wag. | Ujednolicić odtwarzanie certyfikatów i test zgodności z [R5](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/NuttallR5.lean). |
| [G09](README.md#g09) Audyt i Lean | Są testy algebraiczne i przedziałowe oraz wykazy zależności w notatkach. | Nadać twierdzeniom wspólne identyfikatory, powiązać źródła i testy. Formalizację tej teorii zacząć od G00.1 i G02.1. |
| [G10](README.md#g10) Publikacja | Wstępne porównania z literaturą. | Dokończyć przegląd i złożyć tekst według twierdzeń, z osobną listą ograniczeń. |
| [G11](README.md#g11) Kolejność | Plan wyznacza kolejność prac. Ta strona pokazuje aktualny etap. | Po każdym etapie aktualizować wyniki, otwarte pytania i następny krok. |

<a name="kolejnosc"></a>
## G07 · kolejność dalszych prac

**Punkty 1–8 · bieżący stan.** [Wspólna mapa, zakres i zależności](AUDYT_1_8.md). Wyniki asymptotyczne są projektami dowodów. Ostatnia kolumna wskazuje, co pozostało do wykonania.

| Nr | Postęp | Otwarte zadanie |
|---|---|---|
| 1 | [LV](ALFA_LV.md) potwierdza skończone znaki. Po LXIII–LXVI w XL.1 dochodzi [wypukłość](ALFA_LXXI.md) i [wybór pary w zerze](ALFA_LXXIV.md). | Znak w (56.2), rozdzielenie (64.5), błędy z pochodnymi w (70.5) oraz próg początkowy. |
| 2 | [XLI](ALFA_XLI.md) obejmuje sumy skończone. Po LIV, LX–LXII i LXXV–LXXVI projekt [LXXXIII](ALFA_LXXXIII.md) określa stałą dla wszystkich $\gamma>0$ w (76.1). [LXXVIII](ALFA_LXXVIII.md) i [LXXXIV](ALFA_LXXXIV.md) dopuszczają rosnące grupy. [XCIII](ALFA_XCIII.md) daje dodatni brzeg, [XCVI](ALFA_XCVI.md) i [XCVIII](ALFA_XCVIII.md) rozszerzają rozstaw. [CVIII](ALFA_CVIII.md) obejmuje dowolne znaki w (107.1). [CXVI](ALFA_CXVI.md) daje (116.2) z dowolnymi znakami i modułami przy (116.1). [CXXVI](ALFA_CXXVI.md) usuwa wyjątki przy (121.1). [CXXIX](ALFA_CXXIX.md) obejmuje (127.1), [CXXXIII](ALFA_CXXXIII.md) równość w (96.2). [CXLIV](ALFA_CXLIV.md) obejmuje bloki bez luk ilorazowych. [CLI](ALFA_CLI.md) i [CLV](ALFA_CLV.md) obejmują trwałe remisy. [CLIX](ALFA_CLIX.md) daje (159.1). [CLXXVII](ALFA_CLXXVII.md) daje profil po kasowaniu, [CLXXXVIII](ALFA_CLXXXVIII.md) obejmuje trwały styk, [CXCIII](ALFA_CXCIII.md) daje (193.3). [CCVI](ALFA_CCVI.md) usuwa (35.2) przy zerowym profilu, [CCXIV](ALFA_CCXIV.md) obejmuje (214.2). [CCXVIII](ALFA_CCXVIII.md) składa (218.1), [CCXXIV](ALFA_CCXXIV.md) klasyfikuje granice częściowe. [CCXXV](ALFA_CCXXV.md)–[CCXXVII](ALFA_CCXXVII.md) obejmują siatkę potęgową i zmiany współczynników (227.2). | W B6 porównać koszt z dokładnością wymaganą przy zaniku profilu. |
| 3 | [XLII](ALFA_XLII.md) daje test (42.9) w podklasie. [XLIX](ALFA_XLIX.md) obejmuje ustalone węzły dowolnych krotności, w tym sprzężone. [LI](ALFA_LI.md) dopuszcza jeden ruchomy węzeł przy pozostałych wyjątkowych. [CX](ALFA_CX.md)–[CXII](ALFA_CXII.md) obejmują dowolne kolizje przy stałym stopniu. | Skontrolować (111.1)–(111.4) i wyznaczyć stałą w (110.2). |
| 4 | [Wzór A](AUDYT_1_8.md), [XLVII](ALFA_XLVII.md) i [L](ALFA_L.md) dają wspólny opis, a przy zbliżeniu progów regułę (50.2) z fazą i parzystością. [LXXXII](ALFA_LXXXII.md) i [LXXXVI](ALFA_LXXXVI.md) wyznaczają profil i dokładniejszy próg dla szeregów. [CV](ALFA_CV.md) porównuje dokładne progi również przy $k=k_c$. [CXIV](ALFA_CXIV.md) daje kryterium w pasie (50.4), [CXIX](ALFA_CXIX.md) tempo przy (118.1). [CXLIII](ALFA_CXLIII.md) osłabia odcięcie, [CXLVII](ALFA_CXLVII.md) dodaje test w zerze. [CLII](ALFA_CLII.md) rozszerza odcięcie, [CLIII](ALFA_CLIII.md) ogranicza badanie wnętrza do ostatniego rozmiaru. [CLXII](ALFA_CLXII.md) ogranicza liczbę minimów, [CLXVIII](ALFA_CLXVIII.md) daje (168.2). [CXCII](ALFA_CXCII.md) rozszerza (175.1), [CXCV](ALFA_CXCV.md) daje dokładny test na wskazanych poziomach, [CXCVII](ALFA_CXCVII.md) daje (197.2). [CCIX](ALFA_CCIX.md) poprawia przedział, [CCX](ALFA_CCX.md) konstruuje styki, [CCXIII](ALFA_CCXIII.md) rozszerza zakres kosztów. [CCXX](ALFA_CCXX.md) proponuje (220.1), [CCXXI](ALFA_CCXXI.md) i [CCXXII](ALFA_CCXXII.md) redukują równości, [CCXXIII](ALFA_CCXXIII.md) sprawdza B1 i B3. [CCXXVIII](ALFA_CCXXVIII.md)–[CCXXXII](ALFA_CCXXXII.md) ograniczają wyjątki, dają test względny i certyfikat (197.2). [CCXXXVII](ALFA_CCXXXVII.md) podaje algorytm początku CLXII. [CCXXXVIII](ALFA_CCXXXVIII.md)–[CCXLI](ALFA_CCXLI.md) dają dokładne styki w wybranych rodzinach i osłonę (240.1). [CCXLII](ALFA_CCXLII.md)–[CCXLVI](ALFA_CCXLVI.md) dają (243.2), (243.3), redukcje i ograniczenie wyjątków. | Równości momentów po wyjęciu wspólnych czynników, weryfikacja (237.4) oraz zakres poza (212.1) i (213.2). |
| 5 | [Porównanie §2](AUDYT_1_8.md) rozdziela wpływ ogona, liczby wag, ich parametrów i analityczności w zerze. [XLVII §5](ALFA_XLVII.md) wyznacza ruchome przecięcie progów. [LI §3](ALFA_LI.md) wyznacza wpływ tempa zmiany węzła na koszt. [LXXXII](ALFA_LXXXII.md) daje warunek konieczny i wystarczający (82.3) przy $C_*>B_k$. [XCIX](ALFA_XCIX.md) rozszerza kryterium i usuwa (35.2) przy rozstrzyganiu istnienia granicy. [CII](ALFA_CII.md)–[CIII](ALFA_CIII.md) wyprowadzają (35.2) i domykają (103.4) w tych klasach. [CXII](ALFA_CXII.md) daje rozdzielenie grup, [CXVI](ALFA_CXVI.md) także kryterium wystarczające przez korelacje. [CXXXIV](ALFA_CXXXIV.md) daje (134.3) i kryterium (134.4) przy (134.1)–(134.2), [CXXXVII](ALFA_CXXXVII.md) obejmuje oba brzegi. [CLXXVI](ALFA_CLXXVI.md) daje podział zależny od rzędu przy (176.1). [CCVII](ALFA_CCVII.md) i [CCVIII](ALFA_CCVIII.md) dają (208.1)–(208.2) przy (207.1). | Dla większych liczności porównać dokładność z wymaganą w B6. Przejście od profilu do minimum wymaga niezależnego audytu. |
| 6 | [Porównanie §3](AUDYT_1_8.md) obejmuje XV, Nuttalla i Srę. Sprawdzono składanie obu nierówności etapu 72 oraz zależności etapu 100. [XLIX](ALFA_XLIX.md) odzyskuje główne wyrazy XV.1 inną drogą. | Niezależna kontrola założeń obu wcześniejszych prac, zwłaszcza §§4–20 etapu 72. |
| 7 | [XLIII](ALFA_XLIII.md) i [XLVI](ALFA_XLVI.md) dają częstości, powtórzenia i rozkład wspólny dla każdego ustalonego $B>0$ w XXV. [LXXII](ALFA_LXXII.md) i [LXXIII](ALFA_LXXIII.md) opisują częstości w XL.1. [LXXXVII](ALFA_LXXXVII.md) daje rozkład oscylacji w (76.1) z wagą $1/r$. [CXVI](ALFA_CXVI.md) ogranicza liczbę rzędów poza ustaloną tolerancją w (116.2). Przy (121.1) [CXXVI](ALFA_CXXVI.md) wyklucza wszystkie takie wyjątki od pewnego rzędu. [CXL](ALFA_CXL.md) daje częstości dla trzeciego przykładu CXXXVIII. | Częstości wyjątków w [L](ALFA_L.md), efektywne stałe w błędzie oraz odstęp wag zależny od rzędu. |
| 8 | [Kontrole wewnętrzne](AUDYT_1_8.md), w tym [LXVIII](ALFA_LXVIII.md) i [LXIX](ALFA_LXIX.md). [CI](ALFA_CI.md) i [CIV](ALFA_CIV.md) sprawdzają jądro i kontur. [CCXVII](ALFA_CCXVII.md) kontroluje macierz przy dużych argumentach. Do CCXXVII przeszło lokalnie 77 skryptów i generator C++. Do CCXXXII doszedł [test V8](check_alfa_c_228_232.js), w CCXXXVII [test C6](check_alfa_c6.py), w CCXLI [test C4–C5](check_alfa_c45.py) i [certyfikator](certify_alfa_ccxli.py). [CCXLIII](certify_alfa_ccxliii.py) i [CCXLVI](check_alfa_ccxlvi.py) dodają testy wielu poziomów i redukcji. | **Niezależna recenzja pozostaje otwarta.** Priorytet mają XX.2 i XXIII, geometria XXXIX i XLV, przesunięcie (70.1), a dla szeregów LIII, LXI, LXXV–LXXVI, LXXIX–LXXXI, LXXXIII i LXXXVI–LXXXVIII oraz XC, XCIII, XCVI, C oraz CI–CCXLVI. |

### Historia kroków G07

Zaznaczenie oznacza wykonanie opisanej czynności. Przygotowanie dowodu warunkowego i sprawdzenie jego założeń to osobne czynności.

- [x] Wyprowadzić równanie progu oraz dwustronne oszacowanie minimum dla klasy z Alfy XV, tw. XV.1. Dowód czeka na audyt.
- [x] Oddzielić koszt sprawdzania początku półosi od pełnego minimum i zapisać zależności w Alfie XVII.
- [x] **H1 — próg i faza modelu.** Wyprowadzić oba współczynniki i kontrolę dwóch pochodnych reszty dla ustalonego $k=3/2,5/2,\ldots$ (XVIII §1). Powiązanie ze znakiem rzeczywistego wyznacznika sprawdzamy w H2.
- [x] **H2 — dwa zakresy.** Dowód dodatniości dla $p\le\eta m$ na całej półosi przy dużym $m$ oraz dla $\pi\exp(4t^k)\ge C_0 r$ na każdym poziomie (XVIII §2). Stałe są egzystencjalne.
- [x] **H2 i H3 — wspólna część.** Udowodnić lemat o błędzie wyznacznika po odjęciu wierszy i kolumn. Wyprowadzić dokładną normalizację momentów i osłonę reszty Taylora na pierwszym pionie w pobliżu zera (XVIII §§3–6).
- [x] **H2 i H3 — miara.** [XIX](ALFA_XIX.md) daje rozkład (19.1) na wspólnej wysokości z wariacją reszty $\le \exp(-c q\varepsilon^3)$. [XX §§1–2](ALFA_XX.md) kontrolują dwie wagi pomocnicze i pozostałą część drugiej drogi.
- [x] **H2 i H3 — jądro.** [XX §§3–4](ALFA_XX.md) podają dowód odwracalności macierzy odniesienia, łącznie z punktem styku przy obcięciu, oraz wzór (20.1). Zakres $|Z|\le q^{1-\sigma}$ dla ustalonego $0<\sigma<1$.
- [x] **H2 — pozostałe rozmiary.** [XXI §§1–5](ALFA_XXI.md) wykluczają zera w obszarze zewnętrznym i ustalają znak mianownika. Wniosek opiera się na XX.2 także poza obszarem dwóch siodeł.
- [x] **Obie strony dla pełnej theta.** [XXI §6](ALFA_XXI.md) daje (21.1) i regułę zaokrąglenia (21.6) poza wskazanymi pasami. Świadek dolny ma rozmiar $p=r$.
- [x] **H3 i rozkład błędu.** [XXI §5](ALFA_XXI.md) obejmuje H3 z $K=2$. [XXII](ALFA_XXII.md) przechodzi od lokalnego testu do rzeczywistego $b_r$. Błąd dystrybuanty na bloku wynosi $O_k(1/\log N)$, a reszta w oszacowaniu średniej i maksymalnej różnicy na bloku wynosi $O_k(1)$.
- [x] **Wewnętrzna kontrola XX.2.** [XXIII](ALFA_XXIII.md) sprawdza odbicie, parzystość $p$, jednostajną normę operatora Cauchy'ego i pierwszą kolumnę aż do końca obcięcia w obu zastosowaniach.
- [x] **Wewnętrzna kontrola XIX i XXI.** [XXIV](ALFA_XXIV.md) podaje wyraz wiodący dla obu znaków $a$, ilościową lukę dla $B_3>B$ oraz kolejność wyboru stałych w obszarze zewnętrznym.
- [x] **Porównanie w G06.** [XXV](ALFA_XXV.md) porównuje funkcje o różnych parametrach zaniku, stopniach wielomianów i wagach. W (25.8) podaje przykład, dlaczego sama równość granicznych amplitud nie wystarcza do (25.4).
- [x] **Jedna waga, górna granica.** [XXVI](ALFA_XXVI.md) wyklucza ciąg zer przy $p/q\to1$ i $\varepsilon\to0$ bez ograniczenia ich względnego tempa. To daje (26.1) przez sprzeczność.
- [x] **Jedna waga, dolna granica.** [XXVII](ALFA_XXVII.md) wymusza co najmniej $r$ zmian znaku jednej kombinacji pochodnych. [XXVIII](ALFA_XXVIII.md) kontroluje koszt interpolacji na początku. To daje (27.1) niezależnie od górnej granicy.
- [x] **Skończone sumy.** [XXIX](ALFA_XXIX.md) oddziela przypadek całkowity od różnicy po obrocie wokół zera. (29.1) obejmuje także $0<k<1$. Nie przenosi się go tym dowodem na nieskończoną sumę theta.
- [x] **Świadek G08.** [XXVII §5](ALFA_XXVII.md) i [weryfikator](verify_alfa_xxvii_r100.py) wykluczają poziom 34 w rzędzie 100 dla $f(t)=\exp(-\exp(t^2))$.
- [x] **Współczynnik 1.** [XXX](ALFA_XXX.md) daje geometrię przy $1<\lim p/q<2$, [XXXI](ALFA_XXXI.md) kontroluje ucięcie Taylora, [XXXII](ALFA_XXXII.md) przedłużenie wymierne i złożenie z (27.1).
- [x] **Współczynnik 2 dla skończonych sum.** [XXXIII](ALFA_XXXIII.md) wymusza zły znak przy pierwszej niecałkowitej potędze, nawet gdy znikają wcześniejsze wyznaczniki. [XXXIV](ALFA_XXXIV.md) daje niezależny zakres dodatni (34.2) i dwustronne oszacowanie przy niecałkowitym $k$.
- [x] **Pełna theta i szeregi.** [XXXV](ALFA_XXXV.md) sprawdza osłony sum oraz znak $\Phi''(0)$. Przesłankę (35.2) dla pełnej theta spełniają dokładnie $k>0$ z $2k\notin\mathbb Z$.
- [x] **Świadek G08.** [XXXIV §4](ALFA_XXXIV.md) i [weryfikator](verify_alfa_xxxiv_r101.py) wykluczają poziom 198 w rzędzie 101 dla jednej wagi przy $k=3/2$.
- [x] **Pasmo przy $p/q=1$.** [XXXVI](ALFA_XXXVI.md) rozdziela transformatę w dodatnim punkcie, [XXXVII](ALFA_XXXVII.md) przenosi skok na oś rzeczywistą. [XXXVIII](ALFA_XXXVIII.md) daje projekt obu granic z poprawką mniejszą od $r/\log r$ i ujemnym deficytem w klasie (38.1).
- [x] **Porównanie i parzystość.** Równanie (38.4), zaokrąglenie (38.7), pary kolejnych rzędów (38.8) i różnica minimów pary i pełnej theta w (38.9). Wyniki do audytu.
- [x] **G08 ponad $2r$.** [Weryfikator](verify_alfa_xxxviii.py) wyklucza poziomy 102, 205, 222, 267 i 308 odpowiednio dla rzędów 51, 101, 109, 131 i 151 przy jednej wadze z $k=3/2$.
- [x] **Pasmo przy $p/q=2$.** [XXXIX](ALFA_XXXIX.md) zachowuje poprawkę $2\varepsilon$ w równaniu końców, a [XL](ALFA_XL.md) kontroluje pion siodłowy oraz zależność osłon od malejącego $b$. Projekt jednej strony (40.1).
- [x] **Małe wykładniki i porównanie klas.** [XLI](ALFA_XLI.md) rozdziela sumy skończone i szeregi, [mapa](AUDYT_1_8.md) podaje zakresy oraz wzory A i B.
- [x] **Czynnik liniowy.** [XLII](ALFA_XLII.md) podaje test parzystości, przykład z siedmioma dokładnymi minimami i zależność od parametrów.
- [x] **Statystyki.** [XLIII](ALFA_XLIII.md) sprawdza rachunek XVII przy H1–H2 dla małych błędów oraz przy H1–H3 dla rozkładu wspólnego.
- [x] **Szeregi poniżej połowy.** [XLIV](ALFA_XLIV.md) dobiera drogę z dowolnym ścisłym zapasem ponad (41.7). Przedział (44.7) dla stałej jest sprawdzony wymiernie.
- [x] **Węższe pasmo końców.** [XLV](ALFA_XLV.md) daje (45.1). Największy koszt na skali zewnętrznej pochodzi z przecięcia z dodatnią osią.
- [x] **Wyjątek w statystykach.** [XLVI](ALFA_XLVI.md) sprawdza czwarty współczynnik i rozszerza argument XLIII.
- [x] **Przejście między progami.** [XLVII](ALFA_XLVII.md) wyprowadza (47.5) ze wspólnej macierzy trzech okien i wskazuje zakres jednostajności.
- [x] **Świadkowie przy kwadracie.** [XLVIII](ALFA_XLVIII.md) wyklucza poziomy 41, 88, 134, 179, 203 i 210 w rzędach odpowiednio 49, 100, 150, 199, 224 i 233.
- [x] **Dowolny ustalony wielomian.** [XLIX](ALFA_XLIX.md) sprowadza problem do węzłów wielomianu operatora i rozdziela równe moduły w skończonym bloku poziomów.
- [x] **Poziom całkowity.** [L](ALFA_L.md) wyprowadza (50.2)–(50.4) przy (50.1), z zachowaniem wyjątków.
- [x] **Jeden węzeł ruchomy.** [LI](ALFA_LI.md) daje (51.2) z jednostajną stałą dla podejścia do wyróżnionej liczby całkowitej z obu stron.
- [x] **Rosnący indeks theta.** [LII](ALFA_LII.md), [LIII](ALFA_LIII.md) i [LIV](ALFA_LIV.md) wyprowadzają (54.1) oraz koszt obcięcia (54.6) przy założeniu poprawności wskazanych argumentów.
- [x] **Skończone znaki.** [LV](ALFA_LV.md) sprawdza ponownie 233 i dodaje rozmiary 300, 400, 499, 550 i 552.
- [x] **Kwadrat.** [LVI](ALFA_LVI.md) zachowuje wkład ruchomego końca. [LVII](ALFA_LVII.md) wyodrębnia parę siodeł, [LVIII](ALFA_LVIII.md) dobiera parzysty rozmiar, [LIX](ALFA_LIX.md) uściśla próg. Są to etapy projektu dowodu.
- [x] **Maksimum i szeregi.** [LX](ALFA_LX.md) daje świadectwo (60.2). [LXI](ALFA_LXI.md)–[LXII](ALFA_LXII.md) łączą dolną granicę przy odseparowanym składniku i ścisłą stratę przy luce.
- [x] **Jedna waga, cała klasa XL.1.** [LXIII](ALFA_LXIII.md)–[LXVI](ALFA_LXVI.md) zawierają projekt dwustronny dla każdego ustalonego całkowitego $k\ge2$.
- [x] **Zera i macierz odniesienia.** [LXVII](ALFA_LXVII.md) rozstrzyga ścisłość niższych rzędów w klasie analitycznej. [LXVIII](ALFA_LXVIII.md)–[LXX](ALFA_LXX.md) kontrolują zależność od odległości końców i przesunięcia czasu przy wskazanych wejściach.
- [x] **Jedna waga.** [LXXI](ALFA_LXXI.md)–[LXXIV](ALFA_LXXIV.md) zawierają projekty wyboru poziomów i statystyk.
- [x] **Pary.** [LXXV](ALFA_LXXV.md)–[LXXVI](ALFA_LXXVI.md) opisują wspólną fazę i próg kasowania w (76.1).
- [x] **Grupy i koszt.** [LXXVII](ALFA_LXXVII.md)–[LXXXI](ALFA_LXXXI.md) wyprowadzają profil oraz proponują przejście od niego do minimum.
- [x] **Klasyfikacja w klasie LXXXII.** [LXXXII](ALFA_LXXXII.md)–[LXXXV](ALFA_LXXXV.md) zawierają kryterium, stałą dla (76.1), skalę po jej zaniku i przykłady.
- [x] **Dalsze wyrazy.** [LXXXVI](ALFA_LXXXVI.md)–[LXXXVIII](ALFA_LXXXVIII.md) podają dokładniejszy próg poza brzegiem oraz rozwinięcie dla par z dodatnią granicą.
- [x] **Dodatni brzeg.** [LXXXIX](ALFA_LXXXIX.md)–[XCIII](ALFA_XCIII.md) podają projekt (93.1) także dla $c=B_k>0$. W klasie (91.5) odstępy mogą być dowolnie małe.
- [x] **Rozstaw z (85.1).** [XCIV](ALFA_XCIV.md)–[XCVI](ALFA_XCVI.md) obejmują wcześniejszy przypadek $\tau/\Gamma=1/2$ i rozszerzają zakres. [XCVII](ALFA_XCVII.md)–[XCVIII](ALFA_XCVIII.md) dają rodzinę z $\tau/\Gamma=1$.
- [x] **Granica i kolejna skala.** [XCIX](ALFA_XCIX.md) ustala grupy bez znajomości rzędu i rozstrzyga istnienie granicy w podanych klasach. [C](ALFA_C.md) proponuje (100.1)–(100.2).
- [x] **Audyt wewnętrzny i potęga w zerze.** [CI](ALFA_CI.md) i [CIV](ALFA_CIV.md) sprawdzają przejścia macierzowe i drogi. [CII](ALFA_CII.md)–[CIII](ALFA_CIII.md) dają (35.2) w klasach XCIX i przy (103.2).
- [x] **Próg krytyczny.** [CV](ALFA_CV.md) daje projekt (105.1)–(105.4). [CVI](ALFA_CVI.md) rozróżnia przypadki zgodności kolejnych przybliżeń.
- [x] **Znaki bez okresowości.** [CVII](ALFA_CVII.md)–[CVIII](ALFA_CVIII.md) obejmują (107.1) przy granicznej gęstości.
- [x] **Zmienny koszt.** [CIX](ALFA_CIX.md) dopuszcza też zmienną siatkę i koszt $n\ell(\log n)$ bez granicy ilorazu kosztu przez $n$, przy warunkach (109.1) oraz jednym z dwóch warunków na mnożniki.
- [x] **Wiele węzłów.** [CX](ALFA_CX.md)–[CXII](ALFA_CXII.md) opisują próg (110.1) bez dolnej granicy odstępu.
- [x] **Pas przejścia.** [CXIII](ALFA_CXIII.md)–[CXIV](ALFA_CXIV.md) dają (114.1) przy (50.1).
- [x] **Gęstość wyjątków.** [CXV](ALFA_CXV.md)–[CXVII](ALFA_CXVII.md) dają (116.2), (116.4) i ograniczenie metody (107.5).
- [x] **Tempo na podciągu.** [CXVIII](ALFA_CXVIII.md)–[CXIX](ALFA_CXIX.md) rozszerzają (105.1) przy (118.1).
- [x] **Pełna granica na siatce CIX.** [CXX](ALFA_CXX.md)–[CXXVI](ALFA_CXXVI.md) omijają przeszkodę CXVII dzięki zmianie czasu i rozmiaru.
- [x] **Nieregularne wagi i grupy.** [CXXVII](ALFA_CXXVII.md)–[CXXXIII](ALFA_CXXXIII.md) dają dwie drogi do granicy, z (127.1) albo (130.1)–(130.2).
- [x] **Istnienie granicy.** [CXXXIV](ALFA_CXXXIV.md)–[CXXXVIII](ALFA_CXXXVIII.md) obejmują oba położenia maksimum, przypadki brzegowe i trzy przykłady.
- [x] **Przykład bez granicy.** [CXXXIX](ALFA_CXXXIX.md)–[CXL](ALFA_CXL.md) dają (139.1) i (140.1)–(140.4).
- [x] **Projekty A–D.** [CXLI](ALFA_CXLI.md)–[CXLVII](ALFA_CXLVII.md) obejmują (141.1), (142.1), (143.2), (144.2), (146.2) i przypadek (147.1).
- [x] **Projekty A–C.** [CXLVIII](ALFA_CXLVIII.md)–[CLV](ALFA_CLV.md) obejmują (151.1), (152.1), zejście i (155.1).
- [x] **Projekty CLVI–CLXVIII.** (157.1), (159.1), (161.1), (162.1) i (168.2).
- [x] **Projekty CLXIX–CLXXV.** (171.2), (174.1) i (175.1) bez (168.1).
- [x] **Projekty CLXXVI–CLXXIX.** (176.3), (177.1), (178.3) i warunek dodatniego brzegu.
- [x] **CLXXX–CLXXXIII.** (180.1), (181.1), (182.1) oraz certyfikat (183.1).
- [x] **Projekty CLXXXIV–CLXXXV.** Względna osłona na łuku i rozszerzenie do (185.1).
- [x] **Projekt A i lematy analityczne.** [CLXXXVIII](ALFA_CLXXXVIII.md) obejmuje trwały styk, [CXCIII](ALFA_CXCIII.md) poprawia (103.2).
- [x] **Projekt B.** [CXCII](ALFA_CXCII.md) obejmuje oba znaki przy (190.1).
- [x] **C w podanych klasach.** [CXCIV](ALFA_CXCIV.md)–[CXCVIII](ALFA_CXCVIII.md) obejmują test wymierny, jedną zmianę znaku oraz dowolny skok minimum przy jednej wadze.
- [x] **A5 i A7.** [CCVI](ALFA_CCVI.md)–[CCVIII](ALFA_CCVIII.md) dają (206.1) i (208.1)–(208.2) dla profilu.
- [x] **Przedział i przykłady w C.** [CCIX](ALFA_CCIX.md) i [CCX](ALFA_CCX.md) zawierają (209.1) i cztery dokładne minima.
- [x] **Projekty B i A6.** [CCXI](ALFA_CCXI.md)–[CCXIV](ALFA_CCXIV.md) rozszerzają klasy kosztów i liczności w podanych zakresach.
- [x] **Kontrola A i B.** [CCXVII](ALFA_CCXVII.md)–[CCXVIII](ALFA_CCXVIII.md), [CCXXIII](ALFA_CCXXIII.md) i [CCXXIV](ALFA_CCXXIV.md) zapisują zakresy i wyniki warunkowe.
- [x] **Redukcje C.** [CCXXI](ALFA_CCXXI.md)–[CCXXII](ALFA_CCXXII.md) obejmują dwa kierunki porównania oraz drugi poziom.
- [x] **Zakończenie A6 w zakresie planu.** [CCXXV](ALFA_CCXXV.md)–[CCXXVII](ALFA_CCXXVII.md) i [archiwum wyników](ARCHIWUM_A.md) z założeniami.
- [x] **C6 w (50.1).** [CCXXXVII](ALFA_CCXXXVII.md) podaje sposób wyznaczania progu z danych funkcji, do audytu.
- [x] **C7 przy zadeklarowanych porównaniach.** [CCXXXII](ALFA_CCXXXII.md) zestawia procedury i certyfikaty. Dla dowolnych danych wymiernych pozostają C4–C5.
- [x] **[Plan szczegółowy B](PLAN_ABC_PO_CXCVIII.md).** B1–B8 w zakresie projektu warunkowego do audytu.
- [ ] **Niezależna weryfikacja XVIII–CCXLVI.** Sprawdzić dowody na rzeczywistych drogach według listy niżej. Zaznaczyć poprawki i ich wpływ na każdy wniosek.

<a name="audyt"></a>
## Zależności i niezależny audyt G07

Zaznaczenia powyżej dotyczą zapisania argumentów. Każdy z poniższych punktów wymaga kontroli wykraczającej poza test na skończonym przykładzie.

| Co sprawdzić | Gdzie to wpływa na wynik |
|---|---|
| XX.2, skoki w obu kartach, rzeczywistość, granice w węzłach i norma Cauchy'ego dla malejącej soczewki. Szczególnie $\chi\asymp a\to0$ i odzyskanie pierwszej kolumny w końcu obcięcia. | W XX.1 odwracalność macierzy pierwszej wagi. W XXI §4 odwracalność macierzy pełnej na skończonej drodze z prawej strony. Oba zastosowania są potrzebne do ustalenia znaku. |
| XIX (19.3)–(19.7) dla ujemnego $a$, pion w zerze, przesunięcie $\varepsilon^5$, zbieżność theta i oba poziome odcinki. XX §§1–2, spadek fazy i odległość od $\Sigma$. | Wariacja poza oknami w XVIII §3 i błąd po normalizacji w (20.1), także przy rosnącej amplitudzie. |
| XXI §§2–4 i XXIV §5, podział zakresów, analityczność pełnej wagi i wybór $V$ przed $M_0$ przy $\theta\to1$. | Znak zewnętrzny (21.3), dodatniość czynnika odniesienia oraz kierunek nierówności H2 i H3. |
| XVIII §§1–2, pochodne progu H1 oraz ścisłe znaki dla małych rozmiarów i na dalekim ogonie. XXI §6, kolejność wyboru stałych przy zaokrągleniu. | Obie strony (21.1) używają H1 i H2. Do (21.1) nie jest potrzebne H3. |
| XXII, tożsamość (22.5), cztery graniczne węzły, wspólny czas $t$ i kompletność maksimum $b_r$. | H3 wchodzi dopiero przy przejściu od (22.6) do (22.7) dla pełnego $b_r$. |
| [XXV](ALFA_XXV.md), warunek w zerze, czynnik $\exp(\Delta L)$ i zapas między wagami w (24.3), także przy $\Delta<0$. | (25.1)–(25.4) dla klas spoza theta. W (25.4) trzeba zgodności pełnego modelu wiodącego obu wag. |
| [XXVI](ALFA_XXVI.md), deformacja od zera, (26.3) przy $\theta\to1$, ukośne półproste (26.4) i kontrola momentu stopnia $2p-2$. | Stała oszczędność procentowa dla pojedynczej wagi i liniowa skala różnicy po dodaniu drugiej. Ten krok nie jest przesłanką XXV. |
| [XXVII](ALFA_XXVII.md), argument dla słabego znaku, dwa przedziały i porównanie (27.7) przy $n=\lceil A r/\log\log r\rceil$. | Dolny współczynnik 1. Dla (27.8) potrzebny jest tylko lemat XXVII.2, niezależność w §5 i arytmetyka przedziałowa. |
| [XXVIII](ALFA_XXVIII.md), jednostajność (28.2)–(28.7), odstępy częstotliwości i kolejność wyboru $M,R$. | Osłona interpolacji (27.3) przy całkowitym $k\ge2$. |
| [XXIX](ALFA_XXIX.md), droga na kolejnej gałęzi, wniesienie pochodnych przed zwinięciem okręgu, (29.4) i znaki pierwszej wagi. | Zakres (29.1) dla skończonych sum. |
| [XXX](ALFA_XXX.md), gałąź (30.4), pochodna radialna, kąt karty oraz (30.8). [XXXI](ALFA_XXXI.md), dokładne momenty, spadek w (31.4) i błędy (31.8). | Przypadek $\varepsilon\to0$ przy $1<\lim p/q<2$. Szczególnie ważne jest rozdzielenie błędu względnego na krótkich wyjściach od osłony po normalizacji na pozostałej części. |
| [XXXII](ALFA_XXXII.md), odwrócenie po przedłużeniu (32.4), obrót promienia oraz kolejność wyboru $V,D,B_*$. | Powrót do wszystkich $t$ w (32.2) i granica 1. |
| [XXXIII](ALFA_XXXIII.md), obie możliwości dla $R_j$, odwrócenie bloku $A$ i rzędy w (33.6). | Dowód dolny przy niezerowej potędze niecałkowitej. Dotyczy też przypadków z zerem poprzedniego wrońskianu. |
| [XXXIV](ALFA_XXXIV.md), test Tody przy $k<1$, zmiana początku, zanik na obu pionach. [XXXV](ALFA_XXXV.md), zbieżność na pasach i pierwszy wyraz w zerze. | (34.2) potrzebne jest po obu stronach (34.1) i (35.1). Niezależny certyfikat (34.6) używa tylko §4 i ogólnych własności $SR_r$. |
| [XXXVI](ALFA_XXXVI.md), wyraz liniowy w (36.3), dwa zaokrąglenia w (36.6), kolejność wyboru długości pionów i przejście od (36.7) do (36.8). | Odwracalność macierzy odniesienia i współczynnik w (36.9). |
| [XXXVII](ALFA_XXXVII.md), znak przy obrocie obu brzegów, parabola dla $k=1/2$, deformacje zależne od $x$, jednostajność (37.6) przy zanikaniu przedziału. | Wariacja poza skokiem i jedna miara rzeczywista w (37.1). |
| [XXXVIII](ALFA_XXXVIII.md), znak odniesienia, błędy zależne od $p,\theta$ w (38.6), przejście do słabego znaku przy zerze, wspólne parametry w (38.9). | Minimum, pary rzędów i różnica minimów. Osobno sprawdzić arytmetykę całkowitą kongruencji w §6. |
| [XXXIX](ALFA_XXXIX.md), złożenie skal i nierówność (39.7). [XL](ALFA_XL.md), osłona (40.5), kąty, model zewnętrzny oraz operator na malejących dyskach. | (40.1) i rozszerzenie XLII §7. Wcześniejsza granica (32.1) ma osobny dowód. |
| [XLI](ALFA_XLI.md), przejście od odcięcia do drogi (31.4), powrót na pion (41.3), oddzielenie ostatniej wagi i wspólny znak odniesienia. | Drugi wiersz (41.1) oraz zakres $k\le k_c$ w pierwszym. |
| [XLII](ALFA_XLII.md), porządek stochastyczny i iloraz całek, przedłużenie gamma w §7. | Rozdzielić (42.8)–(42.10) od asymptotyki przy zmiennym parametrze i ujemnych węzłach. |
| [XLIII](ALFA_XLIII.md), niezerowy wyznacznik H1, obszary błędu i przesuwanie pasów o $2d$ oraz wiele okien przy $2Y<1$. | (43.1)–(43.2) wymagają H1 i H2, pierwsza współrzędna (43.5) także H3. |
| [XLIV](ALFA_XLIV.md), dobór odcięcia, przejście (44.5)–(44.6), odległość nowych dróg od łuku. | Górna granica (44.1). Sam przedział dla $\mathcal C(1/4)$ jest niezależny od tego przejścia. |
| [XLV](ALFA_XLV.md), arkusz na wyjściu, składanie skal i dokładność $o(h)$ przy końcu. | Poprawka w (45.1) wymaga też osłon operatorowych XL §3. |
| [XLVI](ALFA_XLVI.md), wyprowadzenie (46.6)–(46.8), płaskie reszty i rozbieżność faz. | Rozszerzenie XLIII na (46.1). Rachunek współczynników nie rozstrzyga H2 ani H3. |
| [XLVII](ALFA_XLVII.md), trzy okna, jedna macierz odniesienia, mieszane minory i jednostajność po $k$. | (47.1) i (47.2) wymagają też poprzednich osłon XLI i XXXVIII. (47.7)–(47.8) opisują progi skalarne. |
| [XLVIII](ALFA_XLVIII.md), błąd szeregu i ogona, kongruencja, znak przekątnej. | Skończone dolne granice zależą od XXI §1 i arytmetyki przedziałowej. Nie wymagają XLV. |
| [XLIX](ALFA_XLIX.md), zlewanie węzłów, osłony pochodnych w (49.4), wspólny kierunek kolumn w (49.10), wybór parzystości w (49.12). | (49.1) używa osłon (42.6) i argumentu XLII §7 dla małych różnic. Wariant stałego kosztu ma osobny dowód w §6. |
| [L](ALFA_L.md), osłona warstwy przy zerze, przejście do sąsiedniego indeksu, (50.4). | Potrzeba (47.5) wraz z błędami. Reguła (50.2) ma warunek na fazę i pas niepewności wokół liczb całkowitych. |
| [LI](ALFA_LI.md), jednostajność XLII §7 i (51.4) dla całej rodziny, również przy ograniczonym poziomie. | Używa XLIX §§1–3. Jedna niezerowa poprawka usuwa potrzebę rozdzielania faz z XLIX §5. |
| [LII](ALFA_LII.md)–[LIV](ALFA_LIV.md), dobór czasu, obie deformacje, pozostałe indeksy (54.3). | (54.1) zależy od XX.2, XXIII, XXXVI, XLIV. Porównanie (54.6) wymaga też XLI. |
| [LV](ALFA_LV.md), sumowanie przedziałów C++ i kontrola kongruencji w Pythonie. | Certyfikaty skończone, bez LVI–LIX. |
| [LVI](ALFA_LVI.md)–[LVIII](ALFA_LVIII.md), znak w (56.2), naprawa holomorficzności, zmienne końce w (57.4), krok fazy w (58.5). | (58.1) zależy od XX.2, XXIII, XXXIX, XL i XLV. |
| [LIX](ALFA_LIX.md), kontrola pochodnej po rozmiarze i po poziomie, dokładniejsza całka od końca. | (59.2) i (59.3) korzystają z LVI–LVIII. Błąd w samej (59.5) nie zmienia wcześniejszego (58.1). |
| [LX](ALFA_LX.md)–[LXII](ALFA_LXII.md), podstawienie (60.2), wybór $n+1$ wartości, osłona pochodnej amplitudy, separacja (61.6) i przypadek granicy czasu 0. | (61.2) i (62.1) zależą od LIII i XLIV, sama jednoznaczność z LX jest niezależna. |
| [LXIII](ALFA_LXIII.md)–[LXVI](ALFA_LXVI.md), obie orientacje, drugi obrót, bezwzględny błąd w (64.7), pochodne i zaokrąglenia w (65.3). | (63.2) i (65.3) zależą od XX.2, XXIII i wersji XL §3 przy małym $b$. Dodatkowo (66.1) wymaga LIX §4. |
| [LXVII](ALFA_LXVII.md), zlewanie środkowej grupy i znak po przestawieniu wierszy. [LXVIII](ALFA_LXVIII.md)–[LXX](ALFA_LXX.md), normy po podziale na pierścienie, obie karty, odwrócenie z nowym środkiem i wyraz kwadratowy (70.3). | (67.1) jest niezależne od analizy konturowej. (70.5) wymaga danych skalarnych z XXXIX, XLV, LVI i LXIII–LXIV oraz kontroli XX.2 i XXIII. |
| [LXXI](ALFA_LXXI.md)–[LXXIV](ALFA_LXXIV.md), test trzech czasów, wypukłość, błąd $o(h)$ w (72.3), faza $D_*$ i podciągi w (74.3). | Wybór poziomów i rozkłady dla XL.1 zależą od (70.5). (71.1) nie wymaga rozkładu faz. (74.3) wykorzystuje z LXXII jedynie osłony pochodnych. |
| [LXXV](ALFA_LXXV.md) i [LXXVI](ALFA_LXXVI.md), wspólna deformacja, zaokrąglenie fazy, wyłączenie małej różnicy przed szacowaniem wariacji i większe okno (76.4). | Rozszerzenie (61.2) i (76.2) zależą od LIII i LXI, niezależnie od (70.5). |
| [LXXVII](ALFA_LXXVII.md)–[LXXXI](ALFA_LXXXI.md), znak pochodnej przy stałej wadze, reszta (78.6), przedłużony kontur, rozdzielenie progów (80.4), unikanie zer (80.6) i wybór całkowitego rzędu. | (82.1)–(82.3) i (83.1) korzystają z wcześniejszych oszacowań LII–LIII i przejścia od znaku do minimum. Sama rekurencja (78.4) nie wymaga tych oszacowań. |
| [LXXXII](ALFA_LXXXII.md)–[LXXXV](ALFA_LXXXV.md), wybór podciągu, wzrost po połączeniu par, zapas na drugim progu i sumowanie bliskich środków. | (83.2) wymaga dodatkowo XXXVI–XXXVIII. (85.1) dotyczy osobnego rozszerzenia. Nie używamy go do wyznaczenia stałej par. |
| [LXXXVI](ALFA_LXXXVI.md)–[LXXXVIII](ALFA_LXXXVIII.md), malejące okno czasu, rozwinięcie maksimum po indeksach całkowitych, druga pochodna działania i ruch siodła. | Zależność (87.2) od (86.1) i wzoru (88.1) na stałą. Ewentualna luka na tym etapie nie unieważnia wyprowadzenia (83.1). |
| [LXXXIX](ALFA_LXXXIX.md)–[XCIII](ALFA_XCIII.md), przedłużenie (89.3), odcięcie w $x_\natural$, powrót (90.3), projekcja (91.2), dobór czasu (92.5) i dokładność $o(\beta^2)$ w (93.4). | Dodatni brzeg w (93.1) i profil przy dowolnych odstępach w (91.5) zależą od XX.2, XXIII i XC. Projekcja algebraiczna ma osobny dowód. |
| [XCIV](ALFA_XCIV.md)–[XCVI](ALFA_XCVI.md), osłona obwiedni, niezerowa pochodna w (95.4), uśrednienie faz i oszacowanie wyznacznika ze zsumowanymi masami. | (96.2) używa LXXXV §1–2, LIII i LXXIX. Nie korzysta z konturu XC ani z (93.1). |
| [XCVII](ALFA_XCVII.md)–[XCVIII](ALFA_XCVIII.md), dopasowanie pochodnej fazy modulo $2\pi$ i suma Gaussa z (98.2). | Równość 1 dla (97.1) wykorzystuje (95.2), argument po zaokrągleniu z XCVI i LIII, bez (95.7). |
| [XCIX](ALFA_XCIX.md)–[C](ALFA_C.md), porównanie dwóch podziałów, całkowitość po połączeniu grup, pion w $U_-$ oraz porównanie ze skokiem i (38.7). | (99.6)–(99.7) zależą od (93.1) i LXXVII. (100.1) używa dodatkowo XXXVI–XXXVIII i własnego rozdzielenia w C §2. |
| [CI](ALFA_CI.md) i [CIV](ALFA_CIV.md), (101.1)–(101.3), wybór $M^\circ$, rozdzielenie w $x_\natural$, (104.2) i usuwanie pionów. | Dają kontrolę wewnętrzną XC i C oraz wejścia do CV. Wymagają wcześniejszych osłon XXXVI, XXXVII i XLI. |
| [CII](ALFA_CII.md) i [CIII](ALFA_CIII.md), obcięcie do pasma, odwrotność po różniczkowaniu, pierwszy kontakt obróconego promienia. | (35.2) nie zależy od analizy macierzowej. Dopiero (103.4) korzysta z XCIII i XCIX. |
| [CV](ALFA_CV.md) i [CVI](ALFA_CVI.md), (105.3), (105.5), tłumienie skoku w czasie rzędu $r^{-\delta}$ i rozwinięcie (106.4). | (105.4) wymaga XCII–XCIII i CIV. Skalarne porównanie $M$ z $J$ w CVI pozostaje oddzielne. |
| [CVII](ALFA_CVII.md) i [CVIII](ALFA_CVIII.md), zmiana $q$ przy stałym środku, granica lokalnych ciągów, (108.2), (108.5) i teleskopowanie. | (107.5) wymaga (97.3) i (95.2), a (108.1) dodatkowo LIII, LXXIX, XX.2 i XXIII. |
| [CIX](ALFA_CIX.md), stacjonarność rzeczywistego indeksu, (109.6)–(109.7), brak granicy $\ell$ i warunek (109.3). | (109.4) korzysta z CVIII. W wariancie (109.3) dodatnia średnia zastępuje argument o okresie w CVII. |
| [CX](ALFA_CX.md)–[CXII](ALFA_CXII.md), jednostajność (110.7), (111.1) przy małym $m$, przejście między rozmiarami w (111.4). | CX wymaga XL dla małych różnic. W dolnej granicy CXI potrzebne są (42.6) i (49.3) na wewnętrznej skali $j$. |
| [CXIII](ALFA_CXIII.md)–[CXIV](ALFA_CXIV.md), sprzężenie macierzy na okręgach Airy'ego, nieograniczone drogi, pięć pochodnych. | (114.1) wymaga (113.1) i dokładnego (67.1). (47.5) bez pochodnych nie wystarcza. |
| [CXV](ALFA_CXV.md)–[CXVII](ALFA_CXVII.md), (115.2) z pochodnymi, wspólne środki, filtr (117.2). | (116.2) zależy od CVIII, (116.4) korzysta także z korelacji. (117.1) dotyczy tylko sum modelowych. |
| [CXVIII](ALFA_CXVIII.md)–[CXIX](ALFA_CXIX.md), cięcie przed zmianą drogi, skrócony skok, łączenie kart. | (119.1) używa CV, XCII, XCIII oraz (118.1), które może zawieść przy $\Gamma\le1$. |
| [CXX](ALFA_CXX.md)–[CXXVI](ALFA_CXXVI.md), iteracja Cauchy'ego, nieruchoma droga (122.4), wybór współczynnika i zmiana parzystości. | (121.2) wymaga LII–LIII, LXXIX oraz zgodności jądra XX.2 i XXIII z (126.2). CXX jest osobnym lematem. |
| [CXXVII](ALFA_CXXVII.md)–[CXXIX](ALFA_CXXIX.md), luka (127.4), całkowanie przez części (128.3), przeniesienie z krzywej na oś. | (127.2) wymaga (127.1), XCIV, CXX oraz CXXV–CXXVI. |
| [CXXX](ALFA_CXXX.md)–[CXXXIII](ALFA_CXXXIII.md), holomorficzność (131.2), koszt grupy w (131.5), interpolacja (132.5), pochodne boków (133.1). | (130.3) korzysta z (78.4), (78.5), CXX i rzeczywistych wyznaczników CXXV–CXXVI. Nie wymaga (128.4). |
| [CXXXIV](ALFA_CXXXIV.md)–[CXXXVIII](ALFA_CXXXVIII.md), liczenie tylko do kosztu $q$, pionowy wzrost (135.1), dobór $\delta$, ogon przy (137.1). | (134.3)–(134.4) wymagają LX i LXXIX. Przy $C_*=B_k>0$ dodatkowo XC–XCIII, przy zerze XCIX §2, XXXIII–XXXIV i LXXXI §4. |
| [CXXXIX](ALFA_CXXXIX.md)–[CXL](ALFA_CXL.md), rozdzielenie progów (139.2) przy remisie w zerze oraz osłona różnicy dróg po zsumowaniu grupy. | (139.1) korzysta z LXXIX, CXXXII–CXXXIII i CXXXVI §1. W (140.2) wystarczają dodatkowe wagi pojedyncze. |
| [CXLI](ALFA_CXLI.md)–[CXLII](ALFA_CXLII.md) i [CXLVII](ALFA_CXLVII.md) | Znak w (141.1) jest algebraiczny. W (142.1) skontrolować rozmiar $p_*+1$ również przy $p_*=r$. W (147.1) sprawdzić zachowanie odcięcia przy tym samym $r$. |
| [CXLIII](ALFA_CXLIII.md) | Koszt pionów i końców w (143.3), skok po odcięciu i dobór $d$ po ustaleniu zapasu. |
| [CXLIV](ALFA_CXLIV.md)–[CXLVI](ALFA_CXLVI.md) | Dwa zastosowania (145.1), iteracja przy stałym podniesieniu, zachowanie kosztu w (146.2) i zależności LXXIX, CXXV–CXXVI. |
| [CXLVIII](ALFA_CXLVIII.md)–[CLI](ALFA_CLI.md) i [CLV](ALFA_CLV.md) | Sprawdzić (148.2), wybór faz, krok dwa w CL, jednoczesne zamrożenie kart, normy przy (155.1). |
| [CLII](ALFA_CLII.md) | Reszta (36.2) przy nieskończoności, zanik na skoku, użycie profilu obciętego w CXIX. |
| [CLIII](ALFA_CLIII.md)–[CLIV](ALFA_CLIV.md) | Zera mianownika i znaki przy brzegu. Zastosowanie w (50.1) zależy od CXIV. |
| [CLVI](ALFA_CLVI.md)–[CLVIII](ALFA_CLVIII.md) | Zmiana pionu dla wpisów, przywracanie skoku, użycie profilu obciętego i porównanie odwrotności. |
| [CLIX](ALFA_CLIX.md) | Stała niezależna od szerokości bloku w (159.2) i wspólne odniesienie dla wcześniejszych bloków. |
| [CLX](ALFA_CLX.md)–[CLXII](ALFA_CLXII.md) | Pochodna wzdłuż progu, zapas siatki, pięć pochodnych w CXIII i (162.1). |
| [CLXIII](ALFA_CLXIII.md)–[CLXVIII](ALFA_CLXVIII.md) | Krzywizna obu siodeł, pion zależny od punktu, prostokąt zespolony, skok przy styku, wariacja i znak w (167.2), granica jądra w CLXVIII. |
| [CLXIX](ALFA_CLXIX.md)–[CLXXI](ALFA_CLXXI.md) | Wybór poziomu na łuku, sumowanie po odjęciu wierszy, przedział czasu przesunięty poza skok. |
| [CLXXII](ALFA_CLXXII.md)–[CLXXV](ALFA_CLXXV.md) | Nieparzystość szeregu przy nieskończoności, łuk zamiast środka pionu, zapas kąta i lewy bok w (174.1). |
| [CLXXVI](ALFA_CLXXVI.md)–[CLXXIX](ALFA_CLXXIX.md) | Pomiary całego bloku, odtworzenie danych Hermite’a, zmiana drogi i wybór czasów przy dodatnim brzegu. |
| [CLXXX](ALFA_CLXXX.md)–[CLXXXIII](ALFA_CLXXXIII.md) | Stałe w (180.1), przypadek tożsamościowy w (181.1), dokładne porównania, odtworzenie (183.2). |
| [CLXXXIV](ALFA_CLXXXIV.md)–[CLXXXV](ALFA_CLXXXV.md) | Wybór punktu po zaokrągleniu, osłona przez zera, wspólne przesunięcie listy i względny błąd (185.3). |
| [CLXXXVI](ALFA_CLXXXVI.md)–[CLXXXVIII](ALFA_CLXXXVIII.md) | Zmienny promień, dwa wybory maksimum, błąd mieszany w (188.2) przy fazie bliskiej $\pi$. |
| [CLXXXIX](ALFA_CLXXXIX.md) i [CXCIII](ALFA_CXCIII.md) | Filtr dużej pochodnej, cięcia (193.2), projekcja i cofnięcie filtra dla $o(A)$ węzłów. |
| [CXC](ALFA_CXC.md)–[CXCII](ALFA_CXCII.md) | Pochodne dokładnych progów, wspólna droga grup, odtworzenie amplitudy i błąd po sumowaniu. |
| [CXCIV](ALFA_CXCIV.md)–[CXCV](ALFA_CXCV.md) | Równości, krotności, otwarty brzeg oraz kryterium zakończenia (195.1). |
| [CXCVI](ALFA_CXCVI.md)–[CXCVIII](ALFA_CXCVIII.md) | Znak w (196.1), zanik stałej, oba końce prostej, koncentracja (197.5) i błędy certyfikatów. |
| [CXCIX](ALFA_CXCIX.md)–[CCIV](ALFA_CCIV.md) | Minimalne testy (200.1), koncentracja (201.2), ścisłość (202.2), porównania (204.2). |
| [CCV](ALFA_CCV.md) | Zależność od karty, koszt przesunięcia przy A1 oraz zakres odwrotności (205.3). |
| [CCVI](ALFA_CCVI.md)–[CCVIII](ALFA_CCVIII.md) | Dwa obroty po odcięciu, projekcja między podziałami, przesunięcie w pokryciu i obie granice. |
| [CCIX](ALFA_CCIX.md)–[CCX](ALFA_CCX.md) | Pochodna osobliwa w (209.3), efektywność szeregu oraz oba progi i ścisłość przy dwóch całkowaniach. |
| [CCXI](ALFA_CCXI.md)–[CCXIII](ALFA_CCXIII.md) | Czas regularny, (212.2) poza oknem, cena w (213.3) i skok przy remisie. |
| [CCXIV](ALFA_CCXIV.md) | Stopień wielomianu przybliżającego, norma w (214.3) i użycie CXXXVI. |
| [CCXV](ALFA_CCXV.md)–[CCXVI](ALFA_CCXVI.md) | Obrót promienia, (216.2) i przeniesienie błędu na testy w dwóch zmiennych. |
| [CCXVII](ALFA_CCXVII.md)–[CCXVIII](ALFA_CCXVIII.md) | Dane skalarne łuku, (217.1), kolejność promieni i znak w (218.2). |
| [CCXIX](ALFA_CCXIX.md)–[CCXX](ALFA_CCXX.md) | Wybór czasu na skończonej liście, przesunięcie zależne od pionu i krok (220.4). |
| [CCXXI](ALFA_CCXXI.md)–[CCXXII](ALFA_CCXXII.md) | Obie orientacje, krotności i porządkowanie zer w drugim poziomie. |
| [CCXXIII](ALFA_CCXXIII.md)–[CCXXIV](ALFA_CCXXIV.md) | Kontrola przy zaniku kąta oraz realizacja obu końców przez tę samą listę par. |
| [CCXXV](ALFA_CCXXV.md)–[CCXXVII](ALFA_CCXXVII.md) | Dwa łączniki (225.3), zachowanie argumentu ogona, (226.3), koszt odzyskania i wspólna macierz odniesienia w (227.1). |
| [CCXXVIII](ALFA_CCXXVIII.md)–[CCXXIX](ALFA_CCXXIX.md) | Niezależność funkcji, koszt logarytmów, usuwanie potęg w zerze, zliczanie dodatnich pierwiastków i zakres operacji dokładnych. |
| [CCXXX](ALFA_CCXXX.md)–[CCXXXII](ALFA_CCXXXII.md) | Znak dopełnienia, stała przesunięcia, (231.1)–(231.3), sąsiedztwo ułamków oraz przedziałowe znaki (232.1). |
| [CCXXXIII](ALFA_CCXXXIII.md)–[CCXXXVII](ALFA_CCXXXVII.md) | Zakończenie szukania kart i stałych, wspólne osłony dwóch pełnych dróg, prostokąt (235.1), koszt pięciu pochodnych, znaki i (237.1)–(237.4). |
| [CCXXXVIII](ALFA_CCXXXVIII.md)–[CCXLI](ALFA_CCXLI.md) | Krotności w (239.1), porażka w (239.4), usunięcie potęgi w (240.3), wybór kierunku i wspólnej granicy w (240.7), zakończenie testu (241.1). |
| [CCXLII](ALFA_CCXLII.md)–[CCXLVI](ALFA_CCXLVI.md) | Wspólny błąd (242.1), równoważność (243.2), znak w (243.3), oba kierunki (244.1), interpolacja i przybliżenie z CCXLV, specjalizacja i stałe w (246.3). |

**Odtwarzanie kontroli.** W katalogu tej strony uruchomić polecenia w Pythonie 3 bez opcji optymalizacji. Do pierwszych trzech potrzebne są mpmath i SymPy. Czwarty i szósty wymagają mpmath, siódmy SymPy. Piąty używa tylko liczb całkowitych. Ósmy korzysta z mpmath do zaproponowania mnożnika i sprawdza nierówności w arytmetyce całkowitej. Dziewiąty i dziesiąty wymagają mpmath. Dziesiąty importuje moduł ósmego. Jedenasty korzysta z mpmath i biblioteki standardowej. Dwunasty wymaga mpmath oraz SymPy, trzynasty mpmath. Czternasty wymaga mpmath, piętnasty SymPy i mpmath, szesnasty mpmath oraz pliku trzynastego w tym samym katalogu. Siedemnasty wymaga wyłącznie biblioteki standardowej. Testy LII–LIV, LVI–LIX i LXIII–LXVI wymagają mpmath, testy LX–LXII, LXVII–LXIX i LXX–LXXIV wymagają mpmath i SymPy, test LXXV–LXXVI wymaga mpmath. Do [LV](ALFA_LV.md) potrzebne są również C++17, OpenMP, GMP i GMPXX. Ostatnie trzy polecenia należy wykonać w kolejności z listy, korzystając ze świeżo obliczonych przedziałów. Wśród sześciu nowych skryptów LXXVII–LXXXVIII test rekurencji i weryfikator LXXXII wymagają tylko biblioteki standardowej. Pozostałe wymagają mpmath. Plik check_alfa_lxxvii_lxxx.py musi być w tym samym katalogu. Wśród testów LXXXIX–C skrypty dla konturu XC i sumy XCVIII wymagają NumPy. Test XCIV–XCVI korzysta z mpmath i modułu LXXVII–LXXX. XCI i C używają tylko biblioteki standardowej oraz w przypadku C weryfikatora LXXXII. CI wymaga mpmath, CII wymaga SymPy, CVI wymaga mpmath, SymPy, NumPy oraz modułów verify_alfa_lxxxii.py i check_alfa_lxxxix_xc.py. CVII–CIX używa NumPy i mpmath. Skrypt CX wymaga SymPy, CXIII wymaga mpmath i SymPy, CXV wymaga NumPy i mpmath, CXIX wymaga mpmath. CXX, CXXV, CXXXII oraz CXXXV wymagają mpmath, CXXIII wymaga NumPy, a CXXVII wymaga NumPy i SciPy. CXL używa biblioteki standardowej. CXLI wymaga SymPy, CXLIII używa tylko biblioteki standardowej. Nowe skrypty dla CLXXV, CLXXVIII, CLXXX i CLXXXV korzystają łącznie z mpmath i SymPy. Dla CLXXXVIII i CXCII potrzebny jest mpmath, dla CLXXXIX także SymPy. CXCIV i CXCVI korzystają z SymPy oraz biblioteki standardowej.

~~~bash
python3 check_alfa_xviii.py
python3 check_alfa_xix_xxii.py
python3 check_alfa_xxiii_xxvi.py
python3 check_alfa_xxvii_xxix.py
python3 verify_alfa_xxvii_r100.py
python3 check_alfa_xxx_xxxii.py
python3 check_alfa_xxxiii_xxxv.py
python3 verify_alfa_xxxiv_r101.py
python3 check_alfa_xxxvi_xxxviii.py
python3 verify_alfa_xxxviii.py
python3 check_alfa_xxxix_xliii.py
python3 check_alfa_xliv_xlvi.py
python3 check_alfa_xlvii.py
python3 verify_alfa_xlviii.py
python3 check_alfa_xlix.py
python3 check_alfa_l.py
python3 check_alfa_li.py
python3 check_alfa_lii_liv.py
python3 check_alfa_lvi_lviii.py
python3 check_alfa_lx_lxii.py
python3 check_alfa_lxiii_lxv.py
python3 check_alfa_lxvii_lxix.py
python3 check_alfa_lxx_lxxii.py
python3 check_alfa_lxxv_lxxvi.py
python3 check_alfa_lxxvii_lxxx.py
python3 check_alfa_lxxviii.py
python3 check_alfa_lxxxi_lxxxv.py
python3 verify_alfa_lxxxii.py
python3 check_alfa_lxxxvi_lxxxvii.py
python3 check_alfa_lxxxviii.py
python3 check_alfa_lxxxix_xc.py
python3 check_alfa_xci.py
python3 check_alfa_xciv_xcvi.py
python3 check_alfa_xcvii_xcviii.py
python3 check_alfa_c.py
python3 check_alfa_ci.py
python3 check_alfa_cii.py
python3 check_alfa_cvi.py
python3 check_alfa_cvii_cviii.py
python3 check_alfa_cx.py
python3 check_alfa_cxiii.py
python3 check_alfa_cxv.py
python3 check_alfa_cxix.py
python3 check_alfa_cxx.py
python3 check_alfa_cxxiii.py
python3 check_alfa_cxxv.py
python3 check_alfa_cxxvii.py
python3 check_alfa_cxxxii.py
python3 check_alfa_cxxxv.py
python3 check_alfa_cxl.py
python3 check_alfa_cxli.py
python3 check_alfa_cxliii.py
python3 check_alfa_cxlviii.py
python3 check_alfa_cl.py
python3 check_alfa_cliv.py
python3 check_alfa_clvi.py
python3 check_alfa_clix.py
python3 check_alfa_clxi.py
python3 check_alfa_clxxv.py
python3 check_alfa_clxxviii.py
python3 check_alfa_clxxx.py
python3 check_alfa_clxxxv.py
python3 check_alfa_clxxxviii.py
python3 check_alfa_clxxxix.py
python3 check_alfa_cxcii.py
python3 check_alfa_cxciv.py
python3 check_alfa_cxcvi.py
python3 check_alfa_cc.py
python3 check_alfa_ccv.py
python3 check_alfa_ccx.py
python3 check_alfa_ccxiii.py
python3 check_alfa_ccxvi.py
python3 check_alfa_ccxx.py
python3 check_alfa_ccxxii.py
python3 check_alfa_ccxxiv.py
python3 check_alfa_ccxxv.py
g++ -O3 -std=c++17 -fopenmp moments_lv.cpp -lgmpxx -lgmp -o moments_lv
./moments_lv > moments_lv.tmp
python3 verify_alfa_lv.py
~~~

Drugi skrypt sprawdza m.in. porównawczą krzywą skalarną $\Re C(A)=0$ dla $k=3/2,5/2$, całkę na promieniu, orientacje łączników na przykładzie meromorficznym, cztery skoki Airy'ego, model z dokładnymi momentami przy zerowych parametrach, współczynnik H3, 51 054 kombinacje zaokrągleń i przepływ (22.5) dla $i=1,\ldots,4$. Trzeci sprawdza orientacje i znaki, oszacowanie na przykładzie dwóch bliskich łuków, całkę (24.1), cztery zestawy parametrów dla (24.3) i (25.5), współczynniki (25.8) oraz odejmowanie wielomianu dla $\exp(-\exp(t^2))$ i cztery momenty na ukośnych półprostych dla jawnej transformaty. Są to kontrole rachunkowe. Nie dostarczają progu asymptotycznego ani certyfikatu znaków pełnej theta.

Czwarty skrypt porównuje (27.6) z rekurencją Taylora, sprawdza orientację i skalę (28.5) oraz przejście na drugi brzeg w (29.4). Dla przykładowych sum skończonych przy $r=2000,20000$ wąskie okno $h=0{,}35$ jeszcze nie oddziela pojedynczej częstotliwości. Przy $h=1$ kontrolowana jest już suma modułów pozostałych wkładów. To pokazuje ograniczenie prób wyznaczenia progu z samej asymptotyki. Piąty skrypt potwierdza 100 ścisłych zmian znaku w 101 punktach dla (27.8). Nie daje górnej granicy w tym rzędzie.

Szósty skrypt porównuje (30.4) z całką Stieltjesa, odtwarza poziomicę, kontroluje (30.8), drogę siodłową i oba przedłużenia. Siódmy sprawdza 27 tożsamości silniowych, 20 przykładów lokalnych z obiema możliwościami dla ostatniego niezerowego minoru oraz m.in. wymierne osłony z XXXV §2. Ósmy potwierdza nieosobliwość bloku rozmiaru 100 przy $m=198$ w (34.6).

Dziewiąty sprawdza rachunek luki, orientację skoku na modelu z oboma znakami i ze znikającym skokiem, parabolę, krzywiznę i parzystość. Dziesiąty weryfikuje pięć ujemnych podpisanych wyznaczników przy zerze z XXXVIII §6. Testy skończone nie weryfikują jednostajności granic.

[Jedenasty skrypt](check_alfa_xxxix_xliii.py) sprawdza m.in. skalę końców, przeszkodę dla szeregu, współczynniki Sry, 1372 dokładne porównania całkowite, 132 porównania numeryczne wrońskianów oraz pola z (43.1)–(43.2). [Zakres kontroli i zależności](AUDYT_1_8.md).

[Dwunasty skrypt](check_alfa_xliv_xlvi.py) sprawdza wymiernie $0.267552<\mathcal C(1/4)<0.267553$ oraz pięć ścisłych znaków w (46.8). Numerycznie sprawdza koszty na drogach, zmianę wykładnika w modelu (30.1) oraz rozwinięcie fazy przy $d=1/4,2$.

[Trzynasty skrypt](check_alfa_xlvii.py) porównuje 1440 wyznaczników trzech okien z (47.5) dla jądra modelowego i sprawdza znaki oraz graniczną zmianę skali.

[XLVIII](verify_alfa_xlviii.py) potwierdza sześć ujemnych znaków. [XLIX](check_alfa_xlix.py) obejmuje 84 dokładne porównania wyznaczników, 18 wymiernych kontroli (49.5) oraz 90 numerycznych rozkładów całki. [L](check_alfa_l.py) sprawdza 44 800 przypadków wymiernych, 4752 wybory poziomu w modelu i 1728 porównań przy brzegu. [LI](check_alfa_li.py) sprawdza 2048 przypadków dopełnień i parzystości oraz 152 przypadki modelu skalarnego.

[LII–LIV](check_alfa_lii_liv.py) sprawdza pochodne, fazy i zaokrąglenia w modelu. [LVI–LIX](check_alfa_lvi_lviii.py) sprawdza tożsamość z ruchomym końcem na przykładach oraz geometrię i pochodne w modelu. [LV](ALFA_LV.md) wykorzystuje ścisłe przedziały z [C++](moments_lv.cpp) i [weryfikator](verify_alfa_lv.py).

[LX–LXII](check_alfa_lx_lxii.py) sprawdza dokładnie 20 współczynników w (60.2), a numerycznie pochodne, luki i wybór z pominięciem zer. [LXIII–LXVI](check_alfa_lxiii_lxv.py) porównuje modele siodeł, pochodne, trzy rozmiary i następną poprawkę. Są to kontrole rachunkowe bez sprawdzenia oszacowań operatorowych.

[LXVII–LXIX](check_alfa_lxvii_lxix.py) obejmuje dokładne tożsamości Tody, kontrprzykład, całki Szegő i amplitudy. [LXX–LXXIV](check_alfa_lxx_lxxii.py) sprawdza małe wyznaczniki, krzywiznę i rozkłady na siatce torusa. [LXXV–LXXVI](check_alfa_lxxv_lxxvi.py) sprawdza rozkład różnicy, dobór fazy i skale. Dane syntetyczne sprawdzają wnioski z modelu. Nie potwierdzają równomierności rzeczywistych faz ani progu początkowego.

[Weryfikator LXXXII](verify_alfa_lxxxii.py) zamyka na liczbach wymiernych przedziały z (82.5) i progi LXXXIII. [Test LXXXVIII](check_alfa_lxxxviii.py) porównuje dwie reprezentacje drugiego wyrazu działania dla czterech par parametrów. To kontrola numeryczna.

[Kontur XC](check_alfa_lxxxix_xc.py) sprawdza numerycznie 54 siodła dla dokładnego potencjału. [Projekcja XCI](check_alfa_xci.py) działa na liczbach wymiernych. [Test XCIV–XCVI](check_alfa_xciv_xcvi.py) kontroluje pochodne, średnie faz i wykładniki błędów. [Suma XCVIII](check_alfa_xcvii_xcviii.py) obejmuje 90 modeli rezonansu. [Weryfikator C](check_alfa_c.py) potwierdza przedziały parametrów w przykładzie (100.2).

**Kontrole CI–CIX.** [Model momentów](check_alfa_ci.py) sprawdza ortogonalność i znak mieszany. [Pochodne](check_alfa_cii.py) obejmują 80 dokładnych iloczynów trójkątnych. [Przykład krytyczny](check_alfa_cvi.py) sprawdza współczynniki i przedział $D_*$. [Fazy i wyznacznik](check_alfa_cvii_cviii.py) obejmują 3272 wzorce, 64 przypadki skończonej pamięci, 12 sum i 5 modeli dwóch skupień. Dodatkowo sprawdzono 81 siodeł przy $k_c$ i 12 modeli zmiennego kosztu. Te testy nie przesądzają o jednostajności osłon.

**Kontrole CX–CXIX.** [Algebra](check_alfa_cx.py) obejmuje 70 kroków na resztach i 28 dokładnych wrońskianów. [Trzy okna](check_alfa_cxiii.py) obejmują tożsamość operatorową, 180 wyznaczników modelu i 27 testów punktów krytycznych. [Fazy](check_alfa_cxv.py) sprawdzają 9 pochodnych na kartach granicznych, 9 średnich oraz 3 sumy po filtracji. [Odcięcie](check_alfa_cxix.py) obejmuje 768 dokładnych porównań wykładników i 12 próbek profilu. Te kontrole nie wyznaczają rzędu początkowego.

**Kontrole CXX–CXL.** [CXX](check_alfa_cxx.py) sprawdza 20 tożsamości i 60 pochodnych przy dużej wariacji, [CXXIII](check_alfa_cxxiii.py) 12 odzyskanych współczynników i 36 sum zespolonych. [CXXV](check_alfa_cxxv.py) obejmuje 2001 dokładnych zaokrągleń i 372 wyznaczniki modelowe. [CXXVII](check_alfa_cxxvii.py) sprawdza 199 999 odstępów i 160 całkowań przez części. [CXXXII](check_alfa_cxxxii.py) obejmuje 54 momenty, 486 warunków zerowych i 3 tożsamości z funkcjami wykładniczymi. [CXXXV](check_alfa_cxxxv.py) sprawdza 60 próbek wzrostu, 200 par i 55 oszacowań na podciągu. [CXL](check_alfa_cxl.py) obejmuje 2783 porównania profilu, 11 testów skali i 5 częstości. To testy składowych argumentu. Nie weryfikują wszystkich dużych wyznaczników.

**Kontrola po CCXXIV.** Przeszły poprzednie 72 skrypty i generator C++ oraz cztery nowe skrypty. [CCXVI](check_alfa_ccxvi.py) porównuje reprezentacje ogona w 12 próbach. [CCXX](check_alfa_ccxx.py) sprawdza 21 pionów, 4 siatki i 12 kompensacji fazy w modelu. [CCXXII](check_alfa_ccxxii.py) weryfikuje 8 minimów, 5 tożsamości i 12 form drugiego poziomu. [CCXXIV](check_alfa_ccxxiv.py) sprawdza 9 par końców przedziałów w 27 009 obliczeniach profilu. Testy modeli nie rozstrzygają osłon całkowych.

**Kontrola po CCXLVI.** `python3 certify_alfa_ccxliii.py` odtwarza 33 sprawdzenia masy i mianownika, 21 testów współczynników z (243.3), siedem minimów z tabeli, przypadki ujemnej potęgi, niedostatecznego budżetu i dwa znane dokładne styki. `python3 check_alfa_ccxlvi.py` sprawdza interpolację w dwóch punktach algebraicznych i na krzywej $Y=X$, obie orientacje, 20 postaci Hankela i liczbę wspólnych stałych do $M=100$. Wymagany jest SymPy i poprzedni certyfikator CCXLI. Próby lokalne nie zastępują audytu argumentu istnienia w CCXLV ani twierdzenia o stopniu przestępności w CCXLVI.

**Kontrola po CCXLI.** Polecenia `python3 check_alfa_c45.py` i `python3 certify_alfa_ccxli.py` wymagają SymPy. Odtworzono pięć testów całej półosi oraz ujemny punkt w (238.3), 35 wyznaczników dla rzędów 3–9, 56 sprawdzeń krotności na formalnych danych, 48 sprawdzeń znaku i kofaktora z (239.4), 135 współczynników z (240.3) oraz przykład z CCXL §6. Drugi program zweryfikował też rozróżnienie między brakiem decyzji przy limicie 0 a minimum 1 przy limicie 1. Nie implementowano pełnej konstrukcji z (239.3) ani ogólnego wyszukiwania kierunku i osłony (240.7).

**Kontrola po CCXXXVII.** Polecenie `python3 check_alfa_c6.py` wymaga mpmath. Wykonano 1681 testów (237.1), 46 sprawdzeń końcowych osłon i 80 zaokrągleń. Sprawdzono 349524 słowa w rozwinięciu Fredholma, 21 współczynników Leibniza i numerycznie 18 tożsamości całkowych oraz 72 zestawy parametrów siodła. Ponowiono 10 skryptów dla XVIII, XIX–XXII, XXIII–XXVI, XXXIII–XXXV, XXXVI–XXXVIII, XXXIX–XLIII, XLVII, L, CXIII oraz CXLI. Cały algorytm wyznaczania stałych konturowych pozostaje do implementacji i audytu.

**Kontrola po CCXXXII.** [Nowy skrypt](check_alfa_c_228_232.js) uruchomiono w V8. Sprawdzono 138 znaków w (232.1), wliczając ostatnie wiersze z jednym sprawdzeniem, oraz 11 przykładów CXCVIII. Wyniki powtórzono przy innym odcięciu i precyzji. Pomocniczo sprawdzono 540 współczynników, 675 przykładów wielomianowych, 12 prób rozwinięcia (230.5) i 2420 próbek nierówności lokalnych. W tym etapie nie ponawiano zestawu Python i C++. Do odtworzenia nowego testu w Node.js można użyć

~~~bash
node check_alfa_c_228_232.js
~~~

**Kontrola po CCXXVII.** Ponownie przeszło 76 skryptów i [nowy test](check_alfa_ccxxv.py), a generator C++ odtworzył identyczny plik. Test sprawdza 88 równości liczbowych i cztery różnice całek z łącznikami w modelu $A_0$ z LII. Największy błąd względny w tych czterech próbach wyniósł poniżej $1.4\cdot10^{-30}$. Sprawdzono cztery skale interpolacji, 18 zaokrągleń położeń i osiem wartości profilu z karą, liczonych dla przybliżenia $u_n=n$. Nie testowano tą metodą znaków wyznaczników dla wszystkich dużych rzędów.

**Kontrola po CCXIV.** Ponownie przeszło 70 wcześniejszych skryptów i generator C++. [Test CCX](check_alfa_ccx.py) sprawdza rachunek symboliczny, przedziały na liczbach wymiernych i cztery przykłady. [Test CCXIII](check_alfa_ccxiii.py) sprawdza lokalne tożsamości, zmianę zwycięzcy, sytuację z CCXI §4 i interpolację w środkach z CCXIV. Łącznie 72 skrypty. Kontrole nie są weryfikacją wszystkich dowodów analitycznych.

**Kontrola po CCV.** Skrypt check_alfa_ccv.py wykorzystuje SymPy do sprawdzenia obu kierunków osłony interpolacyjnej na trzech przykładach. Nowy skrypt check_alfa_cc.py wymaga SymPy, modułów CXCIV i CXCVI oraz tabeli CXCVIII. Przeszedł razem z pięcioma ponowionymi skryptami dla CXLI, LXVII–LXIX, CLXXX, CXCIV i CXCVI. W tamtej iteracji nie powtarzano całego zestawu.

**Kontrole etapów XVIII–CXCVIII obejmują 68 skryptów Pythona i generator C++.** Ponownie uruchomiono 63 wcześniejsze skrypty i odtworzono przedziały LV. Przeszło też pięć nowych skryptów. [Test A](check_alfa_clxxxviii.py), [filtr](check_alfa_clxxxix.py) i [test B](check_alfa_cxcii.py) sprawdzają modele i rachunki pomocnicze. [Test znaku](check_alfa_cxciv.py) oraz [certyfikaty](check_alfa_cxcvi.py) dotyczą C. Testy nie zastępują dowodów przejść asymptotycznych ani niezależnej recenzji.

<a name="koniec"></a>
## Kiedy kończymy

**Matematyczną część G07** zamykamy, gdy dla jawnie wskazanych klas potrafimy przejść od warunków na funkcję do następujących trzech wyników.

W klasie [CXXXIV](ALFA_CXXXIV.md) projekt ustala granicę górną poprawki i kryterium jej zbieżności. Gdy poprawka ma granicę, wynika stąd $m_f(r)/r\to2$. Jeżeli $C_*=0$, skala $r/\log r$ ma zerowy współczynnik. W tej ogólności nie wyznaczyliśmy jeszcze pierwszego niezerowego wyrazu. Lista poniżej dotyczy całego G07. [CXCII](ALFA_CXCII.md) rozstrzyga skalę w klasie (190.1) przy (91.5), w tym przy zanikającym profilu. [CXCVII](ALFA_CXCVII.md) wyjaśnia, dlaczego dokładne minimum musi zależeć od dalszych danych funkcji.

- [ ] Znamy współczynnik wzrostu $C_f$ i zakres parametrów, w którym obowiązuje.
- [ ] Mamy wspólne równanie lub rodzinę równań określających skalę i główny wyraz deficytu, z uzasadnieniem zmian skali.
- [ ] Niezależne dolne i górne oszacowania dają zgodny wynik dla rzeczywistego $m_f(r)$ z kontrolą reszty. Każda otwarta przesłanka jest wskazana przy zależnym od niej wniosku.

**Cały program** obejmuje także odtwarzalne przykłady z G08, audyt i formalizację z G09 oraz opracowanie z G10. Kolejny rekord liczbowy sam w sobie nie zamyka G07.

**Oddzielne projekty** to silna hipoteza dla dwóch składników i pełnej theta przy $\alpha=1$ oraz dodatniość $D(n,r)$ i RH. Ich rozwiązanie nie jest warunkiem ukończenia teorii deficytu. G11 w tym planie oznacza kolejność prac.

<a name="zrodla"></a>
<details>
<summary><strong>Wyniki kontrolne i źródła do audytu</strong></summary>

W PR #241 są plan, mapa oraz Alfy XVIII–CCXLVI z testami. Części do XVII włącznie są odrębnymi notatkami projektu.

| Źródło | Co odszukać |
|---|---|
| Regularizacja G00–G08 | G00.1, G02.1, G03.1 i G03.T, G04.1 i G04.3, G05-E1a i G05-E2. Poza theta przykład G08.1 daje $m_f(2)=1$. |
| Alfa II–VI | Alfa II, P7–P10, oraz III, rozdz. 1–9, zawierają argumenty dla pełnej sumy i pary przy $\alpha=1$, do audytu. Tabela VI obejmuje rzędy 1–81, w tym $m_\Phi(5)=1$. |
| Alfa VII–X | Przy $\alpha=1/2$ i $r=3$ para wymaga 4 całkowań, pełna suma 0. Przy $\alpha=3/2$ i $r=100$ odpowiednio 201 i 120. To obala wersję z różnicą do 2 dla wszystkich wykładników i rzędów. Przypadek $\alpha=1$ pozostaje osobnym pytaniem. |
| Alfa XI–XIV | W XIII §12 dla $\alpha=3/2$ potrzeba 35 składników do odtworzenia minimów 1–136 jedną sumą przy dwóch pierwszych wagach 1 i dalszych w $[0,2]$. Asymptotyczny koszt przy błędzie do 2 zależy od S1–S4. Koszt błędu 0 i 1 w ogólności pozostaje otwarty. |
| Alfa XV–XVI | XV.1 i XV §14 opisują klasę wieloczynnikową i testy poza theta. XVI rozdziela znaki przy zerze i we wnętrzu. |
| Alfa XVII §1–4 | Dla $g(r)=m_f(r)-b_r$, gdzie $b_r$ jest dolną granicą z początku półosi, H1–H2 dają $g(r)=O(\log r)$. Przy dodatkowym H3 dochodzi rozkład graniczny różnicy na skali $\log r$. |
| Alfa XVII §5–6 | Pełna suma przy $\alpha=3/2$. Minima 1–136 z XIII, 137–180 z XVI, 181–218 z XVII. Przy $r=214$ brzeg daje 269, minimum 286. Przy $r=218$ minimum wynosi 289. Dla $r=230$ wiadomo tylko, że potrzeba co najmniej 309 całkowań. |
| [Alfa XVIII](ALFA_XVIII.md) · [Testy](check_alfa_xviii.py) | §1 sprawdza model, §2 dwa obszary dodatniości, §§3–4 dają redukcję warunkową, §5 listę braków, §6 normalizację i początek konturu. |
| [XIX](ALFA_XIX.md) i [XX](ALFA_XX.md) | Dowody do audytu. Od pełnej transformaty do (20.1) bez obcięcia poszczególnych momentów i bez założenia odwracalności bloku $p-1$. |
| [XXI](ALFA_XXI.md) i [XXII](ALFA_XXII.md) · [Testy](check_alfa_xix_xxii.py) | Dla ustalonych połówek od $3/2$ projekt dowodu (21.1)–(21.2) oraz (22.1)–(22.2). Dla $k=3/2$ średnia różnica do rzędu $R$ wynosi według tego argumentu $(3Y/2)(\log R-\log\log R)+O(1)$. |
| [XXIII](ALFA_XXIII.md) i [XXIV](ALFA_XXIV.md) | Uzupełnienia analityczne do XX.2, (19.4) oraz podziału XXI §1. |
| [XXV](ALFA_XXV.md) i [XXVI](ALFA_XXVI.md) · [Testy](check_alfa_xxiii_xxvi.py) | Dwie podklasy G06. Różne mechanizmy górnej granicy. Dla $k=2$ przykład z jedną i dwiema wagami jest w XXVI §4. |
| [XXVII](ALFA_XXVII.md), [XXVIII](ALFA_XXVIII.md) i [XXIX](ALFA_XXIX.md) · [Testy](check_alfa_xxvii_xxix.py) | Dolna granica przez interpolację i zmiany znaku. [Świadek rzędu 100](verify_alfa_xxvii_r100.py) dotyczy jednej wagi przy $k=2$. |
| [XXX](ALFA_XXX.md), [XXXI](ALFA_XXXI.md) i [XXXII](ALFA_XXXII.md) · [Testy](check_alfa_xxx_xxxii.py) | Geometria dla $1<\lambda<2$ i współczynnik 1 dla pojedynczej wagi przy całkowitym $k\ge2$. |
| [XXXIII](ALFA_XXXIII.md), [XXXIV](ALFA_XXXIV.md) i [XXXV](ALFA_XXXV.md) · [Testy](check_alfa_xxxiii_xxxv.py) | Wyraz niecałkowity przy zerze. Współczynnik 2 dla (34.1), (35.1) i [certyfikat dla $r=101$](verify_alfa_xxxiv_r101.py). |
| [XXXVI](ALFA_XXXVI.md), [XXXVII](ALFA_XXXVII.md) i [XXXVIII](ALFA_XXXVIII.md) · [Testy](check_alfa_xxxvi_xxxviii.py) | Nadwyżka ponad $2r$, pary rzędów i porównanie theta. [Pięć świadków](verify_alfa_xxxviii.py) dla jednej wagi. |
| [XXXIX](ALFA_XXXIX.md) i [XL](ALFA_XL.md) | Zbliżające się końce łuku, (39.9), pion siodłowy i znak oszczędności w (40.1). |
| [XLI](ALFA_XLI.md) | Małe potęgi, ostatnia waga, przeszkoda (41.6) i stała w (41.9). |
| [XLII](ALFA_XLII.md) | Wielomiany przy $k=1$, próg (42.1), przypadek bez całkowań (42.8), dokładny test (42.9) i klasyfikacja (42.11). |
| [XLIII](ALFA_XLIII.md) · [Kontrole XXXIX–XLIII](check_alfa_xxxix_xliii.py) | Częstość ustalonego błędu, okna równych minimów i rozkład wspólny. |
| [XLIV](ALFA_XLIV.md) | Jawne ograniczenie dla szeregów poniżej połowy i rachunek dla $k=1/4$. |
| [XLV](ALFA_XLV.md) | Wystarczający poziom (45.1), próg metody (45.7). |
| [XLVI](ALFA_XLVI.md) · [Kontrole XLIV–XLVI](check_alfa_xliv_xlvi.py) | Niezależność współczynników faz do czwartego rzędu, także przy (46.1). |
| [XLVII](ALFA_XLVII.md) · [Testy](check_alfa_xlvii.py) | Jednostajny wzór dla ustalonej sumy skończonej i zmiennego wykładnika w otoczeniu $k_c$. |
| [XLVIII](ALFA_XLVIII.md) · [Weryfikator](verify_alfa_xlviii.py) | Sześć dolnych granic dla jednej wagi przy $k=2$. |
| [XLIX](ALFA_XLIX.md) · [Testy](check_alfa_xlix.py) | Ustalony wielomian dowolnego stopnia przy $k=1$. |
| [L](ALFA_L.md) · [Testy](check_alfa_l.py) | Wybór poziomu przy ograniczonej różnicy progów. |
| [LI](ALFA_LI.md) · [Testy](check_alfa_li.py) | Przejście do węzła wyjątkowego i dwa różne tempa zaniku kosztu. |
| [LII](ALFA_LII.md), [LIII](ALFA_LIII.md), [LIV](ALFA_LIV.md) · [Testy](check_alfa_lii_liv.py) | Pełna theta przy $0<k<1/2$ i koszt obcięcia. |
| [LV](ALFA_LV.md) · [Całki](moments_lv.cpp) · [Znaki](verify_alfa_lv.py) | Kwadratowa liczba operacji w sprawdzeniu kongruencji, do rzędu 552. |
| [LVI](ALFA_LVI.md), [LVII](ALFA_LVII.md), [LVIII](ALFA_LVIII.md), [LIX](ALFA_LIX.md) · [Testy](check_alfa_lvi_lviii.py) | Próg dla $e^{-e^{t^2}}$, współczynnik i osłona błędu do kontroli. |
| [LX](ALFA_LX.md), [LXI](ALFA_LXI.md), [LXII](ALFA_LXII.md) · [Testy](check_alfa_lx_lxii.py) | Jedno maksimum, warunek rozdzielenia i brak granicy przy dużych lukach. |
| [LXIII](ALFA_LXIII.md), [LXIV](ALFA_LXIV.md), [LXV](ALFA_LXV.md), [LXVI](ALFA_LXVI.md) · [Testy](check_alfa_lxiii_lxv.py) | Potęgi całkowite dla jednej wagi, próg z amplitudą i dokładniejsza poprawka. |
| [LXVII](ALFA_LXVII.md), [LXVIII](ALFA_LXVIII.md), [LXIX](ALFA_LXIX.md) · [Testy](check_alfa_lxvii_lxix.py) | Zera niższych rzędów i wewnętrzny audyt macierzy odniesienia. |
| [LXX](ALFA_LXX.md), [LXXI](ALFA_LXXI.md), [LXXII](ALFA_LXXII.md), [LXXIII](ALFA_LXXIII.md), [LXXIV](ALFA_LXXIV.md) · [Testy](check_alfa_lxx_lxxii.py) | Przesunięcie czasu, test wypukły, statystyki, porównanie dwóch funkcji i reguła w zerze. |
| [LXXV](ALFA_LXXV.md), [LXXVI](ALFA_LXXVI.md) · [Testy](check_alfa_lxxv_lxxvi.py) | Oddzielone pary i próg kasowania. |
| [LXXVII](ALFA_LXXVII.md), [LXXVIII](ALFA_LXXVIII.md) · [Test rekurencji](check_alfa_lxxviii.py) | Profil pojedynczej wagi i pomiar kasowania w grupie. |
| [LXXIX](ALFA_LXXIX.md), [LXXX](ALFA_LXXX.md), [LXXXI](ALFA_LXXXI.md) · [Testy](check_alfa_lxxvii_lxxx.py) | Górna granica, wybór grupy i dolna granica. |
| [LXXXII](ALFA_LXXXII.md), [LXXXIII](ALFA_LXXXIII.md) · [Weryfikator](verify_alfa_lxxxii.py) | Klasyfikacja, oscylacje i dwa progi przy przeciwnych znakach. |
| [LXXXIV](ALFA_LXXXIV.md), [LXXXV](ALFA_LXXXV.md) · [Testy](check_alfa_lxxxi_lxxxv.py) | Grupy rosnące i gęstsze środki. |
| [LXXXVI](ALFA_LXXXVI.md), [LXXXVII](ALFA_LXXXVII.md), [LXXXVIII](ALFA_LXXXVIII.md) · [Test maksimum](check_alfa_lxxxvi_lxxxvii.py) · [Test całek](check_alfa_lxxxviii.py) | Dokładniejszy próg, rozkład oscylacji i jawna stała. |
| [LXXXIX](ALFA_LXXXIX.md), [XC](ALFA_XC.md) · [Test](check_alfa_lxxxix_xc.py) | Próg przy końcu łuku i rozdzielenie drogi. |
| [XCI](ALFA_XCI.md), [XCII](ALFA_XCII.md), [XCIII](ALFA_XCIII.md) · [Test](check_alfa_xci.py) | Rozdzielanie danych grup, wybór czasu i dodatni brzeg. |
| [XCIV](ALFA_XCIV.md), [XCV](ALFA_XCV.md), [XCVI](ALFA_XCVI.md) · [Test](check_alfa_xciv_xcvi.py) | Skupienie konkurentów i uśrednianie faz dla gęstych środków. |
| [XCVII](ALFA_XCVII.md), [XCVIII](ALFA_XCVIII.md) · [Test](check_alfa_xcvii_xcviii.py) | Rezonans i suma Gaussa przy granicznym rozstawie. |
| [XCIX](ALFA_XCIX.md), [C](ALFA_C.md) · [Test](check_alfa_c.py) | Klasyfikacja i maksimum dwóch poprawek po zaniku granicy. |
| [CI](ALFA_CI.md) · [Test](check_alfa_ci.py) | Warunki dla XX.2 i XXIII w XC i C, błąd (101.3) i znak w modelu dokładnych momentów. |
| [CII](ALFA_CII.md), [CIII](ALFA_CIII.md) · [Test](check_alfa_cii.py) | Prosta osobliwości, (35.2) i profil na podciągach zerowych. |
| [CIV](ALFA_CIV.md), [CV](ALFA_CV.md), [CVI](ALFA_CVI.md) · [Test](check_alfa_cvi.py) | Kontur przy $k_c$, porównanie progów i rozstrzygnięcie (106.5). |
| [CVII](ALFA_CVII.md), [CVIII](ALFA_CVIII.md) · [Test](check_alfa_cvii_cviii.py) | Graniczna gęstość i dowolne znaki w rodzinie (107.1). |
| [CIX](ALFA_CIX.md) · [Test](check_alfa_cvii_cviii.py) | Zmienna siatka, koszt bez granicy ilorazu, warunek średniej (109.3). |
| [CX](ALFA_CX.md)–[CXII](ALFA_CXII.md) · [Test](check_alfa_cx.py) | Próg przy kolizjach, wybór poziomu i rozmiaru, granice dla grup. |
| [CXIII](ALFA_CXIII.md)–[CXIV](ALFA_CXIV.md) · [Test](check_alfa_cxiii.py) | Pięć pochodnych i kryterium w pasie (50.4). |
| [CXV](ALFA_CXV.md)–[CXVII](ALFA_CXVII.md) · [Test](check_alfa_cxv.py) | Częstość wyjątków, korelacje i ograniczenie wyboru fazy. |
| [CXVIII](ALFA_CXVIII.md)–[CXIX](ALFA_CXIX.md) · [Test](check_alfa_cxix.py) | Odcięcie na osi i tempo przy oscylującym profilu. |
| [CXX](ALFA_CXX.md)–[CXXVI](ALFA_CXXVI.md) · [Funkcjonał](check_alfa_cxx.py) · [Masa](check_alfa_cxxiii.py) · [Znak](check_alfa_cxxv.py) | Granica dla wszystkich dużych rzędów w (121.2). |
| [CXXVII](ALFA_CXXVII.md)–[CXXIX](ALFA_CXXIX.md) · [Test](check_alfa_cxxvii.py) | Odstępy zależne od kosztu. |
| [CXXX](ALFA_CXXX.md)–[CXXXIII](ALFA_CXXXIII.md) · [Test](check_alfa_cxxxii.py) | Izolowanie jednej grupy przy granicznej gęstości. |
| [CXXXIV](ALFA_CXXXIV.md)–[CXXXVIII](ALFA_CXXXVIII.md) · [Test](check_alfa_cxxxv.py) | Kryterium granicy, dwa brzegi i przykłady. |
| [CXXXIX](ALFA_CXXXIX.md)–[CXL](ALFA_CXL.md) · [Test](check_alfa_cxl.py) | Profil sumy dwóch list i częstości oscylacji. |
| [CXLI](ALFA_CXLI.md)–[CXLVII](ALFA_CXLVII.md) · [Test znaku](check_alfa_cxli.py) · [Test skalarny](check_alfa_cxliii.py) | Profil, odcięcie, test w zerze oraz audyt boków. |
| [CXLVIII](ALFA_CXLVIII.md)–[CLV](ALFA_CLV.md) · [Certyfikat](check_alfa_cxlviii.py) · [Macierze](check_alfa_cl.py) · [Przykłady](check_alfa_cliv.py) | 175 pól wymiernych, 500 jąder, 1500 prób znaku, 27 porównań skalarnych i kontrprzykład CLIV. |
| [CLVI](ALFA_CLVI.md)–[CLXVIII](ALFA_CLXVIII.md) · [Siodła](check_alfa_clvi.py) · [Bloki](check_alfa_clix.py) · [Faza i momenty](check_alfa_clxi.py) | 200 optymalizacji, 63 próby siodeł modelowych, 16 par jądra, 40 bloków, 120 par, siatka i 30 współczynników. |
| [Siodła](check_alfa_clxxv.py) · [Momenty](check_alfa_clxxviii.py) · [Dwie wagi](check_alfa_clxxx.py) · [Wspólna całka](check_alfa_clxxxv.py) | 27 siodeł modelowych, 32 kasowania, 21 porównań, 78 warunków interpolacji, 104 wybory znaków, 11 osłon momentów, 20 pochodnych, 8 wyznaczników, 15 redukcji, 2987 i 8192 przedziały w (183.1), 500 zakresów wykładników, 48 sum i 12 osłon względnych. |

**Punkt do kontroli.** W tabeli 1–218 jest 6 trójek na 22 maksymalne bloki powtórzeń. Warunkowa granica z XVII, tw. 3a, odtworzona w XLIII §3, wynosi około 85,15%. Nie znamy rzędu, od którego błąd przybliżenia jest mały.

</details>

## Jak aktualizować tę stronę

Po kolejnym etapie zmień datę i wskazanie bieżącej pracy, odpowiedni wiersz tabeli oraz listę zadań. Przy wyniku podaj źródło, zakres i zależności. Jeśli wcześniejszy wniosek upadł, zapisz kontrprzykład i popraw status wniosków zależnych. Na początku strony wskaż najbliższy brakujący dowód lub test.
