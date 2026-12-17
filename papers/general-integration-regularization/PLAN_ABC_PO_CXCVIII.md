# A–C · szczegółowy plan po Alfie CXCVIII

17 grudnia 2026 · [Stan G07](STATUS.md) · [Audyt punktów 1–8](AUDYT_1_8.md) · [Kryteria końcowe](STATUS.md#koniec)

Lista obejmuje 24 zadania badawcze. Puste pole oznacza brak pełnego rozstrzygnięcia lub odbioru dowodu. Nie jest to miara procentowa. Przy każdym zamkniętym zadaniu dopisujemy numer wyniku, dokładny zakres i odsyłacz do dowodu. Kontrprzykład zamyka pytanie o konkretną tezę. Jeżeli szerszy cel pozostaje nierozwiązany, wpisujemy to osobno.

Dla funkcji $f$ i rzędu $r$ szukamy najmniejszej liczby całkowań $m_f(r)$ dającej wymagane znaki wszystkich minorów do rozmiaru $r$. W części programu o głównym wyrazie $2r$ oznaczamy $T=\log r$, $W=\log T$ i $E_r=kT(m_f(r)-2r)/(2r)$. A wyznacza profil $E_r$ z błędem zanikającym. B bada mniejszą skalę, gdy ten profil zanika. C rozstrzyga konkretną liczbę całkowitą. Zakresy parametrów są różne.

## Postęp po Alfie CCXXIV

**Zaznaczono 13 z 24 zadań w opisanym zakresie.** Pozostaje 11 otwartych. To rejestr wykonanych etapów, bez przeliczania na procent zaawansowania dowodu. A1, A3, A4, A8, B1 i B3 otrzymały kontrolę wewnętrzną lub wymagane zestawienie. Ich wnioski o minimum są warunkowe względem wskazanych osłon skalarnych i konturowych. Nie przeprowadzono niezależnej recenzji ani formalizacji Lean.

| Tor | Zaznaczone | Otwarte | Najważniejszy wynik ostatniego etapu |
|---|---|---|---|
| A | A1–A5, A7–A8 | A6 | [CCXXIV](ALFA_CCXXIV.md) klasyfikuje możliwe przedziały granic częściowych profilu przy (207.1). |
| B | B1, B3 | B2, B4–B8 | [CCXXIII](ALFA_CCXXIII.md) sprawdza trzy przypadki i jedną kosztowną grupę. [CCXX](ALFA_CCXX.md) proponuje zniesienie wymogu regularnego czasu w ograniczonej skali. |
| C | C1–C3, C8 | C4–C7 | [CCXXI](ALFA_CCXXI.md) koduje równość dwoma minimami. [CCXXII](ALFA_CCXXII.md) redukuje drugi poziom do jawnych porównań. |

**Najbliższe prace.** W A6 sprawdzić (216.2) z zamrożeniem prostokąta i wspólnym błędem dla testów holomorficznych. W B4 sprawdzić (220.2) i (220.4) na pełnej fazie, w B2 zbadać $\xi\to0$, w B5 zacząć od stopnia 1. W C4–C5 zbadać, kiedy warunek $R_1(\alpha)=-A_j(\alpha)/B_j(\alpha)$ pozwala wykluczyć dokładne zero w (222.7). C6 nadal wymaga efektywnego początku CLXII.

## A · Co wyznacza główną poprawkę

**Punkt wyjścia.** [CLXXVI](ALFA_CLXXVI.md) definiuje koszt bloku po kasowaniu. [CLXXXVIII](ALFA_CLXXXVIII.md) zawiera projekt argumentu dla trwałego remisu. [CXCIII](ALFA_CXCIII.md) dowodzi istnienia niecałkowitej potęgi przy $n(X)=o(X)$ i $2k\notin\mathbb Z$. Przejście do (193.3) korzysta z wcześniejszej analizy.

- [x] **A1. Sprawdzić podstawy macierzowe A i B.** Dla [XX.2](ALFA_XX.md), [XXIII](ALFA_XXIII.md), [LIII](ALFA_LIII.md) i [(101.2)](ALFA_CI.md) wypisać dopuszczalne rozmiary, parametry, kontury i stałe. Porównać je z rzeczywiście używanymi zakresami. Wynikiem ma być tabela każdej używanej nierówności i niezależna weryfikacja jej dowodu albo wskazanie luki.
  - **Kontrola wewnętrzna.** [CCXVII §§1–4](ALFA_CCXVII.md) zestawia zakresy, ponawia rachunek odwracalności, lokalnej deformacji, błędu i daje (217.1) dla argumentów rzędu $1/b,1/c$. Założenia skalarne są wypisane osobno.
- [x] **A2. Zweryfikować koszt bloku.** Sprawdzić (176.2)–(176.4) dla węzłów wielokrotnych i bardzo bliskich wag. Wykazać, że koszt interpolacji w logarytmie wynosi $o(r/T)$ także po przesunięciu dróg. Odzyskać moment wybranego bloku przy wyzerowaniu pozostałych.
  - **Wynik.** [CCV §§1–3](ALFA_CCV.md) daje (205.1)–(205.2) z jawną zależnością od sumy logarytmów. Test obejmuje przesunięcia $10^{-90}$ i powtarzane węzły.
- [x] **A3. Sprawdzić trwały remis.** Przejść przez [CLXXXVI](ALFA_CLXXXVI.md)–[CLXXXVIII](ALFA_CLXXXVIII.md). Skontrolować kolejność wyboru promieni, zmianę poziomu o pół kroku i dwa czasy przy tym samym rozmiarze. W fazie bliskiej $\pi$ wykazać, że reszta po uwzględnieniu interakcji nie wyczerpuje zapasu rzędu $\beta^2$.
  - **Kontrola wewnętrzna.** [CCXVIII §§1–3](ALFA_CCXVIII.md) porządkuje oba promienie, daje (218.2) z czynnikiem normy wnętrza i kontroluje oba znaki po zaokrągleniu tej samej pary.
- [x] **A4. Domknąć obecny zakres.** Zestawić górne i dolne oszacowanie dla granicy powyżej $B_k$, na dodatnim brzegu i przy zerze. Sprawdzić, że wybór dopuszczalnych cięć nie zmienia wyniku o więcej niż $o(1)$. Zapisać jedno twierdzenie dla $0<k<1/2$ z rozróżnieniem (176.1), (35.2) i (193.1).
  - **Twierdzenie warunkowe.** [CCXVIII §4](ALFA_CCXVIII.md) składa trzy zakresy w (218.1), z [CCVII §3](ALFA_CCVII.md) dla cięć i [CCVI](ALFA_CCVI.md) przy zerze. Zależności analityczne pozostają jawne.
- [x] **A5. Zbadać zerowy profil poza (193.1).** Zacząć od $a_j=j$ i $a_j=j/\log(j+1)$, które przekraczają próg liczności z CXCIII, ale spełniają (176.1). Dla wymiernego $k$ sprawdzić, czy brak (35.2) jest możliwy. Jeśli tak, poszukać dolnego oszacowania bez używania skoku lub wskazać funkcję naruszającą wzór.
  - **Wynik.** [CCVI](ALFA_CCVI.md) dowodzi (206.1). Jeśli granica dolna profilu jest mniejsza od pełnego maksimum, brak (35.2) jest niemożliwy. Obejmuje to oba przykłady i każdy zerowy profil z (176.1). Poza pytaniem A5 pozostaje możliwość braku (35.2) przy pełnym maksimum.
- [ ] **A6. Zbadać większą gęstość poza (176.1).** Rozróżnić dużą liczbę rozproszonych wag i koncentrację w jednym bloku. Jako pierwszy test wziąć $a_j=j^\delta$, $0<\delta<1$, na przedziale położeń sięgającym powyżej $\delta$. Oszacować straty osobno przy interpolacji i odzyskaniu momentu. Ustalić, czy potrzebny jest nowy profil.
  - **Nowy projekt.** [CCXV](ALFA_CCXV.md) daje jeden funkcjonał dla ogona. [CCXVI](ALFA_CCXVI.md) uzyskuje warunkowo (216.1) przy współczynnikach 1 także dla $\delta<\sigma_k$. [Test](check_alfa_ccxvi.py) sprawdza reprezentacje. Pozostaje kontrola wspólnej deformacji i odzyskania masy w (216.2).
  - **Częściowo.** [CCV §4](ALFA_CCV.md) wyklucza projekcję dowolnych danych o dotychczasowym koszcie w przykładzie potęgowym. Do sprawdzenia pozostają testy wykorzystujące szczególną postać amplitudy i sam profil.
  - **Dalszy wynik.** [CCXIV](ALFA_CCXIV.md) obejmuje $j^\delta$ z $\delta\ge\sigma_k$ przy współczynnikach 1 i nową klasę skupisk (214.2) o dowolnym wykładniku liczności. W (214.3) wystarcza interpolacja w środkach. Przypadek poniżej progu podejmują CCXV–CCXVI.
- [x] **A7. Rozstrzygnąć istnienie granicy.** Dla bloków zależnych od $r$ przełożyć [kryterium (134.4)](ALFA_CXXXIV.md) na warunek na wagi i koszty. Uzasadnić konieczność i wystarczalność. Przy braku granicy podać regułę dla granicy dolnej i górnej oraz przykład dwóch różnych podciągów.
  - **Wynik.** [CCVII](ALFA_CCVII.md) daje stałą listę (207.2) dla pełnego ciągu z (176.1). [CCVIII](ALFA_CCVIII.md) wyznacza obie granice profilu przez (208.1), daje równoważność (208.2) i dwa podciągi. Przeniesienie na $E_r$ wymaga A4.
- [x] **A8. Zamknąć klasyfikację A.** Opublikować tabelę klas, wzorów i wyjątków. Odtworzyć przypadek theta z LIV, przykład znoszących się par i przykład bez granicy. Dla każdej klasy rozdzielić granicę $m_f(r)/r$ od granicy $E_r$.
  - **Tabela i wynik o profilu.** [CCXXIV](ALFA_CCXXIV.md) oddziela obie granice, odtwarza theta i pary oraz realizuje każdy przedział $[L,H]\subset[B_k,\mathcal C(k)]$ w (207.1). Wiersz A6 pozostaje oznaczony jako projekt.

**Koniec A.** Dla każdej objętej klasy z danych funkcji wyznaczamy profil z dwiema zgodnymi granicami błędu i rozstrzygamy, czy poprawka ma granicę. A1–A4 dotyczą odbioru obecnego wzoru. A5–A7 wyznaczają jego szerszy zakres i kryterium zbieżności.

## B · Co zostaje, gdy główna poprawka zanika

**Punkt wyjścia.** [CXCII](ALFA_CXCII.md) proponuje $E_r=Q_r+o(H_r^2)$ przy $k_c=1-2/\pi\le k<1/2$, rzadkich wagach (91.5) i koszcie grupy (190.1). $H_r=\max(M,J)$ łączy profil wag i próg skoku. Sam moduł współczynnika nie określa kosztu po kasowaniu.

- [x] **B1. Odtworzyć (192.1) w obecnej klasie.** Po A1 sprawdzić trzy lokalne postacie (190.2), odwracalność jakobianu progów, (190.3) oraz odzyskanie amplitudy (191.2). Sprawdzić, czy zaokrąglenie poziomu i rozmiaru zachowuje oba znaki.
  - **Kontrola wewnętrzna.** [CCXXIII §§1–4](ALFA_CCXXIII.md) odtwarza (190.2), (190.3), (191.2) i znaki dla jednej pary całkowitej, pod założeniami skalarnymi B1. Przy dodatnim profilu potrzebna dokładność to $o(1)$.
- [ ] **B2. Ustalić, kiedy koszt zmienia wynik.** Dla każdej grupy porównać $D_i$ ze skalą działania $L_r$ z [CXC](ALFA_CXC.md). Oddzielić iloraz zanikający, skończony dodatni i rosnący do nieskończoności. Wskazać, które grupy można odrzucić z błędem $o(H_r^2)$.
  - **Częściowo.** [CCXI](ALFA_CCXI.md) porównuje koszty na obu skalach. [CCXIII](ALFA_CCXIII.md) daje (213.1) oraz przykład, gdy nawet $D_i/L_r\to\infty$ nie usuwa grupy. Pozostaje m.in. strefa $\xi\to0$ poza (152.1).
- [x] **B3. Wyprowadzić próg dla dużego kosztu.** Zacząć od jednej grupy z $D_i/L_r\to b>0$. Rozwiązać równanie wysokości z kosztem i wykazać górną oraz dolną granicę. Uwzględnić przypadek, w którym rozwiązanie opuszcza dopuszczalny przedział czasu.
  - **Wynik warunkowy.** [CCXXIII §4](ALFA_CCXXIII.md) z [CCXI](ALFA_CCXI.md) i [CCXII](ALFA_CCXII.md) obejmuje jedną grupę przy $M_d,c\to0$, $\delta_i\to\delta\in(0,\infty)$ w obu skalach, w tym wyjście poza czas dodatni, remis i styczność w $\ell=1$.
- [ ] **B4. Połączyć konkurujące grupy.** Dla dwóch, potem rosnącej liczby grup, wybrać zwycięzcę po odjęciu kosztu. Dla prawie równych progów kontrolować sumę przed użyciem wartości bezwzględnej. Sprawdzić obie pary z CXCII §3 i przypadek zmiany zwycięzcy.
  - **Projekt do kontroli.** [CCXIX](ALFA_CCXIX.md) daje rozdzielenie progów przed granicą zbiorów, [CCXX](ALFA_CCXX.md) dobiera fazę przy stałym module i proponuje (220.1) również dla CCXI §4. [Test](check_alfa_ccxx.py) dotyczy modelu. [CCXXIV §3](ALFA_CCXXIV.md) porównuje obie pary CXCII.
  - **Częściowo.** [CCXI §§2–4](ALFA_CCXI.md) i [CCXII](ALFA_CCXII.md) obejmują skończoną liczbę konkurentów oraz wskazane rosnące listy. Przypadek bez regularnych czasów wymaga dodatkowego argumentu z CCXIX–CCXX. [Test](check_alfa_ccxiii.py) obejmuje zmianę zwycięzcy i siatki z CCXI §4.
- [ ] **B5. Dopuścić wielomiany przy wagach.** Najpierw stopień 1, potem 2 i dowolny wspólnie ograniczony stopień z [XXXV](ALFA_XXXV.md). Włączyć zera wielomianu w siodle, zmianę prefaktora pierwszej wagi i możliwość znikania początkowych momentów. Sprawdzić, które kroki wymagają (91.5).
- [ ] **B6. Rozszerzyć liczność.** Po A2 i A6 porównać koszty pracy na blokach z dokładnością wymaganą w B. Osobno oszacować liczbę konkurujących par, koszt odzyskania amplitudy i błąd sumowania. Nie przenosić automatycznie błędu $o(1)$ z A na skalę $o(H_r^2)$.
- [ ] **B7. Sprawdzić wszystkie przejścia.** Zbadać $\lambda_r\to0$, $c_{\rm v}$, $1/2$, pozostałe dodatnie granice oraz $\infty$. Na każdym przejściu objąć podejście z obu stron, remis z częścią wewnętrzną i parametr $k=k_c$. Podać jedną regułę wyboru właściwego wzoru także dla ciągów oscylujących.
  - **Kontrola dla (190.1).** [CCXXIII §4](ALFA_CCXXIII.md) obejmuje wszystkie granice $\lambda_r$ i oscylacje tej klasy, w tym $k=k_c$. Poza nią obowiązują ograniczenia B2 i B4.
  - **Częściowo.** Przy $c\to0$ i ograniczonej skali z regularnymi czasami działa jeden wzór (211.1) także po obu stronach $1/2$. Przy rosnącej skali (213.2) wymaga dodatkowych warunków.
- [ ] **B8. Ustalić ostrość i przekazać wynik do C.** Dla każdej klasy podać pierwszy niezerowy wyraz i resztę. Sprawdzić, kiedy da się uzyskać $O(W/T)$ dla właściwego profilu. Przeliczyć błąd $E_r$ na przedział dla $m_f(r)$ przez mnożnik $2r/(kT)$. Wskazać, czy przedział jest efektywny i ile liczb całkowitych pozostawia.
  - **Częściowo.** [CCXIII §§1,3](ALFA_CCXIII.md) daje (213.1) przy stałym zapasie i przeliczenie reszty na minimum. Nie wyznacza efektywnego rzędu początkowego.

**Koniec B.** W każdej objętej klasie znamy właściwą skalę również przy zanikającym profilu. Mamy zgodne oszacowania obu stron oraz uzasadnione przejścia między przypadkami. Samo $E_r/H_r\to1$ nie rozstrzyga drugiej poprawki ani zaokrąglenia.

## C · Jak znaleźć dokładne minimum

**Punkt wyjścia.** [CXCIV](ALFA_CXCIV.md)–[CXCV](ALFA_CXCV.md) dają algorytm na poziomach zachowujących określoną postać. [CXCVI](ALFA_CXCVI.md) umożliwia test w zerze przy jednej zmianie znaku. [CXCVII](ALFA_CXCVII.md)–[CXCVIII](ALFA_CXCVIII.md) dają dowolny skok minimum i 11 przykładów. [CLXXXII](ALFA_CLXXXII.md) wyklucza uniwersalny algorytm z samych przybliżeń dowolnych obliczalnych współczynników.

- [x] **C1. Rozdzielić rodzaje danych.** Osobno opisać dane wymierne, dane z dokładnymi porównaniami i programy przybliżające liczby rzeczywiste. Rozróżnić test ustalonego $m$, znalezienie pierwszego poprawnego $m$ i dowód zakończenia poszukiwania.
  - **Wynik.** [CXCIX](ALFA_CXCIX.md) rozdziela trzy modele. Istnienie i obliczalną górną granicę uzasadniają CCI–CCII.
- [x] **C2. Zweryfikować przejście o jeden poziom.** Niezależnie sprawdzić znak (196.1), zanik ilorazu w nieskończoności i warunki (196.3). Zestawić je z (141.1). Podać jawny test, kiedy jeden punkt w zerze wystarcza, a kiedy trzeba badać wnętrze.
  - **Wynik.** [CC §§1–3](ALFA_CC.md) daje eliminację kolumnową, sprawdzenie obu znaków i warunek brzegowy. Przy zerowym mianowniku potrzebna jest granica ilorazu.
- [x] **C3. Rozszerzyć test na wiele zmian znaku.** Zacząć od dwóch zmian i uwzględnić zera bez zmiany znaku. Użyć (196.2) do podziału na odcinki monotoniczności. Sprawdzić ścisłość niższych rozmiarów i słaby znak ostatniego według (67.1). Podać ograniczenie liczby wymaganych porównań.
  - **Wynik.** [CC §§3–4](ALFA_CC.md) daje najwyżej $\lceil n/2\rceil$ końcowych porównań przy $n$ zmianach znaku, ścisłych niższych rozmiarach i dodatnim ogonie. Lokalizacja zer pozostaje osobną operacją.
- [ ] **C4. Rozstrzygnąć równości momentów w zerze.** Zacząć od pierwszej całki poza (195.1), przykładowo $e^{-a e^t}$ przy wymiernym $a>0$. Dla kolejnych poziomów wyodrębnić konkretne kombinacje momentów w wyznacznikach. Wykazać znak, podać test zera albo nazwać dokładnie brakujące twierdzenie i pozostawić sprawę otwartą.
  - **Redukcja.** [CCXXI](ALFA_CCXXI.md) daje oba kierunki porównania w (221.1) i osiem minimów. [CCXXII §3](ALFA_CCXXII.md) wyznacza wielomiany momentów na każdym poziomie. Pozostają testy zera, w tym (222.7) na brzegu.
  - **Częściowo.** [CCIV §§1–2,4](ALFA_CCIV.md) rozstrzyga wszystkie poziomy dla czystej jednej wagi przy $k=1$ i wskazuje wyznaczniki momentów. Przy wielomianie pozostają możliwe równości z (204.1).
  - **Dalszy wynik.** [CCX §1](ALFA_CCX.md) realizuje porównanie $R(a)$ z wymiernym kandydatem w teście całej półosi dla każdego wymiernego $a>0$. [Test](check_alfa_ccx.py) rozdziela dwa wymierne parametry odległe o $10^{-50}$.
- [ ] **C5. Rozstrzygnąć równości we wnętrzu.** W [CLXXXI](ALFA_CLXXXI.md) zbadać wspólne zera wyznacznika i pochodnej w punktach określonych przez wcześniejsze równania. Rozróżnić styk od zmiany znaku. Za wynik algorytmiczny uznać tylko procedurę z dowodem zakończenia również przy równości.
  - **Redukcja.** [CCXXII §§1–4](ALFA_CCXXII.md) daje (222.1)–(222.4), podział i rozpoznawanie krotności również przy zerowym kofaktorze. Drugi poziom nadal wymaga wymienionych w §4 porównań przy równości.
  - **Częściowo.** [CCIV §3](ALFA_CCIV.md) sprowadza pierwszą całkę jednej wagi z wielomianem do porównań w punktach algebraicznych. Brakuje ogólnego testu równości i rozszerzenia na wyższe całki.
  - **Dalszy wynik.** [CCX §§2–3](ALFA_CCX.md) przenosi to samo pytanie do minimum wewnętrznego, z podwójnym zerem w razie równości. Dwa certyfikowane minima po przeciwnych stronach progu to 1 i 2.
- [ ] **C6. Wyznaczyć jawny próg rzędu.** Prześledzić stałe od (113.1) przez (114.1) do [CLXII](ALFA_CLXII.md). Uzyskać obliczalne $r_0$ i $L_0$ w pasie (50.1), z kontrolą pięciu pochodnych. Oddzielić najwyżej cztery końcowe porównania w minimach wewnętrznych od kosztu znalezienia tych punktów.
- [ ] **C7. Połączyć małe i duże rzędy.** Dla $r<r_0$ użyć odcięcia [CLXXX](ALFA_CLXXX.md) i testu skończonego, o ile porównania są rozstrzygalne. Powyżej progu użyć efektywnego przedziału z B8 lub niezależnej granicy górnej. Dla każdej klasy uzasadnić znalezienie pierwszego poprawnego poziomu. W samej rodzinie (197.2) odróżnić znalezienie przykładowej wagi od rozpoznania równości zadanej wagi z progiem.
  - **Częściowo.** [CCI](ALFA_CCI.md) usuwa zależność zakończenia CLXXXI od (34.2) przy każdym ustalonym rzędzie. [CCII](ALFA_CCII.md) daje przedział szerokości co najwyżej $2r-2$ na danych wymiernych. Dokładny wybór poziomu w przedziale nadal wymaga C4–C5.
  - **Poprawa.** [CCIX](ALFA_CCIX.md) daje szerokość $r-1$ także przy $0<k<1$ i (209.2). Przy porównaniach samych współczynników brzegowych zostają najwyżej dwa sąsiednie poziomy.
- [x] **C8. Przygotować weryfikowalny certyfikat.** Dla wyniku $M$ zapisać dowód znaków na całej półosi przy $M$ oraz świadectwo porażki przy $M-1$, jeśli $M>0$. Odtworzyć 11 przypadków CXCVIII, styk na brzegu i zero wewnętrzne. Wskazać każde porównanie pozostające założeniem.
  - **Wynik.** [CCIII](ALFA_CCIII.md) i [weryfikator](check_alfa_cc.py) zawierają format, odtworzenie 11 przypadków, oba rodzaje styku i przypadek dwóch zmian znaku. W podanych przykładach nie ma niejawnej operacji rozpoznawania równości.

**Koniec C.** Dla zadeklarowanego modelu danych i klasy funkcji potrafimy ustalić dokładne minimum z certyfikatem albo mamy dowód niemożliwości określonej wersji zadania. Sama trudność obliczeń nie dowodzi niemożliwości. Wynik negatywny dla przybliżeń nie rozstrzyga klasy wymiernej.

## Kolejność wykonania i końcowy odbiór

| Etap | Zadania | Co ma powstać |
|---|---|---|
| 1. Fundamenty | A1–A4, B1, C1–C2 | Zweryfikowane obecne twierdzenia lub jawna lista luk z zależnymi wnioskami. C1–C2 można prowadzić niezależnie od A1. |
| 2. Najprostsze otwarte przypadki | A5–A6, B2–B3, C3–C5 | Rozstrzygnięcia dla gęstszych wag, jednej kosztownej grupy, dwóch zmian znaku i pierwszych nowych momentów. |
| 3. Złożenie wyników | A7, B4–B7, C6 | Kryterium zbieżności, zgodność skal, warunki stosowania testu przy dużym rzędzie. |
| 4. Odbiór | A8, B8, C7–C8 | Tabela klas i wyłączeń, błędy, certyfikaty oraz spis pozostałych hipotez. |

**Zakres końca.** To lista A–C po CXCVIII. Przy odbiorze całego G07 trzeba ją zestawić z [pozostałymi punktami audytu](AUDYT_1_8.md), w tym z całkowitymi potęgami, wielomianami i częstościami. Oddzielnie pozostają formalizacja w Lean, publikacja, silna hipoteza dla theta i dodatniość $D(n,r)$. Kolejną Alfę numerujemy dopiero po uzyskaniu wyniku matematycznego.
