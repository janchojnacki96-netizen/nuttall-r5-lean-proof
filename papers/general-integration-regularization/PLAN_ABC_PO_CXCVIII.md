# Plan szczegółowy B i C

17 grudnia 2026 · [Stan G07](STATUS.md) · [Archiwum wyników](ARCHIWUM_A.md) · [Kryteria końcowe](STATUS.md#koniec)

**Pozostaje 8 zadań.** Tor B ma wyznaczyć następną poprawkę, gdy główna zanika. Tor C ma ustalić dokładną liczbę całkowań albo wskazać, dla jakich danych nie da się jej wyznaczyć.

| Tor | Opracowane w opisanym zakresie | Otwarte | Najbliższa praca |
|---|---|---|---|
| B | B1, B3 | B2, B4–B8 | B4. Sprawdzić (220.2) i (220.4) dla pełnej fazy. |
| C | C1–C3, C6–C8 | C4–C5 | Po wyjęciu wspólnych czynników rozpoznać zerowanie pozostałej kombinacji momentów dla zadanych danych. |

Dla funkcji $f$ i rzędu $r$ oznaczamy przez $m_f(r)$ najmniejszą liczbę całkowań dającą wymagane znaki wszystkich minorów do rozmiaru $r$. Przy wyrazie głównym $2r$ używamy $T=\log r$, $W=\log T$ i $E_r=kT(m_f(r)-2r)/(2r)$. Zaznaczono 8 z 16 etapów. W B1 i B3 wnioski o minimum są warunkowe względem wskazanych oszacowań. W C6 podano matematyczny algorytm do audytu. W C7 połączono metody w zależności od dostępnych porównań, a w C8 zweryfikowano format i przykłady.

## B · Co zostaje, gdy główna poprawka zanika

**Punkt wyjścia.** [CXCII](ALFA_CXCII.md) proponuje $E_r=Q_r+o(H_r^2)$ przy $k_c=1-2/\pi\le k<1/2$, rzadkich wagach (91.5) i koszcie grupy (190.1). $H_r=\max(M,J)$ łączy profil wag i próg skoku. Sam moduł współczynnika nie określa kosztu po kasowaniu.

- [x] **B1. Odtworzyć (192.1) w obecnej klasie.** Po [kontroli macierzy](ALFA_CCXVII.md) sprawdzić trzy lokalne postacie (190.2), odwracalność jakobianu progów, (190.3) oraz odzyskanie amplitudy (191.2). Sprawdzić, czy zaokrąglenie poziomu i rozmiaru zachowuje oba znaki.
  - **Kontrola wewnętrzna.** [CCXXIII §§1–4](ALFA_CCXXIII.md) odtwarza (190.2), (190.3), (191.2) i znaki dla jednej pary całkowitej, pod założeniami skalarnymi B1. Przy dodatnim profilu potrzebna dokładność to $o(1)$.
- [ ] **B2. Ustalić, kiedy koszt zmienia wynik.** Dla każdej grupy porównać $D_i$ ze skalą działania $L_r$ z [CXC](ALFA_CXC.md). Oddzielić iloraz zanikający, skończony dodatni i rosnący do nieskończoności. Wskazać, które grupy można odrzucić z błędem $o(H_r^2)$.
  - **Częściowo.** [CCXI](ALFA_CCXI.md) porównuje koszty na obu skalach. [CCXIII](ALFA_CCXIII.md) daje (213.1) oraz przykład, gdy nawet $D_i/L_r\to\infty$ nie usuwa grupy. Pozostaje m.in. strefa $\xi\to0$ poza (152.1).
- [x] **B3. Wyprowadzić próg dla dużego kosztu.** Zacząć od jednej grupy z $D_i/L_r\to b>0$. Rozwiązać równanie wysokości z kosztem i wykazać górną oraz dolną granicę. Uwzględnić przypadek, w którym rozwiązanie opuszcza dopuszczalny przedział czasu.
  - **Wynik warunkowy.** [CCXXIII §4](ALFA_CCXXIII.md) z [CCXI](ALFA_CCXI.md) i [CCXII](ALFA_CCXII.md) obejmuje jedną grupę przy $M_d,c\to0$, $\delta_i\to\delta\in(0,\infty)$ w obu skalach, w tym wyjście poza czas dodatni, remis i styczność w $\ell=1$.
- [ ] **B4. Połączyć konkurujące grupy.** Dla dwóch, potem rosnącej liczby grup, wybrać zwycięzcę po odjęciu kosztu. Dla prawie równych progów kontrolować sumę przed użyciem wartości bezwzględnej. Sprawdzić obie pary z CXCII §3 i przypadek zmiany zwycięzcy.
  - **Projekt do kontroli.** [CCXIX](ALFA_CCXIX.md) daje rozdzielenie progów przed granicą zbiorów, [CCXX](ALFA_CCXX.md) dobiera fazę przy stałym module i proponuje (220.1) również dla CCXI §4. [Test](check_alfa_ccxx.py) dotyczy modelu. [CCXXIV §3](ALFA_CCXXIV.md) porównuje obie pary CXCII.
  - **Częściowo.** [CCXI §§2–4](ALFA_CCXI.md) i [CCXII](ALFA_CCXII.md) obejmują skończoną liczbę konkurentów oraz wskazane rosnące listy. Przypadek bez regularnych czasów wymaga dodatkowego argumentu z CCXIX–CCXX. [Test](check_alfa_ccxiii.py) obejmuje zmianę zwycięzcy i siatki z CCXI §4.
- [ ] **B5. Dopuścić wielomiany przy wagach.** Najpierw stopień 1, potem 2 i dowolny wspólnie ograniczony stopień z [XXXV](ALFA_XXXV.md). Włączyć zera wielomianu w siodle, zmianę prefaktora pierwszej wagi i możliwość znikania początkowych momentów. Sprawdzić, które kroki wymagają (91.5).
- [ ] **B6. Rozszerzyć liczność.** Porównać [koszt interpolacji bloków](ALFA_CCV.md) i [koszt odzyskania masy ogona](ALFA_CCXXVI.md) z dokładnością wymaganą w B. Osobno oszacować liczbę konkurujących par, koszt odzyskania amplitudy i błąd sumowania. Uzasadnić osobno przejście od błędu $o(1)$ do $o(H_r^2)$.
- [ ] **B7. Sprawdzić wszystkie przejścia.** Zbadać $\lambda_r\to0$, $c_{\rm v}$, $1/2$, pozostałe dodatnie granice oraz $\infty$. Na każdym przejściu objąć podejście z obu stron, remis z częścią wewnętrzną i parametr $k=k_c$. Podać jedną regułę wyboru właściwego wzoru także dla ciągów oscylujących.
  - **Kontrola dla (190.1).** [CCXXIII §4](ALFA_CCXXIII.md) obejmuje wszystkie granice $\lambda_r$ i oscylacje tej klasy, w tym $k=k_c$. Poza nią obowiązują ograniczenia B2 i B4.
  - **Częściowo.** Przy $c\to0$ i ograniczonej skali z regularnymi czasami działa jeden wzór (211.1) także po obu stronach $1/2$. Przy rosnącej skali (213.2) wymaga dodatkowych warunków.
- [ ] **B8. Ustalić ostrość i przekazać wynik do C.** Dla każdej klasy podać pierwszy niezerowy wyraz i resztę. Sprawdzić, kiedy da się uzyskać $O(W/T)$ dla właściwego profilu. Przeliczyć błąd $E_r$ na przedział dla $m_f(r)$ przez mnożnik $2r/(kT)$. Wskazać, czy przedział jest efektywny i ile liczb całkowitych pozostawia.
  - **Częściowo.** [CCXIII §§1,3](ALFA_CCXIII.md) daje (213.1) przy stałym zapasie i przeliczenie reszty na minimum. Nie wyznacza efektywnego rzędu początkowego.

**Koniec B.** W każdej objętej klasie znamy właściwą skalę również przy zanikającym profilu. Mamy zgodne oszacowania obu stron oraz uzasadnione przejścia między przypadkami. Samo $E_r/H_r\to1$ nie rozstrzyga drugiej poprawki ani zaokrąglenia.

## C · Jak znaleźć dokładne minimum

**Po Alfie CCXLI.** [CCXXXVIII](ALFA_CCXXXVIII.md) rozpoznaje zera wynikające ze wspólnego czynnika i daje dokładny przykład (238.3). [CCXXXIX §5](ALFA_CCXXXIX.md) konstruuje dla każdego $r\ge3$, $M\ge1$ i każdej parzystej krotności $e\ge2$ funkcję z minimum $M$ i dokładnym zerem na brzegu lub we wnętrzu. [CCXL](ALFA_CCXL.md) ogranicza liczbę wyjątków na lokalnych siatkach przez (240.1). [CCXLI](ALFA_CCXLI.md) podaje [program dla poziomów 0 i 1](certify_alfa_ccxli.py). Ogólny test dla pojedynczej zadanej funkcji pozostaje otwarty. Projekty dowodów wymagają niezależnej kontroli.

**Po Alfie CCXXXVII.** [Wynik C6 i algorytm](ALFA_CCXXXVII.md) daje dla skończonych danych w (50.1) $L_0=\max\{4A_0+26,3(K+A_0)+9\}$ po przyjęciu całkowitych osłon. Początek testu CLXII wyznacza (237.4). Dowód wymaga kontroli analitycznej. [Skrypt](check_alfa_c6.py) sprawdza rachunek i końcową część algorytmu. Nie wyliczono pełnego liczbowego progu dla konkretnej funkcji.

**Poprzedni wynik.** [Tabela progów i zakresy obliczalności](ALFA_CCXXXII.md) oraz [weryfikator](check_alfa_c_228_232.js) rozstrzygają rodzinę (197.2) dla $r=2,3,4,5$ oraz każdej dodatniej wagi wymiernej o mianowniku do miliona po skróceniu. Ogólny test dla wymiernych danych CLXXX nadal zależy od C4–C5. W modelu z dokładnymi porównaniami można obliczyć minimum bez progu C6.

**Punkt wyjścia.** [CXCIV](ALFA_CXCIV.md)–[CXCV](ALFA_CXCV.md) dają algorytm na poziomach zachowujących określoną postać. [CXCVI](ALFA_CXCVI.md) umożliwia test w zerze przy jednej zmianie znaku. [CXCVII](ALFA_CXCVII.md)–[CXCVIII](ALFA_CXCVIII.md) dają dowolny skok minimum i 11 przykładów. [CLXXXII](ALFA_CLXXXII.md) wyklucza uniwersalny algorytm z samych przybliżeń dowolnych obliczalnych współczynników.

- [x] **C1. Rozdzielić rodzaje danych.** Osobno opisać dane wymierne, dane z dokładnymi porównaniami i programy przybliżające liczby rzeczywiste. Rozróżnić test ustalonego $m$, znalezienie pierwszego poprawnego $m$ i dowód zakończenia poszukiwania.
  - **Wynik.** [CXCIX](ALFA_CXCIX.md) rozdziela trzy modele. Istnienie i obliczalną górną granicę uzasadniają CCI–CCII.
- [x] **C2. Zweryfikować przejście o jeden poziom.** Niezależnie sprawdzić znak (196.1), zanik ilorazu w nieskończoności i warunki (196.3). Zestawić je z (141.1). Podać jawny test, kiedy jeden punkt w zerze wystarcza, a kiedy trzeba badać wnętrze.
  - **Wynik.** [CC §§1–3](ALFA_CC.md) daje eliminację kolumnową, sprawdzenie obu znaków i warunek brzegowy. Przy zerowym mianowniku potrzebna jest granica ilorazu.
- [x] **C3. Rozszerzyć test na wiele zmian znaku.** Zacząć od dwóch zmian i uwzględnić zera bez zmiany znaku. Użyć (196.2) do podziału na odcinki monotoniczności. Sprawdzić ścisłość niższych rozmiarów i słaby znak ostatniego według (67.1). Podać ograniczenie liczby wymaganych porównań.
  - **Wynik.** [CC §§3–4](ALFA_CC.md) daje najwyżej $\lceil n/2\rceil$ końcowych porównań przy $n$ zmianach znaku, ścisłych niższych rozmiarach i dodatnim ogonie. Lokalizacja zer pozostaje osobną operacją.
- [ ] **C4. Rozstrzygnąć równości momentów w zerze.** Zacząć od pierwszej całki poza (195.1), przykładowo $e^{-a e^t}$ przy wymiernym $a>0$. Dla kolejnych poziomów wyodrębnić konkretne kombinacje momentów w wyznacznikach. Wykazać znak, podać test zera albo nazwać dokładnie brakujące twierdzenie i pozostawić sprawę otwartą.
  - **Dokładne zera na brzegu.** [CCXXXVIII §§1–3](ALFA_CCXXXVIII.md) daje (238.1) i przykład dla $A=1$. [CCXXXIX §5](ALFA_CCXXXIX.md) dowodzi porażki wcześniejszego poziomu w innym punkcie przez (239.4). [CCXLI §§1–2](ALFA_CCXLI.md) daje wymierne osłony (241.1) na całej półosi i dowód zakończenia, gdy po podziale reszta ma ścisły znak. Nadal trzeba rozpoznać jej ewentualne zero w $A$.
  - **Ograniczenie liczby wyjątków.** [CCXXVIII](ALFA_CCXXVIII.md) daje (228.1). W grupie rangi $d$ relacje wielomianowe między pierwszymi $M$ momentami mogą wystąpić w co najwyżej $M+d$ argumentach. Dla ustalonej grupy i ustalonego $M$ §4 daje niekonstruktywny dowód istnienia procedury. Nadal brak metody do rozstrzygania dowolnego $R_1(a)=q$ dla wymiernych $a>0,q$ na wejściu. [CCXXI](ALFA_CCXXI.md) wykazuje konieczność takiej decyzji dla ogólnego algorytmu minimum.
  - **Redukcja.** [CCXXI](ALFA_CCXXI.md) daje oba kierunki porównania w (221.1) i osiem minimów. [CCXXII §3](ALFA_CCXXII.md) wyznacza wielomiany momentów na każdym poziomie. Pozostają testy zera, w tym (222.7) na brzegu.
  - **Częściowo.** [CCIV §§1–2,4](ALFA_CCIV.md) rozstrzyga wszystkie poziomy dla czystej jednej wagi przy $k=1$ i wskazuje wyznaczniki momentów. Przy wielomianie pozostają możliwe równości z (204.1).
  - **Dalszy wynik.** [CCX §1](ALFA_CCX.md) realizuje porównanie $R(a)$ z wymiernym kandydatem w teście całej półosi dla każdego wymiernego $a>0$. [Test](check_alfa_ccx.py) rozdziela dwa wymierne parametry odległe o $10^{-50}$.
- [ ] **C5. Rozstrzygnąć równości we wnętrzu.** W [CLXXXI](ALFA_CLXXXI.md) zbadać wspólne zera wyznacznika i pochodnej w punktach określonych przez wcześniejsze równania. Rozróżnić styk od zmiany znaku. Za wynik algorytmiczny uznać tylko procedurę z dowodem zakończenia również przy równości.
  - **Dokładne styki i granice metody.** [CCXXXIX](ALFA_CCXXXIX.md) daje dowolną parzystą krotność na pierwszym poprawnym poziomie. [CCXL §§2–5](ALFA_CCXL.md) ogranicza liczbę możliwych wyjątków na każdej z wybranych prostych, także dla potęg ułamkowych. [Test](check_alfa_c45.py) obejmuje przykłady i obliczenia symboliczne. Dla zadanej funkcji pozostaje wielokrotne zero po wyjęciu wspólnych czynników, w pierwszej całce opisane w [CCXLI §4](ALFA_CCXLI.md).
  - **Nowa redukcja.** [CCXXIX](ALFA_CCXXIX.md) zastępuje ocenę w nieznanych punktach przez test (229.3) z całek po wymiernym prostokącie. Obejmuje wszystkie krotności przy dokładnym porównaniu. Pozostaje rozstrzygnąć zerowanie wielomianów w (229.1) lub ominąć te porównania. [CCXXVIII §3](ALFA_CCXXVIII.md) ogranicza do dwóch liczbę algebraicznych argumentów, w których oba pierwsze momenty są algebraiczne.
  - **Redukcja.** [CCXXII §§1–4](ALFA_CCXXII.md) daje (222.1)–(222.4), podział i rozpoznawanie krotności również przy zerowym kofaktorze. Drugi poziom nadal wymaga wymienionych w §4 porównań przy równości.
  - **Częściowo.** [CCIV §3](ALFA_CCIV.md) sprowadza pierwszą całkę jednej wagi z wielomianem do porównań w punktach algebraicznych. Brakuje ogólnego testu równości i rozszerzenia na wyższe całki.
  - **Dalszy wynik.** [CCX §§2–3](ALFA_CCX.md) przenosi to samo pytanie do minimum wewnętrznego, z podwójnym zerem w razie równości. Dwa certyfikowane minima po przeciwnych stronach progu to 1 i 2.
- [x] **C6. Wyznaczyć jawny próg rzędu.** Prześledzić stałe od (113.1) przez (114.1) do [CLXII](ALFA_CLXII.md). Uzyskać obliczalne $r_0$ i $L_0$ w pasie (50.1), z kontrolą pięciu pochodnych. Oddzielić najwyżej cztery końcowe porównania w minimach wewnętrznych od kosztu znalezienia tych punktów.
  - **Konstrukcja do audytu.** [CCXXXIII](ALFA_CCXXXIII.md) podaje dane i reguły wyznaczania stałych, [CCXXXIV](ALFA_CCXXXIV.md) usuwa podciągi z zakresu zewnętrznego, [CCXXXV](ALFA_CCXXXV.md) wprowadza stały prostokąt dla sum skończonych. [CCXXXVI](ALFA_CCXXXVI.md) wyznacza koszt macierzy i pięciu pochodnych. [CCXXXVII](ALFA_CCXXXVII.md) wyprowadza oba progi wejściowe z danych zamiast zakładać ich znajomość w [CCXXXI §4](ALFA_CCXXXI.md). Przy zejściu ze znanego sukcesu poziomu powyżej pozostają co najwyżej cztery końcowe porównania w minimach wewnętrznych. Lokalizacja i dokładne równości są osobnymi problemami.
  - **Zakres weryfikacji.** [Test](check_alfa_c6.py) sprawdza wybrane tożsamości i nierówności. Pełna implementacja przedziałowa i niezależna weryfikacja pozostają odrębne od konstrukcji matematycznej.
- [x] **C7. Połączyć małe i duże rzędy.** Dla $r<r_0$ użyć odcięcia [CLXXX](ALFA_CLXXX.md) i testu skończonego, o ile porównania są rozstrzygalne. Powyżej progu użyć efektywnego przedziału z B8 lub niezależnej granicy górnej. Dla każdej klasy uzasadnić znalezienie pierwszego poprawnego poziomu. W samej rodzinie (197.2) odróżnić znalezienie przykładowej wagi od rozpoznania równości zadanej wagi z progiem.
  - **Złożenie w zakresie podanych operacji.** [CCXXXII §5](ALFA_CCXXXII.md) daje procedurę dla wszystkich rzędów, w tym najwyżej $\lceil\log_2 r\rceil$ decyzji o poziomach przy teście zerowania z [CCXXIX](ALFA_CCXXIX.md). Warunki C6 pozwalają skrócić test w oknie. Dla danych wymiernych bez takiej operacji granice stosowalności podaje tabela w §5. W rodzinie (197.2) [CCXXX](ALFA_CCXXX.md) daje wzory (230.1)–(230.2), a [CCXXXII §§1–4](ALFA_CCXXXII.md) certyfikat ograniczonych mianowników. Ogólna równość zadanej wagi z progiem należy do C4.
  - **Częściowo.** [CCI](ALFA_CCI.md) usuwa zależność zakończenia CLXXXI od (34.2) przy każdym ustalonym rzędzie. [CCII](ALFA_CCII.md) daje przedział szerokości co najwyżej $2r-2$ na danych wymiernych. Dokładny wybór poziomu w przedziale nadal wymaga C4–C5.
  - **Poprawa.** [CCIX](ALFA_CCIX.md) daje szerokość $r-1$ także przy $0<k<1$ i (209.2). Przy porównaniach samych współczynników brzegowych zostają najwyżej dwa sąsiednie poziomy.
- [x] **C8. Przygotować weryfikowalny certyfikat.** Dla wyniku $M$ zapisać dowód znaków na całej półosi przy $M$ oraz świadectwo porażki przy $M-1$, jeśli $M>0$. Odtworzyć 11 przypadków CXCVIII, styk na brzegu i zero wewnętrzne. Wskazać każde porównanie pozostające założeniem.
  - **Wynik.** [CCIII](ALFA_CCIII.md) i [weryfikator](check_alfa_cc.py) zawierają format, odtworzenie 11 przypadków, oba rodzaje styku i przypadek dwóch zmian znaku. W podanych przykładach nie ma niejawnej operacji rozpoznawania równości.

**Koniec C.** Dla zadeklarowanego modelu danych i klasy funkcji potrafimy ustalić dokładne minimum z certyfikatem albo mamy dowód niemożliwości określonej wersji zadania. Sama trudność obliczeń nie dowodzi niemożliwości. Wynik negatywny dla przybliżeń nie rozstrzyga klasy wymiernej.

## Kolejność pozostałych prac

| Etap | B | C |
|---|---|---|
| 1. Pierwsze otwarte przypadki | B4, B2. Pełna faza przy konkurencji grup i strefa $\xi\to0$. | C4, C5. Po (238.1) rozstrzygnąć $R_1(\alpha)=-A_0(\alpha)/B_0(\alpha)$ w [CCXLI §4](ALFA_CCXLI.md) dla zadanych argumentów. |
| 2. Rozszerzenie zakresu | B5, B6. Zacząć od stopnia 1, następnie zbadać liczność i straty. | C4–C5. Przejść od pierwszego momentu do (222.7) i od punktów algebraicznych do ogólnych punktów styku. |
| 3. Złożenie wyników | B7, B8. Sprawdzić przejścia i przeliczyć resztę na przedział dla minimum. | Po C4–C5 zastosować procedury C6–C8 w rozszerzonej klasie danych. |
