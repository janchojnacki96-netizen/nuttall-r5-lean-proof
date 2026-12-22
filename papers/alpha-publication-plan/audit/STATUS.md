# Audyt teorii alfa · rejestr

> **Zasady od 21 grudnia 2026 r.** [Plan](../Plan_audytu_Alfa.md) · [Mapa kroków](MAPA_DOWODOW.md) · [Przekazanie kodu E02](REPRODUCIBILITY.md)
> Odtwarzamy wskazany dowód krok po kroku. Wynik uzyskany inną metodą zapisujemy osobno. Przy ★ przekazujemy czytelnikowi kod, dane i polecenie. Bez kompilacji, uruchamiania certyfikacji, kolejnych prób i oczekiwania. Kontynuujemy sprawdzanie logiki z jawną zależnością ★. Historyczne wyniki zachowują udokumentowany zakres. Sama gotowość kodu nie rozstrzyga tezy.
>
> **S03.02** · Dla pełnej thety przy $\alpha=3/2$, $r=100$ wystarczalność $m=120$ pozostaje ★. Nie wznawiamy obliczeń przedziałowych. Ta sama zasada obejmuje inne certyfikaty.

> **Bieżący wynik (21 XII, 02:10 CET).** Ścisłe ciągłe pokrycie S03 od **2167/2000 = 1,0835**. Dawne karty oparte na wadliwej wadze 25/4 nadal nie są zaliczone; minimum 120 pozostaje otwarte.

**Stan 21 XII: 24/42 zweryfikowanych.** T03 i T06 zaliczone dla pełnej theta w swoich rozłącznych zakresach. S03 (minimum 120) pozostaje ★.

18 grudnia 2026. Audyt matematyczny, bez Lean, CI i pisania artykułu.

**Stan 18 grudnia, 18:34 CET: 17/42 zweryfikowanych.** N03 i N06 są zamknięte: ścisła wersja Deficytu I obejmuje t=0, a po przejściu do minorów wyznacza dodatkowy pas dodatniości nad przekątną, od pewnego n. N04 zamknięty matematycznie: rzeczywisty mianownik, pełna reszta i oba znaki dla tego samego rzędu, następnie obie strony asymptotyki. Nie jest to wynik Lean. H03 i G05 zachowują jawne otwarte przesłanki; R01 zamknięty: pełna theta dla r=5 wymaga dokładnie jednego całkowania. G01 zamknięty: dwie konstrukcje wykładnicze mają dokładne minima we wszystkich rzędach; G02 zamknięty: dowolnie duże skoki minimów na parach rzędów.

| Zadanie | Tor | Recenzent | Status |
|---|---|---|---|
| F01 · Definicja minimum | A | D | VERIFIED |
| F02 · Normalizacja | A | D | VERIFIED |
| F03 · Momenty i Toda | A | D | VERIFIED |
| D01 · Rewizje | A | D | VERIFIED |
| D02 · Brakujące źródła | A | D | IN PROGRESS |
| D03 · Porównanie treści | A | D | VERIFIED |
| R01 · Dokładnie jedno całkowanie | A | D | VERIFIED — transfer; zależność od wcześniejszych świadectw archiwalnych ★ |
| G01 · G05-E1 i E4 | A | D | VERIFIED |
| G02 · G05-E2 | A | D | VERIFIED |
| H01 · Transformata i kontur | B | E | VERIFIED |
| H02 · Problem macierzowy | B | E | VERIFIED |
| H03 · Znak i progi | B | E | CONDITIONAL |
| H04 · Twierdzenie 1 | B | E | VERIFIED |
| H05 · Niezależna droga | B | E | VERIFIED |
| A01 · Pierwsza poprawka | B | E | CONDITIONAL |
| B01 · Druga poprawka | B | E | CONDITIONAL |
| T01 · $0<\alpha<1/2$ | C | B | REVIEW |
| T02 · $\alpha=1/2$ | C | B | REVIEW |
| T03 · $1/2<\alpha<1$ | C | B | VERIFIED; pełna theta, ustalone α, (38.1) i (38.7) |
| T04 · $\alpha=1$ | C | B | VERIFIED |
| T05 · $\alpha>1$, $2\alpha$ całkowite | C | B | CONDITIONAL |
| T06 · $\alpha>1$, $2\alpha$ niecałkowite | C | E (niezależna recenzja końcowa) | VERIFIED; pełna theta, oba kierunki (38.1), dla każdego ustalonego α z tego wiersza |
| G03 · Jedna waga i sumy | C | B | CONDITIONAL |
| G04 · Przejście krytyczne | C | B | VERIFIED |
| C01 · Twierdzenia 2 i 3 | D | A | VERIFIED — twierdzenia analityczne; liczbowe przykłady odrębnie, archiwum ★ |
| C02 · Twierdzenie 4 | D | A | VERIFIED |
| C03 · Redukcja C6 | D | A | CONDITIONAL |
| Z01 · Zaokrąglanie z CCL | D | A | VERIFIED |
| G05 · Przyrosty i amplitudy | D | A | CONDITIONAL |
| G06 · Zbieżność i oscylacje | D | A | CONDITIONAL |
| N01 · Poziom $2r$ | E | C | VERIFIED |
| N02 · Granica 2 | E | C | VERIFIED |
| N05 · Dolny trójkąt | E | C | VERIFIED |
| N03 · Deficyt I | E | C | VERIFIED |
| N04 · Deficyt II | E | C | VERIFIED |
| N06 · Pas asymptotyczny | E | C | VERIFIED |
| S01 · Certyfikaty | E | C | VERIFIED |
| S02 · Duże rzędy | E | C | CONDITIONAL |
| S03 · Inne wykładniki | E | C | IN PROGRESS (logika); ★ globalne górne świadectwa: pełna theta 120 i para 201 |
| E01 · Zgodność redakcyjna | Koordynator | – | IN PROGRESS |
| E02 · Odtwarzalność | Koordynator | – | IN PROGRESS |
| E03 · Ostateczna decyzja | Koordynator | – | OPEN |

## Rozdziały

| Nr | Zakres | Pierwsza kontrola zależności | Decyzja |
|---|---|---|---|
| 1 | Rząd 5 i kongruencja | F01,F02,R01 | OPEN |
| 2 | Podstawy i znaki | F01,F03 | OPEN |
| 3 | Istnienie i minima | F01,H04,H05,C01,C02 | OPEN |
| 4 | Prawa wzrostu | D02,G01,G02 | OPEN |
| 5 | Klasyfikacja alfa | T01–T06 | OPEN |
| 6 | Inne funkcje i przejścia | G03,G04,A01,B01 | OPEN |
| 7 | Statystyka i oscylacje | G05,G06 | OPEN |
| 8 | Algorytmy i zaokrąglenia | C02,C03,Z01 | OPEN |
| 9 | Nuttall i poziom 2r | F01,N01 | OPEN |
| 10 | Granica i deficyt | N02–N04 | OPEN |
| 11 | Obcięcie theta | D02,S01–S03 | OPEN |
| 12 | Mapa D(n,r) | N01,N03,N05,N06 | OPEN |

18:34 CET: H04 i H05 w niezależnej recenzji. Odnaleziono archiwum tabeli 1024 (D02); świeże przeliczenie i analiza G08.T3 przed akceptacją. Część skalarna G04 oraz lokalny krok C03 nie zastępują globalnego znaku. G06 rozdziela zbiór skupienia profilu od zbioru skupienia rzeczywistych minimów.

18:54 CET: 17/42. C02: przedział co najwyżej r kandydatów po niezależnym sprawdzeniu wejść, nie algorytm dokładnego minimum. G04: odrębne pokrycie zewnętrzne, model trzech okien tylko przy ograniczonych amplitudach. D02: 13 kontrolnych znaków, nie pełny przebieg tabeli 1024.

19:14 CET: H05 i C02 zweryfikowane. Dla skończonej klasy i 0<α≤1 istnieje skuteczny poziom przy każdym ustalonym r. Dla wymiernych danych algorytm zwraca co najwyżej r kandydatów, niekoniecznie dokładną wartość minimum. G04: dolny świadek przy styku odtworzony w swoim zakresie; G06: dla pełnego szeregu pozostaje osłona ważonej wariacji.

19:31 CET: **20/42.** D03 ukończone przez lekturę pięciu przypiętych źródeł. T02: przekazano do niezależnej oceny replikę źródłowych osłon II §4(2) i złożenie obu stron. G04: uzyskano argument górny w zakresie XLVII, do porównania z dolnym świadkiem oraz rachunkiem przejścia. G06: osobne osłony ogonów, nadal bez pełnego sklejenia konturów.

19:54 CET: **20/42.** W T02 niezależnie odtworzono 91 współczynników, osłonę II §4(2) i pełny sygnał theta; pozostają I §7(8) na całym kompakcie oraz transfer osłony operatorowej do transformaty. T03: wykazano ujemny znak lokalnie przy zerze, nie asymptotykę. G06: zawężono brak do warstwy końcowej. D02: wykonano niezależny certyfikat r=23, nie pełne 1024. S01: nadal trwa końcowa część VI.

20:11 CET: **21/42.** S01 zweryfikowane dla 1≤r≤81: 73 zgodne minima, trzy różnice +1 i pięć −1. Dodanie trzeciego składnika przywraca minimum pełnej sumy w każdym z ośmiu wyjątków. Nie jest to wynik asymptotyczny. H04-R sprawdzone niezależnie dla skończonej klasy 0<α<1, nie pełne (34.2). T02, T03 i G06 zachowują jawne analityczne zależności.

20:34 CET: **21/42.** Niezależny przebieg przedziałowy T02 I §7(8) objął oba zakresy β. Całe T02 pozostaje w recenzji: etap (U) wymaga sprawdzenia starszych globalnych osłon konturowych. T03: (37.1) i lokalne (38.6) odtworzone przy jawnych wejściach; wciąż brak jednolitego znaku odniesienia. G06: pełny świadek wymaga osłony niskich wag po odcięciu. S02: przypadek dokładnego zera sprawdzony w modelu lokalnym, wynik dla dużych rzędów pozostaje warunkowy.

20:53 CET: **21/42.** Sprawdzono kierunki oszacowań niezależnego certyfikatu T02; normowy lemat kontrakcji nadal w recenzji. T03: przeniesienie znaku i próg całkowity odtworzone przy wejściach z XXXIV i XX–XXIII. G06: uzyskano osłonę reszty odcięcia dla niskich wag, do niezależnej kontroli i złożenia z całym wyznacznikiem. S02: odtworzono wykładniczą osłonę różnicy jąder w pasie krytycznym; zliczanie wyjątków pozostaje w recenzji.

21:13 CET: **21/42.** T02: koszt globalnej odwrotności odtworzony, otwarte stare rozwiązanie na ruchomych dyskach. T03: kontrola XXIII.1–2 odtworzona przy geometrii XX.2. W G06 wykluczono osłonę na pierwotnym nieruchomym konturze i skorygowano rachunek kosztu dla c₂; potrzeba jeszcze rzeczywistej deformacji. S02: odtworzono argument zliczania różnic o dwa przy jawnych wejściach; silniejsza teza nadal w recenzji.

21:34 CET: **21/42.** T02: odtworzono kontrolę ruchomych dysków i odwrotności przy bazowej osłonie części III. T03: odtworzono lokalne dopasowanie Airy’ego; pozostają globalne wejścia XIX/XXI i pełne pokrycie znakiem. G06: rozdzielono osłony łączników i różnicy po odjęciu brzegu. S02: zliczanie wszystkich niezerowych różnic pozostaje warunkowe. Uruchomiono niezależne kontrole G03, A01, T04, T05 i S03.

21:56 CET: **22/42.** Zamknięto T04: obie części deficytu używają tego samego jądra i minimum, a ich osłony dają współczynnik 2 przy α=1. S03: odtworzono kontrolę (4,0) w zwykłej rozmowie; (201,120) nadal ma tylko zweryfikowane źródła i historyczny log. G03: niezależnie potwierdzono kontrprzykład dwóch wykładniczych. W A01 odróżniono profil skalarny od minimum i wskazano otwarty przypadek trwałego styku. Dla T05 suma i para zachowują się inaczej przy α=3/2; asymptotyka pozostaje warunkowa. Rozpoczęto B01 i oddzielne α=2.

22:13 CET: **22/42.** B01: sprawdzono znaki literalnej drogi v, ale brakuje jednostajnej osłony podwójnej całki na rosnącym odcinku u. A01: przykład trwałego remisu działa na profilu skalarnym, nie rozstrzyga (188.1). G03: rozdzielono V=0 i V>0; dokładne znaki wielokolumnowe pozostają do sprawdzenia. T05: dla α=2 potwierdzono wspólne odniesienie i lokalny rachunek, nie pełny wynik. Uruchomiono T06 dla 5/4; kontrola certyfikatów S03 w toku.

22:33 CET: **22/42.** G03: zamknięto rachunek wielokolumnowy przy j≈r, nadal trzeba sprawdzić wejście momentowe. B01: odtworzono górną osłonę wysokiej drogi przy jawnych wejściach, ale nie separację dokładnych progów. A01: rozdzielono błąd aproksymacji od wkładu mieszanego. T06: zweryfikowano lokalną domenę pełnej theta i właściwy wykładnik skoku 5/2; globalny znak otwarty. S03: sprawdzono ścisły dolny świadek dla (3,0); górne certyfikaty nadal wymagają odtwarzalnego zapisu. Brak nowego pełnego zaliczenia.

22:54 CET: **22/42.** G03: odtworzono przejście momentowe (49.7) i ograniczono górny problem do j<m+D₀. B01: niezależny test pozwala rozdzielać progi na rzędach z dostatecznym zapasem; nie daje dokładnych minimów. A01: doprecyzowano wybór malejących promieni i budżet znaku po przybliżeniu. T06: środkowe drogi sprawdzone przy wejściach XXXVI; pełny zewnętrzny znak blisko θ=1 nadal otwarty. S03: po przerwanym przebiegu zlecono odrębną reprodukcję górnego certyfikatu (3,0).

23:14 CET: **22/42.** B01: poprawiono model odniesienia dla mieszanych pochodnych; reszta dokładnego siodła nadal wymaga dowodu. S03: zidentyfikowano odtwarzalny pakiet (3,0) i uściślono transfer między całkowaniami; oryginalny środkowy test Arb nie został uruchomiony ponownie. Dla T06 potwierdzono osłonę wysokiego pionu w odciętej domenie; otwarty pozostaje znak poza odcięciem. G03: wydzielono normę Cauchy’ego na ruchomych wyjściach. A01: jawny budżet reszty zredukowano do wariacji dwóch rzeczywistych miar.

23:34 CET: **22/42.** Dla T06 odtworzono ścisły znak na dalekim ogonie i styku ze wspólnym odcięciem. B01: ilościowy budżet H3 uzyskano względem konstrukcji potencjału. G03: zaproponowano osłonę operatorową; trzeba sprawdzić połączenia konturów na właściwych skalach. A01: wariacja sprowadzona do względnej amplitudy (92.5) po zaokrągleniu. S03: odnotowano świeży przebieg dla dwóch dolnych świadków (6,2); górne certyfikaty nadal oczekują na reprodukcję. Żadnego z tych pełnych zadań nie zaliczono.

23:54 CET: **22/42.** G03: lokalny styk okręgu i wyjścia sprawdzony, norma globalna otwarta. T06: małe rozmiary na całej półosi sprawdzone osobno, kontrola pośrednich nadal otwarta. B01: najbliższe części trzeba grupować, nie odrzucać; pełny wyznacznik nadal wymaga osłony. A01: względna amplituda utrzymuje się na pierścieniu wokół dobrego czasu, ale nie na całym oknie czasowym. S03: świeży raport górnego certyfikatu dla pełnej theta tylko na 0<u≤1/25, bez zaliczenia pełnej pary (6,2).

19 grudnia, 00:14 CET: **22/42.** T06: reżim dodatniego skończonego δ/ε przeszedł lokalną kontrolę, przy wejściach operatorowych; do sprawdzenia δ/ε→∞. G03: rozdzielono konkretne fragmenty w skali pośredniej. B01: domknięto warunkowy rachunek mieszanego minora; pełny skok i zewnętrzna reszta pozostają otwarte. A01: wykryto i skorygowano pomylenie skali czasu w pomocniczej recenzji, nie w manuskrypcie. S03: doszedł raport certyfikatu pełnej theta do u=1/10; całe zadanie nadal otwarte.

19 grudnia, 00:34 CET: **22/42.** T06: udokumentowano wejścia dla ostatniego reżimu δ/ε→∞; pozostaje niezależne połączenie z dokładną macierzą. G03: domknięto lokalny styk przy Mb. B01: pierwszy odrzucony pierścień ma zapas, nadal otwarta odległa droga i pełny skok. A01: skala czasu i zapas po zaokrągleniu uzgodnione na drodze zamrożonej; pozostaje porównanie dróg fizycznych. S03: nowy raport dla wszystkich pięciu rozmiarów na [1/10,1/4], nie dla całej półosi.

19 grudnia, 00:54 CET: **22/42.** T06: złożenie operatorowe działa warunkowo; wydzielono dopasowanie pełnej transformaty przy θ=0 bez niedozwolonych pochodnych. A01: porównano dokładnie wewnętrzne funkcjonały, nie pomijając grupy końcowej. G03: sprawdzono styk przy η, poza nim norma globalna nadal otwarta. B01: prawa droga odtworzona warunkowo, pełny skok pozostaje. S03: odnotowano świeże pokrycie do u=1/2 i skorygowano dolny margines rzędu 5.

19 grudnia, 01:10 CET: **22/42.** B01: wykryto naturalną granicę dla dozwolonej nieskończonej sumy, stąd pełny skok (EXT) pozostaje nieudowodniony. G03: osłony wyjść radialnych zredukowały normę do par zwartych. A01: po zachowaniu grupy końcowej otwarte są globalne łączniki. T06: przedstawiono dopasowanie przy θ=0 względem geometrii łuku. S03: nowy kandydat obejmuje u≥1/2, z osobną kontrolą transferu; nie zmieniono statusu.

19 grudnia, 01:30 CET: **22/42.** B01: skrócono skok i zbudowano drogę w domenie zbieżności; nowy rzeczywisty łącznik pozostaje. A01: osłonięto pierwszy pion tylko dla skończonego początku. G03: lokalna norma dla centralnych brzegów, bez pełnego złożenia. T06: kandydat dopasowania dla θ→0, przy dokładnych parametrach i jawnych wejściach. S03: poprawiono ilościowy transfer i odróżniono go od globalnego znaku.

19 grudnia, 01:50 CET: **22/42.** B01: początkowy odcinek rzeczywistej reszty ma kandydacką osłonę po zaokrągleniu; brakuje dopasowania środkowej drogi. A01: odtworzono kasowanie pionu przy X_c i J_n dla skończonej części. G03: oszacowano przeciwną parę soczewek przy końcach. T06: lokalny argument dla θ z granicą wewnątrz (0,1); pozostaje θ→1 przy δ/ε→∞. S03: świeży raport certyfikatu pary m=6 koło zera, bez zaliczenia dalszego odcinka.

19 grudnia, 02:10 CET: **22/42.** B01: dokładne kasowanie przy s/16 i osłona krótkiego narożnika; całe lewe przejście otwarte. A01: skontrolowano rzeczywisty początek. G03: osłona dla O±–C pod warunkiem wspólnej interpolacji. T06: odtworzono ostatni lokalny reżim θ→1, ale potrzebne pełne złożenie macierzy. S03: zgłoszono bezpośredni przebieg pary m=6 do u=1/25, bez zatwierdzenia całej półosi.

19 grudnia, 02:30 CET: **22/42.** B01: lewa karta z jądrem osłonięta dla połączonej zwycięskiej grupy przy zachowaniu jej kosztu, nie dla pełnej amplitudy. A01: warunkowa osłona podniesionego wykresu XC tylko dla skończonego początku. G03: przeciwne bloki okrąg–soczewka mają kandydacką normę O(b^(16/3)). T06: złożenie macierzy poprawne algebraicznie; brak potwierdzenia geometrii całego łuku dla granic p/q<1. S03: zgłoszono 50/50 nowych przedziałów pary m=6 do u=1/10, bez niezależnego uruchomienia.

19 grudnia, 02:50 CET: **22/42.** T06: kontrola geometrii na zwartych zakresach p/q<1; reżim p/q→1 i globalny mały skok nadal otwarte. B01: własny blok pierwszej wagi przy k>k_c, warunkowo; przy k_c potrzebny ruchomy łącznik. A01: rozdzielono wejście do konturu końcowego i zachowaną masę. G03: rozliczono dalsze pary z okręgami Airy’ego. S03: zgłoszono 20/20 nowych komórek pary do u=1/8.

19 grudnia, 03:10 CET: **22/42.** T06: sprawdzono mechanizm utrzymujący geometrię środka także przy p/q→1; mały skok i norma nadal do kontroli. B01: ruchome odcięcie daje zapas kwadratowy, ale dotychczasowe oszacowanie siodłowe nie jest jednostajne na progu. A01: wyjście i powrót do V_* rozliczone przy osłonie amplitudy, dalszy pion otwarty. G03: spis typów par kompletny, nie złożenie podkart. S03: zgłoszono 58 dalszych komórek dla pary do u=1/4.

19 grudnia, 03:30 CET: **22/42.** G03: złożenie podkart I bez kosztu ich liczby. T06: bilans małego skoku toleruje malejące a i χ; pozostaje właściwy jednorodny problem brzegowy. B01: lokalna osłona siodłowa na zwężonej dziedzinie, brak dokładnego łącznika. A01: warunkowa osłona wysokiego pionu. S03: zgłoszono 76/76 komórek pary do u=1/2, bez niezależnej reprodukcji.

19 grudnia, 03:50 CET: **22/42.** S03: zgłoszono algebraiczny certyfikat ogona pary dla u≥1/2, więc są kandydackie certyfikaty od 0 do nieskończoności; pozostaje wspólny manifest i niezależne odtworzenie. G03: osłona obu brzegów O. T06: mechanizm nieosobliwości z dokładną amplitudą odtworzony warunkowo. B01: zamknięto lokalne dopasowanie łącznika przy założeniach źródłowych. A01: pierwszy konkurencyjny blok daje zaniedbywalny pełny wkład, nie cała reszta.

19 grudnia, 04:10 CET: **22/42.** G03: złożona norma geometryczna pełnego konturu O(b⁻²) przy zweryfikowanych osłonach blokowych. T06: sprawdzono niekołową konstrukcję jądra; pozostaje podpis. B01: potrzebna kontrola dwustronna i korekta normalizacji dalszych wyjść. A01: warunkowo rozliczono daleki prawy ogon, nie resztę łączników. S03: zgłoszono manifest obu pełnych pokryć i naprawione dolne świadki; niezależne odtworzenie w toku.

19 grudnia, 04:30 CET: **22/42.** S03: zgłoszono ponowne obliczenie obu dolnych świadków; otwarte górne certyfikaty. T06: końcowy znak przez ciągłość fizycznego wyznacznika przy założeniu niezerowości na całej drodze. G03: arytmetyka małego skoku poprawna, potrzebna holomorfia dokładnej amplitudy. B01: osłona skończonych dalszych wyjść z pełną normalizacją, brak kontroli dwustronnej. A01: zidentyfikowano brak jednolitego ubytku na prawym łączniku.

19 grudnia, 04:50 CET: 22/42. S03: odtworzenie pełnej sumy m=2 na [0,1/25] wykryło błędne włączenie ogona momentu; po poprawce lokalne testy nadal przechodzą, dalsze przedziały w kontroli. A01: stara droga traci zapas przy U_R; nowa ma skalarne tłumienie, lecz jej sklejenie pozostaje warunkowe. B01: pełna rura geometrycznie dostępna, lewa osłona nadal otwarta. T06: odtworzono osłonę jednego reżimu z jawnymi przesłankami.

19 grudnia, 05:10 CET: 22/42. S03: ponowny przebieg 139 komórek na [1/25,1/2] dla pełnej sumy m=2, po doprecyzowaniu osłony Cauchy’ego; pozostał nieograniczony ogon i certyfikat pary. G03: jednolity stały wykładnik XXXI (31.3) nie przenosi się do XL; dla k=1 skala qb^(13/2) jest wystarczająca. B01: kandydacka pełna osłona (A) dla pierwszej wagi, do sprawdzenia na dokładnej macierzy, bez EXT. A01: homologia ze zgodnymi końcami, bez kontroli brakującego styku. T06: kontrola θ→0 obejmuje t=0.

19 grudnia, 05:30 CET: 22/42 zadań. S03, α=5/2 i r=5: odtworzono ostatni odcinek dla pełnej sumy; wraz z wcześniejszymi odcinkami i dolnym świadkiem daje to minimum 2 w wariancie pełnym. Górny certyfikat pary m=6 jest w ponownej kontroli. B01: zlokalizowano pozostały brak na krótkim wyjściu przed κS; EXT nadal otwarte. A01: kasowanie pionów przy U_R pod warunkami, pozostaje wspólny dobór parametrów. T06: pełna ważona reszta w reżimie pośrednim osłonięta, lokalna asymptotyka nadal warunkowa.

19 grudnia, 05:50 CET: 22/42. S03: dla pary α=5/2, m=6 odtworzono początek 0≤t≤1/200. B01: odtworzono krótkie wyjście (14), do sprawdzenia wspólne złożenie skończonego konturu i osobno EXT. T06: w pośrednim reżimie odtworzono osłonę amplitudy przy geometrii XXIII. A01: literalne (44.2) traci ścisłość na krytycznym C_e; sprawdzamy zastępczy mechanizm XC. G03: odtworzono połączenie (39.9)–(40.4) dla lewego końca.

19 grudnia, 06:10 CET: 22/42. Odtworzono drugi odcinek certyfikatu S03 dla pary m=6 (83 komórki, 415 znaków). B01: warunkowe złożenie dla dosłownej macierzy na skończonym konturze, nie EXT. T06: osłony dla θ we wnętrzu (0,1) i δ/ε→∞ przy geometrii źródłowej. G03 i A01: lokalne złożenia przy jawnych wejściach. Bez nowych zaliczeń całych zadań.

19 grudnia, 06:30 CET: 22/42. S03: odtworzono kolejne dwa odcinki dla pary m=6, łącznie 70 komórek i 350 znaków. B01: bezwzględna osłona pierwotnego ogona zwycięzcy nie wystarcza do wykazania małości perturbacji. T06: odtworzono amplitudę z ruchomym początkiem w ostatnim reżimie przy dokładnej geometrii. A01: pełny moment nie zmienia się przy zamrożeniu drogi; pozostają boki literalnej deformacji. G03: przejście do dosłownej macierzy przy danych fazowych i osłonie jądra, nie pełne (XL.1).

19 grudnia, 06:50 CET: 22/42. S03: wszystkie zwarte odcinki pary m=6 odtworzone (ostatnie 134 komórki oraz dokładny styk z u≥1/2); trwa kontrola nieograniczonego odcinka. T06: wysokie piony w ostatnim reżimie osłonięte przy geometrii źródłowej; w kontroli złożenie. A01: zamknięto boki dla jednego bloku przy jawnych wejściach. B01: jawny koszt łącznika nie daje automatycznej małości. G03: ostatnie niezależne wejście analityczne do (XL.1) dotyczy λ→2, ε→e>0.

19 grudnia, 07:10 CET: 22/42. W S03 zakończono niezależne odtworzenie przypadku α=5/2, r=5: minima wynoszą 6 dla dwóch składników i 2 dla pełnej sumy. Pozostałe przykłady S03 są otwarte. T06: wyczerpanie przypadków i złożenie warunkowe, do weryfikacji jednostajność znaku ogona w punkcie kotwiczącym. G03: naprawa obcięcia w XXXII przy dodatniej granicy ε, nadal warunkowa. B01: dokładne kasowanie łącznika dla pełnej wagi, nie dla samego ogona. A01: sumowanie bloków warunkowe; pozostaje kompletna podpisana dekompozycja.

19 grudnia, 07:30 CET: 22/42. S03: zastępczy dokładny certyfikat dla α=4, r=4 i pary m=3 obejmuje u≥1/5, bez wznowienia źródłowego pmiddle.py; początek pozostaje w kontroli. T06: odtworzono mechanizm kotwicy dla p≤q, w weryfikacji pełna indukcja majoranty i zakres p/q. G03: poprawiono wyjście graniczne przy a=0. B01: wyodrębniono wąski pas wymagający wspólnej deformacji x,w. A01: rozkład reszty kompletny przy wejściach, pozostaje pełny rachunek minorów.

19 grudnia, 07:50 CET: 22/42. S03: oba zakresy górne dla pary α=4, r=4, m=3 pokryte przez certyfikaty zastępcze; pozostają dolny świadek i pełna theta. T06: przejście Tody i stała wspólna dla p≤q sprawdzone przy dokładnych osłonach wejściowych. G03: jednostajne (30.7) także na odchylonym wyjściu; kontrola transformaty pozostaje osobna. B01: lokalny spadek dwuwymiarowy, bez homologii dalszych ramion. A01: teleskop minorów działa przy wspólnej dziedzinie holomorficznej, która pozostaje w kontroli.

19 grudnia, 08:10 CET: 22/42. S03: dokładna minimalność 3 dla pary przy α=4, r=4; pozostaje pełna theta. T06: literalne wejścia analityczne i krok Tody dla ścisłego znaku ogona sprawdzone, trwa łączenie z dokładną macierzą. G03: daleki ogon transformaty na odchylonym wyjściu osłonięty, do kontroli odcinek zwarty. B01: lewe ramię z ujemnym kosztem przy dostrojeniu, bez identyfikacji szwu X=δ. A01: wspólne otoczenie U_R potwierdzone, wymaga śledzenia odjęcia członu odniesienia na K.

19 grudnia, 08:30 CET: 22/42. S03: pełna theta α=4, r=4, m=0 sprawdzona od zera do u=1/5, z dokładnymi zerami na brzegu; do zamknięcia (3,0) potrzebny nieograniczony odcinek. T06: ścisła kotwica przeniesiona przez 2q całkowań do właściwej macierzy; pozostaje niezależna niezerowość poza ogonem. G03: zwarty łącznik w reżimie a=0 rozliczony przy wejściach, pozostaje ogólna kotwica XL.1. B01: szew X=δ kasuje się dokładnie jako funkcjonał. A01: pierwsza waga odjęta przed testowaniem; pozostają przeniesione pozostałe transformaty.

19 grudnia, 08:50 CET: 22/42. W S03 zamknięto drugi dokładny przykład: α=4, r=4 daje 3 całkowania dla dwóch składników i 0 dla pełnej sumy. Pozostały przypadek α=3/2 i dalsze twierdzenia S03 są osobne. G03: kotwica rodziny k≥2 i małe rangi rozliczone, bez ogólnej niezerowości. T06: pełne pokrycie logiczne przy wejściach, niezależna kontrola wspólnej rury amplitudowej nadal potrzebna. B01: przy X=0 nie powstaje dodatkowy brzeg. A01: literalny podział przy X_c pozwala odjąć i rozliczyć interpolację przed dalszą deformacją.

19 grudnia, 09:10 CET: 22/42. Dla S03 zlokalizowano źródłowe α=3/2, r=100 i cztery wymagane świadectwa; trwa ponowne wykonanie dolnego świadka pełnej theta. T06: skalarne dopasowanie na zakładce w ostatnim reżimie zrekonstruowane; do kontroli pierwsza kolumna przy obcięciach. G03: parametr λ∞≤1 rozbity bez luki zakresowej, jednak (21.4) dla pojedynczej wagi wciąż w kontroli. B01: prawe ramię rozliczone warunkowo do X=2, pozostaje dalszy odcinek. A01: niecentralna transformata rozliczona przy osłonach źródłowych; następna interakcja zachowanych miar.

**19 grudnia, 09:30 CET: 22/42 zweryfikowanych.** S03: dla α=3/2,r=100 pierwszy dolny test daje zgodny znak numerycznie, ale pierwsze niezależne przedziały tracą znak już przy 15. ilorazie. B01: oszacowano nieograniczony ogon zwycięskiej grupy przy zachowaniu przyjętych osłon macierzy; przegrywające grupy nadal otwarte. T06: krok pierwszej kolumny rozliczony przy założeniu małego skoku i odwracalności. G03: lokalna osłona (21.4) dla ε∞>0; pozostaje narożnik ε→0 i globalne złożenie. A01: niewielki wpis mieszany nie zastępuje sumowania wszystkich minorów.

**19 grudnia, 09:50 CET: 22/42 zweryfikowanych.** S03: odtworzono ścisłe ujemne świadectwo pełnej theta dla α=3/2,r=100,m=119,t=7/128; zatem minimum pełnej theta jest co najmniej 120. Trzy dalsze świadectwa potrzebne do (201,120) są nadal otwarte. A01: zsumowano mieszane minory warunkowo; otwarta redukcja rozciągłych skupień do punktów. T06: rozwiązanie jednorodne daje niesingularność skończonego modelu przy osłonach skoku; trwa spięcie z rzeczywistą pełną macierzą. G03: w narożniku osłonięto człony brzegowe. B01: oszacowano jedną przegrywającą grupę warunkowo w tej samej karcie; EXT pozostaje otwarte.

**19 grudnia, 10:10 CET: 22/42 zweryfikowanych.** S03: drugi dolny świadek, dla pary przy α=3/2,r=100,m=200,t=0, przechodzi dokładną walidację na niezależnie wygenerowanych przedziałach. Do (201,120) pozostają dwa górne certyfikaty na całej półosi. T06: dokładna aktualizacja niezerowości w trudnym reżimie daje iloraz 1+o(1) przy osłonach skoku i budżecie zewnętrznym. A01: osłona redukcji skupień zależy od rzeczywistego (92.5), nie od samych mas. G03: skończona droga w narożniku sprawdzona, do osobnego rozliczenia (26.4). B01: odrzucono jedną ustaloną dodatkową grupę; pozostała niejednorodna suma EXT.

**19 grudnia, 10:30 CET: 22/42 zweryfikowanych.** G03: oba nieograniczone wyjścia w narożniku mają wykładniczo małą wariację dla literalnej transformaty; brakuje zszycia z dokładnym jądrem. B01: pierwsza mała wiązka przegranych osłonięta jako suma warunkowo, pozostają inne skale i nieskończony ogon. A01: względna osłona (92.5) dla drugiego maksimum odtworzona przy wcześniejszych wejściach; kontrolowana jest ich zgodność. T06: istnieje jedna ciągła fizyczna rodzina ze stałymi p,q, pozostaje niezależna niezerowość w strefie przejściowej. S03: oba dolne progi odtworzone, brak gotowego górnego certyfikatu.

**19 grudnia, 10:50 CET: 22/42 zweryfikowanych.** G03: dokładna aktualizacja w narożniku działa warunkowo; do oddzielnej kontroli jednorodny problem dla macierzy odniesienia. T06: porównywalna strefa ε~δ przeszła przy osłonach operatorowych; zostaje δ/ε→0. B01: wyznaczono miejsce pierwszej luki w kolejnej wiązce, tj. wspólną osłonę kwartową. A01: wykryto brak dopasowania przedziałów dobrego czasu w CLXXXVII/XCII; zaproponowano lokalną poprawkę przy warunkach liczności i transwersalności. S03: pojawił się początek raportu o dodatnich znakach w t=0 i na krótkim odcinku, bez dostępnych danych końcowych; poproszono o odzyskanie certyfikatu. Niczego nie zaliczono bez zapisanej osłony.

**19 grudnia, 11:10 CET: 22/42 zweryfikowanych.** S03: stara rozmowa osiągnęła limit długości; kontynuacja dostała najpierw ścisły test t=0 dla pełnej theta m=120. T06: w ostatniej przeanalizowanej klasie δ/ε→0 osłonięto deformację i zewnętrzną miarę, warunkowo na operatorze; sprawdzane jest pełne pokrycie parametrów. G03: wykluczono kołowość problemu jednorodnego w narożniku przy danych skalarnych. A01: dopisano ilościowy lokalny wybór czasu przy jawnych hipotezach. B01: osłoniono szew kwartowy warunkowo; pozostaje nieskończona pula wag.

**19 XII, 11:30:** 22/42. G03 i T06 mają pełniejsze rozbicie podciągów, nie komplet wszystkich oszacowań. B01: sumowalna osłona dalekiego ogona przy założonej kontroli dokładnego jądra. S03: pierwsza niezależna kontrola w zerze potwierdza j=1 analitycznie; zgłoszony dodatni znak j=2 wymaga replayu, j=3 nadal nierozstrzygnięty w tej próbie.

**19 XII, 11:50:** 22/42. Odtworzono ścisłe znaki j=1–5 w t=0 dla pełnej theta po 120 całkowaniach przy α=3/2. Nie jest to pokrycie j≤100 ani dodatniego t. T06 zawęża pozostałą kontrolę po rozszerzeniu pasma ilorazów; B01 i A01 nadal warunkowe.

**19 XII, 12:10:** 22/42. S03: w niezależnym odtworzeniu pełna theta po 120 całkowaniach ma właściwe znaki w zerze do j=12 (α=3/2). T06: pięć reżimów po redukcji do większych rang; bez niezależnego domknięcia małych rang na całej półosi. A01, B01 i G03 pozostają warunkowe.

**19 XII, 12:30:** 22/42. S03: pełna theta α=3/2 po 120 całkowaniach ma odtworzone właściwe znaki w zerze do j=40. Nie jest to certyfikat całego r=100 ani dodatnich t. T06: odtworzono redukcję małych rzędów poprzez dokładny wielomian całkowy; pozostają wspólne wejścia geometryczno-operatorowe. G03, B01 i A01 dalej otwarte.

**19 XII, 12:50:** 22/42. W S03 odtworzono poprawne znaki pełnej theta dla α=3/2 po 120 całkowaniach w t=0 do j=61. Pozostałe j oraz dodatnie t nadal otwarte. T06: odtworzono wspólny budżet operatorowy przy wcześniej kontrolowanych osłonach skalarnych; trwa końcowe sprawdzenie całego (34.2).

**19 XII, 13:10:** 22/42. W S03 rzędy j≤80 mają odtworzone właściwe znaki w zerze dla pełnej theta α=3/2 po 120 całkowaniach. Brak j=81…100 oraz dodatnich t. T06 ma niesprzeczny łańcuch warunkowy; pozostaje niezależna kontrola zgodności amplitudy i geometrii w tej samej tubie.

**19 XII, 13:30:** 22/42. S03: pełna theta α=3/2 po 120 całkowaniach, komplet znaków j=1…100 w t=0 niezależnie odtworzony. Nie jest to górne świadectwo na półosi; dodatnie t nadal otwarte. T06 i G03 zawężają pozostałe warunki konturowe; B01 i A01 warunkowe.

**19 XII, 13:50:** 22/42. S03: odtworzono pierwszy dodatni przedział [0,2^−1375] dla pełnej theta α=3/2, m=120, j≤100. Skala jest zbyt mała do praktycznego pokrycia półosi; dalsza kontrola wymaga ostrzejszej osłony. Pozostałe tory nadal w audycie.

**19 XII, 14:10:** 22/42. S03: istotnie rozszerzono certyfikowany odcinek dla pełnej theta α=3/2 po 120 całkowaniach do [0,1/512], wszystkie j≤100. Półoś i para pozostają otwarte. G03 ma pełną klasyfikację warunkową, T06 sprawdzony rdzeń K_q.

### 19 XII 14:30 CET — 22/42 VERIFIED, bez zmiany statusów całych zadań
Częściowe: G03 zakotwiczono na ogonie (ten sam poziom całkowania), T06 rozliczono fazę na szwie soczewki z dyskiem Airy’ego, B01 warunkowy szew lewej karty, A01 warunkowe sumowanie mieszanych minorów Fredholma. S03: dla pełnej theta α=3/2, m=120, wszystkie 100 prefiksów ściśle dodatnie na sąsiedniej komórce [1/512,1/256]; łącznie [0,1/256]. Reszta półosi i górny próg dla pary jeszcze otwarte.

### 19 XII 14:50 CET — nadal 22/42 VERIFIED
G03: izolowana osłona poziomego łącznika rozliczona na źródłowych wejściach. T06: audyt dopasowania Airy’ego na pełnym okręgu pod jawnymi przesłankami. B01: warunkowy zewnętrzny szew, nie cały EXT. A01: dokładne anulowanie skoku w mieszanym teście na jednym wyjściu, nie cała jednostajność transportu. S03: niezależnie odtworzony zakres do 1/256; w toku odbiór i odtworzenie nowych komórek, bez awansu statusu.

### 19 XII 15:10 CET — 22/42 VERIFIED, przedział S03 znacząco wydłużony
Niezależnie odtworzono siedem kolejnych domkniętych komórek [1/256,1/32]. Razem z poprzednimi świadectwami dodatniość wszystkich 100 podpisanych wyznaczników pełnej theta α=3/2 po 120 całkowaniach jest potwierdzona na [0,1/32]. Bez twierdzenia o całej półosi. G03, B01, A01 i T06 zachowują dotychczasowe statusy; przybyły kontrole lokalne, nie całe dowody.

### 19 XII 15:30 CET — 22/42 VERIFIED; A01: konkretna luka w identyfikacji błędu (146.2)
Nie zmieniać statusu całej tezy. W S03 nadal niezależnie odtworzono [0,1/32]; następne komórki pozostają w toku i bez zaliczenia. W T06 rozliczono lokalne końce odcięcia przy przyjętych wcześniejszych normach, w B01 prawy transfer zależy od dokładnej homologii, a w G03 norma na rurze od źródłowego zapasu fazy.

### 2026-12-19 15:50 CET — kolejna runda recenzji

22/42 VERIFIED, bez zmian. A01: dokładny wspólny rozkład usuwa komutator, otwarta jednorodna osłona kompletnego dalekiego uzupełnienia. B01: ścisłe kasowanie przy ustalonym czasie, nieudowodniona potrzeba ani kontrola różniczkowania części interpolowanych. T06: skalarna osłona wariacji przy wejściu fazowym i zgodności odcięcia z fizyczną transformatą. G03: wymagany wspólny dysk analityczny dla małych rang. S03: odebrano rozszerzenie do 25/256; trwa niezależne odtworzenie, dotychczas zaakceptowany zakres pozostaje [0,1/32].

### 2026-12-19 16:10 CET — zakresy częściowe

22/42 VERIFIED. G03: wspólny dysk małych rang B≥1 oraz normalizacja osłony krzywizny. B01: argument znakowy nie różniczkuje interpolacji, lecz potrzebuje jednej odwracalnej rodziny. A01: oddzielono dalekie końce od lewego odcinka przejścia. T06: regularna faza na pełnym pionie przy regularności rzeczywistego łuku, nadal otwarte fizyczne odcięcie. S03: kolejne komórki pozostają w odtwarzaniu; pojedyncze zaliczenia nie zastępują całej półosi.

### 2026-12-19 16:30 CET — S03, certyfikat do 25/256

Niezależne odtworzenie pakietu przedziałowego: rzeczywiste znaki wszystkich 100 początkowych wyznaczników pełnej theta, α=3/2 i m=120, na 17 nowych domkniętych komórkach [1/32,25/256]. Po sklejeniu z poprzednimi certyfikatami pokrycie wynosi [0,25/256]. Nie jest to certyfikat całej półosi ani równanie m(100)=120. S03 nadal IN PROGRESS i licznik pozostaje 22/42.

### 2026-12-19 16:33 CET — kolejne kontrole analityczne

22/42 VERIFIED. G03: znormalizowana krzywizna i dopasowanie małych rang na tych samych p,m sprawdzone po wejściu dysku; reszta XL.1 nadal audytowana. B01: kontrakcja wspólna dla całej interpolacji, pod warunkiem wspólnej osłony amplitud i normy Cauchy’ego. T06: ujemny odcinek znika dokładnie po odwróceniu pionu; zachować ten sam x₀ w odwracalnej macierzy odniesienia. A01: skalarny dolny pion przy źródłowej osłonie nieruchomej drogi w. W E odebrano kolejne 12 komórek po 25/256 i rozpoczęto odtworzenie; nie są jeszcze zaliczone.

S03/R (19 XII, 16:10 UTC): niezależnie odtworzono 12 dalszych komórek od 25/256 do 71/512. Razem z poprzednim certyfikatem daje to dodatniość wszystkich podpisanych wyznaczników j≤100 dla pełnej theta, α=3/2, m=120, na [0,71/512]. S03 pozostaje otwarte: nie ma pokrycia całej półosi ani ustalonego minimum.

S03/R (19 XII, 16:30 UTC): trzy dalsze komórki [71/512,145/1024] odtworzone; 25/25 norm i centralny margines zgodne w ponownym GMP, 181 norm źródłowych oraz cały plik momentów i pochodnych identyczne z poprzednim sprawdzonym wejściem. Cały sprawdzony zakres [0,145/1024] dla j≤100, lecz górny świadek na półosi nadal otwarty.

S03/R (19 XII 16:35 UTC): po pełnym odtworzeniu 50 współczynników GMP i dwóch marginesów centralnych trzy dalsze komórki wydłużają sprawdzone pokrycie do [0,9541/65536], nadal nie cała półoś. Licznik pozostaje 22/42.

S03/R (19 XII, cykl 16:50 UTC): potwierdzone trzy dalsze komórki dla pełnej theta α=3/2, m=120, j≤100. Pokrycie [0,9621/65536], nie cała półoś. 22/42 zadań.

S03/R (19 XII, 17:10 UTC): analitycznie zweryfikowano dodatniość wszystkich j≤100 dla pełnej theta α=3/2, m=120 na [1000,∞), niezależnie od certyfikatów przy zerze. Razem sprawdzone [0,9621/65536] i [1000,∞); otwarta pozostaje rozległa luka pośrednia, nie ma globalnego minimum. 22/42.

S03/R (19 XII, 17:30 UTC): zweryfikowany jawny próg dalekiej dodatniości poprawiono z t=1000 do t=39, dla pełnej theta α=3/2, m=120 i wszystkich j≤100. Pozostaje 9621/65536<t<39; minimum niepotwierdzone. 22/42.

**Kontrola 19 XII 18:50: nadal 22/42.** Dla S03 (`α=3/2,m=120`) próg ścisłej dodatniości wszystkich podpisanych minorów `j≤100` pełnej theta obniżono z `39` do `27/4`. Drugi zweryfikowany zakres pozostaje `[0,9621/65536]`; luka między nimi i minimum niezamknięte. A01, B01, G03 i T06 nie zmieniają statusu.

**Kontrola 19 XII 19:10: 22/42.** Dla S03 `α=3/2,m=120,j≤100` ścisła dodatniość pełnej theta od `15/4`, oraz jak wcześniej na `[0,9621/65536]`. Nie ustalono minimum. B01: jednolita strata `q/L⁴` nie działa na całym dopełnieniu ścisłych okien Gaussa. A01 nadal nie przechodzi od globalnego minoru do dowolnego lokalnego testu.

**Kontrola 19 XII 19:30: 22/42.** S03: pełna theta `α=3/2,m=120,j≤100` ma ścisłe znaki na `[0,9621/65536]∪[43/16,∞)`. Sama dodatniość na środku i dokładne minimum pozostają otwarte. T06 przechodzi do zestawienia pełnej karty do niezależnej recenzji; 42-licznik bez zmiany.

**Kontrola 19 XII 19:50: 22/42.** Dla S03 pełnej theta `α=3/2,m=120,j≤100` odtworzono wszystkie znaki także w `t=1`; to pojedynczy punkt pomiędzy `[0,9621/65536]` i `[43/16,∞)`, nie certyfikat całej półosi. Minimum pozostaje otwarte.


**Aktualizacja 19 XII 20:10 CET (22/42):** S03 nadal w toku. Dla pełnej theta, α=3/2, m=120 domknięto dodatkowo ciągły odcinek `[3799/3800, 3801/3800]` jednocześnie dla wszystkich j≤100; pozostają dwa odcinki między nim a wcześniej sprawdzonym początkiem i ogonem. G03, B01, T06 i A01 nadal mają jawne przesłanki.


**Aktualizacja 19 XII, kontrola 20:30 CET (22/42):** S03 w toku. Dla pełnej theta, α=3/2, m=120 i j≤100 połączono pięć ścisłych komórek w `[4091/4096,4101/4096]`. Nie zamknięto pozostałych przedziałów. A01, B01, G03 i T06 nadal warunkowe.


**Aktualizacja 19 XII, kontrola 20:50 CET (22/42):** S03: pełna theta dla α=3/2, m=120 ma dodatkowy, ścisły punkt t=1/2 dla wszystkich j≤100. Środkowy obszar nie jest pokryty. G03, B01, T06 i A01 zachowują jawne zależności.


**Aktualizacja 19 XII, kontrola 21:10 CET (22/42):** S03: ruchoma dolnotrójkątna baza certyfikuje znaki pełnej theta dla α=3/2, m=120, j≤100 na `[239/480,241/480]`. Poza sprawdzonymi odcinkami luki pozostają. Żadnego zadania asymptotycznego nie przeniesiono do zweryfikowanych na podstawie przyjętych wejść.

### 2026-12-19, 21:10 UTC — S03: dalszy potwierdzony fragment

Przy pełnej theta, \(\alpha=3/2,m=120\), wszystkie podpisane wyznaczniki do rzędu 100 mają prawidłowy ścisły znak również na \([2-10^{-8},2+10^{-8}]\). Jest to oddzielny odcinek, bez domknięcia luk pomiędzy dotychczas certyfikowanymi częściami. Stan zadań bez zmiany: **22/42**.

### Kontrola późnowieczorna, 19 XII

Stan nadal 22/42. S03: replikowany przedział wokół 2 został rozszerzony do promienia 45/10⁹; nadal brak pełnego górnego dowodu m=120. Dalsza próba celuje w zmianę zmiennej i wagi, nie w kolejne mikropromienie.

### Dalsza próba S03/R bez kolejnych mikrokomórek

Stan 22/42. Dokładny test dyadyczny obala osłonę normową <1 dla proponowanego modelu kwadratowego już przy t=2, gdzie rzeczywiste podpisy są potwierdzone. Nie zmienia dolnego świadka ani dotychczasowych przedziałów.

### Odczyt 23:30, 19 XII

Stan 22/42. Małe rangi T06 mają osobny łańcuch argumentu i pokrycie przy przejściu między ogonem a siodłem; globalne rangi konturowe pozostają otwarte. W S03 certyfikat obala również dodatnią określoność bloku parzystego w dotychczasowym modelu, bez zmiany prawdziwych znaków i pokrycia.

### 19 XII, 22:50 UTC

22/42 VERIFIED. S03: na t≥2 ścisły znak rzędu 2 dla całej theta i 119 nierówności przesuniętych; bez nowego przedziału ze wszystkimi j≤100. B01, T06, A01 pozostają warunkowe.

### 20 XII, 00:10 CET

22/42 VERIFIED. Odtworzono jednostajny dysk bez zer dla dokładnego wielomianu w części T06 (małe rangi, b≥1). T06 nadal otwarte dla całej geometrii. S03: nowe osłony transportu rzędu 2 nie poszerzają pokrycia wszystkich 100 rang.

### 20 XII, 00:30 CET

22/42 VERIFIED. T06: pełna theta przy k=5/4 ma sprawdzony dowód dla p≤ηm na całej półosi, lecz to nie cały zakres (34.2). S03: kandydat na znak rzędu 3 na całej prawej luce, stałe w niezależnej recenzji; pokrycie wszystkich 100 rang bez zmian.

### 20 XII, 00:50 CET

22/42 VERIFIED. S03: znak rzędu 3 dla pełnej theta po 120 całkowaniach niezależnie potwierdzony na całej prawej luce [2,43/16]. Nie poszerza to pokrycia wszystkich 100 rang. B01, A01 i duże rangi T06 nadal otwarte.

### 20 XII, 01:10 CET

22/42 VERIFIED. S03: niezależnie potwierdzono także rząd 4 na [2,43/16]. Wyższe rzędy i pełne pokrycie dla j≤100 pozostają otwarte. B01: rozliczono modelowe kasowanie rzędu β przy jednym bloku brzegu, nie cały wyznacznik.

### 20 XII — certyfikaty S03 i otwarte zależności

**22/42 VERIFIED.** Dla pełnej theta z α=3/2, po 120 całkowaniach i dla j≤100, pełne potwierdzone pokrycie prawego końca to [11/8,∞), zgodnie z [dowodem i certyfikatami](S03_PHASE_FLATTENING.md). Osobno potwierdzono [0,9621/65536], [239/480,241/480] oraz [4091/4096,4101/4096]. Świadek ujemny dla 119 całkowań daje dolną granicę 120, ale luki w pokryciu nadal nie pozwalają orzec, że 120 jest minimum.

- **S03/R:** w [23/16,3/2] odtworzono G<3 dla podpisanego ilorazu, dzięki czemu prawy przedział zaczyna się już od 23/16. Na wspólnym dysku |T−45/32|≤4/25 dla próby od 11/8 rachunek podpisany daje |B−1|<.853 ([skrypt](certificates/verify_s03_signed_b_11_8.py)); nie daje to jeszcze geometrii odwrotności ani znaków dla j≤100 poniżej 23/16.
- **T06/R (częściowe):** w przejściu d=1−p/q↓0 przy ε odseparowanym od zera sprawdzana jest degeneracja wyjścia gamma rzędu d. Próba zachowuje d·log q→∞ i zakłada jednolitą wcześniejszą geometrię konturu; nie pokrywa p=q ani całego (34.2).
- **A01/R (warunkowe):** na jednym bloku f_- osłony fazy na czterech ścianach opierają się na wspólnej karcie lokalnej i małym ruchu siodła. Nie weryfikują całej karty ani ogólnych wielomianów.
- **B01/R (warunkowe):** nadal potrzebny literalny łącznik dla konkurencyjnych bloków rosnących z r, z zachowaniem podpisanego kosztu.

**Kontrola 20 XII, 09:10 CET:** T06: dla δ/ε→∞ i θ→1 odtworzono fizyczny początek x₀=0, wybór s₋=−h*/ε oraz stratę łącznika; wniosek macierzowy nadal korzysta z dokładnych osłon RHP. Ogólne (34.2) wymaga wspólnego rozliczenia granic przy ograniczonym δ/ε. A01: brak osobliwości na lokalnej karcie nie wystarcza do jednostajnej osłony fazy czterech ścian, sprawdzamy tylko krzywą wymaganą przez CXX. Licznik 22/42 bez zmian.

**20 XII, 09:50 CET:** S03: podpisany model Gamma stopnia 50 i większy rząd Taylora dają G<3.3 i zamykają [11/8,23/16], bez zmiany statusu całej półosi. T06: kontrola normy Cauchy’ego dla zmiennej tuby zależy od dokładnych danych skalarnych; do sprawdzenia pełne złożenie i zakres δ log q→∞. 22/42.

**20 XII, 10:10 CET (22/42):** T06: z treści (34.2) wynika, że wystarczy wykluczyć ciągi z δ log q→∞ (w razie negacji wybiera się C′=n i q≥n). Dla α=5/4 klasyfikacja podciągów jest kompletna przy wcześniejszych osłonach; nie zastępuje to sprawdzenia (35.2) i osłon przy zerze dla dowolnego ustalonego α>1, 2α niecałkowitego. S03: w próbie [21/16,11/8] poprzednie odcięcie Y=275 wychodzi poza |w|=2/5 już w rzeczywistym punkcie 947/800; zaproponowana przeszkoda geometryczna dodatkowo korzysta z lokalnej osłony B. Przeliczono skończone bramki z wymierną wykładniczą osłoną ogona. Znaków niżej niż 11/8 nie zaliczono.

**20 XII, 10:30 CET (22/42):** T06: bezwarunkowo potwierdzono przesłankę (35.2) dla pełnej theta i ustalonego α>1 z 2α niecałkowitym. Dla Θ(v)=e^v ϑ(e^{4v}) transformacja modularna daje parzystość i Φ=(Θ″−Θ)/16. W Φ″(0) wyraz n=1 jest <−360/27 (wielomian rozwinięty przy 31/10), a suma wyższych wyrazów jest <6 przez geometryczną majorantę od n=2 z ilorazem (3/2)^8(10/27)^15. Pierwsza niecałkowita potęga to więc t^{2α} ze współczynnikiem Φ″(0)/2≠0; skończone obcięcie nie zachowuje tego anulowania. To nie zatwierdza globalnych osłon ani dokładniejszej poprawki XXXVIII. S03: na [43/32,11/8] odtworzono budżet ogona Gamma <1/200 po uwzględnieniu czynnika H i osłonieniu e^(−80.5) przez (1000/2718)^80·8/13. Podpisany model raportuje dodatnie Re B na pomocniczym dysku, ale nie ma jeszcze normy mieszanego jądra ani nowych potwierdzonych znaków. Pokrycie bez zmian: [11/8,∞) oraz wcześniej zapisane odcinki.

**20 XII, 10:50 CET (22/42):** T06: sprawdzono dokładną postać macierzy momentów pełnej theta przy t=0 oraz znak modelowej macierzy Gamma. Po wyjęciu czynników z wierszy jej kolumny są monicznymi wielomianami stopnia j w β−i−1, więc znak pochodzi z odwróconej kolejności węzłów Vandermonde’a. Lokalny skok t^(5/2) zmienia znak wraz z orientacją i nie przesądza znaku wyznacznika. Dla próbnego parzystego poziomu m=2r+(8/5−ζ)r/(log r log log r)+O(1) mamy δ/ε→0 i δ log q→0, czyli poprzedni argument oparty na δ log q→∞ tu nie działa. Nadal brak ujemnego ilorazu pełnych wyznaczników na tej skali; t=0 jest kandydatem, nie sprawdzonym świadkiem. S03: bez nowego pokrycia, próba mieszanego jądra poniżej 11/8 pozostaje otwarta.

**20 XII, 11:10 CET (22/42):** S03: niezależnie uruchomiono wymierny weryfikator podpisanego jądra na [43/32,11/8]; daje osłonę operatorową <8/25 przy wejściach analitycznych. W poprawce Gamma skończoną sumę ogona można zastąpić dokładną sumą od n=79 do nieskończoności, z z=185/232: z^n[(n+1)(n+2)/(1−z)+(2n+4)z/(1−z)^2+2z²/(1−z)^3], przemnożoną przez H²/V²; koszt <0.000072. Domknięcie odcinka wymaga jawnego sprawdzenia osłon zespolonych użytych jako wejścia do rachunku. Potwierdzone nieograniczone pokrycie nadal [11/8,∞). T06: ujemny świadek mógłby być w ruchomym punkcie t>0; t=0 nie wynika z kryterium. Każdy element przekroju miary jest rangi jeden, ale całka z takich elementów może mieć pełną rangę. Nadal brak rozkładu literalnej macierzy na podpisaną miarę cięcia i jednostajnie kontrolowaną resztę na właściwej skali.

**20 XII, 11:30 CET (22/42):** S03: zamknięto dodatkowy certyfikat dla [43/32,11/8]. Niezależny przebieg poprawionych skryptów obejmuje osłony wejściowe, dokładny ogon do nieskończoności i normę zaburzenia <8/25; [szczegóły i komendy](S03_PHASE_FLATTENING.md). Właściwe znaki wszystkich j≤100 dla pełnej theta po 120 całkowaniach potwierdzone na **[43/32,∞)**. Nadal są luki niżej i nie znamy dokładnego minimum. T06 bez nowego wyniku globalnego.

**20 XII, 11:50 CET (22/42):** S03: niezależnie odtworzono certyfikat [21/16,43/32] z poprawioną pełną osłoną Gamma i dokładnym nieskończonym ogonem. Całe ciągłe pokrycie wszystkich 100 znaków po 120 całkowaniach zaczyna się teraz w **21/16**; luki poniżej pozostają. [Odtwarzalność](S03_PHASE_FLATTENING.md). T06 bez nowego wyniku globalnego.

**20 XII, 12:10 CET (22/42):** T06: odczytano XXXVII–XXXVIII z przypiętej rewizji `b14e321b`. W projekcie dolny świadek (38.7) bierze θ=0 i największy p≤r z (−1)^pσ=−1, gdzie σ=sgn(β sin πμ). Dla pełnej theta i α=5/4 jest μ=5/2, β<0, więc właściwy p jest parzysty (nie zawsze r). Użyty poziom to podłoga progu X_f(p) pomniejszonego o r^(−1/20). Wzór (38.6) wymaga co najwyżej polilogarytmicznego Z: nie można zastosować go wprost do stałego ułamka skali r/(log r log log r) poniżej progu. (37.1) zawiera deklarowany dokładny rozkład M−M° i podpisaną miarę cięcia; do zweryfikowania pozostaje rozkład fizycznego łącznika i osłona TV. Nie zaliczono świadka. S03: pokrycie od 21/16 bez zmian; niższy odcinek w kontroli.

**20 XII, 12:30 CET (22/42):** T06: niezależnie sprawdzono część algebraiczną rozkładu XXXVII §1 przy θ=0. Źródłowe M° używa obciętej transformaty (36.6), nie pełnej; rozdzielenie od początku zostawia dokładnie ∫₀^{X_c} − J_n. Odcinek X_b=−d²ε² leży w obszarze zbieżności pełnej theta, bo L·|X_b|^k=O(L ε^(2k))=o(1) dla k=5/4 (potęga brana na odpowiednim brzegu). Na półdrogach w wychodzących z i wracających do w₀ górny i dolny brzeg dają w surowych momentach (−h_++h_−)/(2πi)=−Im h_+/π. Po normalizacji D(u)=2G(u)−Re ℓ−2 log u i exp(−iq Im ℓ)=(−1)^p dają znak (37.1). Zerowa różnica **pełnych** pionów nie obala tej tożsamości. Do audytu pozostaje jednostajny koszt (37.3) dla nowej drogi (37.2), w szczególności łuk i przejście do półprostej w §4; bez niego nie zatwierdzono osłony TV ani ujemnego świadka. S03: certyfikat [41/32,21/16] poddano niezależnej kontroli; poprawiono indeksy ogonów szeregów i przywrócono całkowity wykładnik w osłonie Gamma. Po niezależnym uruchomieniu poprawionego rachunku i sprawdzeniu wejść analitycznych ten odcinek domknięto: norma zaburzenia <25/34. Ciągłe pokrycie 100 znaków po 120 całkowaniach zaczyna się teraz w **41/32**. [Dowód i odtwarzalność](S03_PHASE_FLATTENING.md). Nadal nie ustalono minimum 120.

**20 XII, 12:50 CET (22/42):** T06: potwierdzono krok od (37.4a) do osłony TV dla parabolicznej części (37.2), przy wejściu (36.3) i normalnej zbieżności theta z §2. Dla h₁=z₁+idε obrót o γ ma cos γ=dε/|h₁| oraz Re(e^(iγ)x)=−dε|h₁|. Podział członu −Rdε|h₁| i AM–GM dają koszt ≤−cε−c′Rε², bo 2√2 d>2; to kontroluje również R≈1/ε i daje całkę ogona ≤exp(−cqε)/(c′qε²). Łuk spina się dokładnie z półprostą, a pion przy X_m przejmuje osłonę zwartej części §3 z najniższej wysokości. To nie zatwierdza jeszcze pozostałego pionu przy X_c, interpolacji J_n ani całego (37.1). S03: dla [5/4,41/32] niezależny przebieg wymierny (SHA-256 `7d6b3c01819c04f5a4353486b254654ba7098914e381106e4bf4f54fcd8adaac`) odtworzył osłonę |B−B₅₀|<1/50000 i Re B₅₀>3/10, ale przenoszenie czwartej pochodnej przez wąski margines nie zamyka budżetu. Następne sprawdzenie używa dokładnej mieszanej różnicy F(t+ξ+ζ)−F(t+ξ)−F(t+ζ)+F(t) dla F=log(1−δ″/L₅₀″), więc koszt pochodnej płacimy tylko do rzędu drugiego. Przy warunkowej osłonie normy 1/L₅₀″ ≤1/8000 na A+2H=1149/8000 i |δ|≤61/10⁶ na R=3/20 daje to koszt poprawki <0.00892 przez osobną ocenę na trzech promieniach. Warunek odwrotności i reszta certyfikatu pozostają do sprawdzenia. Pokrycie nadal [41/32,∞) i oddzielne wcześniejsze przedziały.

**20 XII, 13:10 CET (22/42):** T06: niezależnie odtworzono dokładną kompensację pionu przy X_c: V^±+J_N to górny człon brzegowy i całka z reszty Taylora, zarówno dla N=n, jak i n+1. Interpolacja jest kombinacją wypukłą dopiero po kompensacji, więc nie tworzy nowej reszty ani znaku parzystości n. Po odjęciu M° na K nie pozostaje miara reszty; przesunięte składowe są oddalone o cε⁵≫(log q)⁻⁸, przy ograniczonym nachyleniu oraz geometrii końców. Osłona (36.7) zachowuje zapas przy przesunięciu, korzystając z faz (36.2)–(36.5). Dla zwartej drogi XXXVII §3 poziomy powrót w l=l_X ma mały koszt pod warunkiem jednostajnej pochodnej ∂uD=−X_l+o(1) na całej rurze: X=X_l, więc po scałkowaniu na odcinku O(ε) strata jest o(ε). Na pozostałym zwartym paśmie warunek (37.4) daje zapas przy X=X_l, a przesunięcie dodaje ujemny H₁ε(X−X_l) z dala od brzegu. Pełny rozkład i norma TV pozostają zależne od niezależnej kontroli osłony (36.8) i geometrii rury. S03: poprawiona mieszana różnica kandyduje do potwierdzenia [5/4,41/32]; weryfikator pobrano i uruchomiono po poprawieniu testów granicznych. Przebieg po poprawkach zakończył się poprawnie: norma zaburzenia <3/5, więc sprawdzono wszystkie 100 podpisanych minorów na [5/4,41/32]. Ciągłe pokrycie od **5/4**; niżej nadal luki i brak dowodu minimum 120. [Dowód i odtwarzalność](S03_PHASE_FLATTENING.md).

**20 XII, 13:30 CET (22/42):** T06: odtworzono koszt zwartego pasa XXXVII §3. Ponieważ l_X∈[l_{X_c},l_{X_m}] jest odsunięte od 1, pochodna fazy na poziomym powrocie ma jednostajnie ∂uD=−X_l+o(1) także po przesunięciu u o O(ε); po dodaniu uX przy l_X zeruje się wyraz główny i koszt całego łącznika wynosi o(ε). Przy l≤l_X podejście po przesuniętym K wykorzystuje kartę końca z ∂uD→−1, a nie (36.8), którego rura jest węższa. Na dużym v tłumienie członu −v c_*ε√X jest jednostajne przez X_m>0. Wraz z niezależnymi fragmentami daje to osłonę tej części wariacji; (36.8) dla pierwotnego Σ, jego nieograniczony ogon i kontrola dokładnego jądra XX–XXIII nadal wymagają audytu. S03: dla [39/32,5/4] stary test dodatniej Re B₅₀ na dysku 3/20 odpada w jednym jawnym punkcie, a dodatnia majoranta wyrazów Gamma 51–60 już przekracza 1 przy optymistycznym D=326 na większym dysku. Niezależny odczyt wymierny odtworzył Re B₅₀<−1.5282, koszt 1.1634 i niespełnioną daleką majorantę >575.29 ([skrypt barier](certificates/check_s03_barriers_39_32.py)). Nie są to zera B ani ujemne minory. Próba obejmie krótszą pojedynczą kartę i zachowanie znaków przez ucięte momenty. Na półosi Y z Re w≥0 można dodatkowo zachować |F(w)|≤(1+Re w)^(−1/2), bo drugi czynnik całkowy ma moduł ≤1, a |1+sw|≥1+s Re w i log(1+x)/x≤1/√(1+x) dla x≥0. Ten czynnik można łączyć z exp(119 Re(κw)); nie jest jeszcze osłoną całej reszty. Pokrycie znaków bez zmian: od **5/4** i wcześniej zapisane odcinki.

**20 XII, 13:50 CET (22/42):** T06: odtworzono skończoną asymptotykę (36.8) dla pełnej theta przy k=5/4, θ=0, przy wcześniejszych osłonach skalarnych i skompensowanym początku (36.7). Na rurze krótkiego Σ krzywizna w(H′−H″) ma Re≳u, moduł oddzielony od zera. Porównanie całki modułu z dokładnym zespolonym Gaussem kosztuje u^(−1/2); przy u≳ε jest to tylko strata logarytmiczna. W oknie q^(−2/5) błąd wykładnika O(ε q^(−1/5)), poza nim zanik exp(−c q^(1/5) ε²). Dalsza theta jest tłumiona na tej samej drodze przez Re e^(L+z), a dokładny łącznik przez wcześniejszy zapas po normalizacji przez exp(−qV). Osobno pozostał nieograniczony pion z dwiema wysokościami oraz wniosek XX–XXIII o macierzy. S03: na krótszej karcie [79/64,5/4] bezzerowość modelu B₅₀ jest kontrolowana przez moduł i indeks, nie przez Re B₅₀; dokładny ogon Gamma od Y=320 oraz resztę lokalnych rozwinięć rozliczono osobno. Niezależny przebieg wymierny potwierdził (|B₅₀|>23/25), ogon dokładny <1.822·10⁻¹⁰ i błąd lokalny <10⁻⁵³ ([skrypt wejść](certificates/check_s03_onecard_inputs_79_64.py)). Brak jednolitej osłony podpisanej sumy 16 uciętych całek minus ucięty wielomian (BRAK-1), a następnie pełnej krzywizny. Pokrycie znaków bez zmian, od **5/4** i oddzielne wcześniej udowodnione odcinki.

**20 XII, 15:30 CET (22/42):** T06, pełna theta przy α=5/4 i θ=0. Przy wcześniej rozliczonych wejściach (36.8)–(36.9) oraz osłonach konturu (37.1) kontrola wyższych minorów nie wymaga rangi jeden: po odjęciu wierszy każde dodatkowe wejście z okna q⁻²⁄⁵ kosztuje O(q⁻²⁄⁵) w normie jądra; Hadamard i 1/(j!ℓ!) pozwalają zsumować wszystkie stopnie. Wkład spoza okna jest mniejszy od dowolnej potęgi 1/q i nie odwracamy operatora głównego rozcięcia. Używamy dokładnej κ z (38.4), nie zamiennika 1/u². To daje iloraz 1−Z+O(q^(−1/12)) dla parzystego p w obszarze polilogarytmicznego Z.

Kontrola (38.5) przy wejściu analityczności skalarnej: po wyjęciu potęg dokładny prefaktor Z to stała razy q^(−1−μ−ν) s^(μ+3/2) e^(−ν−1/2−μ/k) U(s,e), gdzie μ=5/2, k=5/4 i U jest dodatnią jednostką analityczną. Części U to y*/s, |D″|/s³ i κ/s²; ostatnia korzysta z `y*=1/u*` i stałego obwodu dla log D. Używamy N₀=c₁(qe/a₁)^ν oraz T₀=(1/(kb₀e))^(1/k). Jeśli d₀=2e+2s log s−2s+R z analityczną resztą R znikającą do pierwszego rzędu, to Rₛ,Rₑ=O(s+e), a nie wniosek z samego oszacowania asymptotycznego. To uzasadnia pochodne log Z oraz porównanie z podłogą progu: 1−Z<0 z zapasem rzędu r⁻¹⁄²⁰ log log r, większym od błędu. Wciąż **nie** jest to samodzielny dowód ujemności fizycznego T_{p,m}(0): trzeba rozliczyć znak podpisanego mianownika poprzez dodatni punkt odniesienia i ciągłą nieosobliwość na całym odcinku w θ, nie tylko dla θ=0. Obowiązek pełnego wyniku T06 pozostaje otwarty.

S03: [odtworzona osłona B₆₀ na całym dysku](S03_PHASE_FLATTENING.md), bez nowego przedziału znaków wszystkich 100 minorów.

**20 XII, 16:10 CET (22/42):** T06: skontrolowano logiczne przeniesienie znaku w XXXVIII §4, warunkowo względem osłon skalarno-macierzowych. Dla θ=1/2 cięcie znika, a iloraz 1+o(1) przenosi dodatni znak fizycznego T na podpisane M°. Ciągłość i nieosobliwość M° na [0,1/2] dopiero wtedy przenoszą go do θ=0. Dla θ→1 po wyłączeniu dalekiego ogona A(t)/q=ε exp(−L(1−θ^k))≥ε exp(−1/ε) daje ε ograniczone, L≈log q, s/ε→0 i aL→∞. Warunek qs→∞ wystarcza do scałkowania v^(−2qs), bez wymagania s log q→∞. Nie zatwierdzono samych równomiernych osłon XXI–XXIII i XXXIV §2 ani całej dodatniej kotwicy; próba krótszej homotopii Gamma potrzebuje zapasu zmieniającego się wzdłuż drogi. S03: pokrycie wszystkich 100 znaków pozostaje od 5/4 oraz na zapisanych odcinkach; B₆₀ na nowej karcie ma zweryfikowaną osłonę Gamma, a osłony krzywizny i jądra są jeszcze w kontroli.

**20 XII, 16:50 CET (22/42):** S03, pełna theta α=3/2 po 120 całkowaniach. Zamknięto [19/16,83/64] dla wszystkich j≤100 przez niezależne, wymierne rozliczenie L₆₀″, pełnej poprawki mieszanej i odwrotności. Mniejsza waga 25/4 nadal pokrywa wszystkie skale √(j!) dla j≤99. Po połączeniu ze starszymi kartami ciągłe pokrycie zaczyna się od **19/16**. [Dowód i weryfikator](S03_PHASE_FLATTENING.md). Luki poniżej 19/16 pozostają; wynik nie ustala minimum 120 ani nie zamyka zadania S03. T06 bez zmiany statusu.

**20 XII, 17:30 CET (22/42):** T06/R, niezależna kontrola środkowej homotopii dla α=5/4. Przy ustalonych p,q wersję (36.6) można zapisać jako pełną sumę niższych wyrazów i ostatni wyraz pomnożony przez część ułamkową; przy zmianie n obie granice są jednakowe. Ponieważ funkcja pod całką dla M° jest holomorficzny dla Re w>0, skończoną Σ można zamienić na prosty pion o tych samych końcach, co daje ciągłość bez wyboru ciągłej parametryzacji poziomicy. Sprzężenie odwraca drogę i znosi minus od dw/(2πi), więc wpisy są rzeczywiste. Warunkowo względem skoków i dopasowania (20.4) skale Λ=log q, ρ=Λ^(−10), χ≈Λ^(−1), d=Λ^(−8), h≳Λ^(−1) dają E_q≤O(Λ^20/q+Λ^5 exp(−c q/Λ^16)), a nawet po koszcie O(ρ^(−2)) nadal o(1). Samo (20.4), z dokładną amplitudą i lokalnymi skokami na obu końcach, pozostaje oddzielnym wejściem; nie zaliczono nieosobliwości ani bezwarunkowej kotwicy. S03: odtworzono wszystkie próbki rozważanej nowej karty bez modelu B₆₀; znaki nadal potwierdzone od 19/16, nie od 9/8.

**20 XII, 17:50 CET (22/42):** pełna theta α=3/2 po 120 całkowaniach: ścisłe znaki wszystkich wiodących j≤100 od **9/8** (1,125) aż do nieskończoności. Nowa karta [9/8,19/16] odtwarza wszystkie jety bez przybliżenia B₆₀, przez kierowaną kwadraturę Gamma, dwie przedziałowe FFT, ścisłe indeksy i kontrakcję. [Szczegóły i skrypty](S03_PHASE_FLATTENING.md). Wynik nie ustala minimum 120 i nie zamyka S03, bo niżej pozostają luki.

T06/R–A1: przy danych skalarnych (36.8) i geometrii XXIII odtworzono lokalnie (20.4) na obu końcach. Zgodność czterech skoków wynika algebraicznie z trzech obrotów Airy’ego; zachowano f_q. Dokładny czynnik U(f_q exp(qφ)) usuwa dawny dodatni promień i przenosi skok na rzeczywisty pion. Cofnięty kąt wynika z arg Q(A) = −π/2 + Θ(ε) i ρ=o(ε), nie ze stałego sektora. Rozwinięcie Airy’ego daje 1/(qρ^(3/2)), sprzężenie przez N,N⁻¹ kosztuje ρ^(−1/2); osobny klin ma wykładnik −c q χρ^(3/2). Globalna klasa L² ilorazu błędu, węzły i dokładna reprezentacja Cauchy’ego od XX §3 pozostają w niezależnej kontroli. Nie zaliczono kotwicy ani całego T06.

**20 XII, 18:10 CET (22/42):** T06/R–A2: odtworzono warunkowy argument nieosobliwości dokładnej M° na θ∈[0,1/2]. Wektor zerowy dawałby wielomian stopnia <p z pierwszymi p momentami równymi zeru; stąd znormalizowany wiersz jest O(1/w), bez założenia o niższych blokach. Ciągłość pierwotnej drogi przez końce łuku znosi dwa logarytmy; na rzeczywistych końcach obcięcia pozostaje O(1+|log δ|), co daje ślady L² i znikający wkład małego okręgu. Na granicach dysków użyto skończonych granic sektorowych. Dla zbliżonych brzegów rozkład na przesunięte jądro Hilberta i resztę C[1+ρ/(|u|+ρ)²] daje jednostajną normę; osobno oszacowano gałęzie w węzłach wagą s^(−1/2) i dalekie bloki z okręgiem metodą Hilberta–Schmidta. Przy danych (36.8), geometrii XXIII i dopasowaniu (20.4) równanie R₋=C₋(R₋E) wymusza zerowy wiersz, ponieważ ∥E∥∞=O((log q)^20/q). Z ciągłości i rzeczywistości wynika wtedy stałość znaku, ale nie jego wartość. Pozostają niezależna kontrola (23.3)/(36.9) dla pierwszej kolumny i zakotwiczenie znaku, bez zmiany statusu T06.

S03: pełne samodzielne uruchomienie opublikowanego weryfikatora karty [9/8,19/16] zakończyło się kodem 0: obie liczby nawinięć wynoszą 0, ostre dolne ograniczenie modułu L″ przekracza 7107, a stała kontrakcji jest mniejsza od 0,024. Nie rozszerza to zakresu już zgłoszonego o 17:50.

**20 XII, 18:30 CET (22/42):** T06/R–A3: niezależna rekonstrukcja (23.3) i (36.9) przy jawnych wejściach (36.8), geometrii XXIII i A1–A2. Oba wielomiany powstają z tej samej odwracalnej macierzy rozmiaru p; ostatni moment drugiego wielomianu wynosi −1, co daje dodatnią normalizację Y. Różnicowy iloraz wyznacznika kolumn reprodukuje wielomiany stopnia <p. Na wyjściach górnotrójkątny skok kasuje dokładnie E(s)N(s)e₁; w bliskiej części całki odejmuje się n(s) od n(w), dalej czynnik 1/|s−w| jest O(1/d). To daje kontrolę kolumny i pochodnych również przez punkty obcięcia, gdzie druga kolumna może mieć logarytm. Przejście f_q→f₀ kosztuje η_q/h; przy bliskiej parze argumentów wspólny czynnik (z−w) odzyskujemy przed dzieleniem. W granicy (36.9) wystarcza D(u)=1+o(1)+O(1/u), zgodnie z XXXVI §5; mocniejszego tempa dla D(∞) nie używamy. Nie wynika stąd dodatni znak M° ani gotowość T06. Następne kontrole: gałąź θ→1 w kotwicy fizycznej oraz nowa karta S03 [35/32,9/8], która nie ma jeszcze certyfikatu.

**20 XII, 18:50 CET (22/42):** T06/R–A4: odtworzono osobną gałąź kotwicy na ciągach θ→1, przy danych geometrii XXI §2 i fizycznym kryterium dalekiego ogona XVIII §2. Po wyłączeniu dalekiego ogona A(t)/q ≥ ε exp(−1/ε) daje ε≤E; pasmo (36.1) daje s/ε→0 i qs→∞, a εL=1/[k(1−θ)] daje aL→∞ przez a≈ε. Ujemny początek x₀=−M₀ jest wtedy po dodatniej stronie fizycznego argumentu. W odwróceniu Mellina-Laplace’a odcinek x<0 znika dokładnie dla l≥2qs+2, więc nie potrzeba Jₙ ani zgodności pochodnych przy odcięciu. Na wysokich pionach rozdzielono poziom przesunięty w zmiennej z i lewy łącznik: najpierw V pochłania koszt przez −cε√v, potem M₀ przez −aM₀/2. Osłona jest q^C exp(−c qε)v^(−2qs), stąd całka ≤q^C exp(−c qε)V^(1−2qs)/(2qs−1); nie potrzeba s log q→∞. Przy danych skończonej drogi i A1–A3 rozwinięcie po wszystkich minorach daje iloraz 1+o(1). Dotyczy to niezerowości fizycznej na tej gałęzi, nie znaku w całym zakresie.

Dodatkowa kontrola XXXVII §3: dla X∈[X_m,X_c] i v=b l_X, l_X=[X(2−X)]^(−1/2), na powrocie poziomym pochodna kosztu D+uX−vY wynosi o(1) jednostajnie przez (36.2), bo −X_(l_X)+X=0 na całym zwartym zakresie l_X. Długość wynosi O(ε), więc strata to o(ε), przy zachowaniu ścisłego zapasu z (37.4). Gdy θ≥1/2 i pozostaje oddalone od 1, punkt rozgałęzienia jest w x≤−1, zatem krótki odcinek [X_b,0] nie wnosi skoku. Nadal trzeba połączyć pełne osłony (36.8)/(37.1) na każdym zwartym przedziale θ z kotwicą, a osobno zweryfikować pokrycie mniejszych rozmiarów. S03 bez nowego zakończonego przedziału.

**20 XII, 19:30 CET (22/42):** T06/R: dla każdego ustalonego θ_c<1 odtworzono dokładne rozdzielenie w [1/2,θ_c]. Dwie transformaty mają osobne deformacje pełnych pionów, więc nie potrzebują dodatkowego łącznika pomiędzy końcami obu dróg. M−M° obejmuje oryginalny ogon, drogę przesuniętą oraz skompensowany pion przy X_c, nie zaś dwa osobno oszacowane składniki Taylora. Dla obu stopni N,N+1 całkowanie przez części znosi dolny koniec dokładnie; skończoną resztę interpoluje się dopiero po tym zniesieniu. Ujemny odcinek nie ma cięcia i znosi się z przeciwną orientacją na osi przed normalizacją. Przy osłonach skalarnych (36.8), §§2–4 XXXVII i jądrze (23.3) wariacja jest ≤exp(−c q/log q) na każdym takim zwartym przedziale. Razem z A4 (θ→1) wyklucza to ciąg fizycznych zer w całym zakresie θ≥1/2: podciąg z granicą <1 należy ostatecznie do jednego z tych zwartych przedziałów, a granicę 1 wyklucza A4. Fizyczna dodatniość dalekiego ogona i ciągłość przenoszą wtedy znak do θ=1/2; dodatni iloraz przenosi go na M°, a stałość znaku A2 na θ=0. Jest to domknięcie implikacji kotwicy przy jawnych wejściach, nie potwierdzenie (38.7) na wszystkich rozmiarach ani wszystkich wejść skalarnych.

S03: dla [35/32,9/8] nowa propozycja wykorzystuje kwadraturę Poissona i węższą osłonę modulus B, ale nie została odtworzona. Nierówność log(1+x)/x≤(1+x)^(−1/2) trzeba przenieść na zespolone w=qY z rzeczywistym kierunkiem osłony; same |q|≤1/165 i osłona dla x≥0 nie uzasadniają mianownika (1+Y/165)^59. Niezależnie uruchomiono odtworzenie znaną kwadraturą GL. Przeszły wymierne bramki: |X+119κ|>157, Re X>34, łączny błąd GL <9,05·10^(−28) i ogon Gamma <2,58·10^(−45). Próbki, nawinięcia i osłony odwrotności pozostają do sprawdzenia. Potwierdzone pokrycie nadal zaczyna się w t=9/8.


**20 XII, 20:30 CET (22/42):** S03: odtworzono nową ciągłą kartę [35/32,9/8] dla pełnego szeregu theta, α=3/2, r=100, m=120. Certyfikowane znaki wszystkich 100 wyznaczników zaczynają się teraz od **35/32 (1,09375)** i sięgają do nieskończoności. Ścisłe osłony pełnych łuków i bezpośrednia ocena krzywizny lewego końca pozwoliły przejść kontrakcję; [opis i kod](S03_PHASE_FLATTENING.md#karta-3532-98--niezależne-odtworzenie-glfft). Nadal nie ma pełnego pokrycia przed 35/32 i nie ustalono minimum 120. T06 pozostaje warunkowe.

**20 XII, 21:50 CET (22/42):** S03: ścisły certyfikat pełnej theta w karcie [69/64,35/32]; ciągłe pokrycie wszystkich 100 znaków po 120 całkowaniach zaczyna się od **69/64 = 1,078125**. [Kod i osłony](S03_PHASE_FLATTENING.md#karta-6964-3532--certyfikat-pełnego-szeregu). Nadal brak znaku na całej półosi, więc 120 nie jest ustalonym minimum. T06: sprawdzono warunkowy przypadek 0<lim δ/ε<∞; bez domknięcia niezależnych wejść macierzowych.

**Poprzedni wpis (23:10 CET, wniosek znakowy wycofany):** S03: pełna theta po 120 całkowaniach ma właściwe znaki dla wszystkich 100 wyznaczników od **67/64 = 1,046875** do nieskończoności. [Zweryfikowana karta](S03_PHASE_FLATTENING.md#karta-6764-6964--potwierdzona-niezależnie). Minimum 120 nadal otwarte. T06: wyodrębniono zakres 1/log q ≪ δ ≪ ε, którego nie pokrywa (36.1); pełne oszacowanie (31.2) pozostaje do audytu.

**20 XII, 22:30 CET (22/42):** S03: znaki wszystkich 100 wyznaczników dla pełnej theta po 120 całkowaniach potwierdzone ciągle od **137/128 = 1,0703125** do nieskończoności. [Certyfikat nowego przedziału](S03_PHASE_FLATTENING.md#karta-137128-6964--węższe-odtworzenie-glfft). Ścisły świadek dla 119 pozostaje, ale minimum 120 nadal wymaga wykazania znaków na całej półosi. T06: oddzielono degenerację konturu gamma od stałego zapasu konturu fizycznego przy dodatniej granicy ε; nie jest to nowe rozstrzygnięcie całej tezy.


**S03/R, 21 XII, 00:10 CET:** certyfikat z wagą 10 rozszerza ciągłe pokrycie do t≥3943/3200. Poprzednie [79/64,5/4] odtworzono od zera (kod 0). Karty z wadą operatorową poniżej tego nowego progu nie zostały przywrócone. 22/42 bez zmian; minimum 120 nadal otwarte.


**21 XII, 00:30 CET:** niezależny rachunek ze ścisłą osłoną macierzy potwierdza wszystkie 100 znaków także w pojedynczym punkcie t=37/32. Ciągłe pokrycie od 3943/3200 i 22/42 bez zmian. Uzupełnienie T06 przenosi lokalną konstrukcję Airy’ego pod opisanymi przesłankami, bez domknięcia pełnej macierzy.


**21 XII, 00:50 CET:** potwierdzono osobną ciągłą kartę **[9/8,19/16]** dla wszystkich 100 znaków po 120 całkowaniach. Ponownie wykonano pełny rachunek wymierny na zarchiwizowanych jetach. Ciągły ogon nadal zaczyna się w 3943/3200, a pomiędzy nim i nową kartą pozostała luka. 22/42; minimum 120 nadal otwarte. W T06 sprawdzono fazę na skończonym fizycznym wyjściu. Most do pełnej macierzy działa przez względną aktualizację operatorową pod odnotowanymi wejściami; kotwica znaku i połączenia zakresów podlegają odrębnej kontroli.


**21 XII, 00:57 CET:** niezależnie odtworzono most z [9/8,19/16] do ciągłego ogona. Pokrycie S03 od 9/8 do nieskończoności; poniżej pozostają luki. 22/42.

**21 XII, 01:10 CET:** T06/R: dla $1/\log q\ll\delta\ll\varepsilon\ll1$ na wysokich pionach potwierdzono majorantę $q^A e^{-cq\varepsilon}|v|^{-2q\delta}$ z (34.4) i XXXIV §2, z pełną sumą theta oraz wyborem najpierw $V$, potem $M_0$. Jest wystarczająca: dla $q\varepsilon/\log q\to\infty$ pochłania wielomianowy koszt jądra (23.3) i kontroluje wszystkie rzędy aktualizacji wyznacznika. Nie przenosimy do tego reżimu silniejszej osłony (31.3) z XXXI §1, gdzie obowiązują inne przesłanki. To dowód transferu niezerowości przy danych skończonego RHP, nie znaku. Kotwica przy $\varepsilon=C_0$ zachowuje $p,m$ i dodatnie przeskalowanie (31.1); sprawdzenie całej drogi do niej dla $\varepsilon\to e_*>0$ wymaga osobnej kontroli przesłanek A4/A7. S03: niezależna recenzja potwierdziła w karcie [9/8,19/16] osobną kontrolę translacji Cauchy’ego i skończonego podstawienia; nie użyto nieskończonej normy poza dyskiem. Bez zmiany zakresu i licznika 22/42.

**21 XII, 01:15 CET.** Odtworzenie wymierne nowej karty [279/250,113/100] potwierdza wszystkie 100 znaków pełnej theta (α=3/2, m=120). Centrum 1123/1000: przesunięcie −23/2000 z lewych jetów wejściowych. W obu blokach podpisanych marża >0,48, koszt transportu dla szerokości 7/1000 <0,397. Karta przecina dotychczasowy ogon od 9/8, zatem nowe ciągłe pokrycie to t≥279/250=1,116. Poniższe luki nadal wykluczają wniosek o minimum 120; ścisły dolny świadek dla 119 pozostaje ważny. 22/42.

Pakiet: [s03_signed_left_279_250.zip](certificates/s03_signed_left_279_250.zip), SHA256 `c4ee48b6c99b9e5cc44fb8b8afa77addd95200a6d4553b05f676473e980372d1`. Replay: `python3 -I -B replay_left.py /ścieżka/do/s03_9_8_signed_matrix_certificate.zip`. Odtworzenie korzysta z zarchiwizowanych jetów, bez ponownej kwadratury MPC; stara waga 25/4 nie uczestniczy w tym certyfikacie.

**21 XII, 01:35 CET:** niezależny rachunek wymierny potwierdza wszystkie 100 znaków na [1107/1000,9/8] dla pełnej theta, α=3/2, m=120. Przy centrum 279/250 ścisłe marginesy obu bloków przekraczają 0,46, a koszt ruchu po wydzieleniu współczynnika (2,2) jest mniejszy niż 0,431 także przy osłonie 1 dla wag przesunięć. Pozostałe prążki mają p,q≥2 i pq≥6, więc norma mieszanego antyróżniczkowania kosztuje co najwyżej 100/6. Przedział przecina poprzedni ciągły ogon od 279/250. Pokrycie t≥1,107; poniżej pozostają luki, a 119 całkowań nadal nie wystarcza. 22/42. T06: niezależna kontrola kotwicy dla ustalonych p,m zapisana w CROSS_REVIEW.md bez zaliczenia całości zadania.

Pakiet [s03_signed_quartic_1107.zip](certificates/s03_signed_quartic_1107.zip), SHA256 `d20f94a529ceff4d83f2f2dc42296cb8d010c12eec0812f7ad14aae4c7b0c4ba`. Odtworzenie: `python3 -I -B replay_left.py /ścieżka/do/s03_9_8_signed_matrix_certificate.zip`. Zarchiwizowane jety, bez ponownej kwadratury i bez kompilacji.

**21 XII, 01:50 CET:** na karcie [1093/1000,1107/1000] niezależnie odtworzono wszystkie 100 znaków pełnej theta (α=3/2, m=120). Centrum 11/10 ma ścisłą marżę >0,404433284; po skończonym obcięciu wysokich potęg obu odwrotności i wydzieleniu prążków (2,2), (2,3), (3,2), koszt ruchu <0,354024759. Oba podpisane bloki zachowują margines >1/20. W członie różnicowania podstawienia pozostawiono zwykłą bezpieczną normę; ostrzejsza waga dotyczy zmiany współczynników G i samej normy D. Domknięty prawy koniec jest dokładnie początkiem poprzedniego ogona. Pokrycie t≥1,093, luki niżej nadal otwarte; ścisły świadek dla 119 bez zmian. 22/42.

Pakiet: [s03_signed_bands_1093.zip](certificates/s03_signed_bands_1093.zip), SHA256 `60b1b6bdc95353a15004bc7a2be97c200a1837aa8e8bf9491e68595422124d12`. Odtworzenie: `python3 -I -B replay_from_original.py /ścieżka/do/s03_9_8_signed_matrix_certificate.zip`. Dwa odziedziczone wejścia są sprawdzane przez SHA256; bez ponownej kwadratury, Lean ani kompilacji.

**21 XII, 02:10 CET:** karta z centrum 543/500 i promieniem 7/1000 nie przeszła osłony perturbacji (0,4815 przy marży 0,3561); nie jest to świadek złego znaku. Niezależna karta z centrum 1089/1000 i promieniem 11/2000 przeszła na oryginalnych jetach: centralna marża >0,366, koszt całej perturbacji <0,335, ścisła pozostała marża obu bloków >31/1000. Dowód mieszanej różnicy wykorzystuje pochodną wzdłuż odcinka między dwiema odwrotnościami, z obcięciem pozostałych czynników do stopnia 98, gdy różnicowany czynnik ma stopień ≥1. Przedział [2167/2000,2189/2000] przecina poprzedni ogon na t≥1093/1000. Dla pełnej theta, α=3/2, m=120 zweryfikowano wszystkie 100 znaków od t=1,0835; niżej pozostają luki. 22/42. W T06 rozliczono gałąź λ_*∈(0,1), ε→0 pod danymi skończonego RHP, bez zatwierdzania całego zadania.

Pakiet [s03_signed_bands_2167_2000.zip](certificates/s03_signed_bands_2167_2000.zip), SHA256 `ba3ca9fcfb2f5df571670da350ab36efbd987e7515bd31a2410b1d31947adab6`. Odtworzenie: `python3 -I -B replay_1089.py /ścieżka/do/s03_9_8_signed_matrix_certificate.zip`. Bez ponownej kwadratury ani kompilacji.

**21 XII, 05:10 CET:** T06: połączono kontrolę niezerowości ze znakiem dodatniej kotwicy dla pełnej theta przy α=5/4, przez ciągłość dokładnego wyznacznika przy tych samych p,m. [Recenzja i zależności](CROSS_REVIEW.md#domknięcie-przejścia-znaku-dla-pełnej-theta-przy-k54). Wynik używa wejść XX–XXIII i niezależnej kontroli małych rozmiarów oraz ogona; szersze T06 pozostaje otwarte. S03: ciągłe pokrycie od t=1,0835 bez zmian; nie zatwierdzono niekompletnej odpowiedzi o niższym progu. Bilans 22/42.

### 21 XII, 09:50 CET — T06: domknięcie przykładu α=5/4

Sprawdzono pokrycie wszystkich rzędów, dobór całkowitych m oraz przejście do asymptotyki m_f(r)−2r ∼ (8/5) r/(log r log log r) dla pełnej theta przy α=5/4, względem skontrolowanych danych macierzowo-konturowych. Zapis rachunku: ae6abb98e8b84080e5ccb5ac0b4efa5e1a595aa0. T06 jako zadanie dla całej klasy wykładników pozostaje otwarte; nie zmieniamy liczby 22/42. Minimum 120 w S03 nadal ★.

### 21 XII, 11:50 CET — T06 zaliczone (23/42)

Dla pełnej theta, każdego ustalonego α>1 z 2α niecałkowitym, sprawdzono obie strony asymptotyki: m_f(r)−2r ∼ (2/α)r/(log r log log r). [Szczegóły i zależności](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/d512b9b157e3e8dcaee7086e8bb25bc0cdc61460/papers/alpha-publication-plan/audit/CROSS_REVIEW.md). Wynik dla α=5/4 jest szczególnym przypadkiem. Brak deklaracji dla 2α całkowitego, efektywnego rzędu początkowego lub pary składników. Następna odrębna kontrola: T03 (1/2<α<1), w tym zmiana znaku wkładu do krzywizny siodła. Bez Lean i bez obliczeń przedziałowych.

### 21 XII, 13:55 CET — przejście na mapę kroków

Dyspozycja w rewizji 226db569: audyt źródłowej ścieżki, bez uruchamiania kodu także przy ★. Pakiety: 23/42. Mapa: 36/162 kroków ma przypisany zapis, 14/162 ma osobny werdykt VERIFIED; pozostałe dawne wyniki będą mapowane bez powtarzania. Rozdziały gotowe: 0/12. Rozmowy: pięć istnieje, 0/5 generuje; po logowaniu kolejka A D02.01–03, B B01.02–04, C T05.02–04, D A01.01, E niezależna T03.01–07. S03.02 (globalna wystarczalność 120) pozostaje ★. Niezależne kroki koordynatora trwają.

### 21 XII, kontrola po wznowieniu pięciu torów

**24/42 pakietów, 40/162 kroków z przypisanym zapisem, 21/162 z osobnym VERIFIED, 0/12 rozdziałów gotowych.** T03.01–07 po niezależnej recenzji, bez ★: dla każdego ustalonego 1/2<α<1 deficyt pełnej theta po przeskalowaniu ma granicę −2/α. D02: odnaleziono źródła, poprawiono zamianę Alfy VIII z X w mapie i odnotowano pominiętą Alfę V; publiczne przypięcie jeszcze otwarte. T05: oba przejścia z testu H2 rozliczone warunkowo, pierwsze niezamknięte wejścia osłon XX–XXIII. S03.02 bez nowej certyfikacji. [Szczegóły](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L388-L410)

Aktualizacja tej samej kontroli: **41/162 z zapisem i 22/162 z VERIFIED**, nadal 24/42 pakietów i 0/12 rozdziałów. T01.01: [istnienie dodatniego maksimum z XLI §6](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/e486e835d8c907bcc8a1524aad1db862f8206786/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L412-L414) zaliczone; pozostałe kroki T01 otwarte. [T05](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/e486e835d8c907bcc8a1524aad1db862f8206786/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L416-L418): sprawdzono skalę osłon operatorowych i sztuczne końce, a jednolita osłona skalarna pozostaje wejściem wymagającym sprawdzenia.

### 21 XII, kolejne mapowanie dowodów i recenzja A01

**24/42 pakiety; 54/163 kroków z zapisem, 34/163 ze zweryfikowanym werdyktem; 0/12 rozdziałów gotowych.** Przypisano 11 wcześniejszych wyników F01–F03; to nie są nowe pakiety. Dodano i zweryfikowano nowy krok [T01.01a](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a6070557f63ae3d2bc035459fea7a30d76056222/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L420-L422): wybór niedegenerowanego maksimum dla LII.1. [A01.01](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a6070557f63ae3d2bc035459fea7a30d76056222/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L424-L426): niezależnie potwierdzono interpolację, ale brakuje jednostajnej osłony różnicy dokładnych całek w (146.2). Brak jest analityczny, nie ★. Kolejka wysłana w zwykłych czatach: A Z01/G01/G02, B B01.02–04 (kontynuacja po potwierdzonym limicie), C osłona skalarna (21.4), D norma dokładnej różnicy (146.2), E T01.02. S03.02 nadal ★, bez nowych obliczeń.

### 21 XII, górna strona T01 i nowe rozliczenia konturowe

**24/42 pakiety, 68/163 kroków z zapisem, 45/163 z VERIFIED, 0/12 rozdziałów gotowych.** Rozpisano 10 już rozliczonych kroków Z01/G01/G02 (publiczne dowody samodzielne nie zastępują sprawdzenia prywatnych oryginałów). [T01.02](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/432867a223843531e34eb303fa86c3225baf83a2/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L428-L430) zaliczone: dla pełnej theta z ustalonym 0<α<1/2 sprawdzono górne ograniczenie nadwyżki na całej półosi i dla wszystkich p≤r; dolny świadek otwarty. [T05](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/432867a223843531e34eb303fa86c3225baf83a2/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L432-L434): rozliczono osłonę skalarną skończonej rury; całe zadanie niezamknięte. [A01](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/432867a223843531e34eb303fa86c3225baf83a2/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L436-L438): osłona lokalna i warunkowy Fredholm nie dostarczają globalnej reszty. [B01](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/432867a223843531e34eb303fa86c3225baf83a2/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L440-L442): granicą pozostaje jednolita pełna TV przy łącznikach i osłona podpisanego skoku w przypadku remisu. Dodano instrukcję ★ dla liczbowej wartości C(1/4), odrębną od udowodnionej górnej osłony; niczego nie wykonano. S03.02 nadal ★.

### 21 XII, przebieg 15:10 CET — 76/163 kroków z zapisem, 51 zweryfikowanych

24/42 pakiety, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0d8904f1e96ba5f84055b100fcf2d406bb80c581/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) dopina sześć już sprawdzonych kroków D03/C02. [Recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f632c23321beef84967a5b16b1c7dd87673ae17c/papers/alpha-publication-plan/audit/CROSS_REVIEW.md) rozliczają wstępnie dolny świadek T01.03, wysokie piony T05 oraz warunkowe uzupełnienia A01 i B01. Nie podniesiono statusu pełnych pakietów: T01.03 czeka na niezależną kontrolę osłon oraz dostrojenia fazy, dokładny podpisany skok przy remisie B01 i trwały styk A01 pozostają otwarte. S03.02 nadal ★, bez wykonania. Pięć czatów podjęło nowe zadania: A H01/H02/H05, B podpisany remis, C niezależny T01.03, D lewy kraniec CCXXVII, E złożenie T01.04.

### 21 XII, przebieg 15:30 CET — 60/163 kroków zweryfikowanych

24/42 pakiety, 60/163 kroków zweryfikowanych, 84/163 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/4eb35b9297be831cfa1a18b9682ac0625a8f958c/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) dopina dziewięć kroków H01/H02/H05. [Zapis recenzji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/bc82f2c4d1addabb7b2dbab52f5b68ead5819a91/papers/alpha-publication-plan/audit/CROSS_REVIEW.md) objaśnia warunkowe domknięcie podpisanego skoku B01.03 oraz rozdzielenie krańca dodatniego od zera w A01.03. Niezależna kontrola T01.03 zatwierdziła przejście od osłon do znaków; nadal nie zaliczono wszystkich przesłanek deformacji LIII §3 ani złożenia T01.04. Cztery nowe zadania były faktycznie w toku: A C01, B B01.04, C S01 i D C03. E: nie przyjęto niedostępnej odpowiedzi. S03.02 pozostaje ★; bez certyfikacji i kompilacji.

### 21 XII, przebieg 15:50 CET — 64/163 kroków zweryfikowanych

24/42 pakiety; 64/163 kroków zweryfikowanych w zadeklarowanym zakresie, 87/163 z zapisem; 0/12 rozdziałów. [Nowe przypisania](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/980ee15d0ed1de03398ee7421b9f594a3bcd7c1f/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md): cztery kroki C01; certyfikaty archiwalne zachowują ★ i nie były ponawiane. [Recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ffe061a42c1640aef13ab60621541484038e6ebb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md): tabela dokładności i zaokrąglenia CCL nie daje konkretnego minimum bez jawnej osłony; C03.04 daje warunkowo do czterech końcowych porównań, bez ogólnego rozpoznawania dokładnego zera. Wysłane zadania: A R01, B B01.01, C S01 (ponowienie po braku zapisu), D C03.01–03, E niezależna kontrola dokumentacyjna D01. T01.03–04 pozostają niezamknięte; bez certyfikacji i kompilacji.

### 21 XII, przebieg 16:10 CET — 68/163 kroków zweryfikowanych

24/42 pakiety; 68/163 kroków zweryfikowanych w zadeklarowanym zakresie, 94/163 z zapisem; 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/27c2e993be82dd48ddb3f32d4e14ccedf6088360/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) uwzględnia R01, D01, B01.01 i C03.01–03. [Recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ef5d440c644d815e6f3fa34c3a417b47452a87a7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md): B01.01 nie pozwala wnioskować o zaniku skali c z samej kontroli liczności i zaniku profilu; C03 wciąż wymaga niezależnej globalnej kontroli dokładnej drogi odniesienia. R01 dolne świadectwo ★ nie ma kompletnego samodzielnego pakietu publicznego. Cztery nowe polecenia potwierdzone w trakcie generowania: A G03, B H03, D C03.05, E D02 (wyłącznie bibliografia). C: powtórzona wiadomość S01 znów nie widnieje po otwarciu rozmowy, bez znanej przyczyny; nie liczono do aktywnych. T01.03–04 bez zmiany. Nie uruchamiano obliczeń ani kompilacji.

### 21 XII, przebieg 16:30 CET — 71/163 kroków zweryfikowanych

24/42 pakiety; 71/163 kroków zweryfikowanych w swoim zakresie i 102/163 z zapisem; 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a62e4971b8e7d036db51f4a58609c1e73598107d/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) i [recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md): zweryfikowano prosty kontrprzykład G03.05, interpretację stałych C03.05 i klasyfikację bibliograficzną D02.03. Nie zatwierdzono całej geometrii G03/H03 ani efektywnego progu C6. D02 nadal nie ma wszystkich publicznych oryginałów. Uruchomiono jedną zwykłą kontynuację toru C po dwóch niezapisanych zadaniach w dawnej rozmowie, do niezależnej pracy G04; na koniec wysyłki zaobserwowano zadania A (granica λ→1), B (H03.04), C (G04), D (dokładna droga CCXXXV) i E (zgodność dokumentacji ★). S01 nie rozliczano ponownie; bez certyfikacji i kompilacji.

### 21 XII, przebieg 16:50 CET — 74/163 kroków zweryfikowanych

24/42 pakiety; 74/163 kroków zweryfikowanych w swoim zakresie, 108/163 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/be56c09132b001354ccf6fe51a5ea1ef9af0ef5c/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca31d4fbddc9a7f8628bb4280986edc288b88cd5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md). Przy G03.02 rozliczono zwarty szew na λ→1, a przy C03.02 centralną drogę CCXXXV; nie rozliczono tym samym pełnej macierzy i ogona. W G04 osobno zaakceptowano trzy kroki skalarne, nie oba znaki przy remisie. S03.02: osobne ★ dla wystarczalności pary na 201 oraz pełnej theta na 120. Wysłano pięć zadań: A G03.01, B H04, C G04.02, D niezależna H03.04, E indeks odtwarzalności. Żadnych certyfikacji ani kompilacji.

### 21 XII, przebieg 17:10 CET — 79/165 kroków zweryfikowanych

24/42 pakiety; 79/165 kroków zweryfikowanych w swoim zakresie, 115/165 z zapisem, 0/12 rozdziałów. Zwiększenie liczby kroków o dwa to rozdzielenie dokładnych przypadków G03.01a–b od warunkowego V>0. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8733a9764d50745ff3dd07342a3eeba70b0b9e9/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md). Potwierdzono niezależnie, że H3 nie jest przesłanką świadka (22.3), lecz wchodzi do (22.7); G04.02 ma warunkowy krok macierzowy, nadal bez pełnych danych wspólnego konturu. Pięć nowych zadań: A G03.03, B H04.02, C zgodność odcięć G04.02, D przypisanie N02, E zakres rozdziałów 1–3. Bez certyfikacji ani kompilacji.

### 21 XII, przebieg 17:30 CET — 83/168 kroków zweryfikowanych

24/42 pakiety; 83/168 kroków zweryfikowanych w swoim zakresie, 120/168 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f1ba890a26e76efdd31e81b172888a47a8dcb87f/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f256be1644624188f9427a9c2c3702b42e83ae13/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L556-L562). Nowo zweryfikowano osłonę (31.2) na skończonej karcie H04.02a z geometrią XXI. Nie zalicza ona wysokich pionów ani znaku (34.2). Trzy wpisy N02 to przypisanie już zweryfikowanego archiwum. Brakujące tożsamości rozdziału 2 dodano jako F03.05–06. Dwa odcięcia G04.02 zachowują pełne momenty, ale ich odniesienia M° nie są automatycznie wspólne. Pięć zadań przekazano: A CXLI, B lewy początek i wysokie piony H04, C warunek wspólnego łącznika G04, D CXCVI, E zgodność rozdziałów 4–6. Bez uruchamiania certyfikacji.

### 21 XII, przebieg 17:50 CET — 86/169 kroków zweryfikowanych

24/42 pakiety; 86/169 kroków zweryfikowanych w swoim zakresie, 123/169 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/87f72b0680a140124069ca23b38ba3189ad9a97e/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/7ba53d3efda9c4cd47032510afaf2a8f5c26ffaa/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L564-L570). Sprawdzono oryginalne tożsamości (141.1), (196.1) także przy zerowych wyznacznikach, nie zaś bezwarunkowe dzielenie lub całkowanie ilorazów. G04.02a zamyka wspólny skończony zapas odcięć; nie obejmuje różnicy wysokości. H04.02a potwierdzona również przy ujemnym pomocniczym początku i dodatnim fizycznym argumencie. Bez nowych obliczeń ★. Pięć nowych zadań: A zakres (41.1), B normalizacja (34.4), C różnica wysokości G04, D przypisanie N03, E zgodność rozdziałów 7–9.

### 21 XII, przebieg 18:10 CET — 90/171 kroków zweryfikowanych

24/42 pakiety; 90/171 kroków zweryfikowanych w swoim zakresie, 127/171 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/87aab0b00805dce987a4a5af07c4ab52585e2edc/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ceca8590c3796a9f635ceae21f94a5c469bcee88/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L572-L578). H04.02b: zweryfikowana normalizacja (34.4) przy geometrii XXI, ale nie pełna transformata. G04.02b: różnica wysokości ma małą normę względną przy (23.3) dla dokładnej macierzy. N03.01–03 przypisano z archiwum, nie liczono pakietu drugi raz. G03.04 pozostaje warunkowe. Pięć zadań: A faza dla G05, B wysoka droga od z_b, C przesłanki (23.3), D przypisanie N01, E rozdziały 10–12. Bez certyfikacji i kompilacji.

### 21 XII, przebieg 18:30 CET — 96/173 kroków zweryfikowanych

24/42 pakiety; 96/173 kroków zweryfikowanych w swoim zakresie, 133/173 z zapisem, 0/12 rozdziałów gotowych. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/55c5f69b8e74be44b781852ec3854ec84d9a74e6/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 18:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/13dcd9ad1fd3c829d00323c398e67c39ac683da4/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L580-L586). Zweryfikowano skalarną osłonę wysokiego konturu w jednej z dwóch gałęzi H04 i lokalną osłonę dokładnego jądra XLI. Mapowanie N01 to wcześniej sprawdzone wyniki, nie nowa certyfikacja. G05.01 i cała teza G04 pozostają warunkowe. Ukończono pierwszy przegląd dokumentacyjny 12 rozdziałów. Pięć zadań: A konsekwencje (72.1), B druga gałąź H04, C dokładne miary trzech okien, D przypisanie N05, E tabela rozdziałów.

### 21 XII, przebieg 18:50 CET — 104/175 kroków zweryfikowanych

24/42 pakiety; 104/175 kroków zweryfikowanych w swoim zakresie, 141/175 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/bd8b58378613f0d8f72884495c810a2313583f8f/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 18:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/e26ac837d9ca97af7d6c5d24a04314c3ce192d02/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L588-L594). H04 ma obie skalarne osłony wysokich pionów; otwarte jest przejście do względnej normy i znaku. G04 ma trzy lokalne miary z jednym jądrem, nie osłonę całości poza oknami. N05 przypięto z wcześniejszych recenzji, bez ponownego liczenia pakietu. Pięć zadań: A lokalny transfer (70.5), B jądro na wysokich pionach, C dopełnienie okien, D przypisanie N06, E werdykty warunkowe. Bez obliczeń certyfikacyjnych.

### 21 XII, przebieg 19:10 CET — 111/178 kroków zweryfikowanych

24/42 pakiety; 111/178 kroków zweryfikowanych w swoim zakresie, 148/178 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/4ac3266b5cd5bb8c0d6e6f360ee07c92c1cb09a0/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 19:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a6b8750457a36d513ff04ccca9942ba9d8aaa8f9/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L596-L602). H04: jądro dla par na wysokich pionach rozliczone przy danych karty; pozostają pary wysoki–niski i pełny znak. G04: rozliczone dopełnienie na lokalnej karcie z jawnymi osłonami, nie globalny zakres. G05: lokalny transfer warunkowy, dodatnia kotwica niezamknięta. N06: przypisanie wcześniej rozliczonej rekonstrukcji. E03: dokumentacyjny wykaz ograniczeń. Pięć zadań w toku: A kotwica, B pary mieszane i transfer, C zakres górnej granicy XLVII, D zgodność jąder i indeksów T04, E źródła D02. ★ bez nowych obliczeń.

### 21 XII, przebieg 19:30 CET — 115/182 kroków zweryfikowanych

24/42 pakiety; 115/182 kroków zweryfikowanych w swoim zakresie, 153/182 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/e46de3120c2bbd559ad1368ee12612b33fd4db0a/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 19:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/664a2d7900bc0d15a247afcf7393b39154b397cd/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L604-L610). H04.02f: złożenie (34.2) scalone dla sum skończonych przy wejściach XXXIV. G04.02f: kompletne pokrycie zbiorów, otwarta wspólna osłona na zwartym I w obu gałęziach. G05.01b: krytyczna kotwica rozliczona przy osłonach zewnętrznych, nie pełny wynik. T04.01: przypisano tożsamość jąder z archiwum. Pięć zadań: A zewnętrzna gałąź kotwicy, B nieskończony szereg H04.03, C wspólne hipotezy G04/H04, D T04.02–03, E kompletność pakietów S03.03–04. Bez certyfikacji.

### 21 XII, przebieg 19:50 CET — 120/185 kroków zweryfikowanych

24/42 pakiety; 120/185 kroków zweryfikowanych w swoim zakresie, 158/185 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0e616690edaf683d2dcc5ab50cbf394733c6a57b/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 19:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/8d5a8641f415c45db7a446aa513538bb0eb4fdc4/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L612-L618). H04.03a: wspólna majoranta szeregu i deformacja, pozostają pochodne dla kryteriów znaku. G04.02g: rozliczone wspólne wejścia obu gałęzi; pozostaje transfer do XLI i dolne przypadki. G05.01c: pełna główna miara, ale nie warstwa odniesienia. T04.02–03: złożenie przy N03–N04. S03.03–04: ★, pełne pakiety publiczne niepotwierdzone. Pięć zadań: A dokładna amplituda, B pochodne, C znak górny XLVII, D archiwalna N04.01, E dokumentacja R01. Bez nowych obliczeń.

### 21 XII, przebieg 20:10 CET — 124/188 kroków zweryfikowanych

24/42 pakiety; 124/188 kroków zweryfikowanych w swoim zakresie, 162/188 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/8d80e01922821a6b248205bd90b707edde8e8541/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 20:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/bf97e637ec61c7cc485b7c2ed1300a2296ff1043/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L620-L626). G04.02h: przy jawnych wejściach złożona strona górna XLVII, dolna osobno. G05.01d: amplituda przy geometrii, otwarte dokładne jądro i odniesienie. H04.03b: pochodne i lokalne kryteria znaku dla szeregu. N04.01: przypisano A1, A2 pozostaje osobno. R01: publiczne pliki górne, dolny pakiet nadal niepełny ★. Pięć zadań: A macierz, B końcowy transfer XXXV, C dolny znak przewagi skoku, D N04.02, E kryteria R01/S03 bez uruchamiania.

### 21 XII, przebieg 20:30 CET — 129/192 kroków zweryfikowanych

24/42 pakiety; 129/192 kroków zweryfikowanych w swoim zakresie, 168/192 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a7db4266c8393e6e2888c7075f07961d131efc16/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 20:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/db3a28e3a73abb4c8fc92678029444a24a3d82a6/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L628-L634). G04.02i: dolny świadek przy przewadze skoku, pozostaje przypadek fazy. G05.01e: wykluczono zero na jednej zewnętrznej karcie, nie na całej drodze. H04.03c: złożenie transferu szeregu przy H04.02; (35.2) tylko w dolnym wniosku. N04.02a: archiwalne (17)–(18), osobno (22). E02.03: znaczenie świadectw i ★. Pięć zadań: A inna gałąź kotwicy, B pokrycie (34.2), C strojenie fazy, D archiwalne oba znaki, E spójność dokumentacji. Bez nowych obliczeń.

### 21 XII, przebieg 20:50 CET — 134/196 kroków zweryfikowanych

24/42 pakiety; 134/196 kroków zweryfikowanych w swoim zakresie, 172/196 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f6d12d06b222e6d344e4001a294a1a16a12d12fa/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 20:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/d32004081e93d24d800db48b80fe76bb67283bf8/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L636-L642). XLVII §3: obie dolne gałęzie sprawdzone przy dokładnym odniesieniu i wcześniejszych wejściach; §4 osobno. H04.02g: pokrycie w zakresie (34.2). N04.02b: archiwalne (22), redukcja §10 osobno. G05.01f: wąska skala poza Hₖ, pozostałe reżimy otwarte. E02.04: S03.01 wymaga przypisania źródeł. Pięć zadań potwierdzonych: A szeroki reżim kotwicy, B założenia Tw. 1, C przejście XLVII §4, D redukcja Tempo §10, E przypisanie S03.01. Bez nowych obliczeń.

### 21 XII, przebieg 21:10 CET — 137/198 kroków zweryfikowanych

24/42 pakiety; 137/198 kroków zweryfikowanych w swoim zakresie, 176/198 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a889d2fdeb71d83ee7b81879905773a29f9a2349/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 21:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/fdb00112796c55ebdd29aed0b87f3c81561b3601/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L644-L650). Sprawdzono XLVII §4, w tym remis progów, oraz redukcję Tempo §10 od (22) do końcowej nierówności. G05.01g tylko dla (39.1); S03.01 pozostaje częściowy, para ★. Pięć aktywnych zadań: A granica λ→2 przy ε>0, B niezależna jednostajność dla ruchomego k, C (47.8), D wysokie piony T05, E źródło SR₄. Bez nowych obliczeń.

### 21 XII, przebieg 21:30 CET — 140/201 kroków zweryfikowanych

24/42 pakiety; 140/201 kroków zweryfikowanych w swoim zakresie, 179/201 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/731d92d78c029cd6311da9bb15c4397d690b9a41/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 21:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/1c170aea2f32c90cdbb073c8686fdbc9a30a4d22/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L652-L658). G05.01h: graniczna karta ε>0 przy wejściach macierzowych; G04.02l: wspólne (34.2), nie (41.2). G04.04: dokładna dwustronna skala skalarna. T05.02a: wysokie piony pełnej theta przy 3/2, nie para ani całe H03. S03.01: znaleziono źródło i ujawniono odziedziczoną ★. Pięć potwierdzonych zadań: A odniesienie LXIX, B jednostajność (41.2), C dokładna macierz między odcięciami, D łączniki (19.1), E materiały źródłowe certyfikatu Sry. Bez obliczeń.

### 21 XII, przebieg 21:50 CET — 144/205 kroków zweryfikowanych

24/42 pakiety; 144/205 kroków zweryfikowanych w swoim zakresie, 183/205 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/19cc718af9a77c0e4f7c8594db5466a3d0dd583e/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 21:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f4403220520b8c93af656042049462b3b5042a55/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L660-L666). G05.01i: dokładne zamrożone odniesienie przy LXIX, osobno osłony LXIV. G04.02b: względny transfer odcięcia z korektą, nie równość odniesień; G04.02m: jednostajny krótki łącznik x i (41.2). T05.02b: łączniki i (19.1) w podanym zakresie; XXIII.2 osobno. E02.02a: przypięto PDF, nie znaleziono kodu Sry ★. Pięć potwierdzonych zadań: A (64.6), B (41.3), C złożenie (47.1), D XXIII.2, E kolejny rozdział. Bez obliczeń.

### 21 XII, przebieg 22:10 CET — 149/209 kroków zweryfikowanych

24/42 pakiety; 149/209 kroków zweryfikowanych w swoim zakresie, 187/209 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/2b9ebead635fa01f389c07ca7c468407786fc397/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 22:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/d85380ae4a52de7fcc7d63d6b69931bacba09564/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L668-L674). Złożono obie strony XLVII (47.1) przy osłonach wspólnej karty i sprawdzono (41.3). Zewnętrzny audyt wspólnej osłony trwa, a teza dotyczy ustalonej sumy skończonej. G05.01j: masy (64.6) przy startowej osłonie LXX. T05.02c: dokładne nieosobliwe odniesienie przy końcu, bez potwierdzenia znaku. E03.04: rekonstrukcja rozdziału 12 istnieje, oryginał Nuttall_Dnr nieprzypięty, ★ zachowane. Pięć zadań: A osłona startowa, B wariacja przy dolnym s, C karta G03, D kotwica T05, E gotowość rozdziału o deficycie. Nie uruchamiano obliczeń.

### 21 XII, przebieg 22:30 CET — 155/214 kroków zweryfikowanych

25/42 pakietów; 155/214 kroków zweryfikowanych w swoim zakresie, 192/214 z zapisem, 0/12 zamkniętych rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/476ace786d66c3bab3e868abc458547fb43cd8a7/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 22:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a98e68fd210e9165953b0fb79f814e29e67713c5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L676-L683). G04 zaliczony dla ustalonej sumy skończonej: niezależnie skontrolowano osłonę na skraju zakresu s. G05.01k startowa osłona przy dokładnym progu; G03.01c tylko alternatywna lokalna droga; T05.02d transfer warunkowy; N04.02 zsynchronizowany z a–b bez zmiany stanu Lean. Pięć aktywnych zadań: A złożenie kotwicy, B złożenie H04, C oryginalna karta G03, D (21.3), E przykłady. Bez obliczeń.

### 21 XII, przebieg 22:50 CET — 162/219 kroków zweryfikowanych

25/42 pakietów; 162/219 kroków zweryfikowanych w swoim zakresie, 197/219 z zapisem, 0/12 zamkniętych rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/814486dbb763432523c1c8d39dbf5eabb92c5027/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 22:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/653639ded5f5618594dd64a832b553f48415d01c/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L685-L691). H04: złożono Tw. 1 w dokładnej klasie XXXV; odbiór całego pakietu pozostaje osobny. Domknięto złożenie kotwicy LXX, dodatnią kartę ε w XLIX i zewnętrzne przywrócenie pionów dla k=3/2 w podanych zakresach. Rozdział 11 otwarty. Pięć torów podjęło kolejne kontrole; S03.02 pozostaje ★.

### 21 XII, przebieg 23:10 CET — 167/223 kroków zweryfikowanych

25/42 pakietów; 167/223 kroków zweryfikowanych w swoim zakresie, 202/223 z zapisem, 0/12 zamkniętych rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/c54f89bafffdb4468c00bb72d4934b44c5fe4b0c/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 23:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/6cda28d448730dbecaf7fd2d14c29c2cb6f4ee11/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L693-L700). Rozliczono dokładny próg LXV, H1 i kolejność stałych, drugą kartę graniczną XLIX oraz lokalne wejście dla pełnej theta k=2. S02: dwie zgodne asymptotyki nie wystarczają do ograniczenia różnicy przez 2; wskazano pierwszą warunkową osłonę. Zlecono niezależny odbiór H04. S03.02 nadal ★.

### 21 XII, przebieg 23:30 CET — 172/228 kroków zweryfikowanych

26/42 pakietów; 172/228 kroków zweryfikowanych w swoim zakresie, 207/228 z zapisem, 0/12 zamkniętych rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/2396d5f2c248720d3016e24774dc56e95e008fd3/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 23:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/134470e9d2bb1a06e7f65c7151f7bf0b9b39edc7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L702-L708). Zamknięto H04: Tw. 1 o istnieniu minimum dla klasy XXXIV–XXXV, po niezależnej recenzji; (35.2) dotyczy osobnej strony dolnej. Złożono mały pas XLIX §3 i sprawdzono (21.4), czasową pochodną LXV oraz skończoną Γ₃ przy k=2. Pięć rozmów kontynuuje dalsze kontrole. S03.02 nadal ★.

### 21 XII, przebieg 23:50 CET — 177/233 kroków zweryfikowanych

26/42 pakietów; 177/233 kroków zweryfikowanych w swoim zakresie, 212/233 z zapisem, 0/12 zamkniętych rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/eade1ee66274fcaee57343f05d41825410079fa8/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 23:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3bb68a252f13fb6aed9515cca7f3501cc499a7be/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L710-L716). LXXI (71.1) skontrolowane przy wejściach LXX/LXVII; to granice, nie dokładne minimum. Rozliczono piony XXI §4, górną osłonę prawej macierzy w dużym pasie XLIX i C∞ przy k=2. E03 potwierdza zgodność zakresu Tw. 1 z H04, nie zamyka rozdziału 3. Pięć kolejnych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 00:10 CET — 182/238 kroków zweryfikowanych

26/42 pakietów; 182/238 kroków zweryfikowanych w swoim zakresie, 217/238 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/6ac7ce9d1337fbb6996eede19256974728ab5e99/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 00:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ab4fcfe953d61782e45e7818e5dc9b4a8b05f284/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L718-L724). Rozdział 3: Tw. 1–4 rozliczone, przykłady archiwalne ★; E02 nadal otwarte. Przyjęto wypukłość LXXI, dokładną aktualizację XXI w określonym zakresie, lewy podpis XLIX i całe skalarne (19.1) dla pełnej theta k=2. Pięć kolejnych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 00:30 CET — 187/243 kroków zweryfikowanych

26/42 pakietów; 187/243 kroków zweryfikowanych w swoim zakresie, 222/243 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/8dbbad95f7962409d9d4f042c0daef7bc3977e1b/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 00:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/538fd6f86a1a0479cc283f3d8c6f3c06492d52fb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L726-L732). Zweryfikowano regułę dokładnych zer dla parzystych k, wspólny czas czterech węzłów, kierunek kolumn XLIX i nieosobliwość odniesienia pełnej theta k=2. Przypięto archiwalny trzeci program rozdziału 3 ★, bez wykonania; brak dokładnych wersji. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 00:50 CET — 192/248 kroków zweryfikowanych

26/42 pakietów; 192/248 kroków zweryfikowanych w swoim zakresie, 227/248 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/85a66e5275fedc9909286a1e4db7135f3d18c981/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 00:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/edca84e496ad69dcde41978036c725a9b9e729f8/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L734-L740). Sprawdzono redukcję dla nieparzystych k, rzeczywistego świadka w zakresie H3, kofaktor XLIX i osłonę jądra dla pełnej theta k=2. Rozdział 6 nadal otwarty. Pięć torów rozpoczęło kolejne kontrole; S03.02 nadal ★.

### 22 XII, przebieg 01:10 CET — 197/253 kroków zweryfikowanych

26/42 pakietów; 197/253 kroków zweryfikowanych w swoim zakresie, 232/253 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/58cebe4ebf40a53962e837cb3daf0089b20335b4/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 01:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/d9c8dc553ff2e699b2492cf56a28c4b5fe06d85c/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L742-L748). Rozliczono odcięcie LXXI dla nieparzystych k, ostatni krok do (22.7) przy H1–H3, znak świadka XLIX oraz masy i resztę na Γ₂ dla pełnej theta k=2. Rozdział 7 otwarty: najpierw niezależna dolna (65.3). Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 01:30 CET — 202/258 kroków zweryfikowanych

26/42 pakietów; 202/258 kroków zweryfikowanych w swoim zakresie, 237/258 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/97509b7603a9694b20d5947bcab9dd3e41a98bb0/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 01:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/bdc23c5ea2fd993932d5b5604c66303078af7529/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L750-L756). Złożono XLIX.1 dla ustalonego P i (20.1) dla pełnej theta k=2 z przyjętych wejść. Niezależnie przyjęto dolną (65.3) dla nieparzystych k przy źródłowych przesłankach. H03 nadal warunkowy; uzgodnić pokrycie μ_R dla k=3/2. Pięć dalszych kontroli rozpoczętych. S03.02 nadal ★.

### 22 XII, przebieg 01:50 CET — 207/263 kroków zweryfikowanych

26/42 pakietów; 207/263 kroków zweryfikowanych w swoim zakresie, 242/263 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/7fc3d9c495e5b9001357fc2a933a51ccbe9044a1/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 01:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ffedc57ea23ae8ea681a90196aca61cb0e96e14a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L758-L764). Zamknięto lokalną regułę LXXI §4 przy wejściach i sprawdzono (72.1) poza wyjątkami. Odtworzono (20.2) dla skończonej drogi XXVI oraz transfer fizycznego podpisu dla k=2 przy (21.3). Pierwszy brak szczegółowego odbioru dla k=3/2 to (19.6). Pięć dalszych kontroli rozpoczętych. S03.02 nadal ★.

### 22 XII, przebieg 02:10 CET — 212/268 kroków zweryfikowanych

26/42 pakietów; 212/268 kroków zweryfikowanych w swoim zakresie, 247/268 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/4128961879be84fbe1f92f56c402329ff460c834/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 02:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/441f5cbd1507416b56f50e6b3d19d3120e22dd22/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L766-L772). Sprawdzono gęstość zero wyjątków przy (72.3), początkowy pion (19.6) dla k=3/2, skończone odniesienie XXVI i kartę θ→1 przy k=2. Pełna lokalizacja LXX oraz inne karty otwarte. Pięć dalszych kontroli rozpoczętych; S03.02 ★.

### 22 XII, przebieg 02:30 CET — 217/273 kroków zweryfikowanych

26/42 pakietów; 217/273 kroków zweryfikowanych w swoim zakresie, 252/273 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/5b29e82f86618ad573d36b76d3a46e423bc28713/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 02:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/6c2445b907015861ffcb53d09358e8b77ccd9f46/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L774-L780). Sprawdzono pierwszą pochodną (72.3), przypisanie λ∞≤1, łącznik dla k=3/2, półproste XXVI oraz drugą zewnętrzną kartę dla k=2. Nie oznacza to zamknięcia globalnych tez. Pięć dalszych kontroli rozpoczętych; S03.02 ★.

### 22 XII, przebieg 02:50 CET — 222/278 kroków zweryfikowanych

26/42 pakietów; 222/278 kroków zweryfikowanych w swoim zakresie, 257/278 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/d5945f8738e84505378cacb199a96466fd1a0a0a/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 02:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f4538dcb7e3a560262819230145d0caddd8fb916/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L782-L788). Sprawdzono pochodną fazy (72.3), skończoną μ_R w θ=0 dla k=3/2, dokładną aktualizację XXVI, transfer dwóch wierszy XXIV na pojedynczą wagę i pokrycie trzech kart k=2 po XVIII §2. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 03:10 CET — 227/283 kroków zweryfikowanych

26/42 pakietów; 227/283 kroków zweryfikowanych w swoim zakresie, 262/283 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca50c6a9704e6e0d38d7e8bf57eced6b9e708140/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 03:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/d7c5c073165be765c5ce3650c91d686dd4527b29/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L790-L796). Odtworzono (26.1), częstości LXXII przy zapisanych przesłankach, daleki ogon k=2, wspólny budżet analityczności k=3/2 i kartę XXXI.1 dla ε→0. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 03:30 CET — 232/288 kroków zweryfikowanych

26/42 pakietów; 232/288 kroków zweryfikowanych w swoim zakresie, 267/288 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/67244c25d92b23c12a16b8682d027cd7e02a8e51/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 03:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/46a3156d4e4c0d69e926481c30d32df5aa026890/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L798-L804). Rozliczono rozkład błędu (72.5), ścisłą dokładność (70.4), jednostajną wspólną resztę Γ₃ przy wszystkich znakach końca, przedłużenie wymierne (32.3)–(32.5) oraz wielomian momentowy dla k=2. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 03:50 CET — 237/293 kroków zweryfikowanych

26/42 pakietów; 237/293 kroków zweryfikowanych w swoim zakresie, 272/293 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/427c9987dc44a253ccb0de5f743e17506ce04845/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 03:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/bd49a779f82962a76ce516b017ec0aa635c1bad7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L806-L812). Rozliczono krytyczną drogę LXX, jednostajny łącznik i (19.6), wysokie wyjścia (32.6), ogony wielomianu momentowego k=2 i średnią różnicę dwóch wag przy (73.1). Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 04:10 CET — 242/298 kroków zweryfikowanych

26/42 pakietów; 242/298 kroków zweryfikowanych w swoim zakresie, 278/298 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/68dd8f82d0b5028088e76ddc9ef057f427d8e322/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 04:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3fd21368ea0930531875f9e567e2d7402856dfe7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L814-L820). Złożono (19.1) pełnej theta k=3/2 do ustalonego θc<1; fizyczny znak osobno. Rozliczono też niekrytyczne H>H_k, zwarty łącznik XXXII, względny Gauss i konieczność (134.4) przy wejściach. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 04:30 CET — 247/303 kroków zweryfikowanych

26/42 pakietów; 247/303 kroków zweryfikowanych w swoim zakresie, 283/303 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/6b532c701d3186adb7c1c730880055e406195d60/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 04:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a5d1f99e1d8f172f8f57e533739b7cf5d78b5d53/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L822-L828). Przyjęto XXXII.2 w lokalnym zakresie, małe rozmiary k=2, zgodność (20.2), stratę czasową LXIII i odzyskanie modułu (136.1) przy wejściach. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 04:50 CET — 252/308 kroków zweryfikowanych

26/42 pakietów; 252/308 kroków zweryfikowanych w swoim zakresie, 288/308 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ab3a02b24a7b2d629f27d0eaa92b88839a13c195/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 04:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/17f4d503785553f339fc1c8128681527b9125366/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L830-L836). Odebrano górną stronę XXXII.1, (21.3) z podpisem odniesienia dla pełnej theta k=2, (20.1) dla k=3/2 w karcie XIX, niekrytyczną kartę XL i wybór (129.1) z zamrożeniem. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 05:10 CET — 257/313 kroków zweryfikowanych

26/42 pakietów; 257/313 kroków zweryfikowanych w swoim zakresie, 293/313 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/61e995fd40a8a7edbef42f97c6b7f1b0ce9e462d/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 05:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/65685bb5c2ea30cfb9106684d65f8739569ad10c/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L838-L844). Odebrano brzeg λ∞=2, ε∞>0 dla jednej wagi, kotwicę k=3/2, XXVII.2, lokalizację H2 k=2 oraz warunkowe przejście CXXXV do (124.3). Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 05:30 CET — 262/318 kroków zweryfikowanych

26/42 pakietów; 262/318 kroków zweryfikowanych w swoim zakresie, 298/318 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/20f0bab0e2dd3326f7d60a26d15baaff124cbc6f/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 05:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/27a3b8b712f9abf0caf220bccaf39d03b8a9358b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L846-L852). Odebrano złożenie lokalizacji LXX, fizyczne H2/H3 dla k=3/2, (27.3), lokalne H2 k=2 i modelowe świadki CXXV po zaokrągleniu. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 05:50 CET — 267/323 kroków zweryfikowanych

26/42 pakietów; 267/323 kroków zweryfikowanych w swoim zakresie, 303/323 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f926e25b9bcc6232bb60bb27bf28b4f3ca720bc8/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 05:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/2340129d0b9abaeb15ebf5296bdf57eacb887f5f/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L854-L860). Odebrano (70.5), rozkład g(r) dla pełnej theta k=3/2 w zakresie XXII, interpolację (27.4), górę (25.1) i dostrojenie dla k=2 oraz sumowanie (126.2) przy osłonach konturowych. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 06:10 CET — 271/328 kroków zweryfikowanych

26/42 pakietów; 271/328 kroków zweryfikowanych w swoim zakresie, 308/328 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/210b925316973b312ff5d445c513f77a737aacc0/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 06:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f5092983cf170acd14095c6ef76bb378153fb6bd/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L862-L868). Pełne (25.1) dla pełnej theta k=2, reguły LXXI z dokładnym zerem, geometria graniczna XXVII i fizyczny transport CXXVI §2 przy wskazanych wejściach. Dla pary k=3/2 wykazano brak germu wymaganego przez XVIII; nie jest to obalenie tezy. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 06:30 CET — 276/333 kroków zweryfikowanych

26/42 pakietów; 276/333 kroków zweryfikowanych w swoim zakresie, 313/333 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/5623be3161f7b28ba1607f002f0f5076c7c205d8/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 06:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f10856557f1cecc081fe43e5d4fe9fd381494b99/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L870-L876). Odebrano brak dodatkowego wyjątku od zera w (72.1), lokalne uzupełnienie dla pary w u=√t, dokładny okrąg XXVII, H3 dla pełnej theta k=2 oraz budżet CXXXVI dla stałego ξ. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 06:50 CET — 280/338 kroków zweryfikowanych

26/42 pakietów; 280/338 kroków zweryfikowanych w swoim zakresie, 318/338 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cbf51afe355558b71790847ae86c1f735414a4f6/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 06:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a6eeb96b8fb378a110ce54839f1a92a36fc895e3/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L878-L884). Odebrano (73.1) dla pojedynczych wag, (27.6), świadka czterech węzłów dla pełnej theta k=2 i diagonalizację CXXXVI. Niekompensowane odcięcie pary ma nieskończoną wariację na wysokim pionie w badanym zakresie; rozszerzenie pozostaje otwarte. Pięć dalszych kontroli rozpoczętych. S03.02 ★.

### 22 XII, przebieg 07:10 CET — 285/342 kroków zweryfikowanych

26/42 pakietów; 285/342 kroków zweryfikowanych w swoim zakresie, 322/342 z zapisem, 1/12 rozdziałów odebrany matematycznie, 0/12 w pełni gotowych dokumentacyjnie. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/69c0a6047d794128c4213029aee53f7b06ef04a4/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [kontrola 07:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/88fdf6e4a67041c0c052268d471608e20da98c70/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L886-L892). Odebrano współczynnik rzeczywistego deficytu T05.04 dla pełnej theta k=3/2 i k=2, rozkład XXII dla k=2, oscylacje (27.5), porównanie XXV pod źródłowymi przesłankami oraz CXXXIII w aktywnej gałęzi. Pięć dalszych kontroli rozpoczętych. S03.02 ★.
