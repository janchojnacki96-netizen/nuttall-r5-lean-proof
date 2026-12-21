# Recenzje krzyżowe

Plan A→D, B→E, C→B, D→A, E→C (autor → recenzent). Najpierw samodzielne wyprowadzenie na podstawie źródeł, następnie porównanie z argumentem autora.

## 18 grudnia · pierwsza fala przekazana do recenzji

| Zadanie | Autor → recenzent | Pierwsza kontrola bez werdyktu autora | Status |
|---|---|---|---|
| F01 | A → D | Konfluencja, niższy rząd, całkowanie | oczekuje |
| H01 | B → E | Kontynuacja, poziomice, piony i reszty | oczekuje |
| T01 | C → B | Oba kierunki, zmienny składnik i reszta | oczekuje |
| C01 | D → A | Brzeg i całkowanie, progi i dokładne minimum | oczekuje |
| N01 | E → C | Zakres analityczny, osobno pokrycie certyfikatów | oczekuje |

Dopiero po tych niezależnych wyprowadzeniach należy porównać z argumentami autorów.

## Druga część recenzji pierwszej fali

- F01: niezależny rachunek potwierdził znak permutacji i parzystość, z rozdzieleniem założeń ogona i brzegów; trwa porównanie.
- C01: niezależna kontrola potwierdziła mechanizm jednego prostego zera oraz potrzebę osobnego argumentu dla CLXXXIII; trwa porównanie granic zakresów.
- N01: niezależna kontrola potwierdziła rachunek analityczny r≥10¹¹. Przekazano świeże odtworzenie certyfikatów do kontroli zastosowań poniżej tego progu.
- H01: niezależna kontrola wykryła H01-a; lokalny poprawiony rachunek zapisany w GAPS.md. Sprawdzany wpływ na resztę dowodu.
- T01: oczekuje na zakończenie pierwszego wyprowadzenia recenzenta.

Równolegle zlecono F02, T02, Z01 i N02. Żadna z tych pozycji ani założeń zależnych nie jest jeszcze zaakceptowana.

## Zakończone porównania i kolejne kontrole

- **F01 — VERIFIED.** Zgodność w obu kierunkach, włącznie z najniższym rzędem, znakiem permutacji, zlewaniem węzłów i argumentem bez dzielenia przez najwyższy wrońskian. Założenia ogona, CXLI i CXCVI są odrębne.
- **C01 — REVIEW.** Porównanie mechanizmu prostego zera i asymptotyki progów dla ustalonego r zgodne. Nie zastępuje osobnej kontroli klasy CLXXXIII przy granicznym parametrze i dokładnego zakresu w CCXXXII.
- **H01 — GAP (poprawka lokalna).** Recenzent potwierdza, że poprawne rozdzielenie całki Cauchy’ego nie zmienia definicji prefaktora, okresu ani formuł XIX. Sprawdzana poprawiona wersja całości dla ustalonego θ_c<1; żadnego wspólnego progu dla θ→1.
- **T01 — REVIEW.** Ślepa kontrola wyprowadziła oba kierunki. Zlecono wskazanie dokładnej osłony odwracalności odniesienia, pokrycia przy θ→1 i ustalenie zależności od H01.
- **F02, Z01, N02 — REVIEW.** Pierwsze samodzielne wyprowadzenia są dostępne. Dwie pierwsze ślepe recenzje przekazano; N02 oczekuje na niezależną kontrolę, szczególnie wszystkich kofaktorów i brzegowego współczynnika w przesłankach porównania.

## Trzecia fala recenzji

- **F02, Z01:** ślepe nowo otrzymane odtworzenia zgadzają się co do wykładnika i odpowiednio ostrego progu; przekazano porównania końcowe z rachunkiem autora. Nie przyjęto jeszcze wniosków dla rosnącego r ani aplikacji ze znanym tylko symbolem asymptotycznym.
- **F03:** niezależna recenzja w toku. Sprawdzić, czy dywergencja granicznego momentu wymaga f(t)>0. Nie utożsamiać braku reprezentacji z brakiem wpisu macierzy.
- **N01:** zbieżna recenzja dla r≥10¹¹; odrębna kontrola odtwarzalności w REPRODUCIBILITY.md. Samo zapisane pokrycie nie rozstrzyga poprawności każdej osłony normy.
- **N02, N05:** przekazano ślepą recenzję dwóch oszacowań transferu (w tym brzegowego) i obu zastosowań kryterium minorów.
- **C02:** pierwszy argument rozdziela dolne świadectwo i górne pokrycie; bez efektywnego ogona i istnienia z H05 wniosek o zakończeniu pozostaje warunkowy.

## Zweryfikowane porównania

- **F02 — VERIFIED:** niezależne rachunki zgadzają się co do kongruencji, eksponentu, maksymalnego stopnia jetu i przeskalowania przez pierwiastki silni przed użyciem progu 1. Wniosek ogonowy dla ustalonego r.
- **Z01 — VERIFIED:** oba dowody podają ten sam dokładny przedział, gwarancję co najwyżej jednego i ostry przypadek graniczny. Wniosek dla rzeczywistego minimum pozostaje zależny od rzeczywistej osłony.
- **H01 — VERIFIED po wskazanej naprawie:** obie strony porównania zgodne; odbicia, oba łączniki, zero parametru a oraz ograniczenie do ustalonego θ_c odnotowane w dzienniku B. Nie zamyka H02 ani T01.
- **F03:** ślepa recenzja zgodna z istnieniem pojedynczego brakującego momentu przy m=2r−2 oraz z Todą bez dzielenia. Porównanie końcowe zlecono.
- **D01:** przypięto sześć odsyłaczy podczas niezależnej kontroli źródeł; odesłanie wewnętrzne §10.1 do §6.2 skorygowano na §10.2, bez zmiany numeru twierdzenia 6.2 o ograniczeniach liniowych.

## Zakończone i bieżące recenzje

- **F03 — VERIFIED:** potwierdzono rząd pochodnych, obie formuły wariancyjne, hipotezę dodatniości punktowej przy dywergencji i znak Tody w trzech rzędach.
- **D01 — VERIFIED:** sześć wcześniej ruchomych odsyłaczy jest przypiętych i niezależnie zidentyfikowanych. Nie jest to zatwierdzenie cytowanych dowodów.
- **N01 — VERIFIED:** zgodność niezależnego dowodu analitycznego, świeże wyniki siedmiu bloków i wszystkich trzech tabel, sprawdzone zszycia oraz ścisłość w zerze.
- **N02, N05:** ślepe odtworzenia zgodne co do kofaktorów, przesunięcia q na wszystkie duże r oraz dwóch przejść do minorów parzystych. Końcowe porównanie w toku.
- **H02, T02:** dokładne brakujące kontrole w dziennikach B/C; bez zmiany statusu na VERIFIED.

## Dalsze porównania

- C01: odtworzono oba rachunki skończone; recenzent dostał końcowe porównanie dokładnego zakresu, poziomu 1 i globalnej przesłanki CXCVII. Prace nad R01 i G05 prowadzone niezależnie.
- N03: niezależne rachunki zgodne co do naprawy argumentu na łuku oraz jednostajnej skali a i iloczynu norm. Otwarte jest przypięcie wszystkich przesłanek geometrycznych i przeniesienia znaku, nie rachunek wykładników.
- D02: zlokalizowano kopie źródłowe zeszytu G00–G08, Alfy III, IV, VI–X oraz noty o przekątnej. Numery wersji tych kopii nie są ani publiczną rewizją Git, ani sumą kontrolną. D02 pozostaje otwarte do wskazania publicznego źródła lub pełnego samodzielnego dowodu; nie opublikowano prywatnych odsyłaczy.

## Porównanie końcowe drugiej fali

- **C01 — VERIFIED:** domknięte minimalność, wszystkie niższe rzędy, warunek lewego ogona, certyfikaty wymiernych klas i osobno całka CLXXXIII.
- **H02 — VERIFIED:** niezależna geometria obu rodzin i wspólny bilans O(ρ⁻²); znak nadal osobny.
- **N02 — VERIFIED:** zgodne dwa transfery i każdy dostatecznie duży r.
- **N05 — VERIFIED:** oba niezależne kryteria dają n≥r; niższa osłona z pełnego testu i wyższa osłona z testu parzystego nie są sprzeczne, bo testują inne bloki. Dodatkowe porównanie w toku w zakresie n=r−1.
- R01 przechodzi do ślepej recenzji; G05 ma kontrolę warunkową; N06 nadal ma jawne wejście N03.

- **N03 — VERIFIED:** ślepa kontrola objęła również rzeczywisty punkt odniesienia, oba zewnętrzne zakresy p, ścisłość przy t=0 i końcowe zaokrąglenie; poprawka argumentu czwartego pierwiastka uzgodniona.
- **N06 — VERIFIED:** dowód dyskretny od zweryfikowanej ścisłej wersji N03, bez N04. Zakres tylko od pewnego n.
- N05: niezależna kontrola węższej ścieżki potwierdziła dodatkowy pojedynczy znak przy n=r−1; pełny test kolejnych bloków ma inne przesłanki.
- R01: skontrolowano niezależnym rachunkiem także wartość dolnego świadka; ślepa recenzja pełnego dowodu jeszcze w toku.
- H03 i N04: rozdzielone odpowiedzialności za znak punktu odniesienia, dokładną odwracalność po lewej stronie osi oraz pełny szereg perturbacji.
- **R01 — VERIFIED:** niezależne odtworzenie zgodne co do dolnego świadka, dokładnej kongruencji, 51 komórek/255 znaków i całego ogona. Rachunek z danych powtórzony przez koordynatora, bez Lean.
- **G01 — VERIFIED:** dwa niezależne rachunki potwierdzają E1 i E4. Dolna osłona czynnika Vandermonde’a dotyczy tylko jednego przesunięcia; właściwy jet w zerze uzyskano na górnym poziomie. Samodzielny dowód w A_FOUNDATIONS.md. G02 skierowano do ślepej recenzji.

- H03: niezależne rachunki zgodne dla ścisłego rzeczywistego ogona i wspólnego C₀. Przy równości A=C₀r trzeba użyć pełnej transformaty (θ→1, ε nie dąży do zera). Przenosi się znak oryginalnego testu, a pomocnicze odniesienie tylko przy stałym indeksie. Rachunek lokalnych progów nadal do kontroli.
- N04: dwa niezależne argumenty zgodne dla niezerowości dosłownego pierwszego składnika w pasie |a|≤Cε³. Osobna ślepa recenzja pełnej reszty i obu trafień dla jednego p nadal trwa; nie zaliczono N04.

- **G02 — VERIFIED:** niezależna zgodność dla obu parzystości, pary wewnątrz pozycji i ścisłego świadka przy skoku. Samodzielny dowód w A_FOUNDATIONS.md, włącznie z poprawionym zakresem obcięcia.
- N04: niezależnie sprawdzona pełna reszta, wyraz mieszany, możliwość uzyskania przeciwnych znaków ilorazu przy jednym p. Pozostało połączenie z ilościowym wejściem rzeczywistego modelu na całej rurce, nie tylko niezerowość.

- **N04 — VERIFIED:** krzyżowa zgodność na wspólnym konturze ze smukłą soczewką, cykl (A1) i (A2) domknięty. Sprawdzono niezależnie wszystkie stopnie wyznacznika, rzeczywiste znaki dla tego samego p, (22) oraz arytmetykę §10. Bez kompilacji.
- S01: pierwszy pakiet dla r≤51 odtworzono; szerszy zakres i trzeci składnik nadal do powtórzenia.

- H04/H05: alternatywne argumenty przekazane do niezależnej recenzji. Sprawdzona kolejność osłon w przypadku wypukłym: rzeczywisty ogon, lokalna deformacja, niezerowość dysku, dopiero potem logarytm i Toda. Status (34.2) bez zmiany.
- G04/C03: porównano skalarne gałęzie i trzy okna; potrzebny niezależny test globalnego wejścia. D02: znalezienie odtwarzalnego źródła nie jest wykonaniem certyfikacji. G06: samodzielny lemat przedziałowy sprawdzony; krańce dla rzadkich wag nadal warunkowe.

- G04: dwa odczyty zgadzają się, że trzech okien używa się po osłonach amplitud; CCXXXIV odrębnie daje zewnętrzny zakres. Daleki poziom pod X_J pokazuje, dlaczego sama geometria nie wystarcza. Zlecono szczegółowy test świadka przy kompensacji. C02 ma kompletną propozycję dla przedziału r−1; skierowano ją do ślepego odtworzenia. D02 wciąż częściowy, bez pełnego uruchomienia Arb.

- H05: niezależna kontrola koordynatora na przypiętych CLXXX, CC, CCI odtwarza wariant B, w tym skrajne ogony całki koncentracyjnej, stałą w nieskończoności i normalizację wyznacznika przy t=0. H05 VERIFIED w skończonej klasie.
- C02: ślepa recenzja A zgadza się z dowodem D, również w ułamkowym przypadku osobliwego brzegu. Po domknięciu wejścia H05 przyjęto Twierdzenie 4 dokładnie dla przedziału. Dokładne zero nie jest wymagane na pierwszym skutecznym poziomie.

- D03: niezależna lektura deklaracji przez koordynatora potwierdza pięć zestawień, w tym konieczność użycia późniejszej rewizji Deficytu I i dosłowne hWitness w Deficycie II. Zamknięte bez ponownej kompilacji. T02 i górny G04 przyjęte do dalszej recenzji, nie jako wynik końcowy.

- T02: niezależnie zgodne 91 współczynników i wspólna osłona II §4(2); pełny sygnał theta nie zastępuje transferu operatorowego F13. Ponowna ocena dotyczy dokładnie wskazanych przesłanek, nie ponawiania wykonanych testów. T03 i G06 mają zawężone otwarte kwestie; D02 pozostaje niepełne.

- S01: pełny odtworzony Arb IV–VI, ślepa recenzja Schura, ogona i plateau niezależna od odtwórcy; kontrolne znaki dla 70/71 zgodne. Rozbieżność 20/19 pochodzi z duplikatu, nie z niezgodności znaków. Przyjęto zakres do 81 i osiem przypadków trzeciego składnika, nie przejście asymptotyczne.

- T02: niezależna replika obu dziedzin I §7(8) zakończona; w recenzji implementacja zaokrągleń i końców oraz osobna kontrola globalnego konturu dla (U). T03, G06 i S02 pozostają warunkowe z jawnymi wejściami opisanymi w dziennikach torów.

- G06: ślepa recenzja potwierdza znaki całkowania przez części, lecz obala małość na nieruchomej drodze; do sprawdzenia połączony ruch U_± i X_c. T03: XXIII.1–2 odtworzono warunkowo przy dosłownej geometrii z XX. S02: IV §§2,8–9 odtworzono przy wejściach III; VI §§7–8 nie zastępować tym wynikiem.

- 21:34 CET: G06 — obie grupy łączników i zamknięcie X_c wymagają różnych osłon; koszt c₂ na regularnej karcie potwierdzony, osłony zewnętrzne i pełne (33) pozostają. T03 — macierz Airy’ego zorientowana na fizycznych wyjściach przy jawnej geometrii. S02 — VI §§7–8 odtworzone warunkowo, wejścia V-F1–F2 i V-R1–R3 nie są zaliczone. Rozpoczęto odrębną ślepą kontrolę T04 i G03.

- T04: niezależnie odtworzono zgodność N03/N04 (jądro, minimum, brzeg i podpis), a także współczynnik 2 ze ścisłego obustronnego oszacowania; oba wejścia matematyczne już przyjęto oddzielnie. W G03 niezależna recenzja daje wprost ujemny podpisany minor na stałych węzłach 1,2 dla każdego m. Nie zmienia to statusu pozostałych części G03. W A01 rozpoczęto ślepą kontrolę trwałego styku.

- A01: niezależna kontrola odtwarza trwały styk skalarny przy dodatnim koszcie — nie zalicza transferu macierzowego. T05: sprawdzono w źródle kolejność z XXI §6; ponowne dostrojenie po zaokrągleniu jest konieczne. B01 i G03: nowe jawne zależności i ograniczenia zakresu zebrane w dziennikach.

- G03: przeliczono koszt wyrazów wielokolumnowych w XLIX, bez założenia globalnej monotoniczności skalarnego H. B01: wysokiej osłony absolutnej nie utożsamiać z osłoną pochodnej różnicy progów. A01: oceniono prawidłowy budżet dwóch przypadków w (188.2); osłony analityczne pozostają otwarte. T06: niezależny rachunek na paraboli zastępuje zbyt silne lokalne żądanie Re Y≥1 przez wystarczające Re Y≥1/2. S03: sprawdzono dokładnie wyznacznik dolnego świadka (3,0), nie zatwierdzono górnego certyfikatu.

- Lokalna kontrola G03 zwęża pas wymagający dowodu konturowego; żadnego automatycznego transferu do m−j=O(1). Niezależnie przeliczono w B01 test przewagi dwóch kandydatów i regułę różniczkowania przy stałym θ. W A01 wybór dużych q dopiero po ustaleniu promienia pozwala kontrolować skalę Ra_j; nie obejmuje modelu dysków końca. T06: oddzielono sprawdzoną geometrię środkową od znaku na całej półosi.

- G03: odtworzono część skalarną i zredukowano brak do jądra na ruchomych konturach. B01: zweryfikowano czynnik 1/(1−θ) w literalnym (77.1), stary model unieważniono jako przybliżenie pochodnych do wymaganej dokładności. A01: przeliczono budżet reszty względem β² warunkowo na wariacji miar. T06: niezależnie sprawdzono sztuczkę e^σ albo v/(1+σ_+)^(1/5). S03: poprawiono iterację ze ścisłego kryterium, przez indukcję po rzędzie a nie stosowanie go do izolowanego minoru.

### 21 XII: kontrola kotwicy T06/R dla pełnej theta, α=5/4

Przy stałych `p,m=2q` i `δ=1−p/q` zwiększamy ε po fizycznej drodze `L=log(qε/π)`, `θ=1−1/(kLε)`, `t=θ(L/4)^(1/k)`. Dla stałego końca ε=C₀, stosunek `π exp(4t^k)/q` dąży do `C₀ exp(−1/C₀)`, zatem można zastosować niezależną kotwicę dalekiego ogona z XVIII §2, bez zakładania (34.2). Całą drogę bada się przez podciąg potencjalnych zer: gdy ε→0, utrzymuje się `1/log q ≪ δ ≪ ε`; gdy ε→e₀>0, część rzeczywista końca modelu XXI ma dodatnią granicę, a lokalna krzywizna i odległości na skończonej drodze mają stały zapas na zwartej karcie. Dosłowne odcięcie `x₀=−M₀` dotyczy transformaty bez wielomianu brzegowego; trzeba stosować osłonę XXXIV §2, nie utożsamiać jej z pomocniczą konstrukcją XXI. Niezależna recenzja pokrycia potwierdza, że po odwracalności na tych kartach znak przechodzi przez ciągłość dla tego samego `p,m`. Ustalenie dotyczy tej gałęzi i dziedziczy wejścia skończonego RHP; nie zalicza całego T06. Zwrócono również uwagę, że (34.2) ma egzystencjalną stałą C′ i samo jego dowodzenie przez sprzeczność wymaga wykluczania ciągów `δ log q→∞`, nie wszystkich stałych wartości `δ log q`.

### 21 XII: kwantyfikatory (34.2) i geometria poza p/q→1

Jeżeli (34.2) zawodzi dla każdej stałej C′ i dowolnie dużych q, wybór C′=j i q_j→∞ daje ciąg złych punktów z `δ log q≥j`. Zatem do twierdzenia z egzystencjalną stałą wystarcza wykluczenie takich ciągów; nie trzeba domykać całego pasa `δ log q=O(1)`. (36.1) nie zastępuje tego kroku: ogranicza parametr rozmiaru i ma dodatkowe przesłanki czasowe. Po małych rozmiarach i gałęzi p/q→1 trzeba audytować także `p/q→λ_*∈(0,1)` dla tych samych danych fizycznych. Przy ε→0 stosujemy x₀=0; graniczny koniec modelu ma `R=2, a=2(1−λ_*), b=2√(λ_*(2−λ_*))`. Równanie skalarne XXI dla R ma tam niezerową pochodną −1/2, a h=λ_*R/2. To rozlicza lokalną niedegenerację równań końców modelu, nie dwustronną geometrię całego łuku lub identyfikację dokładnej macierzy na pełnym przedziale θ. Weryfikacja tego transferu w toku.

### 21 XII: T06, granica λ_*∈(0,1) i ε→0

Na prawym brzegu pomocniczego pionowego cięcia przy `w=a_*+iy`, `0≤y<b_*`, mamy `Re φ(w)=-∫_y^{b_*} v√(b_*²-v²)/(a_*²+v²) dv<0`. Na prawo `Re(T_*(w)/w)>0`, więc poziomica ma dokładnie jeden punkt na każdej wysokości i przecina dodatnią oś. Sprzężenie oraz przeciwne wartości brzegowe dają dwie strony poziomicy; regularna karta przy końcach ma stały dodatni zapas kąta. Przy θ oddalonym od 1 wybieramy początek deformacji `s_-=−ξL` dający `0<x_-<1` z dodatnim jednostajnym odstępem od końców; przy θ→1 bierzemy `s_-=−h_*/ε` i otrzymujemy `x_-=1−h_*+o(1)`. Cała część od x₀=0 do x_- pozostaje rzeczywista (włącznie z nieanalitycznym początkiem θ=0). Na deformowanej części pełna theta jest normalnie zbieżna i kolejne wagi są wykładniczo małe. Nie wolno tu użyć pomocniczego wielomianu Taylora z XXI w zerze. Otrzymana osłona amplitudy ma błąd `O((qε)^(-1/5))`; ponieważ `ε≥1/(kL)`, wystarcza do wejścia XXIII.

Zewnętrzny transfer przy δ≥δ₀>0: bez deformowania transformaty na wysokich pionach `|𝓛(a+iv)|≤∫ e^{qax}|h_q(x)|dx≤q^A e^{Cq}`. Dla x≤1 pełna theta jest ograniczona po normalizacji przez potęgę q, a dla x≥1 (z≥0) jej połowa zaniku `exp(−qεe^z/2)` pochłania wzrost `aεH_L(z)` i druga połowa daje całkowalność z amplitudą oraz jakobianem. Z rozwinięcia G poza stałym obwodem `D_q≤−2δ log|v|+C′`. Rozdzielając tę potęgę na dwie równe części, wybieramy stałe V tak, by jedna z nich pochłonęła `q^{A'}exp((C+C′)q)`, zostawiając całkowalną osłonę `e^{-cq}|v|^{-qδ}`. (23.3) na obu parach pionów pomnaża wariację najwyżej przez potęgę log q przy zatwierdzonych danych skończonego RHP. To daje względną aktualizację `1+o(1)` i niezerowość w tej gałęzi, nie osobno znak. Weryfikacja przejścia przez dodatnią granicę ε dla λ_*∈(0,1) została zlecona oddzielnie. T06 jako zadanie nadal otwarte.

### 21 XII: T06, dodatnia granica ε i λ_* wewnątrz (0,1)

Podczas audytu A14 potwierdzono stabilną geometrię modelu XXI dla dodatniej granicy ε przy λ_* oddzielonym od 0 oraz 1: końce rozdzielone, `Re Q(a+iv)>0` na skończonym pionie i stały zapas kątowy kart. Dosłowny punkt x₀=−M₀ jest po dodatniej stronie argumentu funkcji fizycznej, bo `θ→1`. Ujemny odcinek nie zmienia momentów: dla `l=m−i−j≥2` odwrócenie `w^(-l)` jest zerem dla x≤0, a Fubini wymaga tylko całkowalności tej potęgi na pionie i ważonej całkowalności h na [−M₀,∞), nie ciągłości zera przedłużenia w x₀. Dla odcinka skończonego pełna suma theta jest normalnie zbieżna na zdeformowanej części. Na wysokich pionach pojawia się `q^C exp(−cq ε)|v|^(-2qδ)`, z V wybranym przed M₀. Ponieważ ε ma dodatnią granicę, wariacja jest tu wykładnicza w q. Konkluzja transferu używa skończonego RHP XX–XXIII i osłony jądra także na sztucznych końcach; ostatnie wejście podlega niezależnej kontroli. Ciągłość do kotwicy przy tych samych p,m nie wymaga wspólnego konturu pomocniczego, tylko wykluczenia dowolnego ciągu zer na spójnej drodze. Dla wewnętrznego λ_* gałąź ε→0 audytowano osobno. Nie utożsamiać kontroli α=5/4 z całym zadaniem T06.

#### Niezależna kontrola końców pionów

Dla pełnej theta z α=5/4, λ_*∈(0,1), ε→e_*>0 recenzja potwierdza, że ujemny odcinek znika z każdego momentu, nie z samej transformaty. Po wyborze V>b_*+2 oba promienie pozostają w stałej odległości od właściwego cięcia; wybór M₀ zmienia amplitudę, nie geometrię modelu. Druga kolumna może mieć osobliwość logarytmiczną w sztucznym końcu (lokalnie L²), lecz jądro zależy od pierwszej kolumny. Na fizycznym wyjściu skok błędu anihiluje pierwszą kolumnę modelu n(s); w reprezentacji Cauchy'ego pozostaje iloraz różnicowy [n(w)−n(s)]/(s−w), ograniczony także na końcu. Tym samym osłona XXIII.2 obejmuje wszystkie pary punktów z dwóch pionów, również sztuczne końce, przy zweryfikowanych przesłankach skończonego RHP i skalarnej osłonie (31.2). Dla parametrów o dodatnich granicach zostaje stała zamiast straty logarytmicznej, a iloczyn tej osłony i wariacji ogona jest wykładniczo mały. To recenzja dopasowania do XX–XXIII, nie nowy bezwarunkowy dowód wszystkich przesłanek T06 ani zamknięcie (34.2).

#### Niezależna kontrola amplitudy i prostszy ogon dla dodatniej granicy ε

Dla pełnej theta, k=5/4, λ_*∈(0,1), ε→e_*>0, skończona rura leży w Re w≥u₀>0. Po wyborze V, na obrazie lewego pionu s_-=−M₀/(2ε) obowiązuje Re x=1−M₀/2+O(1/L) i Im x ma znak Im w. W porównaniu z dokładnym działaniem siodła Re(w+εF₀) dostajemy zapas ≥u₀M₀/2−ε₊ sup|Re F₀|−o(1); dla dostatecznie dużego ustalonego M₀ kontroluje obydwa fragmenty dojścia. Mapa x(z) zachowuje główną gałąź 4/5, a Re(qεe^z)≥c(M₀,V)q w całym obszarze deformacji, więc pełen szereg jest tam normalnie zbieżny. Na poziomej drodze przez z₀ krzywizna spełnia Re(wH″_L)≤0, gdyż H″_L=−(1+z/L)^(-6/5)/(5L), jego zmiana argumentu względem ujemnej półosi jest O(1/L), a Re w≥u₀. Stąd Re S″<0 i strata ≥c min(|s−Re z₀|²,|s−Re z₀|). Lokalna całka Gaussa w oknie (qε)^(-2/5), z dx=εH′_L dz, daje dokładny prefaktor (31.2) z resztą O(q^(-1/5)); n≥2 ma dodatkowy zanik exp(−cq), gdyż (n²−1)Re(qεe^z)≥c(n²−1)q. Pierwiastek wybierany w Re κ>0. To sprawdza skalarne wejście w tej gałęzi, a nie w reżimie dochodzenia do osi urojonej.

Dla wysokich pionów w tej gałęzi można też uniknąć deformacji całej transformaty. Na [−M₀,1] zmienna z jest rzeczywista i niedodatnia oraz qεe^z≥c(M₀)q, więc |h|≤C(M₀) i |exp(qwx)|≤exp(qa). Na x≥1 mamy z≥0, H_L(z)≤z, 0<H′_L(z)≤1 oraz |h|≤C exp(9z/4−qεe^z). Dla ograniczonego a zachodzi a z−e^z/2≤C niezależnie od M₀; zachowana druga połowa zaniku całkuje exp(9z/4). Stąd |𝓛(a+iv)|≤C(M₀) exp(C′q) z wykładnikiem C′ niezależnym od M₀. Rozwinięcie (34.4) daje D_q≤−2δ log|v|+C″, gdzie δ≥δ₀>0. Przed wyborem M₀ dobieramy V tak, aby jedna połowa tej potęgi pochłonęła exp((C′+C″)q) i polinom w q. Pozostaje exp(−cq)|v|^(−qδ), całkowalne na obu pionach. Wraz z kontrolą ich jądra daje małą aktualizację w rozpatrywanej gałęzi, przy wejściu geometrycznym i skończonym RHP z XXI–XXIII. T06 jako całość pozostaje otwarte.

#### Dodatnia granica ε przy λ→1: wysokie piony bez dzielenia budżetu przez δ

Dla pełnej theta k=5/4 rozważamy λ=p/q→1 od dołu, ε→e_*>0 i δ=1−λ z δ log q→∞ jak w argumencie sprzeczności. W XXI znak δ jest przeciwny do znaku w XXXIV. Graniczny a₀=εR²/(2+εR)>0, a b₀>0. Zatem osłona na skończonej rurze oraz odwrócenie momentów z poprzednich recenzji działają bez nowej osobliwości: stałe zależą od e_* i V, a l=2q−i−j≥2, nawet gdy δ→0. Nie działa natomiast pochłanianie straty exp(Cq) przez v^(−qδ) przy V ustalonym.

Na wysokim pionie dla v>0 wybieramy ustalone ω∈(0,π/2) i deformujemy dokładną transformatę przez z_b+iy, 0≤y≤ω, a następnie z=s+iω, s≥z_b. Dla ustalonego M₀ argument fizyczny jest dodatni na początku; w pasie Re(1+z/L)>0 i Re(qεe^z)≥c(M₀,ω)q, więc theta jest normalnie zbieżna, a domknięcie po prawej zanika dla każdego v. Łącznik ma Re x≤−M₀+o(1), Im x≥0 i ograniczoną amplitudę. Zatem kosztuje najwyżej C(M₀)exp(−qaM₀/2) dla wszystkich v≥V.

Na poziomej części Im x≥cε/(1+s₊)^(1/5) z pochodnej H′_L=(1+z/L)^(-1/5). Jednocześnie Re x≤1+Cε(1+s₊) z całkowania po rzeczywistym s i przejścia na wysokość ω. Stałe wykładnicze nie zależą od M₀: wystarczy z_b/L≥−1/2 od pewnego q. Część ujemna wykładnika od pierwszej wagi, −qεe^s cos ω, pochłania wzrost a Re x dla s≥0; zachowujemy dwa dodatnie ułamki tej części, jeden do osłony w v, drugi do całkowalności amplitudy exp(9s/4). Dla s≤0 sam człon v/(1+s₊)^(1/5) jest równy v. Dla s≥0 albo (1+s)^(1/5)≤√v, albo s>v^(5/2)−1 i wtedy e^s≥√v dla v≥2. Wkład poziomy jest więc ≤C(M₀)exp(q(C₁ε−c₁ε√v)). Reszta theta jest objęta tym samym majorantem po zsumowaniu n, ponieważ Re(qεe^z)≥cq. Dolny pion otrzymujemy przez sprzężenie.

Po (34.4) wybieramy V tak, by c₁√V pochłonęło stałe w części poziomej (δ/ε→0), a następnie M₀ tak, by aM₀/2 pochłonęło stały koszt regularny na łączniku. Otrzymujemy wariację ≤C(M₀)q^A exp(−cqε) V^(1−2qδ)/(2qδ−1), więc znika wykładniczo przy ε→e_*>0. Ponieważ sztuczne końce pozostają oddalone od właściwego łuku, poprzednia kontrola (23.3) stosuje się przy danych skończonego RHP. To rozlicza zmianę w wysokim ogonie przy λ→1 i dodatniej granicy ε, nie reżim jednoczesnego zaniku ε i δ ani całe T06.

#### Porównywalne zanikające skale δ i ε: część skalarna (31.2)

Dla pełnej theta k=5/4, δ=1−p/q i δ/ε→d∈(0,∞), z δ log q→∞ dostajemy εL→∞. Przy wejściu geometrycznym XXI, a≍δ+ε≍ε, w skończonej rurze mamy Re w≥a/2≫1/L, |w| ograniczone z góry i od zera. Bierzemy x₀=−M₀ i s_-=−M₀/(2ε); z_b=−(1+M₀)(1+o(1))/ε i oba początki mają moduł o(L). Z dokładnego równania siodła z₀=log w+log H′_L(z₀) wynika σ=log|w|+O(1/L), ψ=arg w+O(1/L) z tym samym znakiem i cos ψ≥c a. Mapa x(z) zachowuje dodatnią fizyczną gałąź. Na całym odkształcanym pasie Re(qεe^z)≥c q ε a exp(−C(M₀)/ε)=q^(1−o(1)); ostatnia równość w skali logarytmicznej wynika z 1/ε=o(log q) i a,ε≫1/log q. To wystarcza dla pełnego szeregu, nie tylko skończonej sumy.

Na lewym dojściu Re wx≤u(1−M₀/2+o(1)) przy u=Re w, bo Im x ma znak Im w. Względem u+ε Re F₀ różnica jest ≤−u M₀/3+O_V(ε), więc ustalone M₀ zapewnia stratę c a. Po drodze poziomej W(s)=Re[w H_L(s+iψ)−e^(s+iψ)] ma ścisłą wklęsłość: argument (1+(s+iψ)/L)^(-6/5) jest jednostajnie O(1/L) dla s≥s_-, zatem Re(wH″_L)≤0 przez u≫1/L. Ponadto −W″≥e^s cos ψ, skąd strata ≥c a min(|s−σ|²,|s−σ|), najpierw przez całkowanie na jednostkowym otoczeniu σ, a dalej przez monotoniczność W′. W oknie |s−σ|≤(qε)^(-2/5) pochodne trzeciego rzędu są jednostajnie ograniczone; koszt kubiczny jest O((qε)^(-1/5)). Re κ≥c a, |κ|≍1, więc osłona całki modułu po normalizacji rośnie co najwyżej jak a^(-1/2). Stąd względny błąd O(a^(-1/2)(qε)^(-1/5))=O_log(q^(-1/5)). Poza oknem strata co najmniej c a(qε)^(1/5), z zachowaniem zaniku e^(−cqε e^s cos ψ) na dalekim prawym końcu. Dla n≥2 dodatkowy czynnik exp(−(n²−1)Re(qεe^z)) jest superwielomianowo mały równomiernie na poziomej drodze. To daje (31.2) z pierwszą amplitudą i właściwym pierwiastkiem także w porównywalnych skalach. Dowód nie zastępuje osobnej kontroli fizycznych kart Airy’ego, dopasowania RHP ani przejścia znaku do kotwicy.

#### Zapas kątowy przy porównywalnych zanikających skalach

W zakresie δ/ε→d∈(0,∞) dla k=5/4 stosujemy ten sam dokładny potencjał co dla (31.2). Z XXI §2 (a_0=R(εR+2δ)/(2+ε R)\), (R→2\), a poprawka do końca kosztuje O(ε/L), więc a/ε→2(1+d) i b→2. Na w=a+iv, b≤v≤V, dokładny (19.2) na tych samych końcach ma błąd O_V(ε/L) przez analityczne przybliżenie potencjału. Część rzeczywista pierwszego członu to 2a/[R_a(a²+v²)]≥c_V a; całkowy składnik ma nieujemną część rzeczywistą, gdyż Re(t+w)>0. Stąd Re M≥c_V a, a Im M(A)→−1/2. Na pionie T=i√(v²−b²) i d Re φ/dv=−√(v²−b²) Re M, więc Re φ≤−c_V a(v−b)^(3/2) bez sztucznego przesuwania pionu.

Dla górnego końca piszemy η=arg M(A)+π/2. Poprzednia osłona i rząd ε poprawki całkowej dają c a≤η≤C a. Z rozwinięcia fazy na pionie φ(A+iy)=(2/3)√(2b) (−M(A))y^(3/2)(1+O(y)), z tą samą kartą, w której główny łuk przechodzi w ujemną półoś. Argument wyjścia w karcie Airy'ego wynosi −π/3+2η/3+O(y); znak i czynnik 2/3 wynikają z gałęzi (−3φ/4)^(2/3) kontynuowanej od głównego łuku. Dla promienia ρ=(log q)^(-10)=o(a) zachowuje się zapas χ≍a. Dolny koniec jest sprzężeniem z odwróceniem orientacji całej drogi. Ta kontrola daje fizyczny kąt i zanik wyjścia dla porównywalnych skal; nie zakłada, że karty soczewki, pełna klasa L² i dopasowanie macierzy są udowodnione przez sam kąt.

#### Dane XX–XXIII dla porównywalnych skal

Dla pełnej theta k=5/4, δ/ε→d∈(0,∞), δ log q→∞, w centralnych kartach graniczna pochodna T/w z XIX ma ścisłą część normalną; po oddzieleniu stałych dysków końcowych dodatnie minimum zachowuje się przez zbieżność analityczną na obu arkuszach. Druga pochodna daje osłony krzywizny przez równanie uwikłane. Na końcach po wyłączeniu pierwiastka czynnik M ma granicę różną od zera, a stały kontur omija w=0 i ujemną półoś; karta i jej odwrotność mają jednostajne osłony na zmniejszonych stałych dyskach. Są to warunki skalarnych kart XXIII.1. Fizyczna waga jest holomorficzna przy rzeczywistej drodze w Re w>0 i spełnia sprzężenie. Na rzeczywistym przecięciu dosłowna całka jest dodatnia (argument fizyczny >0, wszystkie składniki theta dodatnie), a czynnik normalizujący jest tam dodatni. Model f₀ i jego odwrotność są holomorficzne i jednostajnie ograniczone w stałym otoczeniu łuku, także poza węższą rurą transformaty: z₀→log w, κ→w, f₀→w^(7/4) na wspólnej gałęzi z dala od zera i ujemnej półosi. W szczególności wybór logarytmu modelu nie kosztuje rosnącej stałej. Dla h≍a, χ≍a i ρ=(log q)^(-10) mamy η_q/h→0 i E_q=O((log q)^20/q) z (20.4)/(23.3). Stosujemy konstrukcję brzegów i normę L² z XXIII, nie wyprowadzamy normy z samego kąta.

Dokładna macierz skończona jest momentową macierzą (31.1) po odjęciu dwóch wysokich pionów. Zmiana pionu przy ustalonym q jest legalna przez jednostajne ograniczenie 𝓛 w stałym pasie Re w>0 i wykładnik m−i−j≥2. Osobliwości przy łączeniach analitycznej gęstości znoszą się w całce Cauchy'ego jak w XXIII §4; przy dwóch sztucznych końcach pozostały logarytm nie wpływa na pierwszą kolumnę jądra. Stałe V dobieramy z dala od części właściwej, więc w (23.3) działa stałe d_0>0. Dla wysokich pionów używamy przesunięcia przez z_b+iω tak jak w gałęzi ε→e_*>0, lecz teraz z_b=−O(1/ε)=o(L); na pasie Re(qεe^z)≥q^(1−o(1)) i cała theta jest normalna. Część pozioma ma wykładnik qε(C₁−c₁√v), a pion przy z_b traci qaM₀/2. Po dodaniu (34.4) jej koszt regularny jest O_d(qε), bo δ/ε jest ograniczone. Wybór V, potem M₀, daje TV≤q^C exp(−cqε)∫_V^∞v^(−2qδ)dv, a qε≫q/log q. W połączeniu z osłoną jądra iloraz wyznaczników wynosi 1+o(1); to wyklucza zera w badanym reżimie bez założonego znaku mianownika.

Do znaku na drodze do odległej dodatniej kotwicy trzymamy p,m i δ bez zmian, zwiększając ε. Ewentualne zera po drodze w granicy tworzą podciąg z dodatnią granicą ε, z porównywalnymi skalami, albo z δ/ε→0. Pierwsze dwie gałęzie są rozliczone w tych notatkach przy zastosowaniu XX–XXIII; trzecia korzysta z oddzielnego audytu A8–A12. Nie jest to dowód dla ciągu początkowego z δ/ε→∞ przy λ→1 i ε→0 ani zamknięcie wszystkich wersji T06.

#### Skala δ dominująca nad ε przy λ→1

Pełna theta, k=5/4, δ=1−p/q→0, δ/ε→∞ i δ log q→∞. Mamy ε→0, a≍δ i aL→∞; początek literalnej transformaty to x₀=0. Jeżeli θ→θ_*<1, wybieramy stałe małe ξ>0 i s_-=−ξ L; x(s_-)=( (1−ξ)^(1/k)−θ)/(1−θ) ma granicę w (0,1) po wyborze ξ zależnym od θ_*. Na deformowanej części qεe^s≥q^(1−ξ+o(1)) i gałąź potęgi ma dodatnią część rzeczywistą przed podniesieniem do potęgi. Jeżeli θ→1, to εL→∞; wybieramy s_-=−h_*/ε dla stałego 0<h_*<1/2, x(s_-)→1−h_* i qεe^s≥q^(1−o(1)). W obu przypadkach nie ruszamy rzeczywistego odcinka 0≤x≤x(s_-), zatem przypadek θ=0 nie wymaga analityczności f w zerze. Na łączniku w z mamy Re x≤1−c_*, Im x o znaku Im w, cos(Im z)≥c_V a i sumowanie pełnej theta daje osłonę. Porównanie z działaniem u+ε Re F₀ daje stratę c_*u−O_V(ε)≥c a, bo a≫ε. Niezdeformowany rzeczywisty odcinek ma ten sam wykładniczy zapas; wystarczy wielomianowa osłona h z ograniczoności pełnej theta na półosi i normalizacji.

Na poziomej drodze przez siodło, argument H″_L względem ujemnej półosi jest O(1/L) także dla s_-=−ξL z ξ<1/2, więc Re(wH″_L)≤0 przez u≫1/L. Wklęsłość, okno Gaussa, pełna suma i błąd O_log(q^(-1/5)) wynikają jak w reżimie porównywalnym. Przejście do dokładnej macierzy jest via (31.1), bez przedłużenia poza 0. Na wysokich pionach wystarcza moduł dosłownej transformaty: dla x≤1 koszt najwyżej q^C exp(qa), dla x≥1, z≥0 mamy H_L(z)≤z i Re wykładnika ≤qa+qε(az−e^z). Ograniczamy az−e^z/2 stałą niezależną od małego a i pozostawiamy zanik e^(−qεe^z/2) dla całkowalności. W rezultacie |𝓛(a+iv)|≤q^C exp(C q a). Z D_q≤−2δ log v+C(δ+ε) i a=O(δ) wybieramy V stałe tak, aby pochłonąć cały exp(C′qδ) jedną połową potęgi. TV≤q^C V^(1−qδ)/(qδ−1) znika szybciej niż dowolna potęga q, bo δ log q→∞. Nie trzeba fałszywej osłony exp(−cq) w tej gałęzi.

Karty mają ten sam niedegenerujący limit (a,b)→(0,2). Fizyczny kąt wyjścia ma zapas ≍a: dodatnia część rzeczywista pierwszego członu (19.2) jest ≍a, dodatkowy składnik O(ε) i błąd O(ε/L) nie zjadają go, a Im M(A)→−1/2. Dane do XXIII są takie jak w porównywalnych skalach: h,χ≳a≫1/log q, η_q/h→0, spójna gałąź modelu i dwa sztuczne końce w stałej odległości od głównego łuku. Razem z lematem macierzowym daje to niezerowość w tej gałęzi, a nie osobno znak. Do przeniesienia znaku przy stałych p,m do dodatniej kotwicy trzeba w jednej argumentacji objąć wszystkie napotkane granice δ/ε (w tym A8–A12), nie przyjmować, że pozostaje nieskończony.

#### Domknięcie przejścia znaku dla pełnej theta przy k=5/4

W gałęzi δ/ε→0, ε→0 oraz δ log q→∞, dowód dla porównywalnych skal nie potrzebuje dolnej granicy δ/ε. Mamy εL→∞, a/ε→2 i b→2, więc wszystkie osłony używające h,χ≍a, cos ψ≥ca, aL→∞, z_b=o(L) oraz ε/a=O(1) pozostają prawdziwe. W (34.4) dodatkowo δ+ε=O(ε); poprzednia deformacja z ustalonym ω daje exp(−cqε) v^(−2qδ) po wyborze V, potem M₀. Chociaż δ/ε znika, 2qδ−1→∞ i całkowalność pozostaje. W kartach Airy'ego Re M≥c a, więc końcowy zapas χ≍a i ρ=o(a) są te same. Tym samym stosujemy to samo dopasowanie XX–XXIII, bez używania gałęzi δ≪ε jako odrębnego założenia.

Ustalmy ciąg potencjalnie złych punktów z δ log q→∞. Weryfikacja małych rozmiarów i dalekiego ogona dla pełnej theta k=5/4 daje p/q oddzielone od zera, ε ograniczone od góry i dodatnią kotwicę przy ε=E₀, dla odpowiednio dużego stałego E₀. Zależność t=(1−1/(kLε))(L/4)^(1/k), L=log(qε/π), rośnie z ε na fizycznym zakresie θ≥0. Przy kotwicy A(t)/q→E₀ exp(−1/E₀). Wzdłuż tej drogi nie zmieniamy p ani m=2q: przez ciągłość niedodatni punkt i ściśle dodatnia kotwica wymuszają rzeczywiste zero dla tej samej macierzy. Z każdego takiego ciągu zer wybieramy podciąg, na którym p/q i ε mają granice, a δ/ε ma granicę w [0,∞]. Dla p/q z granicą wewnętrzną rozpatrzone są dwa przypadki ε; przy p/q→1 i ε→0 rozpatrzone są δ/ε→∞, d∈(0,∞) i 0, a przy ε z dodatnią granicą działa osobna osłona pionów. Każda z tych gałęzi wyklucza zero. Stałe konturów mogą zależeć od podciągu: argument sprzeczności zezwala na wybór C′=j i q_j→∞ przy braku wspólnego progu, więc nie zakładamy jednej stałej V dla wszystkich parametrów.

To łączy gałęzie dodatniości typu (34.2) dla pełnej theta przy k=5/4, z wcześniejszą kontrolą małych rozmiarów, kotwicy i lematu macierzowego XX–XXIII. Nie obejmuje bez dodatkowej pracy wszystkich k, ogólnej klasy skończonych sum, dolnej strony minimum z XXXIII ani wersji T06 innych niż ta gałąź. Nie podnosi liczby pełnych zadań audytu.

#### Krzyżowa recenzja końcowego złożenia

Niezależna kontrola nie znalazła luki w przejściu do δ/ε→0 ani w wyborze zera. Pierwszy argument jest jednolity przy 0<δ≤Bε, δ log q→∞, nie jest granicą rodzin oszacowań wymagających dodatniego d. W szczególności η_q/h=O(q^(-1/5) ε^(-17/10))→0, a mianownik 2qδ−1 w osłonie wysokich pionów jest dodatni i rośnie bez względu na granicę δ/ε. Dla kotwicy przy α=5/4 z wypukłości mamy 1−θ^α≤α(1−θ), więc dokładnie A(t)/q≥ε exp(−1/ε). Wybór E₀ z E₀exp(−1/E₀)>C_T zapewnia ścisły znak kotwicy z kryterium dalekiego ogona i umieszcza ją za niedodatnim punktem, gdyż ε exp(−1/ε) oraz t(ε) są ściśle rosnące. Przy wyborze zera nie zmieniają się p,m; podział na sześć gałęzi jest wykonywany dopiero dla tak otrzymanych zer. Recenzja sprawdza złożenie dla pełnej theta przy α=5/4 i dziedziczy XVIII §2, XX.2 oraz XXIII.1–2; nie jest nowym audytem tych lematów ani pozostałych wersji T06.

#### Niezależna kontrola współczynnika (35.2)

Dla pełnej theta wystarczy wykazać, że współczynnik v² nie znika. W otoczeniu v=0 mamy Re exp(4v)>c>0, więc theta i jej pochodne są normalnie zbieżne przez osłonę wielomianu w j razy exp(−cπj²). Działanie 1+4x∂ₓ na P(x)e^(−x) odpowiada P+4x(P′−P). Dwukrotne zastosowanie do P=2x²−3x daje dokładnie 32x⁴−224x³+330x²−75x. Dla j=1 nawias po wyjęciu x jest <−120 już dla 31/10<π<16/5; korzystając z exp(16/5)<27 dostajemy wkład <−360/27. Ostatnią nierówność można sprawdzić przez sumę Taylora do 15 oraz osłonę ogona (16/5)^16/16! · 85/69. Dla j≥2 x>12 i −224x²+330x−75<0. Górna osłona ogona to 32(16/5)^4 Σ j⁸(27/10)^(−3j²): pierwszy wyraz <29/5, ilorazy ≤(3/2)^8(27/10)^(−15)<1/1000. Wszystkie podane nierówności przeliczono niezależnie na ułamkach całkowitych. Stąd Φ″(0)<−22/3<0 i (35.2) zachodzi z l=2 dla każdego ustalonego α z 2α niecałkowitym. Parzystość Φ w XVIII §6 identyfikuje tę potęgę jako pierwszą niecałkowitą; dla α=5/4 ma wykładnik 5/2. Nie jest to jeszcze osłona przy rosnącym rzędzie po całkowaniu ani dowód skali z XXXVIII.

#### T06 — przejście do (35.1) dla pełnej theta przy α=5/4

Z parzystości i holomorficzności Φ oraz sprawdzonego Φ″(0)<0 wynika f(t)=Φ(0)+(Φ″(0)/2)t^(5/2)+O(t^5). Dla każdego ustalonego całkowitego m całka ogonowa g_m spełnia g_m^(m)=(-1)^m f. Całkując lokalną serię, otrzymujemy wielomian stopnia co najwyżej m (łącznie ze stałym wyrazem f), następnie c_m t^(m+5/2) z c_m=(-1)^m Φ″(0)Γ(7/2)/(2Γ(m+7/2))≠0. Reszta po każdym ustalonym różniczkowaniu rzędu j jest O(t^(m+5−j)): po odjęciu dwóch pierwszych wyrazów pozostaje zbieżna seria w t^(5/2), a mnożniki kolejnych pochodnych rosną co najwyżej wielomianowo w indeksie szeregu. W (33.1) dopisujemy zera przy j=m+1 i m+2, czyli n=m+2. Otoczenie zera może zależeć od m i p; do obalenia SR_r wystarcza jeden dodatni punkt dla każdego r.

Kontrola samego XXXIII.1: w §2 korekta Schura po skalowaniu znika z rzędem δ+2>0, łącznie z krańcem n=2s−2. W §3 wyznacznik antyprzekątnego bloku wymusza s+h≥floor(n/2)+1; stąd h>ζ. W osłonie odwrotności suma indeksów w każdym iloczynie dopełnienia wynosi h−u−v. Dwa wpisy łączące dają po dodaniu wykładników co najmniej h+2>ζ, a gdy któryś wykładnik obcięto do ζ, drugi wpis łączący daje ściśle dodatni zapas. Końcowy wykładnik ζ−h−2<0 daje przeciwne znaki dwóch kolejnych ilorazów. Nie trzeba zakładać, że największy dostępny wyznacznik brzegowy jest niezerowy.

Przyjmujemy audytowany zakres (34.2) dla pełnej theta przy tym ustalonym α, ze stałą C′. Dla dolnej strony wybieramy jawnie parzyste m=2q=2 floor(r−K r/log r), K>C′; s₀=floor(q−C′q/log q) jest dodatni i nie przekracza floor(n/2)+1. Znak w t=0 z (34.2) zapewnia hipotezę lematu; otrzymany rozmiar p spełnia p≤m+6−s₀≤q+C′q/log q+7≤r od pewnego r. Zlanie węzłów przy dodatnim punkcie (F01) i zachowanie regularności przez całkowanie dają m_f(r)≥m+1. Dla górnej strony q=ceil(r+K r/log r) spełnia r≤q−C′q/log q; wszystkie potrzebne ścisłe znaki z (34.2) dają m_f(r)≤2q. Złożenie uzasadnia (35.1) dla α=5/4 względem skontrolowanego (34.2) i jego jawnych zależności. Nie mówi, po której stronie 2r leży minimum, ani nie rozstrzyga skali XXXVIII.1. T06 jako całość pozostaje otwarty.

#### T06 — skończony powrót poziomy w XXXVII §3 (pełna theta, α=5/4)

Kontrola dotyczy wyłącznie części zwartej X_m≤X≤X_c i korzysta z dokładnej karty końca oraz (36.2) w zakresie (36.1). Piszemy V_H=D(a+ε⁵+Hε+ibl)+(a+ε⁵+Hε)X−blY, 0≤H≤H₁. Na każdym ustalonym zwartym przedziale l∈[1,V] pochodna pozioma ∂ᵤD=−X_l+o(1) jest jednostajna także przy przesunięciu O(ε), łącznie z l=1 dzięki karcie pierwiastkowej. Całkowanie po odcinku daje V_H−V₀=Hε(X−X_l)+o(ε), jednostajnie dla ograniczonego H i wszystkich rozważanych X. W szczególności przy l=l_X cały powrót poziomy ma koszt o(ε), nie tylko jego koniec.

Na dalszej części pionu l≥l_X, 1+A₃(l)=arcosh(l)+X_l jest niemalejące (pochodna √(l²−1)/l²) i ≥X. Dlatego składnik 2s(X−1−A₃(l)) można pominąć właśnie tam; nie należy pomijać go poza tym zakresem bez kontroli. Pochodna (U(l)+X)/l wynosi (2X_l−1−X)/l²<0 na tej części, a w l_X wartość to arccos(1−X). Warunek (36.5) i monotoniczność arccos(1−X)/√X dają ścisły wspólny zapas. Na krótkim pionie 1≤l≤l_X stosunek s/ε jest ograniczony. Nieprzesunięty koszt podzielony przez ε jest jednostajnie ujemny w stałym otoczeniu zbioru X=X_l przez graniczne wzory oraz zapas na równości; poza tym otoczeniem X−X_l≤−c₀<0. Można więc wybrać jedno skończone H₁, niezależne od X i q, po czym dopiero stosować jednostajne o(ε). Na wysokim pionie Y≥c_*ε√X_m oraz (36.4) dają zapas −cεv od dostatecznie dużej ustalonej wysokości. Nie wymaga to granicy w której H₁ rośnie z q. Nie zamykamy tym rachunkiem dojścia wzdłuż przesuniętego łuku, pełnej tożsamości miar (37.1) ani XXXVIII.

#### T06 — dojście po przesuniętym łuku do krótkiego pionu (XXXVII §3)

Dla ustalonego α=5/4 i parametrów (36.1), z prawej strony K mamy ∂ᵤD=Re(T M−1−ε F₀′), bo φ=2G−ℓ−V. W stałym otoczeniu górnego końca A, oddzielonym od zera i ujemnej półosi, M jest jednostajnie ograniczona z (19.2) dla dokładnego potencjału, a F₀′=H(z₀) jest jednostajnie ograniczona (równanie siodła i H′→1 na zwartych zbiorach). Ponieważ |T|≤C|w−A|^(1/2), po ustaleniu dostatecznie małego promienia i potem dużego q mamy ∂ᵤ(D+uX−vY)≤−(1−X_c)/2 w tej karcie. To jest osłona na całym przesuwanym poziomym odcinku, nie tylko wartość pochodnej w A.

Na K obowiązuje D=−u−ε Re F₀, zatem przy Y≥0 koszt bez przesunięcia jest ≤−u(1−X_c)+Cε. Dla części w karcie końca wystarcza H₁>(2C+2)/(1−X_c) po połączeniu z wyborem H₁ na krótkim pionie. Oryginalne punkty łuku w mniejszej karcie wraz z przesunięciami od 0 do H₁ε+ε⁵ leżą w większej karcie dla dużego q. Na reszcie łuku u ma dodatnią dolną granicę; zmiana po przesunięciu jest O(H₁ε+ε⁵) przez ograniczoną pochodną na prawym arkuszu. To samo daje ujemny zapas na początkowym poziomym odcinku z w₀. W rezultacie dojście zużywa co najwyżej O(ε) budżetu i po przesunięciu spełnia (37.3) z jednolitą stałą. Ten dowód dziedziczy kartę XIX i nie rozstrzyga odległości od całego K na pozostałych drogach ani całej tożsamości (37.1).

#### T06 — dokładna część (37.1) i osłona drogi parabolicznej (pełna theta, α=5/4)

Niezależne odtworzenie z literalnych momentów potwierdza dokładną część (37.1). Jeśli V_± biegnie od X_c do X_c±iεY_c, A_± od X_b do końca tej pionowej drogi, a B_± po odpowiednim brzegu od X_b do 0, to L−L_c=A_±−(V_±+Ĵ)−B_±. To działa również dla jednej i tej samej interpolacji dwóch kolejnych J. Wielomian Taylora ma pierwotną o dolnej wartości −J_n, więc znak reszty (36.7) po odjęciu jest ujemny. Górny tor w idzie od w₀ do ∞, dolny w odwrotną stronę; razem brzegi dają (−B_++B_−)/(2πi)=−Im B_+/π. Dopiero normalizacja u^(-m) exp(q(2G−ℓ))=(-1)^p exp(qD) daje podpisany czynnik (-1)^(p+1)/π. Gdy ρ≥Bε², wartości brzegowe są rzeczywiste i μ_b znika dokładnie. Holomorficzność na obszarze deformacji dla pełnej theta wynika z dodatniego zapasu do |Im(L+z)|=π/2; przy rozgałęzieniu funkcja jest ograniczona, co wystarcza do usunięcia małego łuku. Fubini na pierwotnym pionie wynika z vY≥0, ograniczonego u, skończonej długości drogi x i potęgi 2p−2−m<−2. Deformację wykonujemy przy ustalonym q, bez G w literalnym integrandzie. Przy obrocie od przesuniętego pionu, dla X>0 na krótkim odcinku od pionu do kąta π/2 dopuszczamy Re(wx)≤C_X zamiast ≤0; stała nie rośnie z promieniem. Dalej do kąta promienia jest już ≤0. Całkowany łuk ma koszt O_q(R^(2p−1−m)), więc ten szczegół nie zmienia tożsamości.

Kontrola analityczna §4: z (36.3) różnica R−R₀ kosztuje O(ε/R), którą dla R≥R₀ pochłania część dodatku η₂ε, bez próby podzielenia przez cos γ blisko π/2. Nieparzysty rzeczywisty ogon R₀+2/w daje O(cos γ/R³), więc (37.4a) zachowuje jednostajność do π/2. Na promieniu odłóżmy dodatnią stałą część składnika R d ε|h₁|. Dla pozostałej części nierówność średnich daje stratę 2d sqrt((2−η₂)(1−τ)) ε, wciąż > (2+η₂)ε przy dostatecznie małych η₂,τ, bo d>1/√2. Odłożona część daje co najmniej τd²Rε². Na okręgu koszt dodatni ≤R₀X_m cos γ, podczas gdy strata z (37.4a) jest proporcjonalna do cos γ/R₀ i cos γ≥d ε/sqrt(X_m+2d²ε²). Dobór X_m po R₀ zapewnia ścisły zapas. Na skończonym rzeczywistym dojściu od w₀ graniczna faza jest ściśle ujemna i X_m można zmniejszyć jeszcze raz; półprosta daje po wyłączeniu exp(−cqε) czynnik O((qε²)^(-1)). To daje właściwy typ osłony dla A_± z §3–4. Nie utożsamiamy tego z audytem pozostałych składników μ_e: dokładna tożsamość i geometria A_± nie zastępują osłony pionu (36.7), ogona L_c z XXXVI §4 ani końcowego użycia normy do wyznacznika.

#### T06 — odjęty pion (36.7): jednostajna wariacja bez skracania nieskończonego ogona

Kontrola dotyczy składnika V_±+Ĵ, nie całej L_c. Piszemy Q=qε, n=2QY_c+O(1), a oba zaokrąglenia oszacowujemy przed interpolacją. Na skończonej części, gdy v≥2−o(1), suma wewnętrzna w drugim składniku (36.7) ma logarytm o(Q), bo j/(QY_c|w|)≤1+o(1), j≤O(Q), a suma zewnętrzna ma stały iloraz Y_c/R_c<1. Dla v≥2−o(1) używamy v/2≥1+log(v/2). Pierwszy składnik przedłużamy do całej półosi i otrzymujemy n!/[R_c^n(Qv)^(n+1)]; Stirling oraz R_c>Y_c dają dla obu części łącznie wykładnik co najwyżej −2QY_c(1+log(v/2))+o(Q), jednostajnie przy ograniczonym v≥2−o(1).

Na łuku z u oddzielonym od zera wystarcza D+uX_c=−u(1−X_c)+O(ε), gdyż logarytm całego nawiasu jest co najwyżej O(Q) także przy v bliskim zera (|w| jest jednostajnie oddzielone od zera). Przy końcu łuku u→0, v→2, z a=2(ε+s)+O(ε²) dostajemy po dołączeniu pionowej reszty zapas co najmniej 2ε(1−d₀)h₀+o(ε) w wykładniku podzielonym przez q. Na pionie v=bl od (36.2) całkowity koszt wynosi najwyżej 2ε[U(l)+X_c−Y_c(1+log l)] + o(ε): składnik 2s[X_c−1−A₃(l)] jest niedodatni. (36.5) daje ścisły jednostajny zapas na każdym ustalonym pionie skończonej długości. Przesunięcie o ε⁵ zmienia te osłony o o(ε) przez ograniczone pochodne na kartach.

Na v≥V nie przenosimy skończonego oszacowania z o(ε) na całą półoś. Z (36.4) mamy D+uX_c≤Cε dla u=a+O(ε⁵). Gdy V jest dostatecznie duże, j/(QY_c|w|)≤1/2 dla obu zaokrągleń, więc drugi składnik jest O(exp(−QvY_c)); pierwszy jest ≤exp(C′Q) v^(−n−1), z zachowaniem rzeczywistego n. Stąd po normalizacji i powiększeniu V całki po v≥V wynoszą O(exp(−cQ)), wykorzystując całkę v^(−n−1) równą V^(−n)/n. Czynniki wielomianowe w q nie zużywają zapasu wykładniczego. To domyka typ osłony dla odejmowanego pionu jako składnika μ_e. Osobno pozostaje ogon pełnej transformaty odciętej L_c z XXXVI §4, w tym zgodność geometrii i normalizacji w (36.8).
