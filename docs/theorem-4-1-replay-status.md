# Twierdzenie 4.1: status certyfikatów

## Bieżące pokrycie

Celowane przebiegi Lean potwierdziły ścisłe znaki na całej półosi we wszystkich zakresach rzędów: 1–31, 32 i od 33. Ostatni brakujący rząd 32 zweryfikowano osobno. Weryfikacja wspólnej deklaracji dla dowolnego rzędu i pełnego `lake build Nuttall` na tej samej rewizji pozostaje osobnym krokiem.

Komplet siatek rzędu 27 przeszedł sprawdzenie całkowitoliczbowe, a następnie został użyty w dowodzie ścisłych znaków na półosi. Dla pozostałych rzędów same siatki nie zastępują dowodu. [Wspólny lemat przejścia](../Nuttall/CenteredRankOrderReplayBridge.lean) wykorzystuje dokładne siatki oraz oszacowania analityczne w węzłach, pomiędzy nimi i na ogonie.

### Rząd 32

[Sprawdzony moduł](../Nuttall/CenteredRank32OrderGridClosure.lean) daje `signs_two_mul_rank32_order_grid : signRegularWronskians (2*32) 32` oraz `kernelIntegrationOrder_le_two_mul_rank_32_order_grid`, czyli `m(32) ≤ 64`. Dowód obejmuje całą półprostą, w tym węzły, odcinki między nimi oraz ogon. Lean sprawdził oba typy i wykazał dla każdej deklaracji trzy standardowe aksjomaty Lean, tożsamość Andréiefa oraz 320 nazwanych wyników sprawdzenia części certyfikatu przez `native_decide`. To wynik celowanego lokalnego przebiegu, nie pełnego `lake build Nuttall` ani stwierdzenie dokładnego minimum. Źródła są w [commicie `f84e6c4`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/commit/f84e6c4b2a0312700b0976e1875a71ba6aa7d35e).

### Rząd 19

[Nuttall.CenteredRank19SharedSigns](../Nuttall/CenteredRank19SharedSigns.lean) eksportuje `signs_two_mul_rank19_shared_grid : signRegularWronskians (2*19) 19`. Celowany odczyt `#print axioms` wskazał `propext`, `Classical.choice`, `Quot.sound`, `Literature.andreief` i nazwany wynik sprawdzenia `centeredRank19_all_shared_grids_checked._native.native_decide.ax_1_1`. Pierwsze trzy to aksjomaty standardowe, następny jest jawnie importowaną tożsamością z literatury, a ostatni pochodzi z dokładnego uruchomienia certyfikatu. Nie stwierdzono `sorryAx`; nie jest to pełna kompilacja biblioteki ani dowód dla innych rzędów.

W środowisku repozytorium moduł można odtworzyć poleceniem `lake build Nuttall.CenteredRank19SharedSigns`. Osobno zweryfikowano [deklarację `kernelIntegrationOrder_le_two_mul_rank_19_shared_grid`](../Nuttall/CenteredRank19SharedClosure.lean), czyli `m(19) ≤ 38`, z tą samą listą jawnych zależności. Nie wynika z niej dokładna wartość minimum.

### Rząd 20

[Osobna deklaracja](../Nuttall/CenteredRank20SharedClosure.lean) potwierdza ścisłe znaki i `m(20) ≤ 40`. Sprawdzenie aksjomatów wykazało standardowe aksjomaty Lean, tożsamość Andréiefa i jeden nazwany wynik sprawdzenia wspólnej siatki.

### Rząd 21

[Sprawdzony moduł](../Nuttall/CenteredRank21SharedSigns.lean) daje `signs_two_mul_rank21_shared_grid : signRegularWronskians (2*21) 21`, obejmujące całą półprostą, w tym węzły, odcinki między nimi oraz ogon. Sprawdzenie aksjomatów wykazało trzy standardowe aksjomaty Lean, istniejącą tożsamość Andréiefa oraz nazwany wynik sprawdzenia wspólnej siatki. Jest to wynik celowanego lokalnego przebiegu, nie pełnego `lake build Nuttall` ani stwierdzenie dokładnego minimum.

### Rząd 24

[Osobna deklaracja](../Nuttall/CenteredRank24OrderGridClosure.lean) potwierdza ścisłe znaki i `m(24) ≤ 48`. Używa standardowych aksjomatów Lean, tożsamości Andréiefa i wyników dokładnych sprawdzeń siatek.

### Rząd 25

[Osobna deklaracja](../Nuttall/CenteredRank25OrderGridClosure.lean) potwierdza ścisłe znaki i `m(25) ≤ 50`, z analogicznymi jawnymi zależnościami dla certyfikatu tego rzędu.

### Rząd 26

[Osobna deklaracja](../Nuttall/CenteredRank26OrderGridClosure.lean) potwierdza ścisłe znaki i `m(26) ≤ 52`, zależnie od analogicznych, jawnie sprawdzonych certyfikatów siatek dla tego rzędu.

### Rząd 27

[Osobna deklaracja](../Nuttall/CenteredRank27OrderGridClosure.lean) potwierdza ścisłe znaki i `m(27) ≤ 54`. Używa standardowych aksjomatów Lean, tożsamości Andréiefa oraz nazwanych wyników sprawdzenia siatek całkowitoliczbowych, w tym pięciu pasm ostatniego parametru. Nie ustala dokładnego minimum.

## Składniki certyfikatów

- `MiddleParityReplayAll` sprawdza 87 wierszy obliczeń parzystości dla rzędów 33–1311. Dla 33–649 sam test parzystości obejmuje tylko dodatni deficyt.
- `MiddleParityRow.margin_of_check` jest sprawdzonym lematem, który przekształca test w ścisły margines macierzy, przy założeniu zgodności rzędu, odcięcia i deficytu.
- `MiddleSchurCoarseReplayHigh` sprawdza cztery bloki arytmetyczne testu Schura: 568–589, 590–611, 612–635 i 636–649. Wynik obliczeniowy nie jest jeszcze twierdzeniem o znakach wrońskianów. Każdy blok używa własnego sprawdzenia `native_decide`.
- Te deklaracje przeszły sprawdzenie lokalne. Pełny przebieg GitHub Actions dla tego zestawu nie został jeszcze potwierdzony.

## Weryfikacja znaku w środkowym przedziale

Lemat `shiftedMomentWronskian_pos_highMiddleSchur` w Lean dowodzi ścisłej dodatniości wrońskianu dla przypadku zerowego deficytu (p=k=r) i rzędów 568–649 w środkowym przedziale wybranym przez certyfikowane odcięcie, dla (u>0) poza węzłami theta. Składa testy Schura, weryfikację odcięć i analityczny lemat porównawczy. Nie jest to jeszcze globalne twierdzenie o wszystkich znakach w tych rzędach. Zależności poza standardowymi aksjomatami Lean pochodzą z dokładnych sprawdzeń `native_decide` tabel liczbowych i warunków odcięcia.

Lemat `shiftedMomentWronskian_pos_upperMiddleParity` dowodzi analogicznej ścisłej dodatniości dla rzędów 650–1311, poza węzłami theta i do odcięcia. W tej części wystarcza weryfikacja parzystości, również dla zerowego deficytu. Wspólny lemat `middleParityMargin_of_all_rows` wiąże 87 sprawdzonych wierszy z przedziałami używanymi w dowodzie. To nie jest jeszcze globalny wynik na całej półosi.

## Znaki na całej półosi

Lean zweryfikował ścisłe znaki i granicę `m(r) ≤ 2r` na całej półosi w trzech sąsiednich pasmach: 312–567, 568–649 i 650–1311. Są to deklaracje `kernelIntegrationOrder_le_two_mul_of_rank_312_to_567`, `kernelIntegrationOrder_le_two_mul_of_rank_568_to_649` oraz `kernelIntegrationOrder_le_two_mul_of_rank_650_to_1311`. Poza standardowymi aksjomatami Lean korzystają z zadeklarowanej wcześniej tożsamości Andréiefa oraz dokładnych sprawdzeń `native_decide`.

Dla rzędu 33 osobny dowód łączy test parzystości, zgrubny test Schura i testy podpisanej przekątnej Legendre’a: `kernelIntegrationOrder_le_66_at_rank_33`.

Następne celowane przebiegi rozszerzyły to pokrycie na rzędy 34–38. Żadne z powyższych twierdzeń nie ustala dokładnego minimum dla rzędu 33.

Dla rzędów 39–41 [sprawdzony moduł](../Nuttall/MiddleSchurFineGroup39To41FastChunkClosure.lean) daje `kernelIntegrationOrder_le_two_mul_of_rank_39_to_41_chunked`. Jego jawne zależności to standardowe aksjomaty Lean, tożsamość Andréiefa i osobne wyniki dokładnych sprawdzeń parzystości, pasm Schura oraz warunków odcięcia.

Twierdzenie zbiorcze `kernelIntegrationOrder_le_two_mul_of_rank_312_to_1311` łączy trzy pasma w jeden wynik dla 1000 kolejnych rzędów.

### Rzędy 42–44

[Zbiorczy dowód](../Nuttall/MiddleSchurFineRanks39To44.lean) daje ścisłe znaki i granicę `m(r) ≤ 2r` dla rzędów 39–44. Dla 42–44 używa wspólnego dowodu do przedostatniego przedziału oraz trzech niezależnych dokładnych certyfikatów ostatniego przedziału. Celowane przebiegi Lean przeszły dla wszystkich trzech modułów oraz modułu zbiorczego. Sprawdzenie aksjomatów wykazało standardowe aksjomaty Lean, istniejącą tożsamość Andréiefa i wyniki dokładnych sprawdzeń `native_decide`. Nie jest to dowód dokładnych minimów ani pełny przebieg biblioteki.

### Rzędy 307–311

[Dowód dla całego pasma](../Nuttall/MiddleSchurRanks307To311CoarseClosure.lean) łączy dokładny test Schura z osobno sprawdzonym odcięciem, zapewniając ścisłe znaki na całej półosi i granicę `m(r) ≤ 2r` dla każdego rzędu 307–311. Są to wyniki celowane, z istniejącą tożsamością Andréiefa i sprawdzeniami `native_decide`, nie pełna kompilacja biblioteki.

### Rząd 22 oraz rzędy 45–47

[Dowód rzędu 22](../Nuttall/CenteredRank22SharedSigns.lean) wykorzystuje wspólną siatkę i analityczne przejście obejmujące całą półoś. [Dowód dla rzędów 45–47](../Nuttall/MiddleSchurFineGroup45To47FastChunkClosure.lean) daje ścisłe znaki i granicę `m(r) ≤ 2r` dla każdego z tych rzędów. Oba wyniki przeszły celowane sprawdzenie Lean i nie ustalają dokładnych minimów.

### Rzędy 304–306

[Dowód](../Nuttall/MiddleSchurRanks304To306CoarseClosure.lean) daje ścisłe znaki na całej półosi i granicę `m(r) ≤ 2r` dla rzędów 304–306. Wraz z wcześniejszymi wynikami obejmuje każdy rząd od 304 wzwyż. Sprawdzenie było celowane, z istniejącą tożsamością Andréiefa i sprawdzeniami `native_decide`.

### Rzędy 296–300

[Dowód](../Nuttall/MiddleSchurRanks296To300CoarseClosure.lean) daje ścisłe znaki na całej półosi i granicę `m(r) ≤ 2r` dla rzędów 296–300. Sąsiednie pasma 290–295 oraz 301–303 na tym etapie mają wyniki arytmetyczne, nie pełne dowody znaków.

### Rzędy 288–295 i 301–303

Lean potwierdził całopółosiowe dowody dla [288–289](../Nuttall/MiddleSchurRanks288To289CoarseClosure.lean), [290–295](../Nuttall/MiddleSchurRanks290To295PrefixClosure.lean) i [301–303](../Nuttall/MiddleSchurRanks301To303PrefixClosure.lean). Dwa większe bloki łączą zgrubny test na początkowych przedziałach z osobnym dokładnym certyfikatem ostatniego przedziału. Aktualne dowody obejmują każdy rząd od 229 wzwyż. Ponadto [osobna deklaracja](../Nuttall/CenteredRank22SharedClosure.lean) daje `m(22) ≤ 44`.

### Rzędy 285–287

[Dowód](../Nuttall/MiddleSchurRanks285To287ExceptClosure.lean) wykorzystuje zgrubny test na początkowych przedziałach i osobny dokładny certyfikat ostatniego przedziału. Lean potwierdził ścisłe znaki na całej półosi i granicę `m(r) ≤ 2r` dla rzędów 285–287.

### Rzędy 23, 28 i 48–53

Lean potwierdził całopółosiowe dowody dla [rzędu 23](../Nuttall/CenteredRank23SharedClosure.lean), [rzędu 28](../Nuttall/CenteredRank28OrderGridClosure.lean), [48–50](../Nuttall/MiddleSchurFineGroup48To50FastChunkClosure.lean) i [51–53](../Nuttall/MiddleSchurFineGroup51To53FastChunkClosure.lean). Dla rzędu 28 ostatni porządek siatki jest rozbity na pasma; złożenie sprawdzono w zgodnym zbiorze zależności. Wyniki dają górne granice, nie dokładne minima.

### Rzędy 279–284

[Dowód](../Nuttall/MiddleSchurRanks279To284ExceptClosure.lean) wykorzystuje dwa osobne certyfikaty dla wyjątkowych przedziałów oraz test zgrubny dla pozostałych. Lean potwierdził ścisłe znaki na całej półosi i granicę `m(r) ≤ 2r` dla rzędów 279–284.

### Rzędy 276–278

[Dowód](../Nuttall/MiddleSchurRanks276To278ExceptClosure.lean) wykorzystuje osobny certyfikat w paśmie K39 i test zgrubny dla pozostałych pasm. Lean potwierdził ścisłe znaki na całej półosi i granicę `m(r) ≤ 2r` dla rzędów 276–278.

### Rzędy 54–56 i 273–275

Lean potwierdził całopółosiową [kompozycję dokładnych pasm dla 54–56](../Nuttall/MiddleSchurFineGroup54To56FastChunkClosure.lean) i [dowód dla 273–275](../Nuttall/MiddleSchurRanks273To275ExceptClosure.lean), z osobnym certyfikatem pasma K39. Oba dowody dają też `m(r) ≤ 2r` dla podanych rzędów.

### Rzędy 57–59

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurFineGroup57To59FastChunkClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 57–59, używając dokładnych certyfikatów pasm i analitycznego oszacowania ogona.

### Rzędy 60–62

Lean potwierdził [ścisłe znaki i granicę integracji](../Nuttall/MiddleSchurFineGroup60To62FastChunkClosure.lean) na całej półosi dla rzędów 60–62.

### Rzędy 256–258

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks256To258ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 256–258. Dwa wyjątkowe pasma K37 i K38 mają osobne certyfikaty.

### Rzędy 269–272

Lean potwierdził [ścisłe znaki na całej półosi i granicę integracji](../Nuttall/MiddleSchurRanks269To272ExceptClosure.lean) dla rzędów 269–272. Osobne certyfikaty pokrywają pasma K38 i K39.

### Rzędy 253–255

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks253To255ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 253–255. Trzy wyjątkowe pasma K36, K37 i K38 mają osobne certyfikaty.

### Rzędy 266–268

Lean potwierdził [ścisłe znaki na całej półosi i granicę integracji](../Nuttall/MiddleSchurRanks266To268ExceptClosure.lean) dla rzędów 266–268. Osobny certyfikat pokrywa pasmo K38.

### Rzędy 262–265

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks262To265ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 262–265. Dwa wyjątkowe pasma K37 i K38 mają osobne certyfikaty.

### Rzędy 250–252

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks250To252ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 250–252. Trzy wyjątkowe pasma K36, K37 i K38 mają osobne certyfikaty.

### Rzędy 63–65

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurFineGroup63To65FastChunkClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 63–65.

### Rzędy 259–261

Lean potwierdził [ścisłe znaki i granicę integracji](../Nuttall/MiddleSchurRanks259To261ExceptClosure.lean) na całej półosi dla rzędów 259–261. Pasma K37 i K38 mają osobne certyfikaty.

### Rzędy 247–249

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks247To249ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 247–249. Trzy wyjątkowe pasma K35, K36 i K37 mają osobne certyfikaty.

### Rzędy 66–68

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurFineGroup66To68FastChunkClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 66–68.

### Rzędy 244–246

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks244To246ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 244–246. Trzy wyjątkowe pasma K35, K36 i K37 mają osobne certyfikaty.

### Rzędy 241–243

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks241To243ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 241–243. Trzy wyjątkowe pasma K35, K36 i K37 mają osobne certyfikaty.

### Rzędy 238–240

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks238To240ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 238–240. Trzy wyjątkowe pasma K34, K35 i K36 mają osobne certyfikaty.

### Rzędy 69–71

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurFineGroup69To71FastChunkClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 69–71.

### Rzędy 72–74

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurFineGroup72To74FastChunkClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 72–74.

### Rzędy 235–237

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks235To237ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 235–237. Trzy wyjątkowe pasma K34, K35 i K36 mają osobne certyfikaty.

### Rzędy 78–80

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks78To80ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 78–80. Siedem pasm K14–K20 ma osobne certyfikaty; dla pozostałych pasm zastosowano test zgrubny.

### Rzędy 75–77

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurFineGroup75To77FastChunkClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 75–77.

### Rzędy 232–234

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks232To234ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 232–234. Trzy wyjątkowe pasma K34, K35 i K36 mają osobne certyfikaty.

### Rzędy 81–83

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks81To83ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 81–83. Siedem pasm K14–K20 ma osobne certyfikaty; dla pozostałych pasm zastosowano test zgrubny.

### Rzędy 229–231

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks229To231ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 229–231. Trzy wyjątkowe pasma K33, K34 i K35 mają osobne certyfikaty.

### Rzędy 84–86

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks84To86ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 84–86. Osiem pasm K14–K21 ma osobne certyfikaty; dla pozostałych pasm zastosowano test zgrubny.

### Rzędy 141–143

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks141To143ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 141–143.

### Rzędy 226–228

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks226To228ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 226–228.

### Rzędy 87–89

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks87To89ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 87–89.

### Rzędy 138–140

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks138To140ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 138–140.

### Rzędy 223–225

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks223To225ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 223–225.

### Rzędy 90–92

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks90To92ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 90–92.

### Rzędy 93–95

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks93To95ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 93–95.

### Rzędy 135–137

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks135To137ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 135–137.

### Rzędy 220–222

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks220To222ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 220–222.

### Rzędy 132–134

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks132To134ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 132–134.

### Rzędy 217–219

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks217To219ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 217–219.

### Rzędy 29–29

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/CenteredRank29OrderGridClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 29–29.

### Rzędy 96–98

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks96To98ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 96–98.

### Rzędy 99–101

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks99To101ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 99–101.

### Rzędy 129–131

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks129To131ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 129–131.

### Rzędy 214–216

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks214To216ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 214–216.

### Rzędy 102–104

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks102To104ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 102–104.

### Rzędy 126–128

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks126To128ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 126–128.

### Rzędy 211–213

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks211To213ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 211–213.

### Rzędy 105–107

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks105To107ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 105–107.

### Rzędy 123–125

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks123To125ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 123–125.

### Rzędy 208–210

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks208To210ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 208–210.

### Rzędy 30–30

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/CenteredRank30OrderGridClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 30–30.

### Rzędy 108–110

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks108To110ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 108–110.

### Rzędy 120–122

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks120To122ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 120–122.

### Rzędy 205–207

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks205To207ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 205–207.

### Rzędy 111–113

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks111To113ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 111–113.

### Rzędy 202–204

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks202To204ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 202–204.

### Rzędy 144–146

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks144To146ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 144–146.

### Rzędy 114–116

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks114To116ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 114–116.

### Rzędy 147–149

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks147To149ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 147–149.

### Rzędy 201–201

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks201To201ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 201–201.

### Rzędy 117–119

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks117To119ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 117–119.

### Rzędy 150–152

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks150To152ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 150–152.

### Rzędy 198–200

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks198To200ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 198–200.

### Rzędy 162–164

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks162To164ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 162–164.

### Rzędy 195–197

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks195To197ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 195–197.

### Rzędy 153–155

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks153To155ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 153–155.

### Rzędy 165–167

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks165To167ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 165–167.

### Rzędy 156–158

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks156To158ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 156–158.

### Rzędy 192–194

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks192To194ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 192–194.

### Rzędy 159–161

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks159To161ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 159–161.

### Rzędy 168–170

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks168To170ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 168–170.

### Rzędy 189–191

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks189To191ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 189–191.

### Rzędy 31–31

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/CenteredRank31OrderGridClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 31–31.

### Rzędy 186–188

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks186To188ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 186–188.

### Rzędy 171–173

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks171To173ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 171–173.

### Rzędy 174–176

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks174To176ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 174–176.

### Rzędy 177–179

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks177To179ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 177–179.

### Rzędy 183–185

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks183To185ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 183–185.

### Rzędy 180–182

Lean potwierdził [ścisłe znaki na całej półosi](../Nuttall/MiddleSchurRanks180To182ExceptClosure.lean) i granicę `m(r) ≤ 2r` dla rzędów 180–182.
