# Odtwarzalność

## E02 · Kod dla czytelnika

[Plan audytu](../Plan_audytu_Alfa.md) · [Mapa dowodów](MAPA_DOWODOW.md) · [Stan zadań](STATUS.md)

**Zasada od 21 grudnia 2026 r.** Audytor czyta dowód i kod. Nie kompiluje, nie uruchamia programów weryfikujących, nie generuje danych ani nie odtwarza logów. Dotyczy to też małych prób, zwiększania precyzji, dzielenia komórek, innych rozmów, CI i zadań w tle. Na wynik nie czekamy. Po przekazaniu materiałów dalszy argument sprawdzamy przy jawnie oznaczonej przesłance ★.

### Co przekazać do uruchomienia

1. **Warunek.** Podaj ID kroku, dokładną nierówność, zakres indeksów, przedziały z końcami, założenia o ogonie i miejsce użycia. Uzasadnij matematycznie, dlaczego taki test wystarcza. Oddziel obliczenie poglądowe od ścisłego.
2. **Źródła i dane.** W `audit/certificates/<ID>/` umieść kompletny kod obliczeniowy poza Lean, pliki wejściowe lub ich generator i README. Dla istniejącego pakietu użyj odsyłacza do jego wersji. Podaj rewizję źródła, sumy danych, nazwy zależności i wersje kompilatora lub interpretera. Użyj ścieżek względnych. Nie wymagaj prywatnych zasobów ani ręcznej edycji kodu.
3. **Jedna komenda dla czytelnika.** Po zainstalowaniu podanych zależności jedno polecenie z katalogu głównego repozytorium ma przygotować potrzebne pliki, w razie potrzeby skompilować program i wykonać kontrolę. Dla kodu interpretowanego wystarcza uruchomienie skryptu. Dołącz plik budowania lub skrypt startowy, jeśli potrzeba kilku poleceń. Nie podłączaj go do CI. Dla pakietu sprawdzającego gotowe dane wyraźnie opisz, które dane przyjmuje bez ponownego wyprowadzenia.
4. **Kryterium.** Określ oczekiwany zakres i komunikat, sposób zapisu raportu oraz rozróżnienie sukcesu, wykazanej sprzeczności i braku rozstrzygnięcia. Sukces wymaga pokrycia całego deklarowanego zakresu. Brak danych, błąd programu, przerwanie i przedział obejmujący zero przy teście ścisłego znaku nie dowodzą fałszu tezy. Nie zgłaszaj w takich przypadkach sukcesu.
5. **Kontrola z lektury.** Porównaj kod z formułą źródłową, indeksami, precyzją, zaokrągleniami, osłoną błędu i kryteriami zakończenia. Odnotuj warunki zewnętrzne. Jeśli brakuje danych albo algorytmu, opisz konkretny brak i wróć do logiki. Nie zastępuj brakujących danych przykładowym wynikiem.

### Wpis przy każdym nowym pakiecie

~~~text
★ ID i warunek | konsekwencje dla wskazanych twierdzeń
Kod i dane | rewizja źródeł | sumy danych | zakres przyjmowany z zewnątrz
Wymagania i wersje | jedna komenda z katalogu głównego dla czytelnika
Oczekiwany rezultat | jak rozpoznać brak rozstrzygnięcia | miejsce raportu
Stan przygotowania | pozostałe braki | ewentualny odsyłacz do archiwum
~~~

Wpisz **KOD PRZYGOTOWANY, NIEURUCHOMIONY** po skompletowaniu źródeł i instrukcji lub **NIEKOMPLETNY** z wykazem braków. **ARCHIWUM** oznacza wyłącznie wcześniej udokumentowany przebieg na konkretnej wersji. Tych oznaczeń nie wlicza się do wyniku matematycznego. Przy niezweryfikowanej przesłance pozostaw ★, także po dostarczeniu kodu.

### Przykład istniejącego pakietu dla czytelnika

[S03.02](MAPA_DOWODOW.md#s03) · [Opis matematyczny](certificates/s03_origin_j13_j40/README_PL.md) · [Skrypt](certificates/s03_origin_j13_j40/RUN.sh) · [Sumy plików](certificates/s03_origin_j13_j40/SHA256SUMS) · **ARCHIWUM**

Dla pełnej thety, $\alpha=3/2$, $r=100$, $m=120$, tylko $t=0$ i $13\le j\le40$, skrypt sprawdza zapisane dane i znaki 28 wyznaczników. Czytelnik mający powłokę POSIX i Python 3 z biblioteką standardową może z katalogu głównego tej gałęzi wykonać

~~~sh
sh papers/alpha-publication-plan/audit/certificates/s03_origin_j13_j40/RUN.sh
~~~

Ten wariant sprawdza osłony i obliczenia całkowitoliczbowe na gotowych danych. Nie generuje ponownie przedziałów momentów. Zakres nie obejmuje pozostałych rzędów ani żadnego $t>0$. Wystarczalność poziomu 120 na całej półosi pozostaje ★. W ramach aktualizacji planu polecenia nie uruchamiano.

## Archiwum wcześniejszych prac

Poniższe zapisy dotyczą stanu w chwili ich sporządzania. Dawne polecenia i zapowiedzi ponownych obliczeń dokumentują historię projektu. Nie stanowią bieżącej kolejki zadań.

Odczytano plan, instrukcję i źródła tekstowe. Nie uruchamiano Lean, Lake, importów, CI ani programów certyfikacyjnych. Wykaz poleceń poza Lean powstanie przed odtworzeniem każdego certyfikatu. Pliki z Biblioteki nie są publikowane ani linkowane w tym repozytorium; wyniki kontroli wersji i sumy zostaną uzupełnione po identyfikacji właściwych plików.

## E02 · Pierwsze odtworzenie istniejącego skryptu (18 grudnia 2026)

Przypięte źródło: [check_alfa_c_228_232.js](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/check_alfa_c_228_232.js), obiekt `b410528d3f721ed57e383aeceb26bf1918e1dbdd`. Treść wykonana bez zmian, bez argumentów, w izolacie JavaScript V8 (wersja silnika niewystawiona); polecenie odtworzenia podane przez plik: `node check_alfa_c_228_232.js`.

```json
{
  "rows": 71,
  "signs": 138,
  "maximum": [
    18,
    17,
    16,
    16
  ],
  "distinct": 607927104783,
  "examples": 11,
  "formal": 540,
  "hermite": 675,
  "mellin": {
    "tests": 12,
    "worst": 0.0007319743630291864
  },
  "local": 2420
}
```

138 znaków i wykluczanie ułamków między końcami to obliczenia z arytmetyką całkowitą i przedziałami; wymagają odrębnej kontroli uzasadnienia osłon i redukcji do brzegu w C01. Kontrola Mellina i lokalnych siatek używa liczb zmiennoprzecinkowych i jest tylko diagnostyką. Wynik to odtworzenie tego samego skryptu, nie niezależna implementacja ani dowód asymptotyczny. E02 nadal IN PROGRESS.

### N01 · odzyskano archiwum, odtworzenie obliczeń trwa

Przypięte `certificates.zip` (rewizja `cc90e11642c088c7df70389228095200184a0dc6`), SHA-256 `e9122d0e922f07b3181da48825fa07596dd61f4ce44868ee516ab9bbd76a0cc3`. Sprawdzono wszystkie 105 sum wpisanych w manifeście i zgodność listy plików. Uruchomiono parser `check_archived_blocks` na `upper/fresh_replay.log`: zapisane pokrycia h≥1, h≥0, bloków dużych i czterech bloków Schura są ciągłe w zapisanym zakresie. To kontrola archiwalnych logów, nie przeliczenie nierówności. Rozpoczęto ponowne wykonanie `python -u sprawdz.py` z katalogu `upper` (Python 3.12.16, NumPy 2.3.5, mpmath 1.3.0). Skrypt sprawdza stare tabele i przelicza siedem zadań skończonych; nie uruchamia Lean. Zasięg analityczny i matematyczne założenia osłon nadal do kontroli krzyżowej.

**Ponowne wykonanie zakończone:** kod wyjścia 0, 10 919 starszych komórek (459 + 1 845 + 8 615) sprawdzonych pod względem domknięcia pokrycia i zapisanych granic, siedem nowych zadań zakończonych PASS, świeży log identyczny bajt po bajcie z `upper/fresh_replay.log` (SHA-256 `aed4533e3febd16492ccfab193b1b632d1bbc1e941997563d166ecf7005398e0`). Stare komórki zostały sprawdzone z danych, nie zregenerowane. Oddzielna kontrola matematyczna osłon nadal w recenzji.

### N01 · oddzielna kontrola wymierna historycznych tabel

Odczytano oryginalne pliki ze sprawdzonego `certificates.zip` (SHA-256 wcześniej podane). Osobny rachunek z `fractions.Fraction` pogrupował komórki po rzędzie, uporządkował końce, sprawdził warunki: pierwszy koniec równy lewemu krańcowi, każde następne wejście równe poprzedniemu wyjściu, niezerowa długość, poprawny prawy kraniec oraz zapisany licznik normy w odpowiedniej skali poniżej 1.

| Plik w historical32 | Rzędy | Domknięte pokrycie na każdy rząd | Komórki | Maksymalny zapisany licznik/skala |
|---|---|---|---:|---:|
| t_0_do_1_16.csv | 1–32 | [0, 1/16]; wszystkie 32 zaczynają się w 0 | 459 | 74922273 / 100000000 |
| t_1_16_do_1_4.csv | 1–32 | [1/16, 1/4] | 1845 | 74985709 / 100000000 |
| certyfikat_X.csv | 2–32 | [8, 76(r−1)] | 8615 | 874996571 / 1000000000 |

Warunek zszycia: 8<πe; prawy koniec X przekracza próg analityczny. To weryfikuje pokrycie i **zapisane wartości**, nie ponownie wyliczone osłony normy. Rozpoczęto niezależne uruchomienie weryfikatora dla wymiernej siatki t w czystym Pythonie, bez kompilacji rozszerzenia. Nie przypisujemy mu jeszcze wyniku.

### N01 · świeże odtworzenie obu tabel zmiennej t

`historical32/replay_t.py` uruchomiono w czystym Pythonie z modułem mpmath, bez budowania GMP, ze sprawdzonymi asercjami. Zakończył się kodem 0 i odtworzył bajt w bajt obie tabele, **2304 komórki**, łącznie z początkiem t=0. SHA-256 odtworzone i oryginalne: `befdc5f9687b92681672006c3b6f8a953692dcfd2f5349ec70b7df09919c9161` dla [0,1/16], `7181890789920e925e43a7ac648e364d007bbcb4817979558520f068fdd944e3` dla [1/16,1/4]. Osobno uruchomiono odtwarzanie tabeli X tym samym wydaniem (`luka.py --max-rank 32 --workers 5 --csv regenerated_X.csv`); wynik nie jest jeszcze odnotowany.

### N01 · świeże odtworzenie wszystkich 8615 komórek X

Polecenie `python3 -u luka.py --max-rank 32 --workers 5 --csv regenerated_X.csv` zakończyło się kodem 0, bez flagi GMP i bez kompilacji. `compare.py` potwierdził pokrycie i identyczność wszystkich dokładnych krotek rzędu, końców wymiernych oraz górnej normy zaokrąglonej w górę. Sam CSV w przebiegu równoległym ma inną kolejność wierszy; nie jest identyczny bajtowo. Po sortowaniu krotek z końcami reprezentowanymi jako ułamki, oba pliki oddają SHA-256 `b01727252ca23fe27980af1bd44af5dd2e5ba747d0a4b4923464c4df02cef75c`. Bez duplikatów, zgodne pokrycie [8,76(r−1)] dla każdego r=2,…,32. Surowy SHA-256 nowego CSV: `80b8429cf5e86a591d857bd509545246f9898e7b96df109ac287911600a5cdba`; log `28764aa4e2fbcd79a25e4e09bcb417c35c09b14440392b22b9242c268f71c627`. Do analitycznego ogona wystarcza warunek X≥38L, L=2r−p, dla 2≤p≤r, ponieważ wtedy 38L≤76(r−1). Pierwszy rząd jest bezpośredni. Wszystkie 10 919 historycznych osłon zostały więc ponownie policzone, nie tylko porównane z wcześniejszymi logami.

### C01 · niezależne ponowienie CLXXXIII

Na źródle b14e321b874c944c2235fdbcf717af505e1e47cd, blob skryptu ec0d8242c186f4784aa7d7dedd2ec1a5801744f7, wykonano `python check_alfa_clxxx.py` bez opcji -O. Kod wyjścia 0: 8 wyznaczników gaussowskich i 15 redukcji stopnia; 2987 całych odcinków dla maksimum; 8192 odcinków dla osłony G przy 1.65≤c≤1.66, zapas >17/1000. Osłona ogona G(4)≤78F(4) wynika z Y(4)−1.66>1 i z ∫_4^∞3s²exp(−(s−4)) ds=78. Rachunek nie jest próbkowaniem i nie zastępuje analitycznego przejścia do minimum. W CCXXXII odrębna kontrola arytmetyki i znaków dała 138/138, w tym cztery poziomy końcowe.

### R01 i T02 · ponowione obliczenia

R01: na dfaede6d37bb019d97a223d500cbade407e0f994 odtworzono certificate/audyt_theta_W5_integer.py (blob c023d40382fdda3fb3d262b94303b3e6b57444b8) i sąsiedni w5_przedzialy.txt, uruchamiając python3 audyt_theta_W5_integer.py. Kod 0, 51/51 komórek, 255/255 ścisłych znaków, 51/51 surowych przekątnych A11 ujemnych; skrypt sprawdza oba warianty osłony ogona <10⁻³⁵ i stosunek kolejnych wyrazów <1/2. Najmniejszy raportowany margines pivota ostatniego rzędu ok. 0.00015694 w komórce 27; decyzje znakowe całkowitoliczbowe, wartość dziesiętna tylko do prezentacji.

T02, 65 I §4(5): świeże uruchomienie niezależnego rachunku w skali 2⁹⁰ (256 odcinków θ, 512 odcinków u, 3 pasy η) dało kolejno dolne marginesy 0.0273177, 0.0120472, 0.0043534 przy wymaganym 0.002. To kontrola lokalna; jeszcze nie publikujemy kodu jako sprawdzonego dowodu bez osobnego sprawdzenia jego majorant analitycznych i źródłowej normalizacji. Nie odtworzono niezależnie §5(6) ani §7(8).

### R01 · niezależny dolny świadek pełnej thety

Arytmetyka przedziałowa w skali 2⁷⁶⁸: Machin z 200 i 80 wyrazami odpowiednich szeregów naprzemiennych, pierwsze 24 składniki, P₀(y)=2y²−3y i P_{k+1}=(1−4y)P_k+4yP_k' do k=8, obliczenie wyznacznika przez 120 permutacji z zaokrągleniem na zewnątrz. Na |z|≤1/8 można ograniczyć ogon od n=25 przez 40000e^(−625π/3)<2⁻⁹⁰⁰, gdyż każdy składnik ≤20000e^(−π n²/3) i stosunek kolejnych <1/2. Do pochodnej rzędu k dodano symetrycznie błąd 2⁻⁹⁰⁰ k! 8^k. Wynik mieści się ściśle w ujemnym przedziale [−3993243730834984210, −3993243730834984209] (sprawdzone testem całkowitoliczbowym). Rachunek nie zakłada ucięcia thety ani nie zastępuje argumentu konfluencji.

- S01 (częściowy): pierwszy pakiet IV, r≤51, zgłoszono świeże odtworzenie ośmiu przebiegów: 66 dolnych świadków i 68 pokryć, 5025 zaakceptowanych komórek na 8856 prób; 134 rekordy zgodne po usunięciu czasu wykonania. V–VI i pięć przebiegów trzeciego składnika mają dopiero sprawdzenie archiwów; konieczne niezależne odtworzenie. Same nazwy materiałów nie zastępują publicznie dostępnych wersji.

### D02 · tożsamość materiału wejściowego (bez przeliczenia)

Regularizacja_zrodla_i_testy.zip: SHA-256 e1f55dcf5c2c8439085e20e55e68d4d6053d53ff8f1df70ebd449a6a468cbc3c. endpoint.csv ma 1024 wiersze r,m,reason,tests i zgadza się bajt w bajt z odrębną tabelą; SHA-256 f01c4e0de5c0d7005de9be5e680480495c145a81bbed38127c895e80938f8de0. Generator endpoint.py, porównanie check_all.py, analityczna redukcja endpoint.tex G08.T3, redukcje poly.tex i polysharp.tex; direct.py liczy wybrane wyznaczniki bezpośrednio, ale współdzieli generator momentów. Archiwalne, nieodtworzone parametry: 12288 bitów, N=1688, limit 512, python-flint 0.9.0, drugi przebieg 13312 bitów i N=1805. Sumy kontrolne nie zastępują publicznego dostępu ani powtórzenia obliczeń. Zamierzony test: oddzielnie G08.T3, ponowne uruchomienie generatora, rzeczywiste porównanie całego CSV; jeżeli wykonane tylko bloki, raportować wyłącznie bloki.

D02, ponowienie częściowe: próba pełnego endpoint.py 1024 12288 zatrzymała się na braku python-flint. Bez Arb wykonano 13 kontroli znaków dla rzędów 3–21, zgodnych z tabelą; to nie jest odtworzenie certyfikacji przedziałowej 1–1024. Odtworzono kierunek monotoniczności G08.T3 przy G07.P2/P5, d=j−m≥1/4 i 1≤m<j; osobny argument dla m=0. Potrzebny pełny przebieg z python-flint i porównanie z wzorcem.

### D02 · dodatkowa replika dyadyczna dla r=23

Próba niezależna od Arb i kondensacji: Python 3.13.5, mpmath 1.3.0 jedynie do propozycji odwrotności. Polecenie `python3 verify_dyadic_r23.py`. SHA-256 skryptu 0c1a16ac7fdf49d22ea7af6fa765252814b57155036e1409f111fa505108e1bf; logu f481dcfa1eb3280eeb3d4333f385ec574475934de275618c85ae08f03c3508eb. Oryginalny `endpoint.py`: 9be8c448f19e35057cb49a062679d8ebd86ce3eb9bb6b2167d510d2caefc98ff; wymagania python-flint==0.9.0, sympy==1.14.0; publicznego przypięcia pakietu nie znaleziono na cc90e116, b14e321b ani de670c76. Nie ponawiano niezmienionej próby Arb.

Wykonano 10 znaków: dodatnie T_{p,5}(0) dla nieparzystych p=7,…,23, ujemne T_{23,4}(0). Maksymalna zgłoszona norma błędu Neumanna <2^−205. Mianownik przedziałów 2^2048, momenty na [0,6] z 24 Taylorowskich odcinków oraz oddzielną osłoną ogona. Nierówność ||I−CB||+||C||||H−B||<1 zapewnia stały dodatni znak det(C H) przez prostą homotopię do I, zatem znak det(H) odczytuje się ze znaku det(C) wyliczonego dokładnym Bareissem. Do wniosku o minimum m_{φ1}(23)=5 potrzebne jeszcze przywołane G05.P1 i G08.T3 oraz dziedziczenie przez całkowanie; nie jest to świeże przeliczenie pozostałych wierszy ani publicznie samodzielny certyfikat.

### S01 · zakończony przebieg V–VI

Archiwum VI SHA-256 fb322a38d6bfac765422ff23705db64f9fbc9fe0bdab99be6f733a34b5a0ca4e; dołączone V a5362154a9a78fc0657436bbd1a671446d19d854775892583d55f36a97f23478. Python 3.12.16, python-flint 0.9.0, FLINT 3.6.0; asercje aktywne. Polecenia: `triple.py` bloki 0–4; V sześć zakresów dla każdego jądra; VI `certificate6.py` bloki 0–14 w trybie domyślnym `both` i osobno `zero 1`, `zero 0`. 34 zakończone uruchomienia, 55 pokryć, 15 228 komórek, 17 134 próby, zgodność wierszy niezależnie od czasu. Wliczając poprzednią replikę IV: 123 pokrycia i 20 253 zaakceptowane komórki.

Korekta protokołu VI: bloki 3 i 5 wypisują identyczne `False 74 93 negative 0 /32`, dlatego naliczają 20 wierszy ujemnych, ale 19 różnych świadków; `audit.py` oczekuje 19. Porównywać klucz (jądro,p,m,s), bez deduplikacji 20 dodatnich pokryć. Wiersze obu testów `zero` są oddzielną stopką, nie głównymi świadkami minimum. Flaga `True` w `certificate6.py` oznacza parę, a w `triple.py` trzy składniki.

### T02 · pełne pokrycie I §7(8) w niezależnej implementacji

Oryginał: [checks/phase.py na 0b2d7fbe](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0b2d7fbec7609c367e77b9ad69b953a3d91742ff/papers/sra-linear-bound/upper-bound/checks/phase.py), blob 5b94850130442348479e8f33bf41d7817809de73. Niezależny przebieg: Python 3.13.5, mpmath.iv 1.3.0, 35 cyfr, phase_iv_checkpoint.py z argumentami kolejno „0 12000” i „1 12000” powtarzanymi do PASS. Zakres 1/4≤β≤2: 86 837 liści zaakceptowanych, głębokość 26, dolna osłona zaokrąglona w dół 0.00010000745093388. Zakres β≥2: 17 808 liści zaakceptowanych i 476 poza dziedziną, głębokość 18, osłona 0.0001040245. Granica kąta 0 ma osobną analityczną dolną osłonę >0.10. SHA-256 wykonanego skryptu: 67f7fc5ad0cd758644e0ebb71defd62170e3c5705028ea877acc22792fb8422c. Oddzielić wynik przebiegu od publicznego źródła: skrypt repliki nie jest jeszcze przypięty w repo, a w audycie trwa kontrola zaokrągleń, odtwarzania końców i porównania z oryginałem. To nie jest nowy przebieg Arb ani akceptacja całego T02.

### T02 · kontrola zapisu pełnego przebiegu

Odczyt kodu potwierdza konstruowanie stałych wymiernych przez mpmath.iv, brak float w ścieżce obliczeniowej, test wykluczania rho.b < 2*e.a i monotoniczne osłony na końcach E. Sprawdzono dokładne binarne końce przykładowych rekordów checkpoint. Pusta kolejka potwierdza koniec przebiegu, lecz nie stanowi niezależnego archiwum nierówności każdego liścia. Wersja checkpoint wymaga modułu phase_iv_replay; nie oznaczać jeszcze repliki jako przypiętej publicznie.

- S03 / Alfa VIII / α=4, r=4: archiwum SHA-256 fc481b4fc14d987c9458245643cdc171a0ad10a39865a25043bbe103fed199cf. Po rozpakowaniu: sha256sum -c SHA256SUMS, środowisko python-flint==0.9.0, skrypty endpoint/quarter/{bounds,checkextra,pfar,pmiddle,param}.py; uruchomić bez -O. Alternatywa: endpoint/quarter/run.py (również testy spoza górnego dowodu). W powtórce odróżnić raport archiwalny od nowych logów. Podstawowa brakująca kontrola niezależna to pmiddle.py na [1/5,1] dla obu jąder i wszystkich j≤4.

- S03 / Alfa IX / α=5/2, r=5: według raportu przebiegu archiwum ma SHA-256 58a20b1240c052ad12f50044ec58ea61a7206983336ccb2f69f00a6abfda0a60 i 126 wpisów manifestu. Źródła historyczne rank/{negative,mi,one,two,three,pfar,pmiddle,run}.py; rank/run.txt jest historyczny. Świeży raport podaje przedziałowe marginesy dolnych świadków, nie świeży pełny przebieg górnych certyfikatów. Przed awansem statusu potrzebny jest dostępny, przypięty kod albo samodzielny certyfikat; najbliższa powtórka dotyczy m=2 pełnej theta na 0<u≤0,04.

- S03 / IX lokalny certyfikat m=2 dla pełnej theta i α=5/2: trzy skrypty reprodukcji podane w raporcie, do przypięcia lub ponownego wykonania: a25_two_moment_bounds.py, a25_two_direct_j1to4.py, a25_two_fixed_interval.py --D 180 --dps 100 (mpmath i SymPy). Kontrola arytmetyczna: 20·2¹⁸⁰·(7/10)⁴⁴¹<1,50·10⁻¹³; 12·2³⁵¹·7⁻¹⁸⁰·25⁶<1,0250·10⁻³⁷. Te rachunki sprawdzają podaną skalę reszt, nie przebieg całego certyfikatu. Zmiana λ to specjalizacja λ=2/5, nie rozszerzenie zakresu parametrów oryginału.

- S03 / Alfa IX, odcinek u∈[1/25,1/10]: świeży raport używa s03_a25_m2_u004_010_selfcontained.py, sam liczy momenty i reszty; 25 komórek × 5 znaków. Skrypt do przypięcia i niezależnego odtworzenia. Nie zaliczać jako uruchomienia oryginalnego rank/two.py ani pełnej półosi.

- S03 / α=5/2 / m=2 / [1/10,1/4]: raport samodzielnego przebiegu s03_a25_m2_u010_025_selfcontained.py, Python 3.13.5 z mpmath==1.3.0, SHA-256 e20e54f509105bd26963e7ece30b15cc863b8405c408cf3fd83c74a9687f87bb. Po przypięciu skryptu sprawdzić wszystkie 38 komórek i obie osłony reszty przed kongruencją; historyczny program Arb nie był uruchamiany w tej rundzie.

- S03 / m=2 / [1/4,1/2]: raport świeżego przebiegu s03_a25_m2_u025_050_local.py (mpmath==1.3.0), SHA-256 afe116ea05a78c4cdb3297ec144d69b14de34235bb6ffd3c3d6a39c995105c15; segmenty 0–17, 17–34, 34–52, 52–70, 70–76 oraz s03_a25_m2_u025_050_verify_segments.py. Przed akceptacją przypiąć skrypt i osłony. Korekta dolnej osłony rzędu 5 w E_NUTTALL; sam znak nie jest podważony przez tę różnicę.

- S03 / α=5/2 / para m=6 / [1/25,1/10]: zgłoszony `s03_a25_pair_m6_u004_010_direct.py` (mpmath 1.3.0), SHA-256 `35ceaff9b4b1d6354e4ed945f590a865336513620fc34a09aa48e57938b8d38f`, oraz `verify_s03_pair_m6_u004_010.py`; raport 50/50 i dodatnie marginesy nie zastępują przypięcia i niezależnego odtworzenia dokładnych plików. Dokładne wymierne pokrycie i nakładanie przedziałów sprawdzone osobno.

- S03 / α=5/2 / para m=6 / [1/10,1/8]: zgłoszony pakiet `s03_pair_m6_u010_0125_certificate.zip`, skrypt `s03_a25_pair_m6_u010_0125_direct.py`, log i `verify_s03_pair_m6_u010_0125.py`. Raport 20/20 komórek i dodatnie osłony; niezależnie sprawdzono dokładną arytmetykę końców, nie pełne uruchomienie. Manifest i log do przypięcia przy reprodukcji.

- S03 / para α=5/2, r=5, m=6 / [1/8,1/4]: `s03_pair_m6_u0125_025_local.py`, SHA-256 `8abc565a19b86475c2a9a7b5795aec13a586f4dbd19f9e037d5d9ed0029a41b0`, weryfikator `verify_s03_pair_m6_u0125_025.py`. Raport wykonania 58/58; niezależna weryfikacja pliku, łańcucha transportu i wykonania nieprzeprowadzona w tej kontroli.

- S03 / para α=5/2 m=6 / [1/4,1/2]: zgłoszone `s03_pair_m6_u025_050_cert.py`, `s03_pair_m6_moments_hi.py` i `verify_pair_m6_u025_050.py`; SHA-256 pakietu `a4b5a0d73526a55fa1a0bf836cc935abe2de49705940a234f940af81605f5d32`. Sprawdzono arytmetykę pokrycia, nie niezależne wykonanie załączonych plików.

- S03 / para α=5/2, r=5, m=6 / u≥1/2: zgłoszone `s03_pair_m6_ge_u05_exact.py` i log o tej samej nazwie bazowej; SHA-256 skryptu `b38525911301ba398aec5c021b73601d7cd5e688b71c742be0517bb5df4fa4bb`. Dokładna rekurencja pochodnych i transfer F01 zgodne; współczynniki i pełny skrypt nadal do niezależnego odtworzenia.

- S03 / manifest α=5/2, r=5: raport `s03_validate_complete_manifest.py` i log statyczny: zgodność SHA-256 i rozmiarów 50 plików, 287 komórek pary i 139 pełnego jądra, oba logi ogonów i świadków. Bez ponownego uruchomienia samych certyfikatów. Następne: oddzielne potwierdzenie dolnych świadków i pełnego łańcucha osłon.

- S03 / dwa dolne świadki α=5/2 r=5: zgłoszono ponowne obliczenie `s03_pair_m6_moments_hi.py`, przebieg `s03_S03_lower_witnesses.py` i kontrolę `independent_lower_recheck.py`, pakiet `S03_R_two_lower_witnesses_independent.zip`. Raport trzech wykonań i ośmiu sum plików; górne certyfikaty nie były w tym kroku uruchamiane.

- S03 / pełna suma α=5/2, m=2 / [0,1/25]: raport wykonania pakietu `S03_R_full_m2_origin_audit.zip`; kluczowa korekta `a25_two_direct_j1to4_tail_corrected.py`, osobne `independent_analytic_boundary_check.py` i `verify_rank5_structure.py`; `REPRODUCE.sh`. Podano pozytywne logi po korekcie ogona momentów. Weryfikacja całej półosi ani obu górnych certyfikatów nie wynika z tego przebiegu.

- S03 / pełna suma α=5/2 m=2 / [1/25,1/2]: zgłoszone `S03_R_m2_middle_complete.zip`, 3 skrypty oryginalne, 2 kopie z przedziałami ogonów, 5 logów, `independent_middle_verifier.py`, `REPRODUCE.sh`. Raport 139 komórek i 695 podpisów; ostre oszacowanie Cauchy’ego wymaga udokumentowania razem z reprodukcją. Nie dotyczy części nieskończonej.

- S03 / pełna suma α=5/2, m=2 / u≥1/2: raport `S03_R_full_m2_far_audit.zip`, ponowne wykonanie `original_polytransfer.py`, niezależne `independent_far_verifier.py` i SHA256SUMS. Oba przebiegi i kontrola SHA zgłoszone jako poprawne. F01 przenosi certyfikowane znaki m=0 do m=2 od dokładnego styku; bezwzględne marginesy obliczone na zwartym przedziale nie rozciągają się na całą półoś.

- S03 / para α=5/2 m=6 / start do t=1/200: zgłoszono `S03_R_pair_m6_origin_audit_20261219.zip` i `verify_origin_independent.py`. Oryginał, kopia z kierunkową osłoną ogona, niezależny weryfikator i obliczenie momentów stopnia 180 zgłoszone jako ukończone oddzielnie kodem 0. Przebieg zbiorczy przerwany limitem podczas obliczeń wysokiej dokładności; nie jest dodatkowym pełnym odtworzeniem. Kontrola SHA zgłoszona poprawna.

- S03 / para α=5/2, m=6 / [1/200,7/25]: zgłoszono `python -u s03_a25_pair_m6_eta_004_direct.py --quiet-origin` (kod 0; `PASS 83 OF 83 CELLS; SIGNED J=1..5`) i niezależny `verify_next_independent.py` (PASS). Raport wymienia pakiet `S03_R_pair_m6_eta_004_audit.zip` z logami i kontrolą SHA; odnotowanie nie oznacza publikacji pliku.

- S03 / para α=5/2, m=6 / [11/40,2/5] oraz [39/100,11/25]: 50 i 20 komórek w nowych przebiegach; zgłoszone dwa lokalne i wspólny `verify_both_independent.py`, z logami i SHA w `S03_R_pair_m6_two_segments_20261219.zip`. Archiwum odnotowane, nie opublikowane w PR.

- S03 / para α=5/2, m=6 / ostatnie dwa zwarte odcinki: 134 komórki i zgłoszone oba uruchomienia oraz `verify_last_two_independent.py`; pakiet `S03_R_pair_m6_final_two_audit_20261219.zip` (15 plików, logi, sumy SHA), `bash REPRODUCE.sh` z mpmath 1.3.0. Rejestr nie zastępuje publikacji pakietu i nie obejmuje nieskończonego odcinka.

- S03 / para α=5/2, m=6 / u≥1/2: zgłoszone ponowne wykonanie `s03_pair_m6_ge_u05_exact.py` z kodem 0 (wszystkie pięć dokładnych testów), `verify_algebra_seam.py` i kontrola SHA. Raport wymienia pakiet `S03_R_pair_m6_far_20261219.zip` z logami, weryfikatorem i `REPRODUCE.sh`. Jest to ostatni odcinek w audycie tego przykładu; wpis nie jest publikacją archiwum.

- S03 / α=4, r=4 / para od u=1/5: w raporcie `verify_alpha4_pmiddle_exact.py` i oba testy niezależne odtworzone z czystego archiwum `S03_R_alpha4_pmiddle_20261219.zip`, SHA zgodne. Źródłowego `rank/pmiddle.py` nie uruchomiono z powodu braku python-flint; zamiennik wymierny sprawdza konkretną parę przy α=4, a nie historyczny test parametryczny.

- S03 / α=4, r=4 / para m=3 na 0≤u≤1/5: raport zgłasza uruchomienie niezależnego `verify_pair_alpha4_near.py` (kod 0, 27,75 s, 134/134 komórek, 536/536 podpisów). Pakiet `S03_R_alpha4_near_m3_cert_20261219.zip` ma skrypt, log, kontroler logu i SHA; `bash REPRODUCE.sh` z mpmath 1.3.0. Wpis nie oznacza dołączenia ZIP do PR ani uruchomienia historycznego FLINT.

- S03 / α=4, r=4 / para m=2: zgłoszony PASS `verify_lower_alpha4_pair_m2.py` (11,11 s, bez dodatkowych bibliotek), pakiet `S03_R_alpha4_pair_lower_m2_20261219.zip`. Niezależna kontrola koordynatora w wymiernej arytmetyce ze skalą 10³⁴, zaokrągleniem na zewnątrz, 50 wyrazami arctan i 160 wyrazami wykładniczej także daje a₀>0, a₁>0. Pakiet źródłowy odnotowany, nie opublikowany tutaj.

- S03 / α=4, r=4 / pełna theta, m=0 na 0≤u≤1/5: zgłoszono pomyślny przebieg `verify_full_alpha4_m0_near.py` (26,93 s, kod 0) i oddzielny symboliczny test wyznaczników brzegowych. Pakiet `S03_R_alpha4_full_m0_origin_20261219.zip`: log, sumy SHA, instrukcja `bash REPRODUCE.sh` z mpmath 1.3.0 i sympy 1.14.0; nie jest opublikowany w PR. Niezależna kontrola koordynatora rozwinęła najniższe składniki determinantów przez permutacje.

- S03 / α=4, r=4 / pełna theta m=0 dla u≥1/5: zgłoszony świeży i powtórny PASS z czystego archiwum `S03_R_alpha4_full_m0_far_20261219.zip`, `verify_full_alpha4_m0_far_exact.py` (SHA-256 c03de28755c04fd7daa1fbc13083788355a0db571c54dcf1ee1d6d1e26d5a09e), z sympy 1.14.0 i dokładną arytmetyką wymierną. Stare pmiddle.py/pfar.py zatrzymały się na braku python-flint; nie są oznaczone jako wykonane. Raport odnotowany, plik ZIP nie jest załączony do PR.

## 19 grudnia, 09:50 CET — S03, pełna theta α=3/2,r=100,m=119

Archiwum `S03_R_alpha15_r100_m119_strict_witness.zip` (20 plików; SHA256 `fb693e5a1d9918cf34c9b32240a016ecaa44bc8f70cf2792da18887774fed3b4`). W niezależnym przebiegu koordynatora sprawdzono sumy z manifestu, `python verify_analytic_bounds.py` i `python validate_exact_congruence.py` z ograniczonym odczytem zapisanych dyadycznych przedziałów, mpmath 1.3.0. Wynik `STRICT_NEGATIVE_WITNESS_PROVED`, minimalny margines po kongruencji 0,99758923416, ścisły dolny moduł 10^(−4943). `REPRODUCE.sh --full` przelicza 32 panele i 1200 próbek zamiast odczytu gotowych wejść; wariant ten uruchomiono w odrębnym katalogu. Nie dotyczy trzech pozostałych świadectw.

**Pełny przebieg koordynatora:** w czystym katalogu ponownie obliczono wszystkie 32 panele i cztery segmenty Cauchy’ego, sprawdzono osłony oraz dokładną kongruencję. Proces zakończył się kodem 0 i tym samym certyfikatem; SHA256 przeliczonego Q: `0aafd7b41125b9e4f0b9984f6c855ce44ab3b30f9a1c25a1b6a714028af4a747`.

## 19 grudnia, 10:10 CET — S03, para α=3/2,r=100,m=200

Archiwum `S03_R_alpha15_r100_pair_m200_strict_witness.zip` (53 pliki, SHA256 `6e50c12b7cf1fb5336b1b4775cfbca40fb8b36360597711498e6d5ecd61be2a4`). Koordynator uruchomił sprawdzenie manifestu, rzeczywistego pokrycia 32 paneli, osłon analitycznych i dokładnej walidacji kongruencji na zapisanych przedziałach, z wynikiem `STRICT_NEGATIVE_PAIR_WITNESS_PROVED`. W osobnym katalogu uruchomiono niezależne przeliczenie wszystkich paneli od zera.

**Pełny przebieg koordynatora:** przeliczono od zera wszystkie 32 panele, tym razem bezpośrednio do M₂₀₀ również na panelach 0–9, bez plików uzupełniających. Sprawdzono osłony analityczne, ponownie dobrano kongruencję i uzyskano `STRICT_NEGATIVE_PAIR_WITNESS_PROVED`, osłonę >999/1000 i dolny moduł 10^(−22689).

**S03/R, 19 XII, 11:50.** Pakiet `certificates/s03_origin_j3_j5/`: kod SHA-256 `99eec8dc6058f98d5acd4af1581ad08bfdc1e3ef6d53f6d7db66296b52ec809a`; log oryginalny `73fb7f925650b9f50b9f490b1f26d2e82113ba86ff3696f8842a43eb1aeef47a`; dowód erraty i osłon `cc337fd87e15e887a9c86937eb4c4dfd42ac319c3d51479a8a324ac0b5f2c1f0`. Sprawdzono manifest i odtworzono wszystkie 72 panele w Pythonie, bez kopiowania wyników pośrednich. Dodatkowo `det_int_interval(2)[1] < 0` przy wykonaniu pliku przez `runpy.run_path` (wymagany podpis dla j=2 to −1).

**S03/R, 19 XII, 12:10.** Pakiet `certificates/s03_origin_j6_j12/`, pierwotne archiwum SHA-256 `c5f8f7a24aca23d9235a44d1f8548d2bb0834c38ab493a3a576f06f10748aebc`. Wszystkie pliki potwierdzone manifestem. Uruchomiono `python -u s03_t0_j6_j12_rigorous.py`, następnie `python -u verify_s03_t0_j6_j12_exact.py`; odtworzony JSON identyczny z manifestem, pełny margines >9/10 i wszystkie znaki j=6–12 przeszły. Walidator samodzielny weryfikuje kongruencję na danych, pierwszy skrypt odtwarza same osłony.

**S03/R, 19 XII, 12:30.** `certificates/s03_origin_j13_j40/`, archiwum źródłowe SHA-256 `8b479ba01a026f59dcdeff9ada3b678aa63db3f59e42b5fe47456157b67623b5`. Niezależnie uruchomiono `sh RUN.sh --regenerate`: 160 paneli ×112 węzłów, 21 sprawdzeń liczbowych osłon, manifest po regeneracji poprawny, dokładny walidator potwierdził j=13…40. Do odtworzenia wymagana jest przedziałowa arytmetyka mpmath przy całkowaniu, ale nie przy walidacji samej kongruencji.

**S03/R, 19 XII, 12:50.** Archiwum `certificates/S03_R_alpha15_m120_t0_j41_j61_strict_certificate.zip`, SHA-256 `f90f9399937e906478624385ef2666abd531f2548b21f9280e3f6996f43596ff`. Przed uruchomieniem sprawdzono manifest. `bash RUN.sh` ponownie wylicza pełną kwadraturę 104×160, Φ(0), sprawdza ścisłe stałe analityczne, kongruencję całkowitoliczbową i zgodność 79 przedziałów ze starszym pakietem. Regeneracja zachowała SHA256 wszystkich 14 plików manifestu, a dokładny log osiągnął j=61 z ubytkiem marginesu <2^−331.

**S03/R, 19 XII, 13:10.** Oryginalny ZIP `e001bb0257996cab3be7b2a5c6664d7d5acd2b9733731d15718897233ecd86ec` zgodny z wszystkimi 24 pozycjami manifestu. Do repo zapisano odchudzony, samodzielny pakiet `certificates/S03_R_alpha15_m120_t0_j62_j80_verified.zip` SHA-256 `0858a0eec99ba516c6663f9f15e70d41249bb0682d4c32656816e278e62419a3` (zachowuje kod, dane, opis i nowy manifest). `sh RUN.sh` wykonał racjonalne kontrole i niezależne odtworzenie pochodnych, a walidator dokładny potwierdził j=62…80. Oddzielnie porównano dokładne końce wszystkich 120 momentów i Φ(0) z własnym wcześniejszym replayem; są identyczne.

**S03/R, 19 XII, 13:30.** Oryginalny ZIP SHA-256 `4c5ef79e765971316ed21856720a5bd673cb97e63eb62d925f6e0c12be6c70a6`, wszystkie wpisy manifestu zweryfikowane. Samodzielny pakiet odtwarzający `certificates/S03_R_alpha15_m120_t0_j81_j100_reproduce.tgz` SHA-256 `0356bf1fd5391bad4758beab2e62186afb4dbc323dcbeea0b339b8ad5e13286a`: po rozpakowaniu `sh RUN_LOCAL.sh` generuje certyfikat i kontroluje go oddzielnie. Zweryfikowano źródłowe momenty przez dokładne porównanie z wcześniejszą rekonstrukcją, uruchomiono oryginalne kontrole oraz ponownie wygenerowano pochodne, Q i pełny certyfikat. Powtórny certyfikat SHA-256 `7b4aca15d49099da3f3722fcfd7cf21a4b562b4186c795fc5db5a45ce21cfdd3`; zapas >1−2^−282.

**S03/R, 19 XII, 13:50.** Archiwum źródłowe SHA-256 `044f9b05f1f7e79d2d6864fda7b6d5913370ac4a6fd2454aafcfb3d742dd5e4a`, wszystkie 21 pozycji manifestu przeszło, źródłowy `certificate.json` identyczny z własnym replayem j=81…100. Kod w `certificates/s03_first_positive_cell/`. W tym samym katalogu najpierw odtwórz źródłowy `certificate.json` i `moments_1_120.json` z poprzedniego pakietu t=0, a następnie uruchom `python verify_first_cell.py && python verify_budget_independent.py`. Odtworzone oba walidatory, dokładny wybór h i pełne marginesy.

**S03/R, 19 XII, 14:10.** Archiwum źródłowe SHA-256 `1ea2d98e63bdd4913115e558b710f99a9b875e6a005f0fd4bf866d9fef08ad3d`, wszystkie 40 wpisów manifestu poprawne. Zgodność `certificate.json` z własnym odtworzeniem rzędu 100 stwierdzono bajtowo. Pakiet uzupełniający `certificates/S03_R_alpha15_m120_cell_2m9_replay.tgz`, SHA-256 `e912b1198508c3ad1663d2a78522a497c81cb5e315ad9540acdde996f9bc28c4`, podaje sposób ponownej kontroli na plikach punktu 0. Sprawdzono analityczne założenia, odtworzono nowe przedziały pochodnych metodą Toucharda i dokładny budżet Taylora. Koordynator ponownie obliczył wszystkie współczynniki 0…44 dziewięcioma niezależnymi wywołaniami walidatora całkowitoliczbowego; wszystkie dokładnie zgadzają się z plikami osłon.

### 19 XII 14:30 CET — S03/R: odtworzona sąsiednia komórka [1/512,1/256]
Pakiet odtworzeniowy: `certificates/S03_R_alpha15_m120_adjacent_cell_replay.tgz`, SHA256 `7e3ae5a03a068a1b8e35550feb23f3fb535cf5102539b7c9bc74c39de8befaa5`, pierwotny pełny ZIP `b7049972f1124acb136eb3bcf54acb14cda76b5ae5858a9125c8f5165b613c5e`. Używa tych samych 120 niezależnie odtworzonych momentów i poprzednich nieprzesuniętych współczynników 0..44 (sprawdzono identyczność plików). Nowe inkluzje pochodnych 124..138 odtworzono niezależnie wzorem Toucharda/Stirlinga; ścisła osłona ogona theta n≥60 i parzystość Jacobiego obejmują cały szereg. Dokładnie odtworzono Q₁=RQ₀, współczynniki przesunięte 0..10 i stare 45..60, wszystkie z pełną arytmetyką całkowitą. Środek 3/1024, promień 1/1024, margines >0,703435 po zsumowaniu perturbacji. Wniosek obejmuje oba końce i wszystkie prefiksy 1≤j≤100 po m=120 dla pełnej theta α=3/2, ale nie resztę półosi. Instrukcja `RUN_CHECKS.sh` przyjmuje bezwzględne ścieżki do poprzednio wygenerowanych momentów/certyfikatu i do rozpakowanego pakietu komórki [0,1/512].

### 19 XII 15:10 CET — S03/R: siedem dalszych komórek [1/256,1/32]
Użyto tych samych, porównanych bajt w bajt momentów, certyfikatu w zerze, przedziałów do q=138 i osłon pierwotnych współczynników do p=60. Przedziały pochodnych q=139..178 odtworzono niezależnie metodą Toucharda/Stirlinga (wszystkie niezerowe wyniki mieszczą się w źródłowych przedziałach; reszta to dokładne zera z parzystości). Odtworzono w Pythonie 77/77 współczynników przesuniętych dla siedmiu baz i 40/40 nowych współczynników w zerze, w dokładnej arytmetyce całkowitej. Kontrola budżetów wymiernych i ośmiu styków przeszła, minimalny zapas >333637/10^6. Komórka próbna [1/32,9/256] nie przechodzi zastosowanego ograniczenia błędu (budżet ok. 2,403455); to nie kontrprzykład. Pakiet `certificates/S03_R_alpha15_m120_multicell_1_256_to_1_32_replay.tgz` (SHA256 `e0aa9353e267052a69fa812a122bae1d9ea5fca08f600ea6638e385a39953d93`. Pełny ZIP źródłowy SHA256 `df08e1f3086e1fcc7a63ae0d4d12a3973fec482269f82a296f7f36b097f206d0`). Instrukcja `RUN_REPLAY.sh` odtwarza duże macierze z poprzednich danych i sprawdza ich hashe przed użyciem. Nie dowodzi jeszcze minimalności 120 ani wyniku dla pary.

### S03/R: odtworzenie 17 komórek od 1/32 do 25/256

Pakiet: [S03_R_alpha15_m120_extension_1_32_to_25_256_replay.tgz](certificates/S03_R_alpha15_m120_extension_1_32_to_25_256_replay.tgz). SHA256 `34c0957ef8d0c24a09d6e21743dff6ae39068c118c3c75e6c4cffab0afa950ad`; źródłowy ZIP `d475b44cd0fd81cf555f71c25063b89d1711aa18d64566903ceb39fe7fafa3a1`. Wymaga odtworzonego wcześniejszego pakietu [S03_R_alpha15_m120_multicell_1_256_to_1_32_replay.tgz](certificates/S03_R_alpha15_m120_multicell_1_256_to_1_32_replay.tgz). Po wypakowaniu: `bash RUN_REPLAY.sh /ścieżka/do/odtworzonego/poprzedniego/pakietu`. Wszystkie pominięte duże bazy Q i pliki wejściowe odtworzono z R, z dokładną zgodnością SHA. Oddzielnie uruchomiono racjonalne osłony Cauchy’ego, kontrolę źródeł i Toucharda, odtworzenie GMP wszystkich użytych współczynników, wymierne budżety oraz 18 styków; pełny niezależny przebieg samego pakietu komendą zbiorczą nie był podstawą akceptacji. Bez Lean/Lake/CI.

S03 dodatek 25/256–71/512: `certificates/S03_R_alpha15_m120_extension_25_256_to_71_512_replay.tgz`, SHA256 `6ae50fcb8c7b95ba495868579bb4fe608684c7bc674094e69431ddfefab77bda`. Rozpakować i uruchomić `bash RUN_REPLAY.sh <katalog-odtworzonego-poprzedniego-pakietu>`. Sprawdzenie pełne: FULL_GMP_REGENERATION_PASS i PASS_NEW_CERTIFICATE.

S03 dodatek 71/512–145/1024: `certificates/S03_R_alpha15_m120_extension_71_512_to_145_1024_replay.tgz`, SHA256 `513e4984a94c648545c67059f9794009101c9eb8237fbd9d1cad8eaf217531ce`. Rozpakować po poprzednim pakiecie; `bash RUN_REPLAY.sh <katalog-odtworzonego-pakietu-25_256-do-71_512>` rekonstruuje dokładny wspólny plik z jego Q36 i współczynników źródłowych oraz niewielkiego transportu. Weryfikacja obejmuje twierdzenie o majorancie, trzy komórki, dokładne styki oraz ponowne GMP.

S03 dodatek 145/1024–9541/65536: `certificates/S03_R_alpha15_m120_extension_145_1024_to_9541_65536_replay.tgz`, SHA256 `3910d9aa414e4bbafec9c4545d5eaf15a79d2ee97fbabf05ce6fabc3c28d3292`. Uruchomić `bash RUN_REPLAY.sh <katalog-25_256-do-71_512> <inputs.json.gz-odtworzone-w-pakiecie-Q37> [liczba-wątków]`. Pakiet rekonstruuje dokładny kanoniczny ładunek z danych poprzednich i dwóch transformacji; sprawdzono FULL_INDEPENDENT_GMP_REGENERATION_50_OF_50_PASS.

S03 dodatek 9541–9621: `certificates/S03_R_alpha15_m120_extension_9541_to_9621_replay.tgz`, SHA256 `a2d858a0818dde7f93e92f81b702b36beda4b027b20cdfdcc50f44e75048c6f8`. Uruchomić `bash RUN_REPLAY.sh <inputs.json.gz-odtworzone-w-pakiecie-Q38-Q39> [--touchard]`. Zweryfikowano identyczny kanoniczny ładunek, majorantę, trzy komórki i styki. Opcjonalna niezależna kontrola wysokich pochodnych używa mpmath.iv.

S03 daleki ogon: `certificates/S03_R_alpha15_m120_tail_t1000_independent_proof.zip`, SHA256 `d4f7fdf1aa720bc120fd6bf9dd6874ea04ddf4e3d07a3fd9c8435f1bc8ce2985`. Po rozpakowaniu `sha256sum -c SHA256SUMS; python3 verify_exact.py` odtwarza log bajt w bajt. Plik PROOF_PL.md zawiera osłonę analityczną i dokładne przekształcenie macierzy; walidator sprawdza rachunek wykładników i tożsamości Hermite’a.

S03 próg 39: `certificates/S03_R_alpha15_m120_tail_t39_analytic_certificate.zip`, SHA256 `bed8935e5fd8d3c98946bbd88128669b28c6bddefe9d46c28da0e3db7802c001`. Rozpakować i `sha256sum -c SHA256SUMS; python3 verify_exact.py`; odtwarza log dokładnie. Dowód analityczny w PROOF_PL.md.

S03/R: `certificates/S03_R_tail_generating_27_4.zip`, SHA256 `6975e36a2379454006115df27e9e3fb56330f37f3367792017cc7eea61a9d14c`. Po rozpakowaniu `sha256sum -c SHA256SUMS` i `python3 verify_exact.py` dały zgodny bitowo log. Skończone nierówności sprawdza program, analityczna ciągła część jest w `PROOF_PL.md`.

S03/R: `certificates/S03_R_tail_phase_15_4_corrected.zip`, SHA256 `1b60865d7d0ea45c7736d310a956febdb087c8b2989c64c71646fd3e9e75539d`. Względem otrzymanego `69f58d067258664b535fa7c5934584a5e783ef9ffac76193cc304ff06caae4dd` zmieniono tylko nieścisłe zaokrąglenie w `PROOF_PL.md` i sumy. `sha256sum -c SHA256SUMS` oraz `python3 verify.py | diff -u verify.log -` zgodne; dowód analityczny przeczytany i skontrolowany.

S03/R: `certificates/S03_R_tail_rowwise_43_16_certificate.zip`, SHA256 `6c5225f7b6c46f61980817771a77773d9eb8404b61427fe4085d7e53c3f03236`; `sh RUN_FAST.sh` kończy się statusem 0, `python3 verify_exact.py | diff -u verify_exact.log -` bez różnic, 338250 wkładów kombinatorycznych. Część analityczna w `PROOF_PL.md` zweryfikowana odrębnie od logu.

S03/R, `certificates/S03_R_alpha15_m120_t1_fulltheta_100_strict_certificate.zip`, SHA256 `dae917dfa94a096b42f42b260b171e796a846a3e9ca5bbd4bebf4b0321030323`. `verify_analytic.py` odtwarza rachunek wymierny; `verify_exact.py` potwierdza 100/100 na liczbach całkowitych. `produce_strict.py` (mpmath.iv 1.3.0) odtwarza SHA256 199 przedziałów `1d55f56b1048bd5c2370b08e5b835189f1eeb92dcb7f62ebe8d87d8be0622e0e`. Czasy w logach zmienne. Dowód analityczny czytany osobno; zakres tylko `t=1`.

### S03/R: transport lokalny przy t=1
Pakiet nakładkowy [`certificates/S03_R_t1_transport_overlay.zip`](certificates/S03_R_t1_transport_overlay.zip), SHA256 `f49488d30e4abc502e4729ac32c8b74e35252a34b1a8d813fb4f9015222c3655`. Po rozpakowaniu do katalogu pakietu skopiować `sources_t1.json` i `Q_t1.json` z wcześniej odtworzonego certyfikatu punktowego w `2d2fc5fc2623b386b1e2ef5a55725813dca2a897`, następnie `sha256sum -c SHA256SUMS`, `bash RUN_REGENERATE.sh`, ponownie `sha256sum -c SHA256SUMS` oraz `python3 verify_radius_3800.py`. W pakiecie są wszystkie 137 osłon wierszowych, generator dodatkowych przedziałów (`mpmath.iv` 1.3.0), pełny rachunek kongruencji w C++/GMP i niezależna kontrola czterech przesunięć samymi liczbami całkowitymi. Przedziały bazowe i Q muszą zgadzać się bajtowo z poprzednim pakietem; testy nie zakładają znaku z przybliżonego rozkładu macierzy.

### S03/R: cztery nowe komórki lokalne
Pakiet [`certificates/S03_R_t1_five_blocks_overlay.zip`](certificates/S03_R_t1_five_blocks_overlay.zip), SHA256 `b76a316f80fddceec87c68576835b4a4dd37b245c160d3379fbf079c96927a14`. Źródłowe Q i momenty z `2d2fc5fc2623b386b1e2ef5a55725813dca2a897`; rozszerzenie pochodnych do 214 i pierwsze 136 norm z `7ec370123295fb4a534f0cee6dc1ba3fab883a42`. W katalogu pakietu wykonać `bash REPLAY.sh` po dostarczeniu pięciu plików wskazanych w REPLAY_PL.md. Odtwarza 64 nowe przedziały, 64 normy źródłowe w GMP oraz wszystkie cztery przesunięte kongruencje i sprawdza ich SHA256. Bazowych przedziałów nie liczono ponownie w tym kroku; uzgodniono ich identyczność z wcześniejszymi, odtworzonymi certyfikatami.

### S03/R: odtwarzalny certyfikat punktu t=1/2
Pakiet [`certificates/S03_R_t_half_fulltheta_cert.zip`](certificates/S03_R_t_half_fulltheta_cert.zip), SHA256 `8d26b78cab7da34f59e7aaa682e92b61f461ec7f45f8a09de7d52adf49bce7ac`. `verify_analytic.py` kontroluje stałe na ułamkach; `verify_exact.py` kontroluje 100 znaków bez numerycznej faktoryzacji. Dla pełnej powtórki skopiować `legendre_288_proposals.txt` ze źródłowego pakietu w `2d2fc5fc2623b386b1e2ef5a55725813dca2a897`; plik nie jest przesłanką ścisłości, gdyż `produce_strict.py` sprawdza osobno wszystkie nawiasy i wagi. Odtworzony SHA256 `sources_t05.json`: `2ce64a038dc90ef922fa263983345979a4ee454d4203bad38af9f53693eb7c86`. Funkcje elementarne przy generacji są oceniane z zaokrągleniem skierowanym w `mpmath.iv` 1.3.0. Dodatkowo osobna implementacja zastosowała bezpośrednie, podpisane końce przedziałów zamiast środków i promieni; zwróciła ten sam ścisły zapas dla wszystkich prefiksów.

### S03/R: odtworzenie ruchomej bazy
Pakiet [`certificates/S03_R_half_moving_basis_verified_overlay.zip`](certificates/S03_R_half_moving_basis_verified_overlay.zip), SHA256 `e6b5ac423b9d1a959e2160f282a5d7f9788dab894a3d0a347c0f6eabb7a1e6c4`. Przedziały źródłowe oraz Q pobrać z pakietu w `97ae6a62b92874d3b34c876b78e3580d5641cd74`; nie są ponownie liczone całki. Odtworzono oba bloki współczynników theta, dodatkowych 300 przedziałów, pełne 301 norm kongruencji oraz współczynniki ruchomej bazy, porównując bajtowo do wejść. Zapisy, wzory i komendy w REPLAY_PL.md. Dodatkowy walidator `verify_radius_480.py` sprawdza ułamkami ścisły zapas >3/50 dla promienia 1/480. Oryginalny zapis norm p=195,…,240 różnił się bajtowo od powtórki; w udostępnionym pakiecie użyto odtworzonych dokładnych liczb. Ścisłe testy promienia 1/512 i 1/480 wykonano ponownie na poprawionym zestawie; oba przeszły.

### S03/R — niezależna reprodukcja t=2

[Pakiet źródłowy](certificates/S03_R_t2_replay.zip), SHA256 `b266a93d96e9bc6bc9dc81563a38a6a82b4d5c1b731c32122144e739ef3df36f`; uruchomić `bash REPLAY.sh` po rozpakowaniu (Python 3.12, mpmath 1.3.0, GMP). Nie zawiera założonych momentów ani gotowego \(Q\); jedyne dane liczbowe wejściowe to propozycje dyadycznych przedziałów węzłów, sprawdzane przez znaki wielomianu i przedziałowe osłony wag. Suma SHA256 `9e227701bc5b161c445419d4421919ed1cdbc23892e31dbb079f5e2b84488365` dotyczy odtworzonych 199 wejść. Wszystkie wyjścia pierwotnego pełnego przebiegu zgodziły się z manifestem; dodatkowy generator \(Q\) przeszedł walidację znaków, ruchu i budżetu niezależnie od oryginalnej propozycji. Ścisłość danych wejściowych opiera się na skierowanej arytmetyce przedziałowej; końcowa algebra jest całkowitoliczbowa lub wymierna.

### Ponowne sprawdzenie rozszerzenia S03/R wokół t=2

Najpierw uruchomić `REPLAY.sh` z `S03_R_t2_replay.zip` (oczekiwane `REPLAY_PASS`), następnie skopiować `certificates/verify_t2_expanded.py` do katalogu rozpakowanego pakietu z odtworzonymi normami i uruchomić Pythonem 3. Oczekiwane: `EXPANDED_REPLAY_PASS: t=2 +/- 45/10^9; all 100 signed minors`. SHA256 nowego skryptu: `c31cc4b8929f5ffd2ac8b4095e3b25773b0eb24a8971e5e4f61c29a98cc36636`. Analityczne wejścia podano w dzienniku E.

### Kontrcertyfikat S03/R dla modelu kwadratowego

Po `REPLAY_PASS` z bazowego pakietu `S03_R_t2_replay.zip` umieścić skrypt `certificates/verify_t2_gaussian_obstruction.py` obok zregenerowanego `h_0_358.txt`, uruchomić Pythonem 3. Oczekiwane: `GAUSSIAN_NORM_TEST_FAIL: norm > 1.48 at t=2 (not a sign failure)`. SHA256 skryptu `d1c2d638668ee0e0ebfdf0878ff8b8c2bdc27cce7831a7d1cc628b72d6330be2`.

### Kontrola parzystego bloku S03/R

Po `REPLAY_PASS` z bazowego pakietu `S03_R_t2_replay.zip` uruchomić `certificates/verify_t2_even_block.py` obok odtworzonego `h_0_358.txt`. Oczekiwane: `EXACT_EVEN_BLOCK_INDEFINITE: det < -0.29, t=2, indices 82/84`. SHA256: `8d990f41c2d25982727a0ce1c8df0100b3b0becfba773e01719bc9eb2a4a7724`.

## 20 XII, 00:50 CET — rachunek wymierny dla rzędu 3 S03

Uruchom `python papers/alpha-publication-plan/audit/certificates/verify_s03_rank3.py`. Wynik `S03_J3_RATIONAL_PASS`, kod wyjścia 0. SHA256 `28772ac53a6b943afe5340c0c27bd8f3f18e354e40f7c94ddcc4e3b5fc664940`. Liczby sprawdzano w ułamkach dokładnych; argument analityczny (kongruencja, pochodne i legalność całkowań przez części) jest w E_NUTTALL. To kod koordynatora, nie powtórne uruchomienie pliku załączonego do rozmowy.

## 20 XII, 01:10 CET — S03, rząd 4

`python papers/alpha-publication-plan/audit/certificates/verify_s03_rank4.py` zwrócił kod 0 i `S03_J4_RATIONAL_PASS`. SHA256 `9d2689efcbc0bbb8607849a0815eeddab7b8a055ce7b6db09d7e3c40e6cd621b`. Jest to wykonany przez koordynatora rachunek ułamkowy z konserwatywną osłoną wspólnej masy; nie uruchomiono obcego załącznika. Weryfikator sprawdza stałe w udokumentowanych nierównościach, nie jest formalizacją Lean.

### ★ XLIV §6: osobna osłona liczbowa C(1/4)

[Przypięta funkcja quarter_bound](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/check_alfa_xliv_xlvi.py#L258-L314) używa osłon całkowitoliczbowych w skali 10^24, punktu 1474/1000 jako dolnego świadka i nierówności analitycznych z XLIV §6 poza zakresem siatki oraz między jej węzłami. Do samodzielnej kontroli z katalogu `papers/general-integration-regularization` tej rewizji: `python3 -B -c 'from check_alfa_xliv_xlvi import quarter_bound; quarter_bound()'`, przy dostępnych SymPy i mpmath oraz aktywnych asercjach. Oczekiwany wynik: wszystkie asercje funkcji przechodzą i pojawia się komunikat o 0.267552 < C(1/4) < 0.267553. Kod odczytano statycznie, nie wykonano. Wynik nie jest przesłanką ogólnego (44.1), a dodatnie domknięcie certyfikatu nie jest częścią audytu logicznego.

### 21 XII 16:50 CET — jawne połączenie archiwum i ★

R01: dolny i górny znak to niezależne świadectwa archiwalne; bieżący audyt nie powtarza obliczeń, a kompletność publicznego pakietu dolnego znaku nie jest potwierdzona. C01: twierdzenia 2–3 oddzielić od certyfikowanych przykładów. S03.02: przy α=3/2, r=100 archiwalne świadectwa przy 119 (pełna theta) i 200 (para) dają dolne ograniczenia. Oddzielne niezamknięte przesłanki ★: globalna wystarczalność pełnej theta przy 120 oraz pary przy 201. Nie ustalono kompletnego pakietu dla żadnej z tych dwóch górnych przesłanek; nie podajemy niezweryfikowanej komendy. Niczego nie uruchomiono.

### 21 XII, 19:50 CET · S03.03–04, przegląd bez uruchamiania

Zapis końcowy obu wcześniejszych rekonstrukcji jest przypięty w [Alfa IX, w. 249–251](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/4837113f5b06beab2f1a7f51f1e3755d38c45f67/papers/alpha-publication-plan/audit/E_NUTTALL.md#L249-L251) oraz [Alfa VIII, w. 269–271](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/4837113f5b06beab2f1a7f51f1e3755d38c45f67/papers/alpha-publication-plan/audit/E_NUTTALL.md#L269-L271). Oczekiwane minima pary i pełnego jądra to odpowiednio (6,2) i (3,0). To wcześniejsze raporty, nie nowe wykonanie. Sam wykaz lokalnych skryptów nie stanowi jednego publicznego polecenia: pierwszym brakiem są kompletne publicznie przypięte skrypty, dane i manifesty, potem polecenie dla całości każdego przykładu. ★. [kontrola 19:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/8d5a8641f415c45db7a446aa513538bb0eb4fdc4/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L612-L618)

### 21 XII, 20:10 CET · R01, dokumentacja bez wykonania

Górny świadek: [kod](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/certificate/audyt_theta_W5_integer.py), [dane](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/certificate/w5_przedzialy.txt). Dla czytelnika z katalogu głównego przypiętej rewizji: `(cd certificate && python3 audyt_theta_W5_integer.py)`. Wynik historyczny opisany w rejestrze: 51/51 komórek, 255/255 ścisłych znaków, kod wyjścia 0; nie uruchamiano teraz. Do pełnej specyfikacji brakuje przypiętej wersji środowiska. Dolny świadek nadal bez kompletnego publicznego skryptu i danych lub generatora. Oba objęte ★. [kontrola 20:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/bf97e637ec61c7cc485b7c2ed1300a2296ff1043/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L620-L626)

### 21 XII, 20:30 CET · decyzje dla R01 i S03.01/03/04

Ścisły znak przeciwny jest matematycznym wynikiem negatywnym. Niepełna półprosta lub ogon, brak pliku, przerwanie wykonania i nieustalony znak to **nierozstrzygnięte**, nie kontrprzykład. Osobno udowodnione zero na brzegu może być dopuszczalne tam, gdzie kryterium wymaga słabego znaku (np. S03.04 dla pełnej theta przy m=0); nie zastępuje ścisłości wymaganej we wnętrzu. Górny świadek potrzebuje wszystkich właściwych rzędów, dolny tylko jednego właściwego negatywnego testu. ★ i brak pełnych publicznych pakietów pozostają bez zmian; nie wykonano obliczeń. [kontrola 20:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/db3a28e3a73abb4c8fc92678029444a24a3d82a6/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L628-L634)

### 21 XII, 20:50 CET · spójność dokumentacji

R01 nadal wymaga przypięcia środowiska i kompletu dolnego świadka. Dla S03.01 historyczny wynik (4,0) odnotowano, lecz należy przypisać oddzielne źródła obu minimów, bez oznaczania całego wyniku jako obliczeniowy na podstawie samego braku wpisu. Zachowano ★ dla S03.02–04 i dotychczasowe wyniki. Niczego nie uruchomiono. [kontrola 20:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/d32004081e93d24d800db48b80fe76bb67283bf8/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L636-L642)

### 21 XII, 21:10 CET · S03.01

Dwa świadectwa dla pary (dolny m=3, górny m=4) mają ★. Pierwszy brak pakietu: publiczny przypięty kod, dane lub generator, zależności i jedna komenda; samo wcześniejsze raportowane pokrycie nie jest pakietem. Dla pełnej theta droga przez źródłowe SR₄ jest analityczna, lecz potrzebuje dokładnego odsyłacza do twierdzenia dla Φ(√t). Nie wykonano obliczeń. [kontrola 21:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/fdb00112796c55ebdd29aed0b87f3c81561b3601/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L644-L650)

### 21 XII, 21:30 CET · S03.01, zewnętrzna przesłanka ★

Wynik m=0 dla pełnej theta powołuje się na [S. Sra, v1](https://hexagonmath.org/pdf/2610.00721v1), tw. 1.1 i lemat 2.2. Transfer SR₄⇒SR₃ jest analityczny, lecz źródło używa w części zwartej rachunku przedziałowego (Assumption 1.5, dokładne operacje Python/SymPy i zaokrąglanie na zewnątrz mpmath.iv). To zewnętrzna ★; publicznie przypięte pliki i jedna komenda są sprawdzane osobno. Świadectwa pary pozostają osobnymi ★. Niczego nie uruchomiono. [kontrola 21:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/1c170aea2f32c90cdbb073c8686fdbc9a30a4d22/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L652-L658)

### 21 XII, 21:50 CET · Sra, publiczne metadane

[Przypięty katalog publikacji](https://github.com/suvrit/preprints/tree/a1ac220e7668e2ebb92a4eaba916a2ce33a7980c/preprints/csordas) zawiera artykuł, znacznik czasu i opis wersji. Nie znaleziono przypiętego kodu, danych ani jednolitej komendy dla znaków do rzędu 3. Opis znaku W₃ obejmuje część zwartą walidowaną przedziałowo oraz ogon analityczny. Nie jest potrzebna kontrola rzędu 4 ani 5 do zastosowania S03.01. Nie wykonano certyfikacji. [kontrola 21:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f4403220520b8c93af656042049462b3b5042a55/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L660-L666)

### E02.02b / C01.03 — CXCVIII: historyczny zapis trzeciego programu ★

[Źródłowy zapis wykonania](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/STATUS.md#L557-L559) i [dokładny kod](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/check_alfa_cxcvi.py) przypięto do rewizji `b14e321b874c944c2235fdbcf717af505e1e47cd` (blob kodu `b082a7391628b3ef6b2a0ec4aafc860761b42acc`). Wejścia to jedenaście przypadków w kodzie. Potrzebne Python 3 i SymPy, z aktywnymi asercjami (bez `-O` i `-OO`); dokładne wersje historyczne nieznane.

Jedna komenda dla czytelnika z katalogu głównego przypiętej rewizji po zainstalowaniu SymPy:

```bash
python3 papers/general-integration-regularization/check_alfa_cxcvi.py
```

Oczekiwane: dziesięć tożsamości symbolicznych, następnie jedenaście wierszy CXCVIII z dodatnim świadkiem na poziomie M i, gdy M>0 (w dziesięciu przypadkach), ujemnym świadkiem na M−1. Pierwszy komunikat potwierdza tylko etap tożsamości. Przejście ze świadków brzegowych na półprostą korzysta z (196.2) i (197.2), nie z samego wydruku. Audyt sprawdził treść i rekord historyczny; **nie wykonywano skryptu**. [kontrola 00:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/538fd6f86a1a0479cc283f3d8c6f3c06492d52fb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L726-L732).
