# Zależności i wersje źródeł

- Baza organizacji #243: `41334ed394b0a0d96bbcae285998b12590e9ceb9`; plan publikacji v6 `ca471ca3c16e06b274e0c71e2c909273931eda22`.
- #241: `b14e321b874c944c2235fdbcf717af505e1e47cd`; przypięte STATUS.md (`dd556075…`), AUDYT_1_8.md (`a8aa3207…`), README.md, PLAN_ABC_PO_CXCVIII.md. Notatki i wcześniejszy audyt wewnętrzny nie zastępują niezależnej akceptacji.
- #238: `968c92cada4f54321ea7af586581c687d378d01f`. #239: zachować przypiętą rewizję porównawczą `c96d397ef026bc83e88001399d850544dbe74c41`; nie wznawiać formalizacji. #240: `0b2d7fbec7609c367e77b9ad69b953a3d91742ff`; etap 72 podlega osobnej kontroli T02.
- D01: ponownie potwierdzone cztery obiekty Git z końcowej tabeli planu na `cc90e11642c088c7df70389228095200184a0dc6`. Nie zmieniono odsyłaczy w obu wersjach planu ani nie zatwierdzono treści dowodów.

## Pierwsza kolejność z planu

- N05 ← D02, N01; potrzeba znaków ścisłych i lematu o minorach. N06 ← N03, N05; nie zależy od N04.
- H04: ścieżka źródłowa (34.2) używa H01–H03 i F01. Alternatywny dowód samego istnienia, w recenzji, używa wielomianu momentowego, lokalnego siodła, kryterium XVIII §2 (Toda), ścisłego zachowania znaku i F01; nie korzysta z macierzowych H02/H03. H05 osobno dla sum skończonych i 0<α≤1.
- T04 ← N03, N04; N01+N02 dają osobno granicę ilorazu. T03 i T06 wymagają powtórzenia kontroli dla właściwych wykładników.
- C02 ← H05; C03 ← G04, a Z01 można sprawdzić bez B01 przy zadanym jawnym błędzie.

Dokładne typy i zakresy zależności rozwinąć po odtworzeniu argumentów.

- H01-a: po poprawce rozdzielić wartości wewnętrzne i zewnętrzne w osłonach fazy/prefaktora. H01-b: ustalone θ_c<1; H03 z θ→1 nie odziedziczy tych samych stałych bez nowego rachunku.

- T02: strona konieczna i strona wystarczająca mają inne wejścia; osłona 65 I §4(5) i pozostałe ograniczenia z 65 I–II są otwarte. Nie zastępować ich certyfikatem 91 współczynników z etapu 70.
- N05: logiczna redukcja opiera się na ścisłym (T_{p,m}(0)>0); słaby (SR_r) i nierówność dla minimum nie wystarczą. N02 nie jest przesłanką N05.
- G01: samodzielny dowód Cauchy’ego–Bineta i F01. Nie zależy od asymptotyk H1–H3; D02 pozostaje otwarte dla pozostałych źródeł.

- G02: Cauchy–Binet, G01 (osłona Vandermonde’a i transfer na węzły), F01 (zachowanie znaków). Brak zależności od H1–H3 lub numeryki.

- D03 (porównanie treści, nie kompilacja): przypięcie 968c92c dotyczy etapu organizacyjnego #238. Końcowy typ Deficytu I znajduje się na 65fb4a9b652ecf5000c61cc2c27257387487e2b3, w DeficitIComplexWindowActualStoppedAssemblySecondOrder.lean; osobny most do ścisłych znaków jest w DeficitISecondOrderSignBridge.lean. Granica 2 ma odrębną końcową deklarację. W odczytanym zakresie Deficytu II typy przyjmują TempoNegativeHankelWitness. Nie uruchomiono Lean.

- N04: dokładne przekształcenie pierwszej wagi i model I §§7–9, ale z promieniem i tłumieniem Tempo, perturbacja oddzielnie w d Re w>1. N03 + N04 dają dwustronną asymptotykę; N06 nadal potrzebuje tylko N03 i dyskretnego N05.
- H04: dla ustalonego 0<α<1 zgłoszono samodzielny lemat dla małych rozmiarów p≤ηm, wystarczający do istnienia w tym zakresie po niezależnej kontroli. To nie jest osłona (34.2) ani cały zakres Tw. 1.

- T06/R–A5, przypięcie `b14e321b874c944c2235fdbcf717af505e1e47cd`: w gałęzi pełnej theta α=5/4, p/q→1, δ log q→∞ i δ/ε→∞ dokładne momenty zachowują fizyczny początek x₀=0. Dla wysokiego pionu bezpośrednia osłona rzeczywistej transformaty |ℒ(a+iv)|≤C exp(qa) wraz z a=O(δ) i znormalizowaną fazą D≤−2δ log v+O(δ) daje całkowalny ogon O(q^C v^(−qδ)); V ustala się przed doborem skończonego łącznika. Na skończonej drodze koszt dojścia pochłania a/ε→∞. Przejście do niezerowości literalnego wyznacznika pozostaje zależne od geometrii XXI §2 i wejść macierzowych A1–A3. Nie jest to cały dowód (34.2); następna kontrola dotyczy ograniczonego δ/ε przy θ→1.

- T06/R–A6: dla θ→1, ε→0 i δ/ε→c∈(0,∞), z δ log q→∞, ujemny fizycznie dopuszczalny odcinek x∈[−M₀,0] znika *dokładnie* w odwróceniu Laplace’a, więc nie zmienia literalnych momentów. Na wysokich pionach w (34.4) zachowuje się koszt C(δ+ε)≤C(1+B)ε. Stałe porządkuje się jako ograniczenie B, wysokość V, M₀, próg q; końcowa osłona ma wykładnik v^(−2qδ). Niezerowość pozostaje zależna od geometrii i wejść macierzowych A1–A3. Ta kontrola nie rozlicza ε z dodatnią granicą ani pełnego (34.2).

- T06/R–A7: przy ε→ε∞>0, p/q→1, zapas rzędu δ dotyczy początku opcjonalnej homotopii gamma, nie fizycznego potencjału używanego w XXXIV §2. Dla fizycznego łuku a pozostaje oddzielone od zera, a dokładna faza różni się od odpowiedniego modelu o O(ε/L) w normie analitycznej na zwartej rurze. Dla ustalonego ε∞>0 uzyskuje się stały zapas wyjścia i skalę reszty Airy’ego O((log q)^20/q)+O((log q)^5 exp(−c q/(log q)^15)), przy wejściu (31.2) oraz wcześniejszym dopasowaniu (20.4). Warunek (35.2) dotyczy dolnej, a nie górnej osłony minimum. Brak domknięcia literalnego T wyłącznie z tej kontroli geometrycznej.

**T06/R–A8 (XXXIV §2, reżim poza XXXVI).** Z (34.3) i δ=o(ε), ε→0 wynika 1/log q ≪ δ ≪ ε ≪ 1 i θ→1; z (36.1) byłoby δ log q≤c₊, więc wcześniejsza karta nie obejmuje tego ciągu. Wykonalność parametrów: ε=(log q)⁻¹ᐟ³, δ≈(log q)⁻²ᐟ³ (odpowiednie całkowite p), L=log(qε/π), θ=1−1/((5/4)Lε). To nie jest świadek zera. Lokalne wejście zachowuje a≍ε i aL→∞. Nadal do niezależnej kontroli pozostaje jednostajność pełnej fizycznej amplitudy (31.2), w tym uwzględnienie pozostałych składników theta oraz dopasowania do (20.4); nie oznacza to obalenia ani domknięcia (34.2).

**S03/R (korekta normy macierzy):** „waga 25/4” daje bramki dla funkcji i odwrotności, ale nie osłonę końcowego operatora. Patrz [jawny kontrprzykład do implikacji](S03_PHASE_FLATTENING.md#korekta-ostatni-krok-przejścia-do-macierzy-waga-254). Karty poniżej 5/4 wymagają ponownej kontroli bezwładności; nie jest to kontrprzykład dla tezy o pełnej theta.

**T06/R–A9 (do recenzji):** wyprowadzono roboczą osłonę względną na skończonej drodze i koszt bezwzględnej całki Gaussa u⁻¹ᐟ² przy u≍ε. Niezależna recenzja lewego dojścia (w tym wszystkich wyrazów theta) trwa; (31.2), pełne (20.4) i aktualizacja fizycznego wyznacznika nie zostają tu uznane za zamknięte.

**T06/R – niezależna kontrola lewego dojścia A9.** Obszar od z₋ oraz rzeczywisty przedział od x₀ są na tej samej gałęzi, a u≥cε daje po doborze ustalonego M₀ względny koszt O(q^C exp(−c q ε)). Normalna zbieżność wynika z Re(Qexp z)≫1, więc osłona zawiera dosłowną sumę n≥2. To druga kontrola lewego dojścia; nie zastępuje pełnego (20.4), wysokich pionów ani dowodu dla fizycznego wyznacznika.

**S03/R:** niezależna karta [79/64,5/4] z wagą 10 przywraca ten odcinek; [weryfikator](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f3ca5c44ee66dda5ce66e5c4e62fc4a7837ebaac/papers/alpha-publication-plan/audit/certificates/verify_s03_b60_mixed_79_64.py). Karty z kryterium 25/4 nadal niezaliczone.

- S03/R: rozszerzona karta B₆₀ z wagą 10 [3943/3200,4007/3200], kod `3020042d5d02c3e4b633b574e816b6aa469635b9`, używa tej samej odtworzonej osłony Gamma co [79/64,5/4]. Pokrycie ciągłe od 3943/3200, bez zaliczania starych kart z wagą 25/4.

- T06/R (pełna theta, α=5/4, 1/log q ≪ δ ≪ ε ≪ 1): dwie niezależne kontrole lokalnego transferu do (20.4). Dla dokładnego f_q rozkład J=L(f_q^{-1}e^{-qφ_-}) J_f L(f_q^{-1}e^{-qφ_+}) zachowuje oba skoki L w fizycznej orientacji. Na dolnym końcu sprzęgamy całe rozwiązanie; zmiana obu półwykładników o (-1)^p się znosi. Przy ρ=(log q)^{-10}, χ≍ε, lokalne dopasowanie daje O((log q)^20/q) po osłonie amplitudy w tubie. Logarytm przy końcu obcięcia należy do L². Lem. XXIII.1: kontrakcja na skończonym konturze wymaga geometrii wszystkich bloków; dla bliskich brzegów zachować przesunięte jądro Hilberta oraz resztę C(1+ρ/(|s−t|+ρ)^2), której test Schura jest jednostajny. Nie utożsamiamy konturu błędu z nieskończonym pionem. Do osobnego sprawdzenia: jednolity zapas fazy od brzegów dysków do końców fizycznych, a następnie względna norma całej poprawki momentów od obcięcia, nie tylko małość element po elemencie. T06 pozostaje warunkowe.
- S03/R (37/32): formalny transport K_t = K_0 · exp(R_t−R_0) na generatorach daje w macierzy dla monomianu o indeksach (p,q) dokładnie S_p K_0 S_q^T; tu S_p ma wpisy sqrt(i!/(i−p)!)/10^p. Dla p,q≥2 ich iloczyn norm ≤9702/10000. Jest to poprawna implikacja warunkowa. Punktowy zapas i dostępne przedziały w czasie wymagają niezależnego odtworzenia. Do sprawdzenia w proponowanej osłonie [183/160,187/160]: promień G 3/25 nie obejmuje a+2H=93/400 przy a=1/80 i H=11/100; potrzebna większa zweryfikowana domena albo inny dowód normy po podstawieniu. Nie zaliczono nowego pokrycia.

- T06/R, gałąź δ≪ε: XXI §2 daje dokładne T=i√(v²−b²) oraz Re M≥c_V a na całym [b,V], przez dodatnią część 2/(Rw), nieujemny model całkowy i błąd O_V(ε/log q). Stąd przez całkowanie Re φ≤−c_V a(v−b)^(3/2), także na wyjściu z dysku Airy'ego. Osłona dotyczy ustalonego V. Aktualizacja pełnej macierzy z (23.3), (34.4) i XXXI §1: B_q=sup|K_q|=O(1) przy ustalonym odstępie od K, τ_q=||μ∞||_TV=O_N(q^−N) po wybraniu V przed M₀. W L²(d|μ∞|) norma HS ≤B_q τ_q, rozkład AB=(M°)^−1ΔM i BA=T_q przenosi odwracalność, a Hadamard sumuje wszystkie stopnie wyznacznika, z błędem względnym O(B_q τ_q). Nie przyjmujemy znaku z samej niezerowości; niezależna kontrola dalszego pionu i połączenia z kotwicą w toku.
- S03/R: potwierdzona naprawa [9/8,19/16], paczka `01193bb58c302c03f3ed61b4558d68b34a3c7598`. Dysk G promienia 3/25 służy tylko do translacji w t; następnie podstawienie odbywa się w skończonej algebrze, z dokładnym ogonem w t, nie z szeregiem geometrycznym przy a+2H. Zapisy 00:30 o konieczności większej domeny były pytaniem do recenzji i nie stanowią stwierdzonej luki w skończonym rachunku.

- S03/R: po dodatkowym certyfikacie `c5da9301e279a46b3f8239ce78f434aa22f8c86f` (wymierne przesunięcie jetów), [9/8,19/16] łączy się ze ścisłym ogonem od 3943/3200 przez [231/200,239/200] oraz [477/400,493/400]. Aktualne pokrycie ciągłe od 9/8; nie zaliczono kart poniżej. Wcześniejsze wpisy o luce między 19/16 i 3943/3200 to stan historyczny.

- 21 XII, 16:30 CET: G03 na zwartej karcie nie implikuje osłony dokładnej transformaty na granicach parametrów. H03 wymaga dalszych osłon (21.4) poza sprawdzonym zakresem T05 i H03.04. C03.05 jest sprawdzeniem interpretacji stałych L₀,D, nie brakującym oszacowaniem Q_in/Q_out ani algorytmem C4–C5. [Recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md).

- 21 XII, 17:10 CET: G03.01a–b (CCIV, XLIX z V=0) nie zależą od nierozliczonej wyższej osłony dla V>0. W H04 pierwszym brakującym wejściem pozostaje pełne (31.2) w rurze c_V a. W G04.02 zredukowano zadanie do zgodności odcięcia i kompletnej osłony jądra/miary w jednej normalizacji. [Recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md).

- 21 XII, 17:30 CET: H04.02a zamyka skończoną osłonę (31.2) przy źródłowej geometrii i aL→∞; osobne są wysokie piony (31.3) i względny transfer macierzowy. G04.02: równość pełnych momentów nie implikuje równości M°; zmiana odcięcia wymaga jednego odniesienia albo jawnej osłony różnicy. G03.03 pozostaje zależne od (21.3), (21.5) i podpisanego mianownika; dowód z jedną wagą jest odrębny. N02 nie zależy od N03/N04. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f1ba890a26e76efdd31e81b172888a47a8dcb87f/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f256be1644624188f9427a9c2c3702b42e83ae13/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L556-L562).
