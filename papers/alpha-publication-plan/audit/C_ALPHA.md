# Tor C · dziennik

Pierwsze zadanie: **T01**. Recenzent: **B**. Stan: pierwsze zadanie dostarczone w zwykłym Chat Pro, najwyższy dostępny poziom. Wynik i recenzja nie są jeszcze zatwierdzone.

## T01 · $0<\alpha<1/2$

$A=r/L$, $c=-2\mathcal C(\alpha)/\alpha$. XLIV i LII–LIV. Sprawdzić dodatniość i skończoność maksimum, wzrost indeksu wybranej wagi oraz błąd reszty dla pełnego szeregu.

## T02 · $\alpha=1/2$

$A=r/(LW)$, $c=\sqrt{2}\,\pi-4$. W [etapie 72](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0b2d7fbec7609c367e77b9ad69b953a3d91742ff/papers/sra-linear-bound/deficit-72/Sra_etap72.md) prześledzić przesłanki etapów 66–76, zmianę $n=r-1$, czynniki 2 i 4 i koszt zaokrąglenia. Wykluczyć użycie wniosku etapu 72 jako jego własnej przesłanki.

## T03 · $1/2<\alpha<1$

$A=r/(LW)$, $c=-2/\alpha$. XXXV–XXXVIII. Wykazać pierwszy niecałkowity wyraz z indeksem 2, sprawdzić (35.2), (36.7)–(36.8), deformację XXXVII i oba znaki w (38.6). Odwrócić znak z (38.1).

## T04 · $\alpha=1$

$A=r/L$, $c=2$. Złożyć N03 i N04 z tą samą definicją $r$. N02 zamyka samą granicę ilorazu, bez współczynnika deficytu.

## T05 · $\alpha>1$, $2\alpha$ całkowite

$A=r/L$, $c=(2+\pi(\alpha-1))/\alpha$. W XXI i XXV po H03 zweryfikować analityczność pełnej sumy przy zerze, dodatniość wiodących współczynników i odstęp wag. Oddzielnie przejść przypadki $3/2$ i $2$. Pary składników przy $3/2$ nie obejmuje ten sam argument.

## T06 · $\alpha>1$, $2\alpha$ niecałkowite

$A=r/(LW)$, $c=-2/\alpha$. Zastosować narzędzia T03 po ponownej kontroli zakresów XXXV–XXXVIII dla większej potęgi. Uzasadnić (35.2) i osłony w pobliżu zera. Sprawdzić przykład $5/4$ bez założenia jednostajności względem wykładnika.

## G03 · Jedna waga i sumy

CCIV, XLIX, XXVI–XXXII, LXIII–LXVI, XXXIV i XLI. Wykazać oddzielnie przypadek zera, redukcję pierwiastków dla $V=0$ i $V>0$, oba kierunki granicy 1 oraz wpływ drugiego składnika na granicę 2. Kontrolować granicę przy ustalonej dodatniej wadze. Sprawdzić świadek braku minimum dla sumy dwóch zwykłych funkcji wykładniczych.

## G04 · Przejście krytyczne

XLVII, L. Dla stałej sumy skończonej wyprowadzić jednostajny błąd (47.1) po obu stronach $1-2/\pi$, jednoznaczność przecięcia z (47.7) i szerokość okna. Sprawdzić remis i rozróżnić przecięcie progów od skoku minimum.

### T01 · Jeden niezależny krok koordynatora, przed recenzją

Niech N(v) będzie licznikiem w definicji 𝒞(α) z planu, a F(v)=N(v)/v. Mamy N(0)=0. Dla pierwszego składnika 2cosh(v)arctan(exp(−v)) pochodne w zerze wynoszą −1 oraz π/2, ponieważ pochodna arctan(exp(−v)) to −1/(2cosh v). Dla drugiego składnika (π/2)exp(−(1−α)v)cosh(v)^α są to odpowiednio −(π/2)(1−α) oraz (π/2)[(1−α)²+α]. Stąd F(0+)=(π/2)(1−α)−1 i F′(0+)=πα(1−α)/4>0. Z kolei dla v→∞ pierwszy składnik N(v) dąży do 1, drugi do 0, gdyż 2α−1<0. Zatem F(v)→0 od wartości dodatnich. Istnieje wartość większa równocześnie od F(0+) i od 0; przez oba limity i ciągłość maksimum jest dodatnie, skończone i osiągane dla v>0. To nie daje unikalności maksymalizatora ani żadnej z dwóch stron asymptotyki Δ. Status T01 nie zmienia się.

### T01 · pierwsze wyprowadzenie przekazane do recenzji

Oba kierunki zgłoszono z różnymi zależnościami: górna osłona nadwyżki wymaga kontroli wszystkich wag, dolna wymaga rosnącego indeksu, zaokrąglenia rzędu oraz przeciwnych znaków przy tych samych parametrach. Osobno stoją: istnienie dodatniego maksimum, rozdzielenie pełnej sumy przed wyjściem poza pas zbieżności, odwracalność i pełna reszta wyznacznika. Recenzja ma sprawdzić analityczne przesłanki, nie sam dodatni współczynnik. Żadnego kierunku asymptotyki nie zaakceptowano na tym etapie.


### T02 · rozdzielenie obu stron, $\alpha=1/2$

Pierwsze odtworzenie na rewizji #240 wyprowadza konieczną stronę (górną granicę deficytu) poprzez świadectwo przy $t=0$, bez zakładania skończoności minimum. Druga strona wciąż korzysta z jednostajnych osłon 65 I–II. Pierwszy jawny punkt do ponownego dowodu: 65 I §4(5), przy ograniczonym parametrze siodła. Przy krytycznym parametrze kontur dochodzi do $\lvert\Im\sqrt Q\rvert=\pi/2$; przesunięcie na niższą wartość przywraca dodatni odstęp pierwszego rzędu. Nie wolno uznać przeciwnego kierunku na podstawie przejścia przez brzeg zbieżności. Obliczenie $c_*=\pi\sqrt2-4$ oraz kontrola 91 wymiernych współczynników Bernsteina w etapie 70 nie rozstrzygają brakującej nierówności. Pełne T02 nie jest zatwierdzone.

### T02 · przedstawiona poprawka i jej kontrola

Dla 65 I §4(5) przedstawiono osłonę po dokładnej zamianie zmiennej i sumowaniu dolnych granic na całych komórkach; zgłoszony margines 0,0043534 przewyższa wymagane 0,002. Poproszono o samodzielnie odtwarzalny plik/pseudokod z zaokrągleniami i pełnym pokryciem. Do tego czasu osłona pozostaje w recenzji. Dalszy niezależny obowiązek: §5(6), a potem pozostałe przesłanki 65 I i II. Nie przyjmujemy pełnego T02 na podstawie pojedynczego rachunku.

### T02 · kroki częściowe

Otrzymano zamknięty weryfikator całkowitoliczbowy 65 I §4(5) i odrębne pokrycie dla §5(6). Nie przyjmujemy całego T02: dalsza nierówność fazowa I §7(8) poza małym kątem i propagacja przez rekurencję nadal otwarte. Odtworzenie kodu przez koordynatora śledzone osobno.

### T02 · uzupełnienie części I
Niezależne wyprowadzenie (8) i propagacja w §§10–15 zgłoszone z certyfikatem przedziałowym; nie utożsamiamy tego z audytem całości etapu 72. W trakcie są części II–III i osobna kontrola arytmetyki §7(8).

### T02 · część II, mały koniec
Odtworzono analityczną jednostajność przy Z=m/(πe^(4√t))→0 ze wspólnym progiem; na zwartym [Z_*,96] nadal trzeba powtórzyć osłony przedziałowe II §4(2) i dalsze. Dolna osłona deficytu z etapu 72 jest warunkowa i nie zastępuje przeciwnej nierówności.

### T02 · replika części II do recenzji

Zgłoszono odtworzenie na poszczególnych komórkach i z zaokrągleniem zewnętrznym. Dla D trzeba zachować wspólną komórkę parametru h w logarytmie i w ℓ(h): iloraz ma osłonę 280234031105424/2^48 < 0,997. Osłona pasa dla D to 441634237168783/2^48 < 1,569. Kontrola szeregów współrzędnych obejmuje 2001 komórek. Zgłoszone złożenie: z ujemnego świadka dla r−k′ wynika Δ(r)≤Δ(r−k′)+2k′, a z obu osłon Δ∼(√2π−4)r/(log r log log r). Do akceptacji nadal potrzebna niezależna kontrola relacji z wcześniej zapisanymi wejściami I §7(8), 91 współczynnikami i osłoną całego pasma Fouriera. Nie uznano samego raportu repliki za drugi przebieg.

### T02 · niezależna kontrola częściowa

Drugi przebieg odtworzył wszystkie 91 wymiernych współczynników Bernsteina, a osobno sprawdził wspólną siatkę II §4(2), bez łączenia z niezależnymi ekstremami. Dolny sygnał pełnej thety w paśmie odtworzono z sumowalnym ogonem, dla wszystkich dużych rzędów, nie na podciągu. Nie odtworzono całego ciągłego certyfikatu F>10^−4 w I §7(8) ani operatorowo-transformatowego przejścia do F13. Status REVIEW, nie VERIFIED.

### T03 · pierwszy świadek lokalny i próg

Dla ustalonego 1/2<α<1 planowana skala Δ_α=−(2/α+o(1))r/(log r log log r). Ujemny T_{3,0}(t) blisko zera wynika z pierwszej ułamkowej potęgi t^{2α} z ujemnym współczynnikiem, po Φ′(0)=0 i Φ″(0)<0. Analiza znaku skoku i maksimum odtwarza skalę s≈ε/log(1/ε), ale nie wystarcza do kontroli wszystkich rozmiarów i całej półosi. Pierwsze konkretne wejście do domknięcia: (36.8) jednostajnie na konturze i rurce, także na pionach, potem odwracalność i pochodne jądra (36.9), transfer (37.1) i (38.6).

### T02–T03 · kolejne redukcje po recenzji

T02: odtworzono algebraiczne normy → (T02.10) → F13 i zachowanie −h₀ log 2. Brakuje jednostajnego (U) dla współczynników B_i, D_i i pochodnych H+ na pełnym T=A^{1/5}, nie tylko T=64(log A)², oraz osłony wzrostu (7.1) na powiększonym prostokącie dla budowy aproksymanty. I §7(8) pozostaje oddzielną repliką.

T03: (36.8) odtworzono w krytycznej skali z geometrią XIX §2, kontrolą pionów, rurki i zbieżności pełnej thety. Przy zastosowaniu XXIII.1–2, na tej samej macierzy i odcięciu otrzymano nieosobliwość odniesienia oraz K_q(u,u)=−(1+o(1))/u². Następny krok to dokładny transfer XXXVII (37.1), dwie deformacje i wariacja reszty, następnie znaki w (38.6).

### T02–T03 · 18 grudnia, dalsza recenzja

T02: zakończona niezależna replika I §7(8), patrz REPRODUCIBILITY. Na rosnącym czasie T=A^(1/5) potwierdzono rozmiar zmian parametrów, dopuszczalny zakres indeksów i pierwszorzędowe anulowanie w kontrakcji operatora (1−2δ_a/a+O(a⁻²)). Lokalna osłona krytycznego fragmentu aθ∈[1/10,π/(2√2)] nie daje globalnej (U). Do recenzji pozostaje ta sama nierówność fazowa G_θ≥(τ−1)f_θ(1/2)+κ/a² na pozostałych fragmentach III §§10–15 i etapu 70 §10, łącznie z legalnością pełnego theta i amplitudą na niezwartych drogach. (7.1) i F13 pozostają warunkowe.

T03: na tym samym odcięciu XXXVI odtworzono orientację i rzeczywistą miarę skoku (37.1). W krytycznym zakresie Z≤(log q)^C, przy osłonach XXXVI i XXIII, dostajemy 1+(-1)^p Z_θ+O(q^(-1/12)), z górną osłoną Z_θ i zgodną wartością w zerze. Redukcja Fredholma kontroluje wyrazy ≥2 przez odejmowanie bliskich wierszy i wariację zewnętrzną. To nie ustala znaku mianownika: następne są XXXVIII §4 na całej półosi, θ→1 i obie strony całkowitego progu.

### T02–T03 · osłony globalne i dokładny próg

T02: w kontroli poza zakresem krytycznym aθ∈[1/10,y₀] odtworzono ścisłą fazę i legalność pełnej theta. Dla θ≥a^(-1/8) dostajemy wykładniczo duże Re X i silny zanik ogona; dla θ<a^(-1/8) wystarcza Re X≥c/a i osłona pełnej amplitudy O(a^(5/2)). Jej logarytm nie zużywa fazy rzędu m/a². Całe (U), F13 i (7.1) wymagają osobnej kontroli złączenia bloków w lemacie kontrakcji, nie tylko oszacowania na jednym bloku.

T03: recenzja XXXVIII §4 odtwarza przeniesienie znaku od θ=1/2 do 0 przy nieosobliwości XX.2 oraz oba kierunki (38.7), w tym wybór nieparzystego p i kontrolę zaokrąglenia. Nadal nie traktować jako dowodu niezależnego od XXIII.1–2 na zbliżających się brzegach i wyjściach ani (34.2) na małych rozmiarach. Przy θ→1 rachunek s/ε→0 i qs→∞ nie zastępuje kontroli wysokich pionów.

### 18 grudnia · kontrakcja i operator Cauchy’ego

T02: kontrakcja 1−δ_a/a jest blokowa, nie globalna. Liczba bloków O(a² log m), między blokami strata wielomianowa; składanie daje log normy odwrotności O(a² log²m). Do H+ i (U) nadal potrzebne są źródłowe (22) dla starego rozwiązania i 1/Z_i na ruchomych dyskach, rzeczywista geometria ich zawierania oraz mała pierwsza zmiana (18). (7.1) dodatkowo wymaga wejść widmowo-aproksymacyjnych. T03: przy konkretnych regularnych kartach i skoku z XX odtworzono jednolitą normę XXIII.1 przez rozdzielenie styku (operator Carlemana) i zbliżających się banków (oscylujące jądro + reszta Schura). Na wyjściach trójkątny skok anuluje pierwszą kolumnę; koszt jądra w XXIII.2 pozostaje d^(-3/2) przed pochodnymi. Pozostają rzeczywisty mały skok i dopasowanie Airy’ego w XX.2 oraz piony z XXXIV.

### T02 i T03 · dwa oddzielne wejścia

T02: model na ruchomym dysku używa u=τh_i=i/m, nie h_i. Reszta podstawienia O(a^(−2)+m^(−1)) i ścisłe zawieranie dysków zachowują poprawkę pierwszego rzędu w odwrotności. Kluczowy element: dla |z|≤r≤π/2 mamy Re exp(−z)≥max(1−r,0). Dla r≤1 minimum na brzegu jest przy z=r: pochodna względem kąta ma znak sin(φ−r sin φ)≥0; dla 1≤r≤π/2 wystarcza cos(Im z)≥0. Kontrola (22) używa bazowego O(a^(−2)) z pomocniczej 100-blokowej kontrakcji III i etapu 70; (18) jest odrębną osłoną deformacji, nie wynika z (22).

T03: tożsamość kolumn Airy’ego Y₀+Y₁+Y₂=0 daje cztery skoki, przy dopasowaniu czynnik (qρ²)^(−1) oraz ρ^(−1/2)exp(−cqχρ^(3/2)). Przy ρ=log^(−10)q i χ≥c/log q mamy qχρ^(3/2)≥cq/log^16q. Odtworzenie XX.2 pozostaje względem globalnej geometrii XIX/XXI, (36.8) i osłon transformaty XXXVI. Na wysokim pionie przy θ→1 wykładnik −cqε√v daje całkowalność przy qs→∞, ale znaku dla małych p i całego (34.2) nie zaliczono.

### T04 · VERIFIED: przypadek α=1

Na cc90e116 sprawdzono zgodność zapisu N03 i N04: przesunięcie aₙ=(log n)/2 zamienia X(t) w n²X(t), a czynnik n⁻¹ᐟ²e^(aₙ) jest równy 1. Ten sam operator ogonowy, ten sam maksymalny rozmiar r i ta sama konwencja słabego znaku. Z dodatnich węzłów do nieujemnych przechodzi się przez ciągłość; N03 dostarcza ścisłego znaku także na brzegu, N04 wystarczy jeden ujemny świadek w t>0. W normalizacji momentów znak potęg (−d) znika, ponieważ łączny wykładnik to rząd p(p−1), parzysty.

Dla dowolnego η>0 przyjęte N03 i N04 ograniczają Δ_r z obu stron przez 2r/(L_r+1±η). Mianowniki są ostatecznie dodatnie, a N03 daje Δ_r>0. Po odwróceniu 2r/Δ_r=L_r+1+o(1); ponieważ (L_r+1)/log r→1, mamy Δ_r/(r/log r)→2. Samo m(r)/r→2 mówi jedynie Δ_r=o(r); np. Δ_r=floor(a r/log r) daje dowolne a>0 przy tej samej granicy. To zamknięcie T04, nie nowy audyt całej analizy siodeł ani formalizacja Lean.

### T05 · osobne przesłanki przy α=3/2

Pełna theta: z Poissona parzysta holomorficzna Φ(v)=(g″(v)−g(v))/16 ma wyłącznie potęgi v^(2j); podstawienie v=t^(3/2) daje zbieżny szereg potęg t^(3j). Dla pary Φ₁₂′(0)=−Σ_(n≥3)Φₙ′(0)>0: w każdej pominiętej pochodnej pojawia się wielomian −8x²+30x−15 przy x≥9π, ściśle ujemny. Para ma niezerowy składnik t^(3/2) i nie spełnia przesłanki analityczności XXV.1. Parametry B=log 4, B₃=log 9, c*=1+π/4 dają warunkową stałą (4+π)/3. Przy a<0 zachować wyraz od ujemnego a w XXIV (24.1); lokalny zapas fazowy ce³ nie jest osłoną całego nieskończonego ogona. H03/H1 (pochodne progu) i H2 (znak odniesienia i pełny test tej samej trójki m,p,t) pozostają otwarte; dodatkowego brzegowego H3 nie trzeba włączać do podstawowej asymptotyki.

### G03 · skalarna redukcja pierwiastków i jej granica

Dla k=1 odtworzono faktoryzację f=R(A)g i jednokrotne usunięcie przy prostym zerze 1/Γ. Dla V>0 i d=r−m równanie H=d(log(d/a)−1)+m log(V/d)=0 ma unikalny pierwiastek μ w sprawdzanym zakresie, gdyż H_m=−2log d+log(aV)+m/d<0 dla 0≤m≤0.55r i dużego r, a znaki na końcach są przeciwne. To monotoniczność lokalna, nie do m=r: testować wyłącznie zaokrąglone μ±C, dalej używać monotoniczności regularności znakowej po całkowaniu. Osłony wielokolumnowe (49.4), (49.10)–(49.12) pozostają wymagane. Górny kierunek granicy 1 dla jednej dodatniej wagi przy k≥2 używa jednostajności na fizycznej deformacji XXXI–XXXII; dolna redukcja tej przesłanki nie potrzebuje.

### T05 · α=2: oddzielny rachunek i dokładne strojenie

Pełna i skrócona theta po podstawieniu t² są analityczne i mają wspólne momenty odniesienia oraz prefaktory duetu dla tych samych m,p,t. Cała (25.7) kontroluje normalną zbieżność szeregu, lecz przy lewym brzegu Q może być rzędu ε², więc nie daje sama wykładniczo małego błędu. W krytycznej karcie zysk trzeciej wagi względem drugiej ma skalę ε³, koszt wyjścia O(ε⁴); brakuje niezależnej pełnej wariacji na Γ₃, C∞, B₁, B₂ oraz ścisłego zewnętrznego znaku (21.3) przy θ→1. Rachunek stałej daje warunkowo 1+π/2; (25.4) o różnicy ≤2 nie wynika z samej małości reszty.

W skrócie argumentu trzeba poprawić kolejność wyboru fazy i zaokrąglenia. Literalny XXI §6 najpierw bierze wspólne liniowe trafienie y₀∈[Me,Y+Me), następnie m=floor(X−2y₀+1−C₆e), a dopiero dla tego całkowitego m dostraja rzeczywisty y w |y−y₀|≤C₅e korzystając z ∂_yΘ<−B. Tak skorygowany argument zachowuje dokładne trafienie i daje ujemny znak z (21.5), o ile przyjąć H1–H2. Nie zakładać zachowania dokładnej fazy wybranej przed zaokrągleniem.

### T06 · α=5/4, lokalna analiza przy zerze

Parzystość pełnego jądra prowadzi w (35.2) do pierwszego niezerowego skoku z wykładnikiem μ=2α=5/2; z aktywnego odcinka otrzymuje się czynnik Γ(7/2). Dla Y=exp(Lζ^(5/4)) granica Re Y≥1 z (35.3) nie musi zachodzić blisko krótkiego ujemnego brzegu. Na paraboli x=(v+i dε)², ζ=θ+(1−θ)x, z Re ζ<0 natychmiast wynika v<dε i θ≤d²ε², więc |ζ|=O(ε²) i Re Y≥1/2 dla dużego L. Dla całego bliskiego obszaru wystarcza osłona ogona przy Re Y≥1/2, przez wyłączenie pierwszej wagi i sumowanie n⁴ exp(−π(n²−n₀²)/2). Wynik lokalny i wyłącznie dla ustalonego α. Do sprawdzenia: faza i całkowita wariacja poza głównym segmentem XXXVII, wejście macierzowe i (38.6) jednostajnie, małe p oraz końcowy transfer do obu stron minimum.

### T06 · środkowa droga i odrębny warunek dla θ→1

Na zwartym X∈[X_m,X_c] odtworzono fazę XXXVI (36.2),(36.4): dla l≥l_X funkcja (U(l)+X)/l maleje (pochodna (2X_l−1−X)/l²<0); w l_X obowiązuje ścisły zapas. Dla 1≤l≤l_X przesunięcie u w prawo o H₁ε wykorzystuje nachylenie X−X_l<0 poza już osłoniętym końcem. Łącznik do wyższej paraboli zachowuje nierówność fazową, ponieważ zwiększa Y przy v≥0. Wariacja wszystkich miar nadal wymaga rzeczywistych ogonów (36.7)–(36.8). Dla θ→1 punkt startu −M₀ jest w dziedzinie pełnej funkcji, a skok znika; nie wystarcza jednak całkowalność v^(−2qs). Trzeba dodatkowo e^(−cqε) na obu wysokich pionach i właściwą osłonę łączników pełnej transformaty oraz odrębny dodatni znak dalekiego ogona. Dla małych p pozostało wejście (34.2) dla pełnej sumy. Nie uznano (38.6) ani klasyfikacji za bezwarunkowe.

### T06 · zewnętrzny pion w odciętej domenie

Dla ustalonego α=5/4 i A(t)<C₀q, przy wejściu geometrycznym XXI §2, zachowano normalną zbieżność na z=σ±iω. Łączny zanik pochodzi z v/(1+σ_+)^(1/5)+exp(σ)≥c√v: albo exp(σ)≥√v, albo σ≤½log v i wystarcza pierwszy wyraz. Uzyskano osłonę v^(−2qδ)exp(−cqε√v) na wysokiej drodze oraz exp(−cqε) na fizycznych łącznikach po wyborze V przed M₀, następnie θ₁ i q. Poziome odcinki służące homologii można usunąć dla ustalonego q przed granicą asymptotyczną. Wniosek nie dotyczy A(t)≥C₀q, więc nie zamyka dodatniego znaku odniesienia. Do odtworzenia odrębny daleki ogon i zgodność C₀, oraz małe p.

### T06 · domknięcie dalekiego ogona dla pełnej theta

Z XVIII §2 i skali z=4k t^(k−1)(v−t), k=5/4, mamy −(log f)''(0)≥A(t)/2 dla dużego t. Na ustalonym dysku pełna theta ma pierwszą wagę razy 1+O(1/A); względny ogon n≥2 jest wykładniczy, więc od logarytmu dostaje się jednostajne współczynniki z R=1/8 i K=2. Dla p≤q, A(t)≥10⁶q spełnia 4√(p/N)≤4√(2/10⁶)<1/80, czyli kryterium Tody; daje wszystkie ścisłe znaki na tej samej półosi. Dla h,h',…,h^(p−1) znak wyznacznika z ostatnim węzłem v>t wynika z uogólnionego Rolle’a i granicy v↓t; całka ostatniego wiersza daje po przesunięciu podpisany wrońskian Ih (dwa znaki (−1)^(j−1) się kasują). Iteracja do m=2q zachowuje ten sam próg. Punkt A(t)=C₀q jest włączony, a na pozostałym obszarze wypukłość daje A(t)/q≥ε exp(−1/ε)≥ε−1, więc ε≤C₀+1. Nie jest to dowód znaku na obszarze A(t)<C₀q ani całego (38.6). Następna kontrola: porównanie (34.2) z niezależnym argumentem XVIII §2 (wielomian P(z), p≤ηm, włącznie z t=0) i jednolita granica z właściwą kartą.

### T06 · małe rozmiary przed progiem (34.2)

Odtworzono z XVIII §2 dla α=5/4, pełnej theta, wielomian P(z)=∫_t^∞(v−t−uz)^(m−1)f(v)dv, którego pochodne do rzędu m−1 są dokładnie skalowanymi pochodnymi I^mf, także w t=0. Przy b<1 wypukłość sprowadza do ogona; przy b≥1 siodło i logarytm P na stałym dysku dają krzywiznę N porównywalną z m. Toda wtedy obejmuje wszystkie p≤ηm. Ten dowód nie przenosi znaku z małego p na duży p; dla znaku odniesienia działa oddzielny transport tylko na spójnej dziedzinie nieosobliwości. Brak w (34.2) zwężony do ηm<p≤q−C_f′q/log q, A(t)<C₀q. Osłona dla δ/ε→0 nie rozstrzyga tego samego L_A i reszty deformacji przy δ/ε→c>0 lub δ/ε→∞.

### T06 · (34.2), 0<lim δ/ε<∞

W ustalonym zwartym przedziale δ/ε⊂(0,∞) pełne równanie końców XXI §2 zastępuje rozwinięcie tylko dla ε→0. Odtworzono wejścia do dopasowania L_A: zapas kąta, wspólną rurę i osłonę amplitudy pełnej theta oraz kandydacką resztę Airy’ego O((log q)^20/q). Do wniosku det M/det M°=1+o(1) nadal wchodzą niezerowość M° i jądro XX.2/XXIII. Nie ekstrapolować stałych do δ/ε→∞, który wymaga oddzielnej kontroli, ani nie utożsamiać lokalnego wykluczenia zer z całym (34.2).

### T06 · ostatni reżim δ/ε→∞

Przy A(t)<C₀q i δ/ε→∞ zakończenia mają a=2δ+O(ε), b oddzielone od zera w rozpatrywanym zakresie p. Wystarcza fizyczne x₀=0; pełną transformatę deformuje się bez wielomianu przesuniętego początku. Odtworzono osłony amplitudy, kąt ≥cδ, i resztę pionów exp(−cqδ). Na powrocie do pełnego wyznacznika przy wejściach XX.2/XXIII użyto sumy majorant Hadamarda, co daje det M/det M°=1+o(1), nie samą kontrolę pojedynczego momentu. Nie oznacza niezależnego zatwierdzenia wspólnej nieosobliwości M° i globalnego łuku XXI §2. Do tego potrzebna jest kontrola dokładnie tego samego p,q,t w trzech reżimach, przed przejściem do znaku całej (34.2).

### T06 · zastosowanie XX.2/XXIII i dokładny brak przy θ=0

W dowodzie przez sprzeczność jednego C_f′ nie trzeba budować jednego konturu dla wszystkich limitów δ/ε; wolno wybrać kartę po wydzieleniu podciągu, ale wszystkie części jednego rozkładu momentów muszą używać identycznego p,q,t i normalizacji. XX.2 z XXIII.2 wystarcza przy literalnych wejściach do skoku i początku pionu, bez absolutnej dolnej osłony det M°. Kluczowy test pozostały w (11): przy θ=0 oraz δ/ε→∞ trzeba dopasować nieuzupełnioną pełną transformatę XXXIV. Nie można powołać XXI (21.4) z pochodnymi brzegowymi przy α=5/4. Dopiero niezależna kontrola tego przypadku pozwala zaliczyć złożenie (34.2).

### T06 · literalna amplituda w granicy δ/ε→∞, θ=0

Odtworzono dopasowanie (11) dla nieuzupełnionej pełnej transformaty z początkiem w x=0 bez pochodnych brzegowych. Rura h=c_h a i kandydackie ‖f_q−f₀‖/h=O(q^(−1/5) L^(C+1))=o(1) względem geometrii XXI §2. To nie obejmuje θ>0 i nie dowodzi lematu XX.2.

### T06 · małe θ, aktualna faza

Odpowiedź rozszerza dopasowanie do ciągów θ→0 przy δ/ε→∞, pod warunkiem literalnej regularności kart XXI §2. Trzyma x=0 w niedeformowanej części i liczy fazę i prefaktor przy aktualnym θ; L(θ)−L(0)=O(θ) samo nie wystarcza po przemnożeniu wykładnika przez qε. Nie zmienia to warunkowego statusu globalnego znaku.

### T06 · granica θ_* wewnątrz (0,1)

Lokalne dopasowanie dokładnej transformaty odtworzono przy θ→θ_*∈(0,1), warunkowo względem geometrii XXI i lematu XX.2/XXIII. Nie przenosi się ono do θ→1, bo x_-=[(1−ξ)^(4/5)−θ]/(1−θ) opuszcza fizyczny przedział. Dla θ→1 oraz δ/ε→∞ trzeba oddzielnie skontrolować początek z_- = −h_*/ε i x(z_-)=1−h_*+o(1).

### T06 · ruchomy początek przy θ→1

Dla δ/ε→∞, przy regularności K z XXI §2, wybór z_- = −h_*/ε daje x_-→1−h_*. Odtworzono zaniki odcinka fizycznego i łącznika, zachowano pełną thetę i prefaktor, uzyskano kandydackie ‖f_q−f₀‖/h+E_q/d=o(1) na wspólnej rurze. Pozostaje złożenie na dokładnej macierzy i wszystkie globalne osłony, nie sam lokalny model.

### T06 · dokładna macierz i pierwszy globalny brak

Bromwich dla n=m−i−j≥2 eliminuje sztuczny odcinek x<0 i daje tę samą macierz do dodatniego wspólnego czynnika i diagonalnej kongruencji. W rozwinięciu aktualizacji każdy czynnik e^(q(2G−ℓ)) w mierze znosi dwa czynniki normalizujące jego wiersza i kolumny; Hadamard i j! dają zbieżną osłonę j^(j/2) (C‖μ‖)^j/j! bez dodatkowego czynnika p. Deformacja korzysta z całego W_F na obu częściach. Warunkowe pozostają odwracalność, jednostajna geometria XXIII dla całego dokładnego łuku i jego przedłużeń oraz normy jądra/reszty. Lokalna karta przy p/q→1 nie rozstrzyga dopuszczalnych podciągów z granicą p/q<1.

### T06 · geometria na zwartych zakresach λ<1

Z literalnego XIX (19.2) dla x≥a₀>0, 0≤y<b₀ mamy Re M₀≥2x/(R|w|²), Im M₀≤0, podczas gdy Re T₀≥√(b₀²−y²), Im T₀≥0 (prawa gałąź pierwiastka). Wobec tego Re(T₀M₀)≥2x√(b₀²−y²)/(R|w|²), bez odejmowania konkurencyjnych oszacowań. Brzeg pionu ma Re φ<0 przed końcem, na prawo faza rośnie do +∞; stąd jeden wykres, dodatni zapas normalny w środku i kontrola cięciwy. Przy λ w zwartym podzbiorze (0,1) a₀,b₀ są od dołu ograniczone, więc recenzja przenosi geometrię na dokładny model przez kontrolowaną perturbację V_q i końców z XXI. Nie rozciąga tej kontroli do λ→1 i nie rozstrzyga małego skoku ani całego wniosku.

### T06 · reżim λ→1

Z równań modelowych a₀∼2(ε+δ), b₀→2, gdy ε,δ=1−λ→0. Graniczna faza na prawym brzegu pionowego cięcia ma ujemną część rzeczywistą przed końcem, co pozwala oddzielić środkową kartę od w=0 i zachować stały zapas normalny i cięciwę mimo a→0. Dla dodatniej granicy ε końce nie degenerują. Nie należy utożsamiać tego zapasu z zapasem wyjść χ≳a, który może maleć. Wniosek korzysta z analitycznego przeniesienia dokładnego potencjału i właściwej gałęzi z XIX/XXI. Następny obowiązek: jednostajna norma w dokładnym konturze i bilans XX.2/XXIII, z jawnie malejącym χ.

### T06 · bilans małego skoku po degeneracji

Przy H=log q, χ,h≳H⁻¹, ρ=H⁻¹⁰, d=H⁻⁸ mamy qχρ^(3/2)≳q/H¹⁶. Wobec tego E_q≲H²⁰/q+H⁵exp(−cq/H¹⁶), a nawet z osłoną operatora O(ρ⁻²) iloczyn jest o(1). Podzielenie przez d kosztuje tylko H⁸. To sprawdza budżet na danych geometrycznych, nie samo przejście od dokładnej macierzy do jednorodnego problemu brzegowego ani dopasowanie obu modeli Airy’ego.

### T06 · jednorodny problem brzegowy dokładnej macierzy

Niezerowy wektor jądra daje wielomian stopnia <p; zanik jego transformaty Cauchy’ego wynika z ortogonalności do 1,w,…,w^(p−1). Po normalizacji i wstawieniu modeli Airy’ego raport dostaje jednorodną równoważną postać R_−=C_−(R_− E), więc ‖C_−‖‖E‖∞<1 eliminuje rozwiązanie bez wcześniejszego istnienia wielomianów monicznych. Pozostają do zastosowania na dokładnej reszcie jądro dla p,p−1 oraz końcowy znak (34.2).

### T06 · niekołowe jądro dokładnej macierzy

Stopień p: wektor współczynników monicznego P_p wyznacza odwracalna dokładna M°. Stopień ≤p−1: pomocniczy wielomian otrzymuje się z ostatniego wektora jednostkowego przez tę samą odwrotność, bez przyjmowania niezerowości bloku p−1. Wzór jądra jest zgodny z tożsamością reprodukcji. Warunkowo wobec XXIII.2 i ważonej wariacji reszty aktualizacja daje det(M^phys)/det(M°)=1+o(1). To nie wyznacza podpisu samej M°: trzeba ustalić legalne połączenie ze znakiem wzorcowym oraz kompletność reżimów (34.2).

### T06 · podpis fizycznego wyznacznika

Dla ustalonych całkowitych p,q znak wzorcowy jest w t_c(q) z A(t_c)=C₀q. Do każdego badanego t prowadzi droga ciągłości tego samego T_{p,2q}(t), również do t=0. Jeśli wcześniejsze osłony wykluczają zero w całym odcinku, znak nie może się zmienić. Nie potrzeba ciągłej rodziny pomocniczych M° ani osobnego podpisu dla modeli z różnymi początkami transformaty. Przesłanka niezerowości nadal zależy od analitycznej osłony wszystkich reżimów.

### T06 · analityczne wejście przy θ→1 i δ/ε→0

Raport odtwarza amplitudę z błędem O(q^(-1/5)(log q)^B) i znormalizowaną wariację obu pełnych pionów ≤exp(−cqε). Na poziomej deformacji pozostawia w wykładniku dwa tłumiki: v/(1+s₊) i e^s. Z podziału s₊≥(log v)/2 albo mniej wynika ich dolna osłona c√v+ce^s. Po dodaniu pionowego łącznika, pełnej normalizacji |w|^(−2q) i osłonie fazy z (34.4) zostaje czynnik v^(−2qδ); jego całka jest skończona i pokrywa pełną resztę, gdy qδ→∞. Wymaga dokładnych danych geometrycznych K, G_q i XXIII, a stałe wybiera się w kolejności V, M₀, q. Nie zalicza pozostałych reżimów, w szczególności θ→0.

### T06 · θ→0, δ/ε→∞, włącznie z t=0

Raport zachowuje jeden początek fizyczny x₀=0 i jeden zespolony łącznik, po odcięciu rzeczywistego początku. Na nieograniczonych pionach dodatniość rzeczywistej pełnej theta daje |ℒ_F(a±iv)|≤ℒ_F(a)≤Cq^B exp(C₁qδ). Z (34.4) po pełnej normalizacji otrzymuje się dla v≥V stałego zanik exp(−cqδ)v^(−qδ). To daje pełną wariację obu pionów ≤exp(−c′qδ), także w granicznym t=0; nie potrzeba różniczkowania po t na początku. Dopasowanie amplitudy nadal zależy od wejścia siodłowego i geometrii dokładnego łuku.

### T06 · pośrednia relacja δ/ε w zwartym przedziale

W reżimie θ→1, δ/ε∈[c_−,c_+]⊂(0,∞) raport trzyma ten sam wiersz i fazę przy obu końcach. Otrzymuje dla obu pionów znormalizowane tłumienie exp(−2qε)v^(−qδ) przy jednej wysokości V niezależnej od późniejszego M₀, a więc wariację ≤exp(−qε). To nie wymaga normy odwrotności M°. Pozostaje udowodnienie lokalnego (7) dla dokładnej nieuzupełnionej transformaty na całym skończonym konturze i rurze z tym samym ustalonym M₀.

### T06 · zamknięcie pośredniego lokalnego wejścia (7)

W pośrednim reżimie δ/ε∈[c_−,c_+] przy θ→1 raport zachowuje jeden początek i M₀, sprawdza domenę zbieżności pełnej theta oraz η_q/h→0 dla wspólnej rury. Na nakładkach górna i dolna formuła reprezentują tę samą holomorficzną amplitudę; nie dochodzi osobny wkład. Wraz z poprzednim budżetem pionów zamyka to wejście analityczne tego reżimu przy dokładnej geometrii XXIII, nie pełne (34.2).

### T06 · zwarty środek θ i δ/ε→∞

Przy θ w zwartym podprzedziale (0,1) raport otrzymuje η_q/h→0 z jednym początkiem konturu i kosztem a⁻¹ᐟ² w osłonie Gaussa. Na pionach |ℒ_F(a+iv)|≤ℒ_F(a); z zewnętrzną fazą D_q≤−2δ log v+O(δ+ε) daje to TV≤exp(−cqδ). Są to wejścia skalarne przy dokładnej geometrii i jednostajnej regularności zewnętrznej fazy, nie cały dowód (34.2).

### T06 · ruchomy początek w ostatnim reżimie

Dla θ→1 i δ/ε→∞ raport odtwarza legalność deformacji pełnej theta i dokładną lokalną amplitudę od z_-=-h_*/ε. Przy dokładnej geometrii Σ zachowano człony 2x_j² i −3x_j, z pierwszym prefaktorem f_(9/4) i korektą −3 f_(5/4)/(2qε); reszta wraz z korektą daje f_q−f₀=o(h) na wspólnej rurze. Nie obejmuje wysokich pionów w tym reżimie ani końcowego podpisu (34.2).

### T06 · wysokie piony w ostatnim reżimie

Przy θ→1, δ/ε→∞ raport zachowuje fizyczny x₀=0, dokładną wagę w⁻²ᑫ i regularną konstrukcję G_q. Przy jednej dużej stałej wysokości V ważona całka na obu pionach ma budżet e^(−cqδ); całkowalność wykorzystuje qδ>1, a zaniedbywalność prefaktora qδ≫log q. Nie deformuje się ponownie przez x=0. Wniosek dla tego wejścia, nie automatycznie dla końcowego (34.2).

### T06 · złożenie przez podciągi i kotwica

Dla k=5/4 raport pokrywa wszystkie reżimy i przenosi znak ciągłością tej samej rzeczywistej macierzy z punktem πe^(4t^(5/4))=C₀q, przy wcześniejszych wejściach XX.2/XXIII. Pierwsza zależność do osobnego audytu to jednostajny ścisły znak ogona dla rosnącego p,q w XVIII §2. Złożenie pozostaje warunkowe i nie jest klasyfikacją dowolnego k.

### T06 · jednostajna kotwica ogonowa

Dla pełnej theta k=5/4 raport buduje jeden dysk, na którym pierwszy składnik wyodrębnia się z niezerowym czynnikiem pozostałej sumy, a lokalna krzywizna spełnia N_s≈πexp(4s^(5/4)). Następnie stosuje indukcję Tody z majorantą dwóch szeregów i zachowanie ścisłych znaków przez całkowanie. Wskazany zakres to p≤q. Do kontroli pozostaje literalna indukcja współczynnikowa (dwa przesunięcia, dodatnia gałąź) oraz porównanie zakresu p/q z (34.2).

### T06 · sprawdzenie dwóch przesunięć majoranty

Przy wejściach N_s≥A_s/2 i współczynnikowej osłonie a₁−1 przez P₀=Kz/(R−z), dodatnia gałąź P=P₀(z+σ/(1−P)) ma nieujemne współczynniki; monotoniczna iteracja jest ograniczona przez 1/2 na mniejszym wspólnym obszarze. Tożsamość P_σ=P_z/(1−P) pozwala ograniczyć b_(j+1) po d_j, a a_(j+1)−1 po dodatkowym d_j; znak następnego τ następuje przed użyciem jego logarytmu. Suma przesunięć <4√(p/N_s), więc C₀>512(1+2K)²/R² wystarcza w p≤q obejmującym (34.2). Odrębnie sprawdzamy dokładny dysk wejściowy dla pełnej theta i przyłączenie do (34.2); nie ma zmiany statusu całego T06.

### T06 · literalny dysk i krzywizna wejściowa dla pełnej theta

Dla s≥1 i z=5s^(1/4)(t−s) główna gałąź potęgi jest legalna w |z|≤1/4; dla Z_s=πexp(4t^(5/4)) zachodzi Re Z_s≥A_s/2. Po wyłączeniu pierwszej wagi osłona obejmuje czynnik −3/(2Z_s) i cały ogon n≥2, więc pozostały czynnik ma logarytm na wspólnym dysku. Nierówność Cauchy’ego daje N_s≥A_s/2 oraz K=4, R=1/8 w majorancie. W połączeniu z indukcją daje kotwicę dla początkowego jądra. Odrębnie trzeba zidentyfikować tę samą rzeczywistą macierz po 2q całkowaniach i przeniesienie do (34.2).

### T06 · ścisła kotwica tej samej macierzy

Skalowanie lokalnego argumentu jest dodatnie i nie zmienia podpisu. Wyznacznik mieszany z j−1 wierszami pochodnych w u i wierszem wartości w v>u ma ścisły podpis z własności Czebyszewa. Po scałkowaniu ostatniego wiersza jego przesunięcie na początek i zmiana znaków pozostałych wierszy wzajemnie się znoszą. Indukcja przez 2q całkowań daje ścisły znak wszystkich j≤p≤q bez nowej stałej. Zapis fizycznych wpisów jako momentów z (2q−i−j−1)! zachowuje znak: czynniki (−1)^(i+j) w wierszach i kolumnach mają iloczyn 1. Dodatniość w kotwicy A(s_q)=C₀q dotyczy zatem tej samej macierzy (34.2), nie jej modelu. Niezerowość poza ogonem pozostaje odrębna.

### T06 · złożenie niezerowości i pierwsze wejście XXIII

Pokrycie przez podciągi i budżet operatorowy dają niezerowość modelu oraz fizycznej macierzy warunkowo na wcześniejszych dwóch wejściach. Pierwsze to holomorficzna osłona dokładnej nieuzupełnionej transformaty f_q−f₀=o(h_q) na jednej wspólnej rurze dla łuku, obu skończonych wyjść i ich połączeń (XXIII §1 pkt 2), a drugie to kontrola pierwszej kolumny i obcięć w XXIII.2. Nie wynikają z samej klasyfikacji podciągów. Cel następnego audytu: pierwsza niedostatecznie wyjaśniona zakładka przy θ→1, δ/ε→∞.

### T06 · wspólna skalarna zakładka w ostatnim reżimie

Dla k=5/4, θ→1 i δ/ε→∞ raport odtwarza jedną gałąź dokładnego siodła i jedną rurę h_q=κa_q przy połączeniu łuku i skończonego wyjścia; uwzględnia pełną theta, składnik korekcyjny −3x_n oraz rzeczywisty początek i łącznik. Błąd f_q−f_(9/4)=o(h_q) i ograniczoność modelu oraz odwrotności przenoszą się przez sprzężenie. Nie zastępuje to niezależnego operatorowego wejścia XXIII.2 z osłoną pierwszej kolumny przy obcięciach.

## 19 grudnia, 09:30 CET — T06, warunkowa kolumna przy obcięciach

Na obu lokalnych dyskach dokładny skok E(s)n(s)=0 pozwala podstawić [n(w)−n(s)]/(s−w) pod całkę z R_- E. Przedłużenie tego ilorazu i jego pochodnej przez przekątną daje wspólną osłonę kolumny i pochodnej na obu pionach, jeśli ||R_- E||₁≤C E_q i pozostała część drogi jest oddzielona; sprzężenie i różnicowanie wyznacznika kolumn nie wprowadzają kosztu na przekątnej. Przesłanki małego skoku, geometrii i odwracalności nie wynikają z tego argumentu; konieczna niezależna kontrola bez powoływania się na (34.2).

## 19 grudnia, 09:50 CET — T06, norma małego skoku

W skończonym problemie przy przyjętych osłonach geometrii i skoku (20.4), wystarcza ||C₋||≤Cρ^(−2), ponieważ ρ^(−2)E_q→0. Problem jednorodny z hipotetycznego wektora zerowego macierzy sprowadza się do kontrakcji w L²; logarytmy przy otwartych końcach są tam dopuszczalne. Dopiero po wykluczeniu wektora zerowego rozwiązanie znormalizowane daje ||R₋−I||₂=O(ρ^(−2)E_q), a Hölder ||R₋E||₁≤C(E_q+ρ^(−2)E_q²). Nie stosowano (34.2) jako założenia. Trwa kontrola dokładnej identyczności macierzy i aktualizacji o zewnętrzną miarę.

## 19 grudnia, 10:10 CET — T06, literalna aktualizacja

Dla θ→1, δ/ε→∞ zachowano dokładną identyfikację fizycznego Hankla z pełną macierzą momentów po diagonalnej kongruencji, na tym samym początku x₀=0. Dodanie dwóch odciętych pionów do M° prowadzi do dokładnego szeregu minory × miara. Przy (34.4), osłonie XXIII.2 i niesingularności M°, Hadamard daje iloraz det M_full / det M° =1+O(exp(−cqδ)) jednostajnie w p. To przenosi niezerowość na prawdziwą macierz w tym reżimie. Tym samym nie ustala znaku bez przeniesienia od kotwicy po rzeczywistej ciągłej rodzinie p,q.

## 19 grudnia, 10:30 CET — T06, przeniesienie znaku

Kotwica i punkt badany należą do jednej fizycznej rodziny pełnej theta dla stałych całkowitych p,q. Zmiana legalnego x₀ nie zmienia momentów. Przeniesienie znaku przez ciągłość działa po wykluczeniu zer; samo δ/ε→∞ nie obejmuje ε porównywalnego z δ, ani reżimu δ/ε→0. Pokrycie podciągami nie wymaga zszycia pomocniczych macierzy, ale każda klasa graniczna musi mieć własne jednostajne wykluczenie zer. W kolejnym kroku sprawdzana literalna strefa przejściowa ε~δ.

## 19 grudnia, 10:50 CET — T06, strefa porównywalnych parametrów

Dla δ/2≤ε≤2δ źródłowy algorytm J₀,J₁→A→K→Σ daje wspólny kontur i zapas χ w skali a. Przy jednym M₀ można legalnie deformować pełną theta z x₀=−M₀, uzyskując η_q=o(h_q) na wspólnej rurze. Przy osłonach XX.2 i XXIII.2/34.4 norma małego skoku i zewnętrzna TV e^(−cqδ) dają niesingularność rzeczywistej macierzy. Nie rozciągać na δ/ε→0 bez jego osobnego argumentu.

## 19 grudnia, 11:10 CET — T06, reżim δ/ε→0

Przy δL→∞ literalna deformacja pełnej theta z tym samym x₀=−M₀ zachowuje gałąź 5/4. Na pionie początkowym pracuje −qaM₀, a na odcinku poziomym −cqε√v; wspólna TV zewnętrzna jest ≤exp(−cqε), mimo zaniku δ/ε. Na części skończonej η_q=o(h_q) wynika z wejścia siodłowego i a≈ε≳1/L. Stąd warunkowo względem XX.2, XXIII i (34.4) niezerowość dokładnej macierzy w tej klasie. Do osobnej kontroli pełne zestawienie klas, w tym δL ograniczone i skończone granice stosunku poza [1/2,2].

**G03/T06/R, 19 XII, 11:30.** Dla G03 pierwszy dodatkowy podciąg wymagający niezależnej kontroli to 2η<p/q≤1−σ i ε→0 (XXI (21.4), XXI §4 i obcięcie XXIV). W T06 zaprzeczenie egzystencjalnej (34.2) pozwala wybrać δ log q→∞; nie trzeba pokrywać ograniczonego δ log q dla z góry narzuconej stałej. Nadal należy odtworzyć jednoczesną osłonę w tubie i zewnętrzną normę wariacji dla δ/ε w dowolnym ustalonym zwartym podprzedziale (0,∞), bez zmiany fizycznych p,q.

**G03/T06/R, 19 XII, 11:50.** Dla G03 przy δ≤−σ biegunowe obcięcie J i czynnik v^(−2σq) dają wykładniczą osłonę wysokich wyjść w XXI §4; przed przyjęciem danego podciągu trzeba sprawdzić analityczność i osłonę dokładnej wagi na tym samym zwartym łuku. Dla T06 rozszerzenie zwartego pasma 0<c_-≤δ/ε≤c_+ używa p/q≥2η z literalnej redukcji XXXIV; bez tej przesłanki b≥b_*>0 nie wynika (p=1). Stałe V,M_0 oraz promień κa zależą od krańców, a oczekiwany zewnętrzny błąd pozostaje wykładniczy w qε. Pozostaje kontrola, czy to i wyniki innych reżimów mają wszystkie przesłanki na dokładnej macierzy (34.2).

**G03/T06/R, 19 XII, 12:10.** G03: obcięcie J i wspólny prefaktor łączą zwartą wagę z wysokimi wyjściami XXI §4 dla λ≤1−σ nawet przy θ→1, według kontroli toru A. Pozostaje jednolita odwracalność M° z XX.2/XXIII dla tego przedziału. T06: dokładne osłony skalarne dla pięciu typów podciągów po wyłączeniu małych rang; literalna (34.2) nadal korzysta z XVIII §2 dla 1≤p≤2ηq i całej półosi oraz z wcześniej opisanych wejść geometryczno-operatorowych. Sprawdzenie ogonowe XVIII §2 nie załatwia t=0.

**G03/T06/R, 19 XII, 12:30.** G03: dla λ∈[2η,1−σ], ε→0, zwartość końców i zapas kątowy dają normę skoku O((log q)^20/q); równanie jednorodne z wektora jądra M° ma kontrakcję L², z dokładnym prefaktorem i bez założenia niezerowości pełnej macierzy. Nie pokrywa to λ∞∈(1,2). T06: w XVIII §2 dla n=2q−1 dokładny wielomian całkowy przenosi podpisane znaki bez różniczkowania pełnej theta w punkcie rozgałęzienia. Dla małych b wystarcza wcześniejszy ogonowy Toda. Dla b≥1 poza siodłem działa globalna osłona pełnego szeregu i zanik wykładniczy; tylko lokalnie używa się wiodącego składnika. Krzywizna wielomianu jest ≥n/3 i można wybrać wspólne η. Zostaje niezależna kontrola operatorowa całego (34.2).

**G03/T06/R, 19 XII, 12:50.** G03: dla 1<λ∞<2 i ε→0 odtworzono wariant XXXI.1 z rzeczywistym obcięciem i bezwzględnym tłumieniem radialnych ogonów, zbudowany dla ustalonej jednowagowej rodziny XL.1; następny przypadek to ε∞>0. T06: końce zachowują niezerowy współczynnik Airy’ego z −Im M(A)≥c, nawet gdy maleje kąt χ≳ε+δ. Przy ρ=(log q)^−10 norma Cauchy’ego O(ρ^−2) wystarcza do małości operatora O((log q)^40/q+(log q)^25 exp(−cq/(log q)^16)) przy znanym dopasowaniu dokładnej amplitudy. Nie przesądza samodzielnie o (34.2).

**G03/T06/R, 19 XII, 13:10.** Tor G03 odtworzył dla 1<λ∞<2, ε∞>0 przejście przez lewy łącznik z deformacją wyłącznie całkowitej jednowagowej funkcji i tym samym prefaktorem Q_L. Warunkowy zapas na wyjściach e^(−cq) nie obejmuje λ→2. Tor T06 odtworzył łańcuch niesprzeczny: kotwica Tody, małe rangi, wykluczenie zer pięcioma reżimami, mały skok dla M°, dokładna aktualizacja, ciągłość znaku. Nadal należy sprawdzić jednoczesną jednostajność dokładnej amplitudy i G_q w tej samej tubie; nie podnosimy statusu pełnego (34.2).

**G03/T06/R, 19 XII, 13:30.** W G03 przy λ→2 i ε→0 sprawdzono skalarną kontrolę końców (39.2)–(39.9) oraz obcięcie i łącznik (40.3)–(40.5). Pozostaje globalna norma Cauchy’ego na wszystkich parach części konturu XL §3 przy b→0, i dopasowanie skoku na promieniu b^12. W T06 wspólne h=κa daje |A−A_model|=o(h) i η_q=o(h) przy dokładnej fazie; zastąpienie e^(qG_q) wykładnikiem modelowym nie jest dopuszczalne. Nadal niezależnie kontrolujemy literalne założenia regularności XXI §2.

**G03/T06/R, 19 XII, 13:50.** G03: przy b→0 odtworzono osłony z pierścieniami i kartą Airy’ego o promieniu b^12. Koszt Cauchy’ego O(b^−13) i skok O(b^−C(q^−1+e^(−cqb^18))) dają kontrakcję przy b≳(log q)^−1/2, w granicach użytych danych konturu. Pozostała niezależna kontrola końcowego złożenia XL.1, w tym λ→2 przy ε oddzielonym od zera. T06: dokładne równania końców i dodatni kąt χ≍a potwierdzone lokalnie; nadal sprawdzamy globalną regularność środkowego łuku K_q poza dyskami końców.

**G03/T06/R, 19 XII, 14:10.** G03: brak nowej degeneracji w (λ∞,ε∞)=(2,e) przy e>0; przedłużenie wymierne zachowuje momenty również dla λ_q>2. Złożenie XL.1 warunkowe, do końcowej kontroli ścisła kotwica XXV §3 i zgodność źródłowych przesłanek. T06: na stałym środkowym odcinku między dyskami końców literalny łuk jest unikalną kontynuacją K_0, z jednostajną krzywizną i dolną granicą gradientu. Tej stałej nie wolno zachować do okręgów o malejącym promieniu, gdzie gradient ma skalę √ρ. Następna kontrola dotyczy tego szwu.

### 19 XII 14:30 CET — G03/R i T06/R
G03: dla pojedynczej wagi, ustalonego całkowitego k≥2, XXV §3 daje znak dla t z A(t)≥C₀r, łącznie z progiem, w każdym rozmiarze p≤r. Pierwotny znak korzysta z jednostajnej krzywizny i kryterium Tody; po każdym całkowaniu zachowuje go ścisły znak confluentnego wyznacznika układu Czebyszewa pod całką. Próg nie zależy od m, więc pokrywa literalny poziom m_r z XL.1. Nie jest to wykluczenie zer poniżej progu ani zamknięcie G03.

T06: w dokładnej karcie Airy’ego (ζ) brzegi ζ=−x±i√3ρ_q/2 łączą się z |ζ|=ρ_q pod z góry ustalonymi kątami. Fazowy zysk ma skalę cρ_q√(x+ρ_q), nie stałą pochodną do samego końca. To daje lokalną geometrię i tłumienie na brzegach przy kontroli karty; dopasowanie P_A N⁻¹ i jego prefaktory oraz dodatkowy górny skok w pełnym złożeniu pozostają w niezależnej kontroli.

### 19 XII 14:50 CET — G03/R (XL §2) i T06/R (20.4)
G03: kontrola łącznika w reżimie ρ=π−arg w→0 daje znormalizowany wkład O(exp(−cqh)) po zachowaniu dokładnego Q_L oraz Gaussowskiego prefaktora. Jest warunkowa na (39.9) i lokalnej geometrii XXXIX; osłony Szegő na sąsiednich kartach XL §3 pozostają do osobnej kontroli.

T06: na |L_{A,q}|=ρ_q Airy ma względną resztę O((qρ_q^{3/2})⁻¹), a złożona koniugacja kosztuje O(ρ_q⁻¹ᐟ²) po dokładnym skasowaniu potęg q przed normowaniem. Drugi skok daje O(ρ_q⁻¹ᐟ² exp(−cqχ_qρ_q^{3/2})) pod warunkiem osłony całego ruchomego klina, nie tylko kierunku stycznego. Badamy przeniesienie na literalny wyznacznik (34.2); nie awansuje całej tezy.

### 19 XII 15:10 CET — G03/R i T06/R
G03: zakładki jednego ramienia korzystają z tego samego czynnika Szegő; porównanie gałęzi górnej i dolnej nie wymaga logarytmu przez ujemną oś. Osłona wielomianowa b^−C jest warunkowa na normie dokładnej amplitudy na pełnej rurze b^6. Sama norma na łuku nie daje jednostajnej pochodnej Cauchy’ego; weryfikujemy źródło tej przesłanki.

T06: mała norma skoku wraz z właściwą klasą L² wiersza i brakiem residuów daje nieosobliwość M°, a nie od razu M_full. Algebra tożsamości aktualizacji i identyfikacja fizycznego wyznacznika na tym samym m,p są rozliczone bez odwołania do (34.2). Dalsza implikacja potrzebuje mieszanego oszacowania K_q na całych zewnętrznych drogach, zwłaszcza na końcach odcięcia, ścisłej reprezentacji zdeformowanych momentów i małej wariacji. Ciągłość i kotwica dodatnia są potrzebne dopiero do znaku.

### 19 XII 15:30 CET — G03/R i T06/R
G03: z przesunięcia siodła i końców łącznika o O(b^6), zapasu fazy (40.5) i ponownego centrowania wynika kandydat na jednostajną normę H∞ na rurze; Cauchy na mniejszej rurze daje błąd pochodnej O(b^−6(qε)^−1/5)=o(1) przy stosowanych ograniczeniach. To pozostaje lokalną implikacją, nie samodzielnym domknięciem XL.1.

T06: tożsamość E_q(s)n(s)=0 zastępuje groźny iloraz Cauchy’ego ograniczonym ilorazem różnicowym i pozwala kontrolować pochodną, przekątną oraz pary końców odcięcia w tej samej aktualizacji. Odtworzenie zależy od normy skoku i dokładnego modelu Szegő. Całe przejście do pełnej macierzy nadal wymaga małej wariacji na zewnętrznych pionach (XXXIV).

### 2026-12-19 15:50 CET — T06, skalarna wariacja na pionach

Jeżeli na literalnych pionach obowiązuje D_q(a±iv)≤−2δ log v+C(δ+ε), całka ∫_V^∞ v^(−2qδ)dv=V^(1−2qδ)/(2qδ−1) daje zanik przy qδ→∞. Dla δ/ε→∞ rzeczywista dodatnia waga daje |ℒ(a+iv)|≤ℒ(a). Dla ograniczonego δ/ε proponowana deformacja całej theta na z=s±iω daje koszt −c qε√v z e^s+v/(1+s₊)^(1/5)≳√v; ogon po n≥2 jest zbieżny jednostajnie tam, gdzie U=Qe^s cosω≥1, i daje ≤Ce^(−3U) względnie wobec osłony pierwszej wagi. Jest to sprawdzenie warunkowe: trzeba niezależnie odtworzyć osłonę regularnej części fazy na całym pionie i w reżimie x₀=−M₀ rozliczyć zgodność tego odcięcia z pełną fizyczną transformatą na tych samych t,m,p. Z samej scalarnej kontroli nie wynika jeszcze aktualizacja pełnego wyznacznika. T06 pozostaje CONDITIONAL.

### 2026-12-19 16:10 CET — T06, jednostajność pionu aż do nieskończoności

Dla regularnej fazy R=G−λ Log w argument przez zwartą miarę skoku ma postać R(w)=∫log(1−s/w)dν(s). Przy rzeczywiście zrealizowanej reprezentacji bez dodatkowych reszt i zgodności kart końcowych, osłony C¹ łuku oraz gęstości z czynnikiem √(1−u²) dają |R_q(w)−R₀(w)|≤C(δ+ε)/|w| na całym pionie. W modelu R₀(iv) ma zerową część rzeczywistą dla |v|>2; przy końcu rozłożenie log(A−s(u))=log(1−u)+log J(u) ujawnia całkowalny czynnik. Wniosek (34.4) daje nieobciętą osłonę pionową przy jawnych wejściach źródłowych. Nadal należy skleić x₀=−M₀ z literalną fizyczną aktualizacją i sprawdzić osłony pozostałej dokładnej perturbacji.

### 2026-12-19 16:33 CET — T06: odcięcie ujemne i macierz fizyczna

Dla q,p całkowitych i p≤q mamy d=2q−i−j≥2. Na pionie c>0 odwrotna transformata w^(−d)e^(qwx) jest (qx)^(d−1)/(d−1)! dla x>0, a 0 dla x≤0, z bezwzględną zbieżnością i legalnym Fubinim. Odcinek [−M₀,0) daje więc dokładne zero we wszystkich pełnych momentach. Nie daje zera na podkonturze: w macierzy M° i w aktualizacji zewnętrznej konieczne jest to samo x₀=−M₀. Skok sztucznie przedłużonej funkcji nie jest dodatkową fizyczną masą. Dla ustalonego q przesunięcie na dopuszczalną drogę w Re w>0 nie tworzy residuów; margines nad zerem i jednorodne osłony są wymagane w osobnej kontroli odwracalności. T06 nadal CONDITIONAL.

T06/R (19 XII, 15:50 UTC): osobliwość dokładnej macierzy momentów daje niezerowy wielomian stopnia <p z p znikającymi momentami; po normalizacji p=qλ wiersz jednorodny zanika jak O(1/w). Dokładna faktoryzacja skoku jest algebraicznie zgodna, bez zakładania niezerowości mianownika. Sztuczny koniec daje lokalnie logarytm w L²; połączenia kasują logarytmy przy tej samej analitycznej gęstości. Wykluczenie niezerowego wiersza i (34.2) nadal zależą od wspólnej normy Cauchy’ego razy norma skoku <1 na rzeczywistym ruchomym konturze oraz od dokładnych lokalnych modeli.

T06/R (19 XII, 16:10 UTC): norma blokowa O(ρ^−2), ρ=(log q)^−10, wystarcza wraz z wcześniejszym błędem skoku: O((log q)^40/q+(log q)^25 exp(−cq/(log q)^16))→0. Kontrola wymaga rozdzielenia niesąsiednich fragmentów rzeczywistej krzywej i poprzeczności węzłów. Poza narożnikiem (δ,ε)→(0,0) trzeba potwierdzić te geometryczne przesłanki, a nie powołać się na samą zwartość parametrów. Bez zaliczenia (34.2).

T06/R (19 XII, 16:30 UTC): dodatkowy audyt geometrii poza narożnikiem wykorzystuje monotoniczną wysokość i Re(T_q M_q)>0 do wykluczenia kontaktu na rozpatrywanej składowej poziomicy, oraz radialną poprzeczność węzłów Airy’ego. To uzasadnia podział blokowy pod warunkiem podanej konstrukcji dokładnej G_q i łuku K_q; wciąż sprawdzane wspólne budżety faktycznej amplitudy oraz zewnętrznej wariacji.

T06/R (19 XII, 16:50 UTC): z tej samej literalnej transformaty i tych samych t,p,q,m powstają dokładne M^full i M°; znormalizowane miara oraz jądro dają Q_q=O((log q)^12)·exp(−c q/log q)=o(1) na przyjętym podciągu. Hadamard i silnia ograniczają cały wyznacznik, bez brakującego czynnika p. Rozliczenie ilościowe jest warunkowe względem osłony dokładnej amplitudy na całej tubie, w tym dróg dojścia.

T06/R (19 XII, 17:10 UTC): odtworzono kandydata ścisłej osłony amplitudy pełnej theta na tubie: rzeczywiste odcinki dojścia, normalna zbieżność na łączniku pionowym, krzywizna Re κ≥ca i okno q^−2/5=o(a). Pozostaje wspólna dziedzina oraz wybór x_- dla poziomego i pionowego dojścia we wszystkich reżimach. Nie przenosimy bezwarunkowo (34.2).

T06/R: odcinek rzeczywisty przy θ=0 zachowuje normalną zbieżność, ale końca x=0 nie wolno deformować w zespolonym otoczeniu rozgałęzienia. Skończony pion zaczyna się w x_-, wysokopionowy obrót w z_b=z(x₀); trzeba zachować cały odcinek od z_b. Nie utożsamiać dwóch konturów. Globalna implikacja (34.2) nadal w recenzji.

19 XII (T06): złożenie (34.2) i klasyfikacja podciągów są warunkowe względem lematów ilościowych. Najwęższy ponowny niezależny sprawdzian to (34.5) i dopasowanie amplitudy literalnej pełnej theta na całej ruchomej tubie, także dla `p/q→1`, na tych samych parametrach co norma i `K_q`.

19 XII: kontrola (34.5) pełnej theta i błędu amplitudy w skończonej ruchomej tubie objęła `p/q→1`; nie można przenosić tej osłony na nieograniczony pion. Osobno sprawdzane są wysokie piony na stałym poziomie `Im z=ω`. Status T06 bez zmian.

19 XII: T06, oddzielnie odtworzono szew `x_-↔z_b` i wysokie piony przy ustalonej `Im z=ω`; ta część nie stosuje (34.5) ponad skończoną tubą. Łańcuch (34.2) pozostaje do niezależnego odbioru jako całość, zwłaszcza kotwica XVIII §2 i dokładne wejście do XX.2.

19 XII: karta T06 dla (34.2) ma warunkowo domkniętą algebrę i klasyfikację. Kotwica XVIII §2 przy α=5/4 potrzebuje XXXIV §1; zastosowanie XX.2 wymaga analitycznej normy dokładnej amplitudy. Pierwsza kontrola zewnętrzna: `sup |A_full−f_{9/4}|=o(a)` na literalnej tubie, z dokładnym x₀ dla każdego reżimu.

### G03/R i T06/R: rozdzielenie pozostałych reżimów (19 XII 20:10)
G03: dla 0<λ∞<1, ε∞=0 sklejenie tej samej wagi i obcięcia z małą wariacją daje brak zera warunkowo na dokładnej domenie XXIII.2 i poprzedniej odwracalności. Należy odseparować węzły poza domeną tego oszacowania; znak dopiero przez kotwicę i ciągłość w pełnym zakresie. T06: test literalnej amplitudy w t=0, p/q→1, δ/ε→∞ dowolnie wolno nie obalił wymaganego o(a). Nie jest to weryfikacja całej jednostajności; rodzina z x₀=−M₀ wymaga własnego budżetu.

### G03/R i T06/R (19 XII 20:30)
G03: dla 0<λ∞<1, e>0 odtworzono pierwszy mechanizm na konkretnej wadze exp(−exp(t²)) przy λ∞=e=1/2. Nie zamyka to gałęzi: pozostaje jednostajny Gauss na skończonym konturze XXI §3 i zgodność tego samego J z XX.2/XXIII.2. T06: w reżimie 0≤δ/ε≤R, δ log q→∞, przy jednym ustalonym x₀=−M₀ i geometrii (2)–(3) osłona η_q=o(h) nadal działa także przy δ/ε→0. Jednostajna geometria literalnej ruchomej tuby pozostaje jawnym wejściem, nie wynikiem tego lokalnego sprawdzenia.

### G03/R i T06/R: dokładna amplituda i geometria
G03: w gałęzi 0<λ∞<1, e>0 odtworzono argument dla jednej transformaty zachowującej węzeł s₀=−M₀ i J=⌊qε_q⌋; wynik lokalny typu (21.4) nie oznacza jeszcze sprawdzenia XX.2/XXIII.2 na tym samym dokładnym jądrze i pionach. T06: samokontakt modelowego łuku wyklucza reprezentacja Cauchy'ego, a przeniesienie do literalnej fazy kontroluje perturbację w otoczeniu łuku, nie fałszywie aż do w=0. Nie zastępuje to kontroli pozostałych przesłanek analitycznych (34.2).

### G03/R i T06/R: weryfikacja łańcuchów bez nowych statusów
G03: dla 0<λ∞<1, e>0 przejście z (21.4) do XX.2/XXIII.2 zachowuje fizyczną wagę, obcięcie J, węzeł i rozmiar pod odpowiednimi wejściami tych lematów. Nie oznacza to ukończenia innych gałęzi XL.1. T06: przy dokładnej pełnej theta kasowanie w jądrze na sztucznych końcach nie wymaga odwracalności macierzy fizycznej w badanym reżimie. Pełny wynik (34.2) pozostaje otwarty do odtworzenia wejścia Airy'ego (20.4), klasy L² i pozostałych lematów.


### Kontrola B01 — 19 XII, 20:30 UTC

Klin XXXI–LIII przy tym samym siodle można badać przez dokładną krzywiznę \(\Re[\Omega_i(1-i\alpha)^2]\), gdzie \(\Omega_i=e^{z_i+u_i}-wH''(z_i)\). Dla stałego dolnego kąta \(\kappa>0\) i \(\Omega_i\) bliskiego dodatniej półosi urojonej, na \(\kappa\le\alpha\le\tan(\arg w/2)\) krzywizna ma zapas \(c\kappa\): przy \(\Omega_i=i b\) równa się \(2b\alpha\). Daje to spadek względem siodła \(-c\kappa t^2\) dla małego \(t\); nie daje znaku bezwzględnego w samym siodle. Na pionowym łączniku \(t=t_0>0\) stały spadek może pochłonąć osłonę wartości w siodle z XC. Nadal trzeba niezależnie sprawdzić, czy pełna dziedzina odkształcenia i normalizacja amplitudy są dopuszczalne dla wszystkich faktycznie użytych składników.


### B01 — 19 XII, 20:50 UTC: stała i ruchoma kotwica

Przy ustalonym \(w\) i analitycznej amplitudzie wspólną lokalną deformację można liczyć wzorem Cauchy’ego, bez doliczania pionu drugi raz po deformacji całej drogi. Pozostają jednak różne środki: w LIII stałe \(z_i(w_{*,i})\), w rachunku gaussowskim ruchome \(z_i(w)\). Różniczkowanie równania siodłowego daje \(z_i'(w)=H'(z_i)/\Omega_i\), więc przesunięcie jest \(O(|w-w_{*,i}|)\), nie automatycznie małe w zmiennej Gaussa. Osłona \(O(y_i^2)\) nie wystarcza do pominięcia przesunięcia w wykładniku, ponieważ już \(q\varepsilon y_i^4\asymp q/L^5\) przy \(y_i\asymp L^{-1}\) nie dąży do zera. Potrzebna osobna zgodna deformacja lub rachunek na ruchomej drodze; kontrola nie obejmuje lewej gałęzi.

### B01 — 19 XII, 21:10 UTC

Lokalny skutek przesunięcia kotwicy we włóknie wewnętrznym można próbować pochłonąć większą stratą zewnętrzną. Tożsamość przez dopełnienie Schura hesjanu rozlicza wynik wiodący po całkowaniu, lecz nie daje deformacji całego dwuwymiarowego konturu. Przy \(X_i\to1\) odległość siodła od cięcia \(K\) kurczy się jak \(y_i^2\). Odcinek LIII o stałej szerokości może więc wejść na niedozwoloną kartę; potrzebna kontrola fizycznych włókien \(w\), łączników i pełnego skoku na szerokości \(O(y_i^2)\).

### B01 — pierwsza dokładna skala włókien zewnętrznych

Dla minimalnego fizycznego indeksu krótkie włókna szerokości \(\eta y_0^2\) dają lokalny budżet \(q^B\exp(q U_0-cq\kappa\eta^2 y_0^3)\) przy zgodnej karcie i obu osłonach łączników. Nie można ogłosić bezwzględnego zaniku przy samym \(C\ge0\): jeśli także \(\theta\to0\), wartość \(U_0\) ma nierozliczony składnik skali \(L^{-3}\), porównywalny do straty łącznika. Z kolei literalna, stałej szerokości droga LIII wychodzi poza tę kartę i może przecinać \(K\); potrzebny dowód deformacji nienormalizowanego integrandu z kontrolą nowych końców. Budżet lokalny nie zamyka B01.

