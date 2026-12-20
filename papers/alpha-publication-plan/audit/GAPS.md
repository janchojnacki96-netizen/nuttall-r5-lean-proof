# Otwarte zależności i uwagi

- **E01, potwierdzona uwaga redakcyjna:** §10.1 w Markdown odsyła do 6.2 w sprawie granicy dla pełnej thety przy alfa=1. §6.2 dotyczy innych funkcji; właściwe odesłanie w tym planie to §10.2, zależne od obu części deficytu. Sprawdzić tę samą stronę w PDF. Nie poprawiano manuskryptu ani plików planu publikacji.
- **F01, uwaga do warunków testu:** gdy pewien niższy podpisany wrońskian ma zero we wnętrzu, z samych nieujemnych wrońskianów nie wynika znak na węzłach; LXVII zawiera sprawdzalny kontrprzykład. W zastosowaniach potrzebna ścisłość niższych wrońskianów we wnętrzu lub osobny argument. Warunki ogona dla CXCVI i dodatni mianownik w CXLI są odrębne.
- **N05/N06:** nie przenosić akceptacji z samego minimum w słabej konwencji na ścisłe znaki w zerze.

To notatki startowe, nie decyzje matematyczne po recenzji.

- **N01 · brak weryfikacji archiwum:** jeszcze nie potwierdzono obliczeń dla r poniżej 10¹¹. Potrzebne są rzeczywiste pliki z `certificates.zip`: dane komórek, pokrycie bloków i protokoły weryfikatorów, z uwzględnieniem t=0. To brak w audycie, nie kontrprzykład. Do czasu kontroli nie używać wersji bezwarunkowej dla całej mapy N05.

Aktualizacja N01: dostęp do przypiętego archiwum odzyskano; zweryfikowano zgodność sum i archiwalne zakresy. Nadal nie zatwierdzono pełnego argumentu ani niezależnego przeliczenia. Szczegóły w REPRODUCIBILITY.md.

Ponowione obliczenia przeszły. Otwarte pozostaje powiązanie kontroli z pełnym dowodem (starsze tabele sprawdzono, nie odtworzono z transformaty).

### H01-a · błędny obszar wartości całki Cauchy’ego

Źródło: [XVIII, akapit po definicji prefaktora](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_XVIII.md#L112-L120). Dla dodatnio zorientowanej pętli Γ wokół cięcia z gałęzią T(ξ)∼ξ w nieskończoności, całka J(w)=∮Γ dξ/(2πi T(ξ)(ξ−w)) wynosi 0 dla w wewnątrz Γ poza cięciem i −1/T(w) dla w na zewnątrz Γ. Dowód: rozciągnąć Γ do dużego okręgu o całce dążącej do 0, bo integrand jest O(ξ⁻²); w zewnętrznym pierścieniu pojawia się residuum 1/T(w) dokładnie wtedy, gdy w leży poza Γ. Punktów na Γ nie obejmuje wzór. XVIII omyłkowo przypisuje −1/T(w) wnętrzu; poprawny wariant 0 jest stosowany w XIX §2.

Poprawka zakresu: dla holomorficznego F w potrzebnym otoczeniu różnicowy iloraz zachowuje właściwą definicję prefaktora. Posiadamy uzasadnienie tej poprawki, ale wciąż sprawdzamy, gdzie dokładnie w dowodzie użyto gałęzi wewnętrznej, a gdzie zewnętrznej. Nie zmieniono notatki źródłowej w innym PR.

### H01-b · ograniczenie θ

Budżet dysku w XIX wymaga [P(1+(k−1)h)+3η](1−h)^(k−1)<P, gdzie h=1−θ. Gdy h→0, część bez η wynosi P[1−k(k−1)h²/2+O(h³)]. Każde stałe η>0 w końcu przekracza ten zapas. Nie wolno używać dowodu przy ustalonym θ_c<1 jako jednostajnego dla θ→1. Nie jest to kontrprzykład do tezy zawężonej do stałego θ_c.

### H01-a · rozstrzygnięcie

Lokalna korekta obowiązuje w audytowanej wersji XVIII–XIX; autor toru i recenzent zgodnie potwierdzili zachowanie wzorów fazy po uwzględnieniu skoku i niezmieniony prefaktor przez iloraz różnicowy. Zakres ograniczony do ustalonego θ_c<1. Kwestia rozciągnięcia tych konkretnych osłon na θ→1 nie została rozwiązana przez H01 i nie jest jego częścią.

### N03-a · trasa czwartego pierwiastka (§7)

Pierwsze odtworzenie znalazło nieprecyzyjny opis wartości argumentów na bankach. Wystarczy i należy wykazać skok **o** 2π na właściwej zorientowanej gałęzi pierwiastka, nie twierdzić, że przy zespolonym łuku argumenty bezwzględnie wynoszą −π i π. Sprawdzana niezależnie poprawna macierz skoku i jej użycie w kontrakcji §10. Poprawki nie przyjęto jeszcze jako pełnego zatwierdzenia N03.

- **Rozdzielone zamiast uznane za luki:** fizyczne wyjścia w H02 nie zbliżają się do brzegów soczewki na skali χρ mimo malejącego zapasu fazy χ. N05 używa innego, mniejszego zestawu bloków niż pełny test kolejnych minorów; wniosek n≥r jest niezależnie domknięty. Warunkowy dodatkowy pas nadal nie jest zatwierdzony bez N03.

### B01 · pełna nieskończona suma na ujemnym cięciu w (EXT)

Dla k_c≤k<1/2 zapis ujemnego cięcia x=−θ/(1−θ)−s daje Y=exp(L(1−θ)^k s^k e^{iπk}). Pierwsze Re Y=0 przypada przy s_bar=[π/(2L(1−θ)^k sin πk)]^{1/k}, a q^(−1/2)≪s_bar≪ε². Pełnej sumy nie wolno przenosić dalej na podstawie osłony XXXVII dla sum skończonych. Istotna przeszkoda: a_j=2^(2^(2^j)), d_j=1 spełniają (91.5) (liczba wag do log a_j≤U ma wzrost O(log log U)); w zmiennej ζ=e^(−Y) suma ζ+Σζ^{a_j} rozbiega się radialnie w każdym dwójkowym pierwiastku jedności, bo późne wyrazy są dodatnie i ich suma rośnie do nieskończoności. Gęstość tych punktów oraz lokalna odwracalność mapowania dają naturalną granicę, nie tylko utratę majoranty. To kontrprzykład dla wymaganego ogólnego przedłużenia, nie dla (249.1). Do ustalonej części (1−η)s_bar skok zachowuje znak orientacji (−1)^(p+1) i kandydacką osłonę przy zapasie nad progiem; dalej brak legalnej tożsamości momentów z kontrolą nowego łącznika.

### 19 XII 15:30 CET — A01 / (146.2): pochodna ruchomych końców i koszt kasowania
**Stan: OPEN, możliwa naprawa.** Źródła przypięte do b14e321b874c944c2235fdbcf717af505e1e47cd: [CXLVI §2](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CXLVI.md), [CLXXVII §3](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CLXXVII.md), [CLXXVI §2](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CLXXVI.md). CXLVI i CLXXVII wyraźnie uwzględniają ruch końców po stronie holomorficznej różnicy, ale nie rozliczają w cytowanym kroku, jak ten wybór odtwarza lokalnie fizyczne wielomiany z pochodnych integrandu przy ustalonej drodze albo jak poprawki się znoszą z częściami dopełniającymi.

Niech H(a,b) będzie całką wagi a po uciętej drodze zależnej od parametru b. Już dla d=1 pochodna H(a,a) daje ∂ₐH+∂ᵦH, podczas gdy mnożnik Y pod całką daje tylko −∂ₐH. To nie przeszkadza na całej wspólnej homologicznej drodze, o ile wykażemy znoszenie brzegów po rozcięciu; nie wynika ono z samej interpolacji (176.4). Dla modelu H(a,b)=∫₀ᵇ e^(−ay)dy i bloku F(A+ε)−F(A)−εF′(A), holomorficzny test ma błąd O(ε²), natomiast fizyczna obcięta różnica ma niezerowy człon εe^(−A²)+O(ε²). To kontrprzykład do automatycznego przeniesienia kasowania na ruchome części, nie kontrprzykład do tezy Alfa. Na ogólnych blokach o d≥1 osłona boków bez −D_B nie wystarcza, gdy D_B jest skali R. Naprawa: wspólna pełna droga dla bloku przed różniczkowaniem i jawny bilans odcinków dopełniających albo bezpośrednia osłona wyrazów końcowych z −D_B. Zlecono oba niezależne sprawdzenia. Nie unieważnia to algebraicznego sumowania Fredholma przy jego przesłankach.

### 2026-12-19 15:50 CET — doprecyzowanie luk

A01: przesunąć ciężar z komutatora na bezwzględne oszacowanie kompletnych dalekich odcinków w jednym dysku zespolonych wag. B01: nie postulować gładkości liniowo interpolowanego rzędu; ustalić, czy potrzeba pochodnej macierzy. G03: wspólny dysk i brak zer literalnego P_{m,t} dla B≥1. T06: osłona regularnej części fazy na dokładnych pionach i uzgodnienie odcięcia z fizyczną transformatą.

## 19 XII, 22:50 UTC — A01/R: zakres przejścia do pełnego ilorazu

Dla warunkowo odwracalnej tej samej macierzy fizycznej M° dokładne skończone rozwinięcie Fredholma ma w rzędzie 2 badany minor jądra. Liniowy funkcjonał Hermite’a zachowuje −D_B, jeżeli błąd jest holomorficzny na dysku i obowiązuje wspólna osłona całej fizycznej homotopii; osłona na jednej rzeczywistej drodze ani dokładność (122.4) na lokalnych prostokątach nie zapewniają tego dla łączników. Przejście od małości normy zewnętrznej do pełnej sumy jest warunkowe; przypadek krytyczny potrzebuje też dwumasowej osłony lokalnego funkcjonału.

## 20 XII, 00:10 CET — A01/R: mapa fizyczna nie przenosi początku drogi

Po (122.4) obraz starego narożnika to (σq w₀/q′,−τ/σ), a nowy narożnik to (w₀′,0). Różnica rzeczywistej aktualizacji może przesunąć obraz w lewo od K′ o rząd 1/T mimo bazowego odsunięcia tylko ε⁵. Trzeba dołożyć łącznik i cofnąć normalizację przy potencjalnym przecięciu K; stała holomorficzność dla położenia wagi nie zapewnia holomorficzności zmiany czasu na nieograniczonym pionie, gdzie czynnik exp(−qτw) może rosnąć. Otwarta ścisła osłona łącznika na wspólnym odsunięciu H₀/T przy ustalonym rzeczywistym czasie; nie przyjmujemy globalnej osłony homotopii.

## 20 XII, 00:30 CET — A01/R: rzeczywista aktualizacja narożników

Dla warunkowo kontrolowanego tego samego fizycznego jądra można przenieść osłonę nieznormalizowanego wielomianowego licznika z prawego odcinka na krótki łącznik przecinający sztuczne K. Dla stopnia ≤2q i przesunięcia O(1/T), rachunek Chebysheva/Bernsteina–Walsha kosztuje exp(O(q/√T)), co nie psuje wykładniczej straty exp(−cq) na nogach w. Rzeczywisty bok Y nie powoduje wzrostu wzdłuż nieograniczonego pionu. Teleskopowy rozkład obejmuje narożnik podwójny dokładnie raz i zachowuje dwie orientacje bez założenia ich wzajemnego znoszenia. Przy istniejącej całkowalnej osłonie fizycznego minoru daje to e^(−cR+o(R)) dla narożników, a po funkcjonale dodatkowo −D_B. Nie rozstrzyga pozostałej homotopii i nie usprawiedliwia zespolenia rzeczywistego czasu.

## 20 XII, 00:50 CET — A01/R: lewy powrót

Po narożnikach warunkowo sprawdzono powrót i przełączenie przy X_m na tych samych fizycznych łańcuchach. Przy ustalonych rzeczywistych parametrach i znanej osłonie tego samego fizycznego minoru, dysk położenia bloku nie psuje ujemnej fazy, bo składnik theta pozostaje O(exp(−γT)) na lewym fragmencie. Po funkcjonale koszt ≤exp(−D_B−cR+o(R)) jest absolutny. Nie wolno go utożsamiać z błędem względem centralnego działania na innych łącznikach; pełny iloraz pozostaje otwarty.

## 20 XII, 01:10 CET — A01/R: pierwszy łącznik przy U_−

Przy wspólnym ścisłym zapasie geometrii dla aktualizowanej rzeczywistej rodziny i warunkowej kontroli tego samego fizycznego M° otrzymano stratę absolutną exp(−D_B−cR+o(R)). Na skośnym ramieniu liniowe przesunięcie O(|t|/T) pochłania spadek kwadratowy, ale sam (122.4) nie gwarantuje wspólnego zapasu: zmiana λ rzędu 1/T może zmienić odpowiedni parametr o stałą. Względna osłona wynika tylko po oddzielnym porównaniu centralnego działania, np. gdy Re P_B≥−o(R). Następny nieobjęty fragment to podniesienie lewego centralnego ramienia do P+H.
