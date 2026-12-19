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
