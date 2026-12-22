# Tor D · dziennik

Pierwsze zadanie: **C01**. Recenzent: **A**. Stan: pierwsze zadanie dostarczone w zwykłym Chat Pro, najwyższy dostępny poziom. Wynik i recenzja nie są jeszcze zatwierdzone.

## C01 · Twierdzenia 2 i 3

CXCVII, CCXXX. Sprawdzić dowolne $M$ dla ustalonego $r$, zerowe minima niższych rzędów, wybór wymiernego $a$, końce $[s_M,s_{M-1})$, $M=0$ i granicę ilorazu progów $e^{-2/3}$. Powiązać testy z lematami na całej półosi. Dla CCXXXII rozliczyć 67 par i 4 pojedyncze znaki, wykluczenie ułamków pomiędzy progami i skok przy 979026. W CLXXXIII sprawdzić oba końce przedziału dla $c_*$.

## C02 · Twierdzenie 4

Po H05 z CCII i CCIX odtworzyć algorytm i jego zakończenie dla skończonych sum dodatnich o danych wymiernych, $0<\alpha\le1$. Udowodnić zawieranie minimum, $U-L\le r-1$ oraz liczbę kandydatów $U-L+1$. Nie przenosić tej gwarancji na szeregi.

## C03 · Redukcja C6

Po G04 sprawdzić [CCXXXVII §4](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXXXVII.md) od danych CCXXXIII do (237.4). Rozpisać obliczenie wszystkich stałych bez zależności kołowej. Użyć znanego sukcesu na $m+1$ i obu pasów błędu. Sprawdzić automatyczne małe rozmiary, rząd graniczny $r-L_0$, pochodne 0–5, dwa punkty i najwyżej cztery końcowe porównania po kontroli modelu. Dla $K=A_0=1$ sprawdzić $L_0=30$, $D=60$. To nie wyznacza liczbowo $r_0$.

## Z01 · Zaokrąglanie z CCL

Dla znanego błędu $e$ zweryfikować sufit i podłogę obu końców. Sprawdzić, że próg jednoznaczności $e<\alpha\log r/(4r)$ ma nierówność ostrą. Dla każdej aplikacji podać liczbowy błąd lub pozostawić jedynie wynik asymptotyczny. Tę kontrolę można zamknąć niezależnie od B01 dla danych wejściowych z udowodnioną osłoną.

## G05 · Przyrosty i amplitudy

LXV, LXIX–LXXIII. W (72.1)–(72.4) skontrolować rozkład faz osobno na obu parzystościach i zbiór odrzuconych rzędów. Wyprowadzić częstości 0, 1 i 2, średnią różnic z (73.1)–(73.2) i wymagane ograniczenie błędu. Dla wielu wag osobno sprawdzić XXV (25.3)–(25.4), XLIII i XLVI wraz z zakresem H3.

## G06 · Zbieżność i oscylacje

CXXXIV–CXL. Przy (134.1)–(134.2) wykazać obie implikacje (134.4). Osobno przypadek $C_*=B_\alpha$. Dla $\alpha=1/4$ odtworzyć (139.1), oba końce (140.1), wszystkie wartości pośrednie i normalizację częstości z wagą $1/(r\log r)$.

### C01 · pierwsze wyprowadzenie przekazane do recenzji

Dla ustalonego r ważne są: ścisłe znaki niższych rzędów na całej osi, jedno proste przejście najwyższego rzędu i zanik ilorazu po prawej przed każdym zastosowaniem CXCVI. Dopiero wtedy zero poziomu r w t=0 pozwala domknąć lewy koniec [s_M,s_{M−1}). Dla a=0 degeneracja wykładnicza ma inne minimum i leży poza twierdzeniem. Odtworzenie 138 znaków jest obliczeniem skończonym, nie zastępuje globalnej implikacji. Recenzja obejmuje również próg c* i przypadek r=2.


### Z01 · niezależny rachunek do recenzji

Przy całkowitej niewiadomej $m$ i osłonie $|E_r-P|\le e$ po przeskalowaniu otrzymuje się $m\in[\lceil x-d\rceil,\lfloor x+d\rfloor]$, gdzie $d=2re/(\alpha\log r)$. Długość przedziału rzeczywistego mniejsza niż jeden gwarantuje co najwyżej jedną liczbę całkowitą, zatem potrzebny jest ostry próg $e<\alpha\log r/(4r)$; przy środku połówkowym i równości oba końce są całkowite. Ten rachunek nie dostarcza osłony rzeczywistego minimum ani efektywnego progu. 


### Z01 · zatwierdzony rachunek całkowity

Dla $r>1$, $\alpha>0$ i znanej osłony $e\ge0$, piszemy $x=2r+2rP/(\alpha\log r)$, $d=2re/(\alpha\log r)$. Dzieląc nierówność przez dodatnią liczbę $\alpha\log r/(2r)$, otrzymujemy dokładnie $x-d\le m\le x+d$. Dla $m\in\mathbb N_0$ końce to $L_+=\max(0,\lceil x-d\rceil)$ oraz $U=\lfloor x+d\rfloor$; jeśli $L_+>U$, zbiór jest pusty. Długość $2d<1$ daje co najwyżej jednego kandydata, a dokładnie jednego tylko jeśli osłona rzeczywiście obejmuje skończone minimum. Przy $x=N+1/2$, $d=1/2$ mieszczą się równocześnie $N$ i $N+1$, więc próg jest ostry. Żadna konkretna aplikacja bez liczbowego, udowodnionego błędu obejmującego prawdziwe minimum nie korzysta jeszcze z tej gwarancji.

### C01 · zakres certyfikatów po odtworzeniu

CCXXXII: 67 przedziałów izolujących progi z dwoma przeciwnymi ścisłymi znakami i 4 znaki dodatnie przy 1/10⁶ na końcowych poziomach (18,17,16,16), dla r=2,3,4,5. W każdej parze iloczyn krzyżowy w odpowiedniej kolejności różni się o 1, a suma mianowników przekracza 10⁶ (najmniejsza 1000676). Jeżeli u/v leży ściśle wewnątrz pary, to v jest dodatnią całkowitą kombinacją obu mianowników, zatem przekracza granicę. Ograniczenie dotyczy zredukowanego mianownika, nie licznika. Skok z 17 do 18 jest między 1/979025 i 1/979026. Transfer na całą półoś korzysta oddzielnie z CXCVII; nie wynika z samego rachunku znaków w zerze.

CLXXXIII: dla t>0 podpisany minor rzędu 2 jest dodatnim czynnikiem razy c−H(t^(1/3)). W punkcie maksimum H znak nieujemny przy c=c_* wystarcza: funkcja log f pozostaje wklęsła i gładka w środku, a jej ciągłość daje także nierówności z brzegiem t=0. Analityczność niestałego H wymusza parzysty skończony rząd zera, niekoniecznie dwa. Dla 1.65≤c<c_* poziom 0 zawodzi, poziom 1 przechodzi dzięki certyfikatowi całkowego ilorazu G_c/F_c i ścisłej log-wklęsłości na dalszej półosi. Dla c<1.65 nie ma tu dowodu, że jedno całkowanie wystarcza. Końcowe porównanie C01 zakończone. Dwa niezależne rachunki analityczne zgadzają się o warunku lewego ogona potrzebnym dla istnienia nowego zera, ścisłości niższych rzędów i domknięciu lewego końca przedziału. Osobny test całkowy CLXXXIII faktycznie powtórzono: 8192 odcinki, zapas >17/1000.

### G05 · pierwszy przebieg, warunkowy

Przy ustalonych danych pojedynczej wagi rachunek przyrostów działa osobno na obu parzystościach r. Dla parzystego k dobre sąsiednie r mają przyrosty 0 i 2 po połowie; dla nieparzystego k przyrost 1 ma częstość 1. Rezonans dwa razy pierwsza częstotliwość plus druga równa zero w (72.4) wymaga pełnej osłony (nie wystarcza błąd o(ε)); rozkład różnic w (73.2) wymaga wspólnej równomierności na torusie, nie dwóch rozkładów brzegowych. Dla średniej i wariancji potrzebna jest osłona (65.3) także na wyjątkach, bo gęstość zero sama nie wystarcza: ciąg równy k przy r=k², zero poza kwadratami ma średnią dążącą do 1/2. Otwarte są osłony (70.5), zgodność globalna LXX §4, pełny błąd fazy oraz osobny przypadek wielu wag.

R1–G05 potwierdza rozdzielenie częstości i momentów: rozkłady na obu parzystościach w części jednowagowej są konsekwencją wspólnej równomierności z kontrolą rezonansu, a nie samego faktu gęstości zero wyjątków. Do porównania pozostały (70.5), LXX §4, pełna dokładność modelu fazy i część wielowagowa.

G05 wielu wag: niezależnie odtworzono rachunek (25.3)–(25.4), zliczanie XLIII i wykluczenie odstępu wyjątkowego przez XLVI. Zależność od H2 dla rzeczywistych minimów pozostaje, a rozkład pełnego błędu wymaga H3 w zakresie O(1/ε_r). Nie ma wniosku dla wag zależnych od r.

### C03 · zakres redukcji
Krok lokalny sprawdzony przy G04, znanym sukcesie poziomu m+1, dodatnim modelu odniesienia, globalnym progu zewnętrznym i jawnej reszcie z pięcioma pochodnymi. Do sprawdzenia z danych: (CCXXXIV, CCXXXVI) jedna efektywna granica X_ext i obie stałe błędu. W zerze m≥2r+4 usuwa potrzebę pochodnej wejściowej funkcji. Dla obliczalnych danych indeks pierwszej niezerowej potęgi jest dodatkowym wejściem, nie wynika z samych przybliżeń.

### C03 i G06 · kolejne niezależne rachunki

C03: zewnętrzny znak sprawdzony dla ustalonej obliczalnej sumy skończonej przy s≥h/(4 log(1/h)) i θ≥θ₁ lub s>C_s h, z jedną regułą wyznaczenia efektywnego X_ext. Zachowano dosłowną macierz transformaty i osobne kroki: odwracalność na skończonej drodze, kontrola pełnego powrotu z pionów, znak od rzeczywistego ogona przy stałych p,m,k. To nie pokrywa środka blisko krytycznego rozmiaru przy t=0. Nadal do zweryfikowania prawdziwy model trzech okien ze wspólną macierzą i resztą C⁵.

G06: profil skalarny, punkty skupienia i ważony rozkład dla przykładu k=1/4 odtworzone; przejście do rzeczywistych minimów wymaga dwustronnego (139.1), szczególnie dolnego świadka mimo możliwej kompensacji grup. Ograniczone zaokrąglenie znika po skali log r/r i nie generuje nowego przedziału. Jeśli końce liminf i limsup są ustalone, monotoniczność m(r) oraz ograniczoność znormalizowanego E_r dają jednostronne skoki w dół o(1), więc wszystkie wartości pośrednie są punktami skupienia. Nie wyznacza to końców.

### C03, G04, G06 · zakres lokalny i jego ograniczenia

Dla G04 odtworzono istnienie i jednoznaczność dokładnych progów X_b oraz X_J jednostajnie po zwartym I⊂(0,1/2) dla ustalonej skończonej sumy; także m nieparzystego (q=m/2). Dolny świadek skoku brzegowego wymaga wyboru parzystości z dwóch sąsiednich rozmiarów; wyklucza wszystkie niższe poziomy przez zachowanie znaku po całkowaniu. Nadal należy sprawdzić jednostajny błąd dosłownej macierzy poza ograniczonym pasmem konkurencji, a nie zakładać lokalizacji prawdziwego minimum.

C03: recenzowany rachunek zewnętrzny daje warunkowo efektywny X_ext i ustala znak przy stałych p,m,k, zaczynając na rzeczywistym ogonie. Krok wewnętrzny CCXXXV–CCXXXVII przenosi model na 0≤v≤D/h dla v=qt/T₀: Cauchy na zwartych odcinkach, pięć pochodnych bezpośrednio na niezwartych pionach. Znormalizowany iloraz korzysta z tej samej nieosobliwej macierzy odniesienia; jej znak przenosi się od zewnętrznego punktu porównania, nie zakłada się go w zerze. Eliminacja okna brzegowego dzieli tylko przez K₀₀, nie przez potencjalnie osobliwy blok dwóch okien. Algorytm Q_in wymaga rzeczywistych osłon amplitud, ogonów i geometrii; brak kompletu liczbowych wejść. Nawet C⁵ małego błędu nie ustala znaku w stycznym zerze: (v−v₀)²−δ ma ujemne minimum przy dowolnie małym δ>0.

G06: dla ustalonego k, E_r=b_r(m_f(r)−2r), b_r=k log(r)/(2r). Jeśli liminf i limsup są skończone, monotoniczność m_f daje E_(r+1)≥(b_(r+1)/b_r) E_r−2b_(r+1), więc skoki w dół zanikają. Pierwsze przejście w dół przez każdą wartość pośrednią dostarcza podciągu, zatem zbiorem skupienia jest cały przedział pomiędzy rzeczywistymi krańcami. To niezależny lemat, nie identyfikacja krańców. O(1) zaokrągleń zanika na tej skali. W przykładzie rzadkich wag [c₂,c₁] odtworzono dla profilu skalarnego; dla rzeczywistych minimów potrzebne są jeszcze dolne świadki dla górnego krańca i jednostajna dolna osłona dla dolnego. Skończony zakres C03 nie przenosi się na ten szereg.

### C02 · dokładny zakres twierdzenia przekazanego do recenzji

Dla skończonych sum, wymiernych danych i 0<k≤1, jeżeli istnieje udany poziom, przeszukiwanie przeplatane zwraca L≤m_f(r)≤U i U−L≤r−1. Dolne świadectwo: ściśle ujemny podpisany minor na rozdzielonych wymiernych węzłach. Górne: efektywny ogon CLXXX i ścisłe znaki na kompakcie po normalizacji brzegu. Przy dowolnym udanym s, całkowa formuła CCII z Vandermonde’em tylko na p−1 nowych węzłach daje ścisłość, gdy właściwy iterat ma jet do p−1. Niezdegenerowanie wynika z niemożliwości superwykładniczego zaniku rozwiązania niezerowego równania liniowego o stałych współczynnikach. CCIX: jeśli pierwsza niecałkowita potęga ma wykładnik ν, koniecznie s+ν>r−2; inaczej rozmiar q+1<r (q=ceil(s+ν)) przy m=s+q−1 rozbiegałby się do +∞ w zerze wbrew wklęsłości logarytmu z Tody. Na s+r−1 pozostaje co najwyżej jeden osobliwy wpis. Jego niezerowy współczynnik, po normalizacji potęgą, ma właściwy znak z nieujemności we wnętrzu i ścisłego mniejszego kofaktora. Przeszukiwanie kończy się dzięki porażce przy M−1 (lub L=0) i sukcesowi o ścisłym certyfikacie przy M+r−1 dla M=m_f(r).

Przedział zawiera co najwyżej r kandydatów, niekoniecznie rozstrzyga dokładne minimum. Wymierny opis f pozwala rozpoznać zera potrzebnych współczynników samego f przez przestępność e^(−1/D), ale nie rozstrzyga zer kombinacji momentów ani stycznych zer wyznacznika. Wariant szerokości 1 wymaga dodatkowych dokładnych porównań brzegowych, zaś dokładne minimum wymaga także decyzji wewnętrznych. Nie dowodzi to nierozstrzygalności. Akceptacja czeka na niezależną recenzję i przypięcie H05/efektywnego ogona.

### G04/C03 · właściwe sklejenie zakresów

Osłona trzech okien nie jest globalna po m: przy m=X_J−A/h²+O(1) nawet s=O(h) jest zgodne z amplitudą |z_J|=q^(ABk+o(1)), B=log(a_J/a₁). Suma wszystkich rzędów nie ma wtedy zapewnionej małości: dla ABk>2/5 mechanizm oparty na masie okna i szerokości q^−2/5 nie daje zaniku. To ograniczenie metody, nie ujemny świadek wyznacznika. CCXXXIV obsługuje zewnętrzny zakres osobno pełną transformatą, a CCXXXVII używa CCXXXV–VI po osłonach amplitud i ograniczeniu do właściwego pasma. Nie trzeba kontrolować wszystkich m poniżej minimum: jeden dolny świadek wystarczy przez dziedziczenie znaku na większych poziomach. Nadal do niezależnego domknięcia znak przy bliskich progach oraz możliwej kompensacji, na rzeczywistym ilorazie.

### C02 · VERIFIED (przedział, nie dokładne minimum)

Ślepe odtworzenie A zgodne z D: CCII §1–3 (blob b20c07259be15ff0d63930f51e036e3ebe810f77) i CCIX §1–3 (43f43be8ca108ac5cc256d4e294c4e14ef682ee7). H05 zapewnia teraz skończone minimum, CLXXX efektywny próg czasu dla zadanego r,m. Dla dodatniej skończonej sumy z wymiernym opisem i 0<k≤1, przeplatany algorytm kończy się z przedziałem U−L≤r−1, więc z co najwyżej r kandydatami. Istnienie i długość nie wymagają rozstrzygnięcia dokładnych zer. Mocniejsze procedury (szerokość 1 lub dokładne minimum) pozostają zależne od osobnych dokładnych porównań; badania styku nie zaliczyć do zweryfikowanej tezy.

### G04/G06 · rozstrzygnięte kroki i pozostałe wejścia

G04: przy wejściu trzech okien XLVII §3 odtworzono ujemny świadek także dla X_b=X_J. Gdy przeważa brzeg, wybieramy parzystość p=r lub r−1, z ujemnym znakiem przy t=0 zachowanym dla małego t>0. W pozostałym przypadku p=r i mały dodatni czas θ=y/(qh) dostraja fazę do nieparzystej wielokrotności π oraz tłumi skok brzegowy jak exp(−c/h²) pomnożony przez wielomian w 1/h. Przesunięcie y o stałą liczbę pełnych okresów przed zaokrągleniem pozwala utrzymać m<max(X_b,X_J) i |m−X_J+2y|≤1/2+O(h). Model ma zapas ≤−B²h²/2 po uwzględnieniu reszty. Wniosek zależy od dosłownego dodatniego odniesienia i osłon amplitudy we wskazanych poziomach. Do pełnego G04 pozostaje niezależna kontrola górnego poziomu równocześnie dla wszystkich p,t.

G06: na r_j=floor(n_j(log n_j)^2) izolowana specjalna waga ma znormalizowany koszt asymptotycznie 1/(8 log n_j) i położenie logarytmiczne dążące do 1/3. Dostrojenie modułu i rzeczywistego czasu daje ujemny model dla krańca c₁. Nie daje jeszcze ujemnego minora pełnego szeregu: brakuje kontroli ważonej wariacji całej pozostałej miary na konturze i osłon jądra w tej samej normalizacji. Nie zaliczono wyniku rzeczywistych minimów.

### G06 · osłony rozdzielone

Duże piony mają niezależną osłonę pełnej sumy; dla późniejszych specjalnych wag n≥n_j² strata ≥n/2 na skończonych drogach dominuje wspólną normalizację. Zwykłe i wcześniejsze specjalne wagi na zwartych kartach kontroluje koszt i lokalny Gauss. Nadal brak (12)–(13) w pełnym zakresie: dokładna deformacja i jednostajna strata −κR na łącznikach do podniesionej drogi przy małych położeniach logarytmicznych oraz globalna osłona jądra odniesienia z oboma połączeniami do pionów. Nie zakładamy znaku mianownika.

### G06 · rzeczywista skala przy końcu łuku

Na dwóch zwartych łącznikach i podniesionej części można utrzymać −κR po wydzieleniu skończenie wielu małych wag, nie deformując całego szeregu ponad płaszczyznę zbieżności. Osłonę odniesienia (19) odtworzono na skończonej drodze, z końcami i stykiem; niezerowość wynika z małej normy skoku, bez zakładania znaku mianownika. Przy h=1−X→0 zachodzi dokładnie v_X=atanh(h), α_X=π/2−arcsin(h); wyraz kontaktowy jest −[1+S−(π/2)(1−k)(1−θ)]h+O(h²). Dla ustalonej niskiej wagi h≈1/log q. Osłona na skali −κq/log q nie wynika więc z kontaktu: skala członu głównego to q/(log q)². Potrzeba błędu o(εh) albo osobnej osłony warstwy, bo nieuszczegółowiony O(ε²) może mieć ten sam rząd. Nie ma kontrprzykładu do zaniku pełnej wariacji; (12) jeszcze niezamknięta.

### G06 · osłona końca wspólnej drogi

Zgłoszono osłonę warstwy X→1 ze stratą exp(−cq/(log q)²) zamiast exp(−κq/log q), bez osobnych siodeł dla najmniejszych n. Dodatkowy wykładnik niskich wag kontrolowany na wspólnej drodze pierwszej wagi, z sumowalnymi e^−D_n i wielomianowymi prefaktorami. Przed przyjęciem G06 trzeba sprawdzić jednorazowe złożenie tej osłony z dokładną resztą odcięcia (17), wszystkimi innymi składnikami i pełną wariacją bez podwójnego liczenia.

### G06 · dokładny rozkład reszty i świadek warunkowy

Przy tym samym interpolowanym odcięciu J_N, L[g]=A[g]+B[g]; A zawiera +J_N i B zawiera −J_N. Odniesienie to tylko A[h_1] na skończonej drodze; różnica z pierwotnym pionem jest osobnym ogonem, nie nowym J_N. Przy ustalonym θ_b>0 skok na krótkim brzegu koło zera znika dokładnie. Przeniesienie niskich A[h_n] poza K kosztuje O(qε⁵), do pochłonięcia przez stratę q/T² przy potwierdzonych osłonach końców. Brak: jawna homologia i ważona wariacja sumy B[h_n] dla log(4)/(3L)≤σ_n<σ₀ po odsunięciu od K. Warunkowo cały Fredholm daje przeciwny znak dla tych samych całkowitych p,m; jest to świadek dla krańca c₁, nie identyfikacja obu krańców lub wszystkich punktów skupienia.

### G06 · osłona odcięcia niskich wag do kontroli krzyżowej

Przy θ_b>0 i stałym X_c<1, dla każdego n osobno, deformacja całki z 0 do X_c przez x_c⁺ daje końcową całkę z x_c⁺ do X_c minus J_N. N-krotne całkowanie przez części kasuje dolne wyrazy dokładnie i pozostawia wyrazy w x_c⁺ oraz całkę z h_n^(N). Na dysku o promieniu εR_c, wewnątrz |Im z|<π/2, wspólna osłona |h_n|≤e^(-D_n). Zgłoszona osłona ważonej wariacji jest O(q^A exp(−κq/log q)) po sumie n. Pomocniczy ujemny odcinek daje zerowe momenty dla m−i−j≥2 na całym pierwotnym pionie, nie na jego połowach osobno. Nie włączać jeszcze jako bezwarunkowego świadectwa: sprawdzić fazę i łączenie pionów dla dosłownego mianownika, położenie względem K oraz cały Fredholm. Wynik dla c₁ nie daje c₂.

### G06 · niezależna kontrola i poprawka drugiego krańca

Recenzja obala bezpośrednią punktową małość ważonego B_N na pierwotnym konturze: przy ustalonej dodatniej Re w wkład x=0 może rosnąć po zważeniu. Nie obala to tezy po deformacji. Przy ustalonym θ_b>0 krótki przedział [-Bε²,0] nie sięga punktu rozgałęzienia, więc miara skoku jest dokładnie zerowa. Początkową część x∈[0,X_m] opanowano po przesunięciu w na prawą drogę, nie przez w=0. Dla c₁ sprawdzono składanie Fredholma bez podwójnego J_N oraz usuwalną przekątną; pozostały jednostajna deformacja łączników U_± i końca X_c (kontrola krzyżowa) oraz konkretne dane konturowe.

Drugi kraniec: dla r=n_j i N=n_(j−1)=√r należy zachować D_N=N, nie zastępować w (28) przez O(q) i następnie pochłaniać O(q), bo q nie jest o(q log T/T²). Przy q≈r, H_N=O(T), dodatniej pochodnej działania w regularnej karcie oraz a=log(N/n), poprawna prawa strona to O(T+√q)−c q a/T²−c' q e^(-2a). Minimalizacja sumy ujemnych kosztów daje ~ q log T/T², która rzeczywiście pochłania O(T+√q). To naprawia rachunek dla n≤N w karcie; nie tworzy pełnej osłony na rzeczywistej drodze ani jednolitego dolnego świadectwa (33) dla wszystkich rzędów. Równość profilu skalarnego i rzeczywistych minimów nadal otwarta.

### G06 · łączniki i osobny przypadek c₂

W recenzji łączników U₋ i U₊ nie potrzeba konturu zależnego od każdej wysokości: po ustaleniu dolnej drogi z marginesem 2cε pochodna Im x względem wysokości jest dodatnia, zaś zmiana Re x jest O(ε/L). Dla górnego konturu w o ograniczonym Re w mamy więc utratę co najwyżej O(ε/L). Podnosić wolno rozdzieloną skończoną grupę, nie pełny szereg theta poza domeną jego zbieżności. Na zamknięciu przy X_c wymóg surowego zaniku fazowego jest zbyt mocny; osłona dotyczy V_N−J_N po odjęciu brzegu, z (44.4), i wymaga tego samego odcięcia po obu stronach. Deformację momentów wykonuje się bez przecięcia w=0 przed dołożeniem normalizacji G.

Dla c₂ skorygowany koszt na regularnej karcie daje ubytek cq log T/T². Widać bez wyznaczania minimum: jeżeli a≥½ log T, działa q a/T²; w przeciwnym razie q e^(−2a)>q/T. Przy interpretacji w normie wariacji każda waga ma własny prostokąt; nie zakłada się bliskości miar dwóch różnych konturów. Potrzebne są również G_x>0 dla odpowiednio małego dodatniego θ_b oraz niezależne zewnętrzne osłony (13) i LXXIX. Nie ma nadal jednolitej dolnej osłony (33) dla wszystkich dużych r ani identyfikacji zbioru punktów skupienia na podstawie samych dwóch podciągów.

**A01/R, 19 XII, 11:30.** Dopuszczalny blok Hermite’a CLXXVI może zawierać parę a=e^n, a′=e^n(1+1/n) przy n proporcjonalnym do T. Jego rozstaw na skali logarytmicznej wynosi O(T⁻²), lecz szerokość względna jest rzędu 1/T, nie q^(−ξ). Nie wolno więc automatycznie użyć (78.6) ani unikania pierwiastków (80.6). Nie jest to luka literalnej (188.2), która zostawia te bloki w J; następna kontrola dotyczy bezpośrednio (186.4).

**A01/R, 19 XII, 11:50.** CLXXXVI (186.4) dotyczy całej podpisanej sumy J, nie osobnych bloków CLXXVI. Po osiągnięciu normy M pożądana lokalna koncentracja na tej samej skali fizycznej 1/q ma błąd o(1), odrębny od o(β²) z części końcowej. Nie jest bezwarunkowa: wymaga zespolonej osłony na skali √q, tej samej gałęzi p_e i zachowania reprezentacji CXXII (122.4).

**A01/R, 19 XII, 12:10.** CXXII (122.4) daje wspólny mnożnik, a podniesienie rzędu kosztuje O(q^(1/50))=o(√q). Nie wystarcza to bez zespolonej, jednostajnej osłony faktycznej podpisanej sumy na malejących promieniach a_j w CLXXVII §3 (kontrole (10)–(11)). To pierwsze dokładne otwarte wejście do globalnego J z (186.4).

**A01/R, 19 XII, 12:30.** Przejście o_j(R)→o(Ra_j) nie jest jednostajne wprost. Ustala się a_j dla stałego j, następnie rosnące progi Q_j tak, by γ_(j,q)+E_(j,q)/R≤a_j/j, po czym diagonalizuje j(q). Zmiana skali i koszt tego samego podniesienia są wtedy poprawne przy źródłowej osłonie konturowej i granicznym zapasie CLXXXVII §1–3, który nadal podlega niezależnej kontroli.

**A01/R, 19 XII, 12:50.** Trwały styk CLXXXVII §1–3, połączony ze źródłowymi osłonami CLXXVII, daje log⁺ normy całej podpisanej sumy J = o_j(R) i stratę poza zachowaną kartą. Nie daje ujemnego zapasu na karcie styku. Nie wolno wyprowadzić go z samej zbieżności M_bl→B_k. Kolejna kontrola dotyczy tego, czy pełna hipoteza trwałego styku jest niezależna, czy wynika na literalnej gałęzi.

**A01/R, 19 XII, 13:10.** Trwały styk jest przesłanką wybranej gałęzi III CLXXIX, nie niezależnym ukrytym założeniem literalnego (188.2) ani uniwersalnym wnioskiem z M_bl→B_k. Dla (188.1) trzeba jawnie rozdzielić I–III; poprawna logika tego rozdziału nie potwierdza automatycznie wejść analitycznych w I i II.

**A01/R, 19 XII, 13:30.** W CLXXIX §1 wystarcza C_*>C_e(θ), nie silniejsze C_*>B_k; z C_e(θ)>B_k−η wynika potrzebny zakres rozmiaru. Pierwszym niedomkniętym analitycznie krokiem jest przeniesienie lokalnego przedziału wysokości na znak przy dwóch maksymalizatorach (CXLVIII–CXLIX i Alfa CL). Nie wymaga zakładania gałęzi trwałego styku.

**A01/R, 19 XII, 13:50.** Dla literalnego podprzypadku I z dwiema różnymi lokalizacjami, model czteropunktowy daje dwa przeciwne znaki przy tych samych całkowitych p′,m′, po warunkowym dopasowaniu podpisanych wag i teleskopowaniu Fredholma. Nie zamyka innych podprzypadków I ani gałęzi II, która wymaga niezależnego testu (93.4).

**A01/R, 19 XII, 14:10.** W CLXXIX II odtworzono dwa znaki modelu przy tych samych całkowitych rozmiarach z (93.4), bez trwałego styku. Nadal trzeba przenieść małą normę H∞* wszystkich prawych bloków na dokładny pełny iloraz Fredholma przy tej samej M° i skali o(β²), bez dzielenia przez 1+Z.

A01/R (19 XII, 15:50 UTC): na dolnym lewym pionie przesunięcie zespolonej wagi kosztuje O_j(T⁻²), lecz przesunięcie wysokości daje jawny człon −2 ε l_X Z_X^(1−k)y rzędu T⁻¹. Zastąpienie siodła przez nieruchomy środek kosztuje O_j(ε²) w działaniu na lokalnym ramieniu (kwadratowa strata). Wspólna droga wraz z pionami i łącznikami korzysta z geometrii i rozwinięć LII/XLIV; ścisłe porównanie całej podpisanej reszty oraz pełne (146.2) wciąż otwarte.

A01/R (19 XII, 16:10 UTC): na rozpatrywanym dolnym pionie wraz z krótkimi łącznikami jawny liniowy człon wysokości daje stratę c_j R na wspólnym dysku; q/T²+T+N_B log T=o_j(R). Podpisany Hermite odejmuje D_B tylko raz. Jest to lokalna kontrola na uprzednio ustalonej drodze i budżecie, nie kontrola pozostałych odcinków (146.2).

A01/R (19 XII, 16:30 UTC): zrekonstruowano lokalną podpisaną stratę na lewym ramieniu do nieruchomego szwu, z kosztem O_j(q/T²) dla krótkich uzupełnień i jednym odjęciem D_B. Pierwszy nieobjęty fragment to prawe ramię i szew: sam warunek e^t₀ sin δ>δ nie certyfikuje fizycznych uzupełnień. Nie zaliczono (146.2).

A01/R (19 XII, 16:50 UTC): prawe lokalne ramię i fizyczny szew przy t₀ zrekonstruowane z warunkiem e^t₀ sin δ>δ i ścisłą podpisaną stratą c_j R na wspólnym dysku; −D_B odjęte raz. Jeszcze nie sprawdzono fizycznego przejścia przy prawym t=M do dalekiego ogona i jego zewnętrznych łączników. (146.2) pozostaje otwarte.

A01/R (19 XII, 17:10 UTC): przejście od prawego ramienia do dalekiego ogona łącznie z zewnętrznym pionem ma osłonę absolutną exp(−D_B−c_out,j R+o_j(R)), jeśli próg M wybiera się od początku z dodatkowym zapasem. Wspólna fizyczna homologia na tej części nie wymaga osobnego przesuwania bocznej drogi w. Nadal kontrola kompletnego podziału i pozostałych szwów (146.2).

A01/R: miejscowy prostokąt i dwa centralne szwy dają jeden zorientowany brzeg i zgodny podpisany budżet przy danych LII–LIII. Nie są zaliczone dołączenie bocznych krawędzi v=±h₂ do fizycznych ramion w, globalne połączenia X_m,U_- i identyczność z pierwotną drogą momentową.
