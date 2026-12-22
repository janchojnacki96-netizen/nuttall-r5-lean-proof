# Tor B · dziennik

Pierwsze zadanie: **H01**. Recenzent: **E**. Stan: pierwsze zadanie dostarczone w zwykłym Chat Pro, najwyższy dostępny poziom. Wynik i recenzja nie są jeszcze zatwierdzone.

## H01 · Transformata i kontur

XVIII–XIX, (19.3)–(19.7). Odtworzyć deformację dla obu znaków parametru, pion w zerze, przesunięcie $\varepsilon^5$, odcinki poziome i końce obcięcia. Uzasadnić każdą zamianę sumy z całką oraz spadek fazy z osłoną reszty na całej użytej drodze.

## H02 · Problem macierzowy

XX, XXIII–XXIV. Po H01 sprawdzić skoki w obu kartach, granice w węzłach i normę operatora Cauchy’ego dla malejącej soczewki, zwłaszcza gdy $\chi\asymp a\to0$. Odzyskać pierwszą kolumnę w końcu obcięcia. Wykluczyć użycie odwracalności bloku, której ma dopiero dowodzić argument.

## H03 · Znak i progi

Po H02 odtworzyć podział zakresów z XXI §§2–4 i XXIV §5, także dla $\theta\to1$. Dla H1 i H2 sprawdzić pochodne progu, małe rozmiary, zewnętrzny znak i kolejność wyboru stałych w XXI §6. Osobno H3 w XXII (22.5)–(22.7), w tym cztery węzły i jeden wspólny czas. Oznaczyć dokładnie, które wnioski wymagają H3.

## H04 · Twierdzenie 1

Z XXXIV.2 i XXXV §1 odtworzyć (34.2) z jawnym wykazem użytych części H01–H03. Oddzielić sumy skończone od szeregów i sprawdzić kontrolę stopni, liczności, współczynników i ogona. Dla każdego ustalonego $\alpha>0$ i $r$ wykazać po F01, że wybór $q\ge\max(q_0,2r,e^{2C_f})$ wystarcza jednocześnie dla $p\le r$ na całej półosi. Nie zakładać (35.2) ani jednego progu dla wszystkich $\alpha$.

## H05 · Niezależna droga

CLXXX, CC, CCI. Dla sum skończonych i $0<\alpha\le1$ sprawdzić odcięcie ogona oraz koncentrację na pozostałym odcinku dla każdego ustalonego $r$. Zapisać osobną wersję istnienia możliwą do przyjęcia nawet przy luce w H04.

## A01 · Pierwsza poprawka

CLXXVI–CLXXVIII, CCVI–CCVIII, CCXIV–CCXVIII. Sprawdzić koszt interpolacji, łączne momenty grup, znoszenie wag i trwały styk. Przy (176.1) odzyskać obie strony oszacowania dla $E_r$. W CCXXIV–CCXXVII zweryfikować każdą granicę z deklarowanego przedziału przy niezmienionym początku szeregu i dowolnie małej sumie zmian.

## B01 · Druga poprawka

CXC–CXCIII i CCXLVII–CCL. Priorytet mają kontur CCXLVIII §2 i wybór progu CCXLIX §2 przy remisie. Sprawdzić pełną fazę, koszt grupy, hipotezy (91.5), (190.1) i ich różne zakresy. Do każdego wiersza CCL §2 przypisać własny błąd, w tym warunki dla $o(W^{-2})$. Wykluczyć automatyczne utożsamienie asymptotyki z dokładną liczbą całkowitą.

### H01 · pierwsze wyprowadzenie przekazane do recenzji

Dwustronna transformata z wielomianem Taylora po lewej istnieje dla Re w>0; w lewo kontynuuje się wyrażenie meromorficzne, nie samą całkę. Potrzebne są jawne odcinki nad obcięciem, kontrola przesunięcia wyjścia bez przeskoku przez w=0 i normalna zbieżność pełnej sumy na każdej użytej części jej pasa. Pojedynczych składników nie wolno regularizować w zerze na podstawie parzystości pełnej sumy. Podano argument dla stałego θ_c<1, nie przy θ→1. Recenzja sprawdza niezależnie osłonę pionów i zamknięcia.

Recenzja H01 znalazła błąd obszaru całki Cauchy’ego i sprawdziła lokalną poprawkę. Ponownie porównywane są miejsca użycia w XVIII–XIX i zakres stałego θ_c<1. Szczegóły i dowód poprawki w GAPS.md.


### H01 · zatwierdzony skorygowany lemat

Potwierdzono (19.3)–(19.7) dla ustalonego $\theta_c<1$, $0\le\theta\le\theta_c$, ustalonego $k\in\{3/2,5/2,\ldots\}$, $|\delta|\le C_0\varepsilon$, $qU\le C_U\log q$ i dostatecznie dużego $q$, pod warunkami skalarnymi określonymi w XVIII–XIX. Na dodatniej półosi transformata z pełnymi jetami rozszerza się meromorficznie, z możliwym biegunem tylko w zerze. Kolejność: deformacja pełnej transformaty bez zmiany indeksu względem zera, obcięcie na $\pm V$, rozdzielenie wag, pozostawienie obu łączników. Osłona pełnego szeregu wykorzystuje ścisły pas $\lvert\Im z\rvert\le\pi/2-c\varepsilon^2$ i sumowalność po kwadracie indeksu. Jednostajny ubytek na wyjściu ma rząd $\varepsilon(v-b)^{3/2}$: przy $a=0$ zapewnia go dodatnia część rzeczywista $\int_0^1 (1-s^2+ivs)^{-1}ds$, nie ciągłość samej osłony. Rzeczywiste przesunięcie $\varepsilon^5$ kosztuje $O(\varepsilon^5)$; wyrażenie $C\varepsilon^2\tau-c\varepsilon\tau^{3/2}$ ma maksimum $O(\varepsilon^4)$ i nie znosi zapasu rzędu $\varepsilon^3$. Wysokie piony mają całkowalną potęgową majorantę po wyborze stałego $V$; stałe po tym wyborze nie zależą od $q$. Oba zespoły łączników są częścią dokładnej równości, a łączna wariacja znormalizowanych miar reszt wynosi najwyżej $\exp(-cq\varepsilon^3)$.

Właściwy podział całki Cauchy’ego: 0 w obszarze wewnętrznym poza cięciem, −1/T(w) na zewnątrz. W formule fazy należy zachować człon residuum skoku, a zapis prefaktora ilorazem różnicowym nie zmienia się. Obie niezależne kontrole potwierdziły naprawę. Wniosek nie obejmuje $\theta\to1$, odwracalności macierzy ani błędu rosnącego wyznacznika. Te zobowiązania są osobne.

### H02 · zgodność niezależnych rachunków i otwarta jednostajność

W XX.2 odwracalność wynika z jednorodnego równania przed konstrukcją wielomianów; do jądra nie potrzeba niższych bloków. Dokładne rozwinięcie Fredholma wykorzystuje przeniesioną wagę, a odejmowanie zarówno wierszy, jak i kolumn przynosi dwie potęgi szerokości okna. Kontrola końców wymaga pierwszej kolumny, nie ograniczonej drugiej kolumny, która może mieć logarytm. Właściwa małość jest iloczynem normy skoku i normy operatora Cauchy'ego. Oba tory potwierdzają konstrukcję przy jawnych założeniach; pozostał audyt wspólnych stałych na rzeczywistej rodzinie z XXIII, w tym kątów, promienia, kart i obcięć. Ciągłość znaku odniesienia nie przechodzi automatycznie przez zmianę dyskretnego J na drodze otwartej.

### H02 · VERIFIED dla rzeczywistych rodzin XX–XXI

Rozwinięto skrót XXIII: końce rozdzielone, niezerowy współczynnik fazy i jednostajne karty przy λ≥λ_*>0. Przy λ→0 zbliżenie końców jest rzeczywiste i wymaga osobnego argumentu. Pionowe wyjście XXI ma zapas zaniku χ≈a, ale od brzegu soczewki dzieli je kąt co najmniej π/4 w zmniejszonej karcie. Na obwodach przecięcia poprzeczne, różne punkty przecięć rozdzielone co najmniej cρ; przeciwne brzegi rozdzielone co najmniej cρ. Dzieląc na O(ρ⁻¹) fragmentów otrzymujemy normę O(ρ⁻²) z lokalnej transformaty Hilberta, testu Schura dla 1/(s+t), i osłon Hilberta–Schmidta poza stykami. W kontrakcji mnożymy tę normę przez rozmiar skoku. Pierwsza kolumna analityczna w końcu otwartej drogi, mimo logarytmu drugiej; rdzeń równania jednorodnego nie zakłada odwracalności pełnej macierzy ani mniejszych bloków.

Rozwinięcie Fredholma wymaga pary K_q i dμ=e^{q(2G−ℓ)}dν, nie K_q z pierwotną dν. Masa okien może rosnąć jak O(1+ε²|Z|); odejmowanie wierszy **i** kolumn daje czynnik kwadratu szerokości i sumowalność dla |Z|≤q^{1−σ}. Dopuszczalna norma O(ρ⁻²) wystarcza, bez osobnego twierdzenia O(1). Odwracalność nie ustala znaku, nie wolno też według niej kontynuować znaku przez skoki liczby jetów J na otwartym odcinku. H03 sprawdza znak osobno.

### H03 · CONDITIONAL: punkt dodatni wymaga wspólnego progu

Pierwsza kontrola wydziela dodatni oryginalny test w ogonie, następnie dokładne porównanie przez pełną transformatę, transport znaku odniesienia przy stałym indeksie n i przeniesienie przez iloraz. Nie wolno utożsamiać tego z kontynuacją otwartego odcinka zmieniającego liczbę jetów J. Z pozostającego zakresu wydzielono małe p/q, kontrolę pełnego szeregu przy θ→1 i krytyczny obszar z małym |Z|. Przesłanka do ostatecznej recenzji: wspólny wybór C₀ zapewniający ścisły znak dla A(t)≥C₀r i jednostajną osłonę porównania od strony A(t)<C₀r aż do równości. Odrębnie należy sprawdzić świadek H3 z tym samym czasem i czterema węzłami. Samo H02 tych wejść nie daje.

### H03 · wspólny próg ogona

Najpierw ustalamy próg ścisłej dodatniości rzeczywistego ogona z kryterium Tody, potem C₀ większe od niego i osłonę konturową na A≤2C₀r. Nie ma koła w wyborze stałych. Dla q∼r i A=C₀r, D=1/ε spełnia D exp(D)→1/C₀, więc ε ma dodatnią granicę, θ→1. Nie wolno w tym miejscu cytować osłon dla ustalonego θ_c<1. W reżimie pełnej transformaty kontrolujemy całe minory, nie tylko masę obciętych pionów. Dodatni znak oryginału na styku dostarcza niezależny ogon; znak pomocniczej rodziny odniesienia przenosimy dopiero w obszarze stałego indeksu regularizacji. Pozostają rzeczywiste lokalne progi (21.5) oraz zakres czterech węzłów oczekiwany w (22.5)–(22.7); nierówność H≤−ce przy e→0 nie daje sama Z=o(1).

### H04/H05 · zakres rozwiązania przekazanego do recenzji

H04 — zgłoszony niezależny od (34.2) dowód istnienia dla każdego ustalonego α>0, przy F>0 i skończonej sumie lub wielomianowych ograniczeniach liczności wag i współczynników oraz ograniczonych stopniach szeregu. Nie daje p bliskiego q. Niech n=m−1, u=s−t, n=u A'(s), A(x)=a₁ exp(b₀x^α), M=A(s), b=κ_s u, κ_s=b₀αs^(α−1). Wielomian P(z)=∫_t^∞(v−t−uz)^n f(v)dv ma j-te pochodne w zerze n!u^j(I^mf)^(j)(t) dla j≤n. Zatem podpisane wyznaczniki różnią się wyłącznie przez dodatnią kongruencję i skalę, także przy t=0.

Dla α≥1, b≥1, zmienna y=κ_s(v−s) daje ψ(y)=b₀[(s+y/κ_s)^α−s^α]≥y. R=e^ψ−1−y jest ≥c_a|y| na |y|≥a. Ujemna strona: |ψ|≤|y|; dodatnia strona: R≥e^ψ−1−ψ. To absorbuje koszt exp(νψ) dla obu znaków ν. Po wydzieleniu (1−z)^n, b log|1+y/[b(1−z)]|≤y+ε|y| na całej rzeczywistej drodze dla małego stałego dysku z. Deformuje się tylko mały zwarty odcinek wokół s, nie część aż do t=0 ani ogon do nieskończoności. Wspólna krzywizna lokalna 1/b+β, β=1+(α−1)/(αb₀s^α), daje zespolony wyraz Gaussa oddzielony od zera i jednostajny błąd względny O(M^−1/5). Tu M≥c n/log n. Krzywizna −log(P) w zerze to n bβ/(1+bβ)+O(1), a na mniejszym dysku druga pochodna ma rozmiar O(n); stosuje się kryterium Tody. Dla b<1 mamy A(t)≥M exp(−b)>n/e z wypukłości i osobno stosujemy Todę do f w ogonie, przenosząc znak na całki. Zakres 0<α<1 ma osobną osłonę rzeczywistych ogonów; nierówności wypukłej ψ≥y nie stosuje się tam. Stałe zależą od F i α.

H05 — alternatywny argument CLXXX, CC, CCI zgłoszony dla skończonej sumy, 0<α≤1 i ustalonego r: rzeczywista koncentracja na zwartym zakresie wraz z osłoną Gaussa na ogonie; wspólny ogon dzięki zachowaniu ścisłych znaków po całkowaniu. Nie daje osłony liniowego pasma p≤ηm ani algorytmu rozstrzygania dokładnego zera z arytmetyki przybliżonej. Przy α>1 nie przenosić uzasadnienia dla odsuniętej poziomo niezwartnej drogi. Oba zadania czekają na niezależny odczyt i kontrolę.

### H05 · VERIFIED (niezależne od H04)

Kontrola B i niezależne odtworzenie koordynatora na CLXXX, CC i CCI (b14e321b). Dla każdego ustalonego r, skończonej sumy z F>0 i 0<k≤1, od pewnego m₀ znaki wszystkich p≤r są ścisłe na całej półosi. Dla zadanego m odcięcie ogona w CLXXX daje holomorficzne przybliżenie standardowego Gaussa. Poziomy dziedziczą wspólny ogon t≥t₀ z poziomu 0 przez CC: (R=B_p/A_{p−1})' = −A_p B_{p−1}/A_{p−1}², R(∞)=0 przy dodatnich niższych wyznacznikach. Granica ma czynnik L z podwójnie wykładniczym zanikiem, który pochłania wszystkie stałe potęgi skal.

Na 0≤t≤t₀, n=m−1, V(x)=a₁exp(b₀x^k)−ν₁b₀x^k. Normalizujemy miarę w^n f(t+w)dw. Siodło uV'(t+u)=n i h=u B'(t+u)∼k log n. Mając c/√(nh) dolnej masy po wyjęciu wysokości siodła, z osłony krzywizny nh na |v−1|≤1/h (v=w/u) dostajemy O_j(h^(−j/2)) dla momentów |√n(1/v−1)|^j. Poza oknem na [1/2,2] działa strata cn/h. Styczna do V dominuje od dołu na wypukłym ogonie, a na pozostałym ustalonym kompakcie dąży jednostajnie do −∞; stąd globalna osłona fazy n(log v+1−v). Małe v mają wykładniczo małą masę mimo czynnika v^−j, duże v liniowy zanik. Wszystkie osłony są jednostajne w t na kompakcie. Rozwijamy najpierw formalny log e^(√n z)(1−z/(√n v))^n do skończonego stopnia, potem potęgujemy i liczymy średnie współczynników; nie podstawiamy średniej do logarytmu. Współczynniki zbiegają do Gaussa, jego podpisany wyznacznik to ∏j!. W zerze używamy wyłącznie pochodnych jądra, nie f. F01 kończy istnienie. To nie jest liniowe pasmo rosnących p ani dowód dla nieskończonych szeregów.

### G04 · górny poziom

Na m=ceil(max(X_b,X_J)+C) w zakresie XLVII: brzeg O(h⁶), model ostatniej wagi ma zapas c h², reszta o(h²); znak odniesienia przenosi się z zewnętrznego dodatniego testu przez ciągłość i niezerowość przy stałym indeksie regularizacji. Pokrycie wszystkich p≤r i t≥0 korzysta poza osłoną wewnętrzną z małych rozmiarów i dalekiego ogona CCXXXIV, nie z ekstrapolacji CCXXXVII. Dopełnić porównanie z dolnym świadkiem oraz jednoznaczność punktu przejścia, remis i szerokość okna (47.1), (47.7). A01: algebraiczny znak poprawki ujemny; przeniesienie z profilu na minimum na dodatnim brzegu niezatwierdzone.

### H04-R · niezależna recenzja rzeczywistej redukcji

Dla skończonej klasy XXXIV §1 i ustalonego 0<α<1 odtworzono ścisłe znaki dla p≤η_f m, jednostajnie po t≥0, oraz ogon. Na małym złożonym łuku przy dodatnim siodle oba łączniki zostają w osłonie, bez przesuwania końca v=0; osłona Gaussa na wspólnym dysku uzasadnia brak zer i estymaty Cauchy’ego. Dla b<1 zachodzi A(t)≥e^−2(m−1), więc działa ogon. Nie rozstrzyga to wnętrza (34.2), nieskończonych szeregów ani jednostajności po α.

### A01 · norma momentów nie zastępuje rzeczywistego świadka

Sprawdzono rachunek kosztu Hermite’a i odzyskanie momentu grupy testem o koszcie e^o(R), bez izolowania jej prawie równych składowych. CCVIII pokrywa przedziałami profil skalarny: jeżeli T−√T należy do odpowiedniego przedziału, koszt TD_i e^(−T)≤Te^(−√T)→0, a lokalizacja zmienia się o O(T^(−1/2)). Nie jest to osłona minimum. Pierwsze nieodtworzone przejście: od (176.4) do fizycznej (10) w tej samej normalizacji (LXXIX, CXXII, CXLVI), a następnie (15)–(16) i znak. Przy dodatnim trwałym styku lim M_bl=B_k>0 dolna nierówność nie wynika z CLXXVII; CCVI obsługuje profil zerowy, a CCVIII używa osobnego (188.1). A01 warunkowe, nie jako wynik o rzeczywistych minimach.

### B01 · druga poprawka pozostaje warunkowa

Literalna droga v w CCXLVIII §2 i kierunek zaniku na trzech odcinkach sprawdzone. Remis z brzegiem przy ℓ=1 rozstrzyga różnica krzywizn dla małego dodatniego czasu, w modelu skalarnym. Pierwszy niezaliczony krok: wspólna kontrola reszty, pochodnych po E, log ρ i θ, gałęzi, amplitudy i łączników na odcinku u wysokości H₀/δ, z błędem o(E+ρ^a); potrzebna do oddzielenia dowolnie bliskich dokładnych progów CCXLIX §2. Liczność wag (91.5) nie ogranicza kosztu kasowania (190.1): pary wag o A_j=2^j i różnicy exp(−A_j²) dają logarytmiczną liczność, lecz koszt rzędu A_j². Z E_r=Q_r+o(W⁻²) wolno wnioskować jedynie błąd o(r/(TW²)) w m, nie dokładny sufit, gdy ta skala rośnie. Nie zaliczono jeszcze tabeli CCL §2.

### A01 · ślepa recenzja trwałego styku

Dla małego k dodatni prosty pierwiastek powstaje ze skali v=kz, z z*=3P/(8−3P), P=π/2. Koszt przy θ=0 jest dodatni z rozwinięcia v tanh²v−P(1−k)(v−tanh v)=v³(1−P(1−k)/3)+O(v⁵). Ścisła wklęsłość w θ na lokalnym prostokącie umożliwia skalarne b(x)=D(x,θ(x)), które zapewnia remis z brzegiem na całym przedziale; pojedyncze ustalone dodatnie położenie nie wystarcza. Próbkowanie na rzadkich skalach pokazuje, że sama liczność i koszt interpolacji (176.1) nie wykluczają tej geometrii. Nie jest to kontrprzykład do (188.1). Wciąż potrzeba normy wewnętrznego funkcjonału na większych dyskach i pełnego mieszanego błędu o(β²), przy wspólnym p,m.

### B01 · wysoka deformacja a separacja progów

Na wysokiej lewej drodze amplituda jest rozdzielona przed deformacją; nieskończony szereg nie opuszcza dziedziny zbieżności. Przy wejściach XXXVI (36.3), XCI (91.4) odzyskano górny zanik wzdłuż pionu/poziomu oraz lewego łącznika; składnik e^u zostaje w całce po wysokości jako różnica brzegowa ograniczona przez 2e^(Re u). Prawy łącznik pozostaje poniżej π/2; za odcięciem wraca szereg pierwotny. To nie daje różnicowej osłony między bardzo bliskimi progami CCXLIX §2. Do niej potrzeba małego względnego błędu dla P_z i P_E także po różniczkowaniu po log ρ, na wspólnej aktywnej karcie z ruchomym q(E), oraz odrębnej kontroli kosztu kasowania i odtworzenia amplitudy. Nie różniczkować osobno logarytmu sumy grupowej w jej zerze.

### A01 · które o(β²) jest niezbędne

Przy wejściach (101.2), XCIII (93.4) i normie J rozwinięcie (188.2) rozdziela błąd aproksymacji o(β²) od wkładu mieszanego O(||J||·(β|1+Z|+β²)), bez odwracania potencjalnie osobliwego bloku końców. Para wpisów mieszanych kosztuje O(β), z dodatkowym kofaktorem rzędu |1+Z|+β; dwie pary kosztują O(β²). Dla ||J||=O(1) i |1+Z|≥Kβ względny błąd wobec |1+Z|² można zmniejszyć dużym K. Przy |1+Z|=o(β) potrzeba osobnej małości normy J; ||J||≤C exp(−cA) przy dużym ustalonym A daje dowolnie mały ułamek β², nie dosłowne o(β²). Pierwszy brak: jednostajna osłona normy na powiększonych dyskach po zamrożeniu rzeczywistych prostokątów (CLXXVII §3 / CLXXXVII §3) i jawne ilościowe użycie (101.2). Sam profil rzeczywisty nie ogranicza normy analitycznej.

### B01 · rozdzielenie przy jawnym zapasie

Na oknie θ∈[T⁻⁶,2T⁻⁶], z jednostajnej osłony wartości η oraz −P_E≥cU, każdy prosty rzeczywisty próg odchyla się od kandydata skalarnego z θ=0 o najwyżej C(η+T⁻⁴(log T)²)/U. Gdy różnica czołowych kandydatów jest większa niż czterokrotność maksymalnego błędu, zwycięzca pozostaje jednoznaczny przez całe okno. Dla η=T^(−1+o(1)) wystarcza odstęp T^(−β), 0<β<1; błąd zaokrąglenia q rzędu T/r jest wtedy mniejszy. To nie daje dokładnego minimum ani znaku minorów. Przy arbitralnie małych odstępach potrzebne osłony mieszanych pochodnych, liczone przy stałym fizycznym θ (∂logρ|θ = ∂logρ|z − 2z∂z) oraz dla ruchomego q(E). (190.1) o koszcie grupy pierwotnej nie przenosi się automatycznie na później wydzielone części.

### A01 · doprecyzowanie wyboru promieni w CLXXXVII §3

Do osłony o(Ra_j) nie wystarcza błąd o(R), gdy a_j→0. Dla ustalonego j wybieramy dodatni a_j poniżej ograniczenia geometrycznego, następnie dostatecznie wysokie odcięcie q, by E_(q,j)/(Ra_j)≤1/j, Ta_j≥j, i dopiero zwiększamy j. Składnik q/T² dzieli się przez Ra_j do 1/(Ta_j). Wspólne boki porównuje się po dokładnej homologii pod holomorficznymi funkcjonałami, nie za pomocą wariacji dwóch różnych podpór. Warunkowo na lokalnych osłonach CXXII/CLXXVII odzyskano normę wewnętrzną. Wciąż trzeba skontrolować (101.2) i XCIII na faktycznych większych dyskach końcowych i wszystkie miary zewnętrzne: błąd Cβ² o niekontrolowanej stałej może odwrócić znak główny −β² w przypadku małej normy J.

### B01 · korekta normalizacji (77.1)

Sprawdzono literalny model w ALFA_LXXVII (77.1) na b14e321b: G*=l(X)(α−(π/2)ρ^(2−2k))/(1−ρ²z)−EV(X). Model G_old z wstępnej kontroli równa się (1−ρ²z)G*. Wartości dla θ=0 się zgadzają, ale ∂E∂z(G*−G_old)=−ρ²(V+zV_z). Już dla ρ=(log T)^−1 koszt jest rzędu ρ² log(1/ρ), większy od T^(−1+o(1)); to błąd modelu pomocniczego audytu, nie wykazany błąd źródła. Operatory przy stałym θ spełniają [∂logρ|θ, ∂z]=2∂z. Geometria poprawionego modelu z q(E) mieści się w budżecie; warunkiem do ścisłej wersji (C2) pozostaje osłona ∂²_h regularizowanego działania dla h=1/L na wspólnym zespolonym polidysku o promieniach odwrotnie wielomianowych w ρ^(−1) i 1+U.

### A01 · jawna reszta aproksymacji na dyskach końcowych

Przy lokalnej znormalizowanej wariacji O(1) i zewnętrznej wariacji ρ_ext=O_N(q^(−N)) zaproponowany budżet reszty ma postać C(q^(−1/2)T^(B+2)+q^(−1/5)T^13+q^(−1)T^40+T^(2D)ρ_ext), z dalszym q^(−1/11)T^B₁ wyłącznie przy zastąpieniu dokładnej masy przez (90.4). Z Tβ→∞ mamy β^(−2)=o(T²), więc taki budżet jest o(β²). Rachunek znaku nie zgubił jawnego składnika mieszanego; w drugim przypadku składnik mieszany i resztę można ograniczyć osobno przez po β²/8 przy małej ||J||, pozostawiając znak ujemny. Otwarte są literalne osłony wariacji (XC §5, XCIII §3) z tymi samymi stałymi po zaokrągleniu i dla obu okien czasu.

### B01 · ilościowy krok H3 na wspólnym polidysku

W reżimie ρ=T^(-o(1)) znormalizowane równania siodła mają perturbację C¹ ograniczoną przez C|h|(1/ρ+(1+U)/ρ^(2k)). Dla h_* = cρ/(1+U), U=log(√2/ρ), i 0<k<1/2 jest ona mała na stałej kuli, dzięki czemu argument kontrakcji jest ilościowy. Przy wspólnej analitycznej konstrukcji G, ℓ i reszty potencjału, osłona całego działania O(1) i wzór Cauchy’ego dają |∂²_h F|≤C(1+U)²/ρ². Fizyczne h=1/L mieści się wewnątrz dysku; po podzieleniu rozwinięcia przez h koszt jest T^(-1+o(1)). Nie zastępuje to kontroli sąsiedniego remisu progów, przejścia na rząd całkowity ani pełnego wyznacznika.

### A01 · dokładne kontury i kolejna zależność

Dla literalnych osłon XC–XCIII spadek na początku dalekiego pionu ma skalę qβ³/T, a qβ³/T²=q(Tβ)³/T⁵→∞. W pierścieniu od q^(-1/2)T² do q^(-2/5) spadek o co najmniej cT³ pochłania czynniki wielomianowe. Zależność pozostała: stosunek amplitud w (92.5) ma w źródle promień względny |z−z_*|/(q/T)≤q^(-1/3) wokół z_* dobranego w maksimum rzeczywistego profilu, więc trzeba sprawdzić odwzorowanie na pierścień rzeczywistej karty po strojeniu i zaokrągleniu, oraz niezerowy mianownik. Bez tego ograniczona podpisana masa nie kontroluje wariacji. Przy tych wejściach rachunek Gaussa daje lokalnie O(1), a wybór schodkowy i ubytki fazy dają zewnętrznie O_N(q^(-N)).

### B01 · niemal równy próg a pełny znak po zaokrągleniu

Jeżeli sąsiednie logarytmiczne wagi dzieli 1/r, uzyskana separacja dokładnych progów nie wymusza rozbieżności różnicy wykładników ich mas. Zaokrąglenie q daje |ΔE|≤kT/(2r), potencjalnie więcej niż separacja r^(−1)B₀^(−10). Nie uzasadnia więc zachowania zwycięzcy ani odrzucenia najbliższej części. Poprawne przejście grupuje bliskie składniki przed zastosowaniem XCI (91.1)–(91.4), odzyskuje niezerowy moment grupy, a następnie przez analityczność i nierówność Markowa dobiera czas niezerowej amplitudy. Ten mechanizm nie zastępuje jeszcze niezależnej osłony połączonego wyznacznika 1+2Re Z+O(ρ²|Z|²)+o(1) dla tego samego całkowitego rzędu, ze wszystkimi rzędami Fredholma i odwracalnością odniesienia w obu próbach.

### A01 · (92.5) na pierścieniu i ograniczenie czasowe

Przy ustalonej grupie oraz po wybraniu dobrego rzeczywistego czasu z XCII, na pierścieniu fizycznym zmiana znormalizowanego argumentu amplitudy wynosi najwyżej CTq^(-2/5)=o(q^(-1/3)). Zaokrąglenie przy stałym argumencie fizycznym wykorzystuje niezmiennik q′ε′exp(t′)=qεexp(t) z (122.4); ruch środka siodła po krótkich korektach mieści się w tym samym promieniu. Mianownik lokalny jest niezerowy z (92.5), a oba kontury mają tę samą osłonę O(q^(-1/11)) przez sprzężenie. Nie wolno rozszerzać tego na okno Δθ=O(1/T), bo jego ruch może być dużo większy niż q^(-1/3); dla tłumionej grupy nie należy dzielić przez jej amplitudę. Osobne zobowiązanie: wykazać, że wybór dobrego czasu mieści się w dopuszczalnym oknie drugiego maksimum i zachowuje zapas względem wkładu wewnętrznego.

### B01 · dokładna masa w mieszanym minorze stopnia 2

Bezpośrednia osłona wariacyjna kosztowałaby potęgi T i nie usprawiedliwia tezy ρ²T^(2C)→0. Najpierw zamraża się cały minor z jednym argumentem w każdym z dwóch sprzężonych okien, oddzielając błąd oscylacji kontrolowany przez mały promień i osłony pochodnych od iloczynu dokładnych podpisanych mas. Dopiero na zamrożonym wyrazie otrzymuje się O(ρ²|Z|²); zamiana dokładnej masy przez model jest oddzielną resztą. Powtarzające się okna w wyższych rzędach kontroluje odejmowanie wierszy. Cały wzór warunkowy na jednostajne (EXT), tj. normę zewnętrznego wkładu wraz ze skokiem dla ostatecznych całkowitych p,q oraz odwracalność odniesienia na tej samej drodze.

### A01 · wybór dobrego czasu i korekta recenzji

Wybór rzeczywistego czasu XCII można wykonać w środkowej części szerszego okna CLXXXVII, przy zapasie na krótkie ruchy. Rozszerzenie przedziału stabilnego zwycięzcy poza odcinek maksymalizacji chroni również przed maksimum przy brzegu. W wariancie I nie wolno skreślić końca tylko z wyboru czasu; nie ma automatycznie P₂≤p_e−q^γ/2. Potrzebny jest mieszany rachunek z CLXXXVIII (188.2). W wariancie II trzeba utrzymać zapas A−C₁ przy tym samym p,m. Koordynator sprawdził literalne CLXXXVII §4: y=√q(θ−θ_*), nie q(θ−θ_*), a pochodna w wykładniczym działaniu to (2/k+o(1))x, nie (2k+o(1))x z recenzji. Właściwa skala daje q^γ y²=O(q^(γ−1)(T²+β⁻²))=o(1) dla ruchów O(T/q+1/(qβ)). Nie jest to usterka manuskryptu. Nadal sprawdzany jest pełny budżet dwóch znaków oraz użycie (186.5) po zaokrągleniu.

### B01 · pierwszy zewnętrzny pierścień (EXT)

Po wyborze całkowitych p,q poza oknem o promieniu r^(-7/20), lecz w małej karcie siodła, lokalny spadek r^(3/10−o(1)) pochłania koszt amplitudy r^(1/8+o(1)) i ruch parametrów r^(1/100+o(1)). Użyto momentowych (191.1)–(191.2) bez dzielenia przez podpisaną amplitudę poza dobrym punktem. Osłona dla dwóch sprzężonych pierścieni nie obejmuje ani prawego obszaru |y|>Kr, ani innych grup i pełnego skoku.

### A01 · zapas w dwóch czasach, brak porównania dróg

Dla y=√q(θ−θ_*) na dwóch dostrojonych czasach przy tym samym p,m mamy θ_±−θ_*=O(T/q), więc kara q^γ y²=O(q^(γ−1)T²)=o(1), a ruch p_e jest O(1). W drugim wariancie zostaje zapas A−C₁−o(1). Z (186.5) wynika ścisła osłona normy tylko na tej samej zamrożonej drodze. Aby przenieść osłonę na dokładny funkcjonał, trzeba wykazać ||J_phys−I_fr||_D≤exp(−cR+o(R)) dla obu czasów z CXXII §3 i CLXXVII §3, w normie holomorficznych testów, nie w wariacji miar o różnych nośnikach.

### B01 · prawa droga po przełączeniu na oryginalną sumę

Dla |ζ|>Kr odtworzono osłonę (EXT-right) przy wejściach geometrycznych CCXLVIII oraz jądrowych CCXVII: przełączenie dopiero w sektorze z ustalonym dodatnim cosinusem daje zanik e^(−c_K r), bez dodatkowego wyrazu brzegowego w punkcie przełączenia. Całkowanie po w zachowuje potęgę |w|^(−2(q−p)); ogon X>2 używa dodatniego pionu. Wynik nie rozstrzyga skoku ani odrzuconych grup.

### A01 · dokładne porównanie lokalnych funkcjonałów

Zmiana CXXII (122.4) zachowuje fizyczny argument, ale zamrożony test musi być g(σ_s q_b w/q_s), razem z pełnym mnożnikiem; zastąpienie przez g(w) wnosi błąd algebraiczny większy niż e^(−cR). Porównanie lokalne przez homologię prostokątów obciąża tylko cztery przesuwane boki. Po zastosowaniu (176.4) do całego podpisanego bloku strata cR pochłania O(q/T²)+o(R), jednolicie w dwóch czasach. Rozkład globalny zawiera niezależnie globalne łączniki i inne karty, w tym niedopuszczalną do odrzucenia grupę końcową. Nie utożsamiać pełnej różnicy z wykładniczą resztą lokalną; następny krok to włączenie tej grupy do (188.2) i kontrola pozostałych kart.

### B01 · bariera pełnego skoku

Dla k_c≤k<1/2 zapis ujemnego cięcia x=−θ/(1−θ)−s daje Y=exp(L(1−θ)^k s^k e^{iπk}). Pierwsze Re Y=0 przypada przy s_bar=[π/(2L(1−θ)^k sin πk)]^{1/k}, a q^(−1/2)≪s_bar≪ε². Pełnej sumy nie wolno przenosić dalej na podstawie osłony XXXVII dla sum skończonych. Istotna przeszkoda: a_j=2^(2^(2^j)), d_j=1 spełniają (91.5) (liczba wag do log a_j≤U ma wzrost O(log log U)); w zmiennej ζ=e^(−Y) suma ζ+Σζ^{a_j} rozbiega się radialnie w każdym dwójkowym pierwiastku jedności, bo późne wyrazy są dodatnie i ich suma rośnie do nieskończoności. Gęstość tych punktów oraz lokalna odwracalność mapowania dają naturalną granicę, nie tylko utratę majoranty. To kontrprzykład dla wymaganego ogólnego przedłużenia, nie dla (249.1). Do ustalonej części (1−η)s_bar skok zachowuje znak orientacji (−1)^(p+1) i kandydacką osłonę przy zapasie nad progiem; dalej brak legalnej tożsamości momentów z kontrolą nowego łącznika.

### A01 · końcówka nie jest błędem

W obu czasach zachowano część końcową i jej mieszany wkład (188.2). Po zadeklarowanych kontrolach kart budżet (12) redukuje się do literalnego pokrycia wszystkich dodatkowych łączników z (37.1)/XC przy tych samych całkowitych p,m; nie zastępują go lokalne osłony.

### B01 · legalne skrócenie zamiast przedłużenia

Zaproponowano s_r=(1−1/log log r)s_bar, wraz z łukiem w domenie Re Y>0. Na ujemnym łuku |x+ϱ|=s_r argument wykładnika jest maksymalny przy arg(x+ϱ)=π, bo k<1/2; po prawej wykres y=γε(x+ϱ)^(1−k) kontroluje argument przez wklęsłość potęgi. Zachowano zgodność dla całkowitych p,q. Osłona nowego kontrolnego pionu nie oznacza usunięcia drogi na osi rzeczywistej: pozostała dokładna całka (22) i dopasowanie do siodeł; przy remisie ze skokiem bez zapasu nie wolno też odrzucić krótkiego skoku.

### A01 · pierwszy pion XC

Pion przy X_m ma zanik exp(−cq/log q) dla skończonego początku i obu czasów przy (44.5)–(44.6). Podstawienie tam pełnego szeregu byłoby niedozwolone (argument może przekroczyć π/2). Następny odrębny pion przy X_c należy zestawić z interpolowanym J_n, nie szacować bez kasowania.

### B01 · rzeczywista reszta po skróceniu

Odtworzono kandydacką wykładniczą osłonę momentów na dodatnim początkowym odcinku do s/16 (dla aktualnych całkowitych parametrów); zachowany pozostaje rzeczywisty łącznik w od w₀ do R_w i środkowe siodła. Zanik prawego ogona zwycięskiej grupy nie obejmuje pozostałych grup. Do ustalenia dokładne dopasowanie na s/16 i osłona z uwzględnieniem jądra, nie tylko składowych momentów.

### A01 · pion X_c i interpolacja

Raport odtwarza dokładne kasowanie dolnego końca przy identycznej interpolacji J_n i J_{n+1} w obu transformatách. Osłona reszty exp(−cq/T) używa S=(1−p/q)/ε>0, styku dla obu czasów, wyłącznie skończonego początku i niewynoszenia interpolacji na Re w<a. To nie pokrywa jeszcze całego rozkładu.

### B01 · styk po skróceniu

Przy s/16 łączniki z identycznymi końcami znoszą się po zsumowaniu orientacji przed modułem, w tym na poziomie holomorficznych testów Fredholma. Krótki narożnik w skali ρ⁻¹ ma osłonę po doliczeniu kosztu jądra. Nie przedłużać wysokiego pionu bez dodatkowego oszacowania: pozostaje całe przejście od s/16 do δρ² z jądrem.

### A01 · rzeczywisty początek XC

Odcinek 0→X_m dla skończonego początku ma kandydacką osłonę wariacji exp(−cq/log q) w obu czasach przy (44.5)–(44.6) i (36.4). Następny nieobjęty fragment to wykres X+iεc_*√X, X_m≤X≤X_c; osobne drogi wag są odrębnym obowiązkiem.

### B01 · lewa karta ze współczynnikiem kasowania

Na s/16≤x≤δρ² kandydacka osłona połączonej zwycięskiej rodziny zachowuje e^(−y−D_*+r^(1/8+o(1))) z (191.1)/(212.2). Sprawdzony rachunek lokalny: r^(−7/8)·r=r^(1/8), więc ten koszt jest niższego rzędu niż r/log r; wstawienie sumy modułów surowych wag utraciłoby −D_* właśnie w skali r/log r. Osłona jądra zależy od wejść CCXLVIII i CCXVII. Nie obejmuje pierwszej wagi odniesienia ani innych grup; wymagają osobnych kosztów i dróg.

### A01 · podniesiony wykres skończonego początku

Dla ustalonych X_m>0, X_c=1−h₀ obliczenie α_X/√X=α_X/(√2 sin(α_X/2)) daje monotoniczność i ścisły zapas c_*√X−α_X, gdy d₁<1. Przy osłonach (44.5)–(44.6), (36.4) daje wariację exp(−cq/log q) w obu czasach przy tym samym p,m. Nie obejmuje pełnej sumy ani osobnych transformat od X_c w prawo; zachowana karta końcowa nie jest resztą.

### B01 · pierwsza waga i próg k_c

Zachowanie tej samej interpolacji znosi wkład pierwszej wagi w części odniesienia przed oszacowaniem. Na własnej drodze tej wagi koszt D₁=0, bez pożyczania D_*; dla stałego k_c<k<1/2 osłona skoku i jądra działa przy wejściach XXXVII/CCXVII i odstępie od progu skoku. Przy k=k_c znika stały zapas π(1−k)/2−1; celem jest osłona z ruchomym h_r rzędu s/ε i wykładnikiem −cqε(s/ε)². Wystarczalność budżetu nie daje jego dowodu. Pozostałe grupy i (EXT) pozostają otwarte.

### A01 · wejście do drogi końcowej XC

Na pierwotnej drodze pozostają interpolacja J oraz całka X_c→x_◊; tylko dokładna całka x_◊→∞ przechodzi na skośną drogę. Krótki łącznik x_◊→x_- ma kandydacką osłonę exp(−cq) przy ubytku ch_* i kosztach O(ε+β³) w fazie; wejście razem O(exp(−cq/log q)) w obu czasach. Dalsze siodło zachowanej grupy nie jest resztą. Do sprawdzenia pozostają skos i powrót na pion poza oknem siodła.

### B01 · ruchome odcięcie na progu k_c

Własny ruchomy X_c=1−S/4 (S=s/ε) daje kandydacki zapas ≥S²/16 na fragmencie interpolacji, przy zachowaniu dokładnego przejścia n,n+1. Tymczasem przy A=a+ib rozwinięcie daje Re(wH′(z₀))=2εS+O(ε²+εθ), a Re A∼2ε(1+S); dotychczasowa stała dodatnia w ilorazie zanika w analizowanym reżimie. Wymagana osłona jest rzędu εS na całej drodze, nie tylko przy punkcie odcięcia. Z niej dopiero trzeba odtworzyć względny błąd siodłowy i normę jądra dokładnej macierzy. Nie zaliczać pełnej osłony (15) ani (EXT).

### A01 · skośne wyjście i powrót

Poza zachowanym siodłem odtworzono ubytek kwadratowy na drodze skośnej; na powrocie maksimum przypada na prawy koniec. Literalna (90.3) działa na pionie tylko do V_*, z kandydackim zapasem qεη³≳q/(log q)^4 przy wejściach (89.1). Wariacja z jądrem jest warunkowa względem osłon amplitudy, wspólnych dla dwóch czasów i tego samego zaokrąglenia. Wciąż brakuje nieograniczonego pionu i przejścia przez wyjście odniesienia z (23.3).

### B01 · lokalne siodło na zwężonej dziedzinie

Przy Re B_w≳εS i S≳1/log log r raport uzyskuje względny lokalny błąd O(q^(−1/5) (log r)^2 S^(−2)) na zwężonej rurze U_S, nie na dawnych wyjściach stałej długości. Pierwszy brak to (20): znormalizowana różnica dokładnej transformaty po odcięciu i całki siodłowej ma być ≤exp(−cqεS²) na tej samej U_S. Dopiero wtedy badać jądro; (EXT) niezaliczone.

### A01 · wysoki pion XC

Przy wejściach XX–XXIII, XC zaproponowano osłonę dokładnej miary q^B exp(−cqε√v) v^(−2qs), v≥V_*. Całkowanie r=√v daje exp(−c′q/log q) dla obu czasów. Warunkowe (23.3) wnosi koszt O((log q)^12) i kontrolę przy przecięciu wyjścia dzięki anulowaniu E(s)n(s)=0 w pierwszej kolumnie; nie należy tego utożsamiać z pełną resztą wszystkich bloków Fredholma ani z niezależnym dowodem deformacji wysokiego pionu.

### B01 · łącznik na krytycznej zwężonej dziedzinie

Odtworzono względny koszt exp(−cqεS²) z (36.7), (101.1) i kontroli modułu przy A. Skrócenie oznacza zmianę reprezentacji na zewnętrznej części tej samej drogi, nie wyrzucenie punktów z M°; nie powstaje wtedy nowy łącznik w w. Niewykazana pozostaje odwracalność M° i osłona jądra po tej zmianie oraz całe (EXT).

### A01 · pierwszy konkurencyjny blok i pełny Fredholm

Na zwartej prawej karcie użyto kosztu podpisanego przez (176.4) i luki ≥c_j R przy ustalonym j. Rozwinięcie wieloliniowe wymaga skali c_j R≫T²⁸+jT przed zmianą j, a nie samego oszacowania jądra pary argumentów. Wtedy ten blok daje o(β²) w obu czasach przy wejściach XC/LXXIX i CLXXVI–CLXXVII. Nie obejmuje dalekiego prawego ogona J_other.

### B01 · dwustronna amplituda i korekta normalizacji

Zmiana reprezentacji na wyjściu pozostawia tę samą M° i jej dokładny skok. Względna osłona jest wymagana dwustronnie w rurze K, soczewce i dyskach Airy’ego; dostępny rachunek jednostronny nie przechodzi automatycznie przez analityczność. Na dłuższych wyjściach wystarczy osłona bezwzględna po rzeczywistej normalizacji. Wcześniejszego zaniku nie można przenieść bez sprawdzenia, gdyż pominięty moduł |w|^(2q) potrafi pochłonąć budżet. Odwracalność dokładnej M° pozostaje otwarta.

### A01 · daleki prawy ogon osobnych wag

Dla ustalonej karty i ρ>0, na zejściu przy U_+ i osi x≥U_+ mamy warunkowo dodatni rzeczywisty tłumik co najmniej cqεq^(ρ/2) dla wag z u_n>ρ log q. Można więc sumować moduły, zachowując algebraiczny plus w M−M°. Z osłoną (23.3), całkowalnością pionów i ograniczonymi normami zachowanych funkcjonałów wpływ na pełny szereg jest o(β²); przy przejściu schodkowym trzeba zachować ρ log q≫log log q. Inne łączniki nie wynikają z tej osłony.

### B01 · znormalizowane dłuższe wyjście

Przy zachowaniu pełnej fazy i osłonie całki z modułu na drodze przy A raport odtwarza exp(−cqεS^(3/2)) dla κS≤τ≤η₁, z pochłonięciem kosztu T^M S^(−M), bo qεS^(3/2)≫log T+log(1/S). Nie obejmuje nieograniczonego pionu ani warunku (A), tj. dwustronnego dopasowania względnego w rurze K i obu dyskach. Bez (A) nie ma odwracalności dokładnej M°.

### A01 · prawy łącznik U_R

Dokładna normalizacja i podpis zachowują własny koszt −D_B z (176.4). Duże dodatnie t_B przy wysokości poniżej P dają tłumienie tylko na części łącznika. Brakuje nierówności (12), tj. ścisłego zapasu wysokości całego łącznika po odjęciu kosztu bloku we wspólnym oknie obu czasów. Luka na siodle nie zastępuje tej osłony; cały J_other nadal niezaliczony.

### B01 · rozdzielenie geometrii i dokładnej osłony lewej strony

Przy progu analizowanym w B01 promień T⁻¹⁰ dysków Airy’ego mieści się w dwustronnej rurze h∼εS, podobnie brzegi soczewki. Dokładna amplituda dla pierwszej wagi jest holomorficzna koło K, bez interferencji cięcia pomocniczego G; nie przenosi to jednak normy z prawej strony. Brakującą przesłanką jest względny błąd Cq^(-1/5)T²S⁻²+exp(−cqεS²) z tym samym składnikiem interpolacyjnym na całej rurze. Taka osłona podzielona przez h nadal dąży do zera.

### A01 · próg utraty osłony i kandydackie nowe zejście

Dla bloków z siodłem na prawo od U_R skalarna wysokość starego łącznika może przekroczyć budżet po uwzględnieniu −D_B. Kandydat: zachować wysokość P+H dla skończonego rozdzielonego bloku do punktu e^(t_B)=2a_θ, następnie zejść do P−δ₀. Przy e^(t_B)=2a_θ pochodna głównej wysokości po y wynosi −2a_θ(1−sin y); koszt zejścia przy dolnym końcu jest O(δ₀³), do opłacenia z luki bloku. Analityczna dopuszczalność dla skończonej wagi nie wystarcza do homologii i zamrożenia na stykach, przy tym samym rzędzie i we wspólnym budżecie obu czasów. Nie jest to kontrprzykład dla tezy A01.

### B01 · kandydackie domknięcie lewego brzegu dla pierwszej wagi

Raport rozlicza mostek, dokładnie te same J_n i J_(n+1), drogę siodłową i powrót do osi. Wybór dalszego końca wymaga uwzględnienia kosztu wH(R_z) rzędu W, a nie O(1). Kandydacki względny błąd po lewej to Cq^(-1/5)T²S⁻²+exp(−cqεS²), również w lewych połowach dysków. Nie zakłada naturalnie niedostępnego przedłużenia pełnej sumy. Następna kontrola: pełny skok dokładnej M° przy tym samym interpolancie i styk z wyjściami, następnie otwarte EXT.

### A01 · homologia skończonego bloku

Wymiana brzegów prostokąta jest dokładna przy identycznych końcach, bez osobliwości wewnątrz i z właściwą orientacją. Liniowy funkcjonał Hermite’a zachowuje koszt −D_B dokładnie raz, przy zamrożeniu nowej drogi dla całego bloku. Gdy faktyczny stary koniec przy U_R nie ma wysokości P+H, pozostaje pionowy człon resztowy; nie można go skreślić. Potrzebna wspólna osłona również na całym dysku indeksowym w obu czasach; homologia nie dowodzi małej wariacji J_other.

### B01 · cztery skoki i krótki odcinek wyjścia

Przy zachowaniu jednego interpolanta rachunek odtwarza oba modele Airy’ego, w tym okres (−1)^p u dołu. Dwustronna osłona w rurze i dalsze wyjścia (B) nie pokrywają automatycznie odcinka od h do κS. Jest to pierwsza brakująca przesłanka do małego skoku dla rzeczywistej M°; nawet po jej spełnieniu odwracalność musi wynikać przez jawny argument z ważoną osłoną, a nie przez użycie dosłownego XX.2 z innymi przesłankami. EXT nadal otwarte.

### A01 · podpisane kasowanie przy rzeczywistym U_R

Właściwy stary koniec leży na P−δ₀. Nowy pion osobno nie musi być wykładniczo mały. Po złożeniu go ze starym pionem końcowym dla odległych bloków występuje dokładne kasowanie. Dla bliskich raport wskazuje osłonę e^(−c_jR) z kosztem −D_B i błędami O(t₀+δ₀³)+o(1) na całym dysku indeksowym obu czasów. Jest to osłona podpisanego funkcjonału na testach holomorficznych, nie wariacja różnicy miar na różnych konturach w. Warunek do sprawdzenia: dopuszczalność wspólnego zmniejszenia t₀,δ₀=κt₀ w pozostałej geometrii LXXIX.

### B01 · krótkie wyjście (14)

Na h≤τ≤κS, dla dostatecznie małego ustalonego κ, raport zachowuje tę samą interpolację i pełną normalizację. Otrzymano ograniczone f_q z błędem względem f₀ rzędu q^(-1/5)T²S⁻²+exp(−cqεS²), po sprawdzeniu lokalnych przesłanek siodłowych poza rurą. Dolny odcinek przez sprzężenie. Brakuje dosłownego złożenia wszystkich osłon przy jednym κ, bez automatycznego uznania nieograniczonego EXT.

### A01 · parametry lokalne i utrata globalnego zapasu

Wybór małych t₀ i δ₀=κt₀ jest zgodny lokalnie, bo e^(t₀)sin(κt₀)>κt₀, z różnicą rzędu κt₀². Po rozdzieleniu bloków i wspólnych marginesach obu czasów nie jest to zasadnicza sprzeczność. Nie można jednak równocześnie przyjąć ścisłego globalnego (44.2) z LXXIX i przejść do C=C_e. Potrzebny zamiennik z geometrii XC na tym dokładnym nowym łączniku oraz funkcjonałowy budżet całej drogi.

### B01 · kontrakcja dla skończonej M°

Przy (A), krótkim (14) i (B) stosuje się wspólne κ, dokładny interpolant i pełne |w|^(2q). Wariant dowodu XX.2 potrzebuje na dalszym wyjściu małości trójkątnego skoku, nie ograniczoności samego f_q. Jednorodny wiersz pochodzi z ewentualnego jądra dosłownej M°, więc kontrakcja nie zakłada jej odwracalności. Wynik warunkowy; EXT i przegrywające grupy nieobjęte.

### A01 · lokalny zamiennik XC

Na zamrożonym prawym łączniku jednego odrzuconego bloku raport uzyskuje ujemny zapas także na dysku Hermite’a i dla obu czasów. Na niskiej części t_B′≈1/ε i cos(P−δ₀+Im η)≥sin(δ₀/2)>0. Wniosek zależy od jednostajnych gładkich osłon fazy, geometrii w, luki poza kartą i normy Hermite’a. D_B dochodzi raz do podpisanego bloku. Wciąż trzeba rozliczyć U_R i różnice między zamrożonymi a fizycznymi reprezentacjami w normie funkcjonałowej.

### B01 · ograniczenie bezwzględnej osłony ogona zwycięzcy

Na pierwotnym pionie, z pełną potęgą |w|^(2q), raport uzyskuje całkowalność i budżet wykładniczy exp((2+o(1))Q−D_*), niekoniecznie zanikający. Dokładne jądro daje na dwóch dalekich argumentach algebraiczny zysk O(T^C/(|wz|)), który nie pochłania dodatniego wykładnika. To nie jest dolna granica rzeczywistego ogona. Następny krok to legalna deformacja podpisanej wagi do właściwego siodła i oddzielenie głównego wkładu od reszty, z tym samym jądrem.

### A01 · co daje zamrożenie drogi

Z uwzględnieniem starego U_R różnica pełnych podpisanych momentów znika przez homologię. Dla lokalnych boków wyciętych reprezentacji otrzymano −γ_jR+o(R) w dualnej normie testów holomorficznych, pod warunkiem osłony całej powierzchni; koszt D_B wchodzi raz. Pullback dwóch bliskich czasów kosztuje O_j(T) na ustalonej karcie i nie obejmuje szerokiego okna. Nie jest to kontrola różnicy TV; pozostaje sprawdzenie wszystkich boków literalnej deformacji w.

### B01 · łącznik po deformacji zwycięzcy

Na aktywnym zakresie x homologia zachowuje dokładną wagę i jądro poza cięciem i zerem. Łącznik C_e wychodzący z końca skończonego Σ nie znika automatycznie: uzyskany wykładnik qD(e_+)−D_*−H_J+o(Q) może nie dawać zapasu. Potrzeba podpisanego kasowania z sąsiednim odcinkiem przy tej samej wadze i zakresie x albo osobnego oszacowania. Nie uznano małości całej wygrywającej wagi ani EXT.

### A01 · boki dokładnej drogi dla jednego bloku

Raport rozlicza poziome dojście, przesunięte łuki, piony ±Mε, krótkie łączniki, część siodłową i górne zamknięcie. Osłona na całym dysku Hermite’a i obu czasach opiera się na przyjętym lokalnym (17), kartach LII–LIII i (176.4). Stary pion pozostaje w podpisanej tożsamości, bez szacowania odrębnej TV. Następny brak: wspólna norma testów z K_q i sumowanie po wszystkich blokach z jednostajnym zapasem; nie zaliczono (188.2).

### B01 · waga na skończonej części i ogon

Na tym samym zakresie x oraz przy tej samej wadze C_e można usunąć homologicznie tylko po dodaniu rzeczywistej części zwycięzcy na Σ. W tożsamości samego ogona pozostaje dokładny ujemny składnik odpowiadający temu wkładowi na Σ. Nie jest to mała wariacja i nie zamyka EXT ani grup przegrywających.

### A01 · sumowanie i testowanie bloków

O(T²) bloków na ustalonej karcie, wspólny zapas przy ustalonym j i dokładne holomorficzne testy z K_q pozwalają kontrolować Fredholma w normie testowej, nie przez zakładaną małość TV. Pozostaje jedna kompletna podpisana dekompozycja J_other z jednolitym budżetem, a następnie interakcja dwóch zachowanych miar.

### B01 · pas przed oknem siodłowym

Po dokładnym kasowaniu odcinka rzeczywistego z tym samym wkładem zwycięzcy raport osłania ukośne dojście do bezpiecznej odległości ω_safe≈T^(−1/2+o(1)). Budżet fazy pochłania koszt miary i dokładnego K_q poza tym pasem. Na ω_r≤1−y<ω_safe nie wolno przyjąć małej wariacji dla rzeczywistego x. Pozostaje wspólna deformacja x,w i sprawdzenie jej brzegów.

### A01 · kompletność J_other przy wejściach

Raport przypisuje wszystkie fragmenty do podpisanego rozkładu, nie licząc starego U_R samodzielnie ani dwukrotnie części zachowanych. Przy osłonach XC–XCIII i wspólnej klasie testów daje T²⁴‖J_other‖_(H∞)*=o(β²), nie małą TV. Wciąż trzeba przeprowadzić teleskop we wszystkich minorach na wspólnej dziedzinie iloczynowej oraz osobno oszacować interakcje dwóch zachowanych miar.

### A01 · teleskop wszystkich rzędów, warunkowo na wspólnych otoczeniach

Dla łącznie holomorficznego dokładnego jądra i zakresu norm z raportu, rozwinięcie różnicy funkcjonałów tensorowych ma n składników, każdy z co najmniej jednym zachowanym podpisanym J_other. Użycie Hadamarda i n!≥(n/e)^n daje jednostajną sumowalność n(C/√n)^n oraz błąd O(T²⁴η_q), η_q=‖J_other‖_(H∞)*, bez małej TV i bez osobliwości na przekątnej. Nie udowodniono jeszcze pokrycia wszystkich podpisanych homotopii jedną klasą testów i granicy CT¹² dokładnego jądra na ich produktach; pozostaje także interakcja dwóch zachowanych miar.

### B01 · lokalny spadek wspólnego siodła

Modelowy środek V=i jest przesunięty względem dokładnego o O(ρ²), większe od szerokości pasa; po wycentrowaniu w dokładnym siodle słabnięcie w dwóch kierunkach ma osłonę −cqρξ²−cqερ^(1−2k)t². Na brzegu okna r^(−7/20) pierwszy składnik daje stratę r^(3/10−o(1)), większą od raportowanego kosztu amplitudy i jądra, przy dostrojonej wysokości i jednorazowym D_*. To rachunek lokalny: brakuje włączenia ramion do rzeczywistego konturu, zwłaszcza lewego powrotu do X=δ, a pełne EXT nadal otwarte.

### B01 · lewe ramię do X=δ przy dostrojonej wysokości

Raport z dokładną orientacją X=δ → lokalne okno, podpisaną amplitudą, tym samym K_q i pojedynczym D_* rozdziela niskie ramię, podniesienie, wysokie ramię i zejście. Przy dostrojeniu H_* zgłoszona strata co najmniej cQρ^(1−2k) wystarcza do wielomianowych prefaktorów na tej karcie. Nie obejmuje to dopasowania ścieżek w przy X=δ do rodziny 0≤X≤2δ ani pełnego EXT.

### A01 · otoczenie wspólne dla starej i nowej drogi U_R

Obie drogi wraz z dozwoloną deformacją są w jednym otoczeniu poza łukiem głównym K; nie trzeba unikać wszystkich wyjść odniesienia. Osłona CT¹² dzięki (23.3) dotyczy dziedziny pozostającej po dokładnym odjęciu karty Σ∩K. Surowe osobne składniki na K, w szczególności karta z interpolacją i pionem przy X_c, nie są objęte normą H∞. Następna kontrola śledzi dokładne odjęcie przed dowolnym testowaniem; (188.2) nadal warunkowe.

### B01 · szew X=δ

Obie drogi w w CCXLVIII od wspólnego początku v₀/ρ są homologiczne poza K i zerem. Zanik zamknięcia na końcu i wspólna orientacja dają dokładną równość momentów i całek z K_q; jest to równość działania dwóch krzywych na analityczne testy, nie równość samych miar ani osłona TV. Należy zachować wspólny początek i nie dublować zakresu [δ,2δ]. Odcinek rzeczywisty 0≤X≤δ i pełne EXT nadal poza tą kontrolą.

### A01 · odjęcie pierwszej wagi na Σ∩K

Przy tej samej interpolacji dla każdego czasu podpisany pion w dół przy X_c daje −Q_τ. Po dokładnej deformacji pierwsza transformata na Σ∩K odejmuje się przed użyciem G i K_q. Pełna pionowa transformata w nieskończoności występuje raz; pozostałe transformaty wymagają własnych deformacji poza K. Ewentualny skok μ_b z (37.1) znika przy θ_τ/(1−θ_τ)≥B ε_τ², inaczej trzeba go liczyć osobno. Nie zaliczono jeszcze norm przeniesionych składników.

### B01 · odcinek rzeczywisty od 0 do δ

Na [0,δ] raport zachowuje wspólny prawy łuk i pion, pełny podpisany czynnik i K_q. Przy dostrojonej wysokości i założeniach analitycznych podaje ujemną stratę względem siodła i wykazuje brak atomu/brzegu przy X=0 (dodatkowo całka po kierunku w znika przez domknięcie z prawej przy q>p). Nie obejmuje prawej strony siodła ani pełnego EXT.

### A01 · podpisany podział w X_c

Kartę obejmuje pełna interpolacja na pierwotnej drodze; poza K wolno przesunąć tylko część od x_natural do ∞, a nie cały L_c. Raport podaje podpisaną tożsamość pionu z J_ω i małą pozostałość w tej samej normie dla obu czasów przy zachowaniu tego rozdzielenia. Przeniesienie pełnego L_c pozostawiłoby nieuwzględnioną pozostałość (9). Zachowane siodło końcowe Z należy wyłączyć z J_other; pozostałe osłony XC/XCIII nadal są odrębne.

### B01 · dalsze prawe ramię do rzeczywistego X=2

Raport zachowuje dokładny kontur x,w i podpisaną miarę. Do |A_*Y|=Kr kontrola kosztowa z jednym D_* daje stratę cQρ^(1−2k); potem wykorzystuje pierwotny zanik rzędu r bez zmiany integrandu. Osłona przy wejściach CCXLVIII i K_q obejmuje powrót do rzeczywistego X=2. Nie obejmuje fizycznego X>2 ani pełnego EXT.

### A01 · niecentralna część T[h_F]

Przesunięty łuk przed siodłem przy wejściach daje stratę co najmniej cq y_B³; pierścień q^(−1/2)T² do q^(−7/20) korzysta z osobnej względnej osłony, a dalszy fragment z osłon poza oknem. Przegrywające grupy wymagają osobnej separacji, a −D_B liczy się raz. Przy XCII (92.3)–(92.5) i wyborze czasów XCIII–CLXXXVII raport uzyskuje normę podpisanego niecentralnego fragmentu i zachowuje Z poza J_other. Nie rozstrzyga mieszanego składnika dwóch zachowanych miar w (188.2).

## 19 grudnia, 09:30 CET — B01, zwycięski ogon; A01, para mieszana

B01: na fizycznym X>2 pozostaje wspólny pion z powrotem przy X=2. A(x)/x rośnie na tym ogonie, więc czynnik e^(qw₀x) zużywa najwyżej 1/8 A(x), a pełna podpisana amplituda przed wzięciem modułu ma osłonę e^(−D_*−A(x)/2) po połączeniu czynników. Całkowanie w w zachowuje |w|^(−2(q−p)), a koszt dokładnego K_q jest algebraiczny przy wcześniejszej osłonie (217.1). D_* występuje raz. Wniosek nie obejmuje EXT i pierwszej przegrywającej grupy.

A01: względny wpis mieszany dokładnego K_q jest O(√β) na obu dyskach po normalizacji, z błędem βδ_q. Dwie osłony mas nie osłaniają normy funkcjonału. Przy dodatkowej osłonie stosunku wariacji do modułu masy z XC §5/XCIII para wpisów daje O(Mβ); sumowanie wszystkich minorów (188.2) pozostaje, m.in. cykl przez oba końce z jednym bezpośrednim połączeniem koniec–koniec.

## 19 grudnia, 09:50 CET — B01 oraz A01

B01: regularna separacja czasów daje stratę c r^(1/16) dla pierwszego aktywnego przegrywającego w tej samej karcie, z jego własnym kosztem D jednokrotnie. Wniosek w dokładnym K_q wymaga domknięcia jego własnej drogi. Nie wolno stosować drogi zwycięzcy ani przenosić karty na pierwszego przegranego w innej skali.

A01: z dokładnego rozkładu minorów po punktowej redukcji dwóch końców: zamknięcie jednego końca daje β|1+Z|, ustawienie obu przez jedną krawędź między końcami daje β² (dwa wpisy O(√β) i jeden O(β)); bez niej potrzeba czterech wpisów O(√β). Rozwinięcie według wyróżnionych wierszy lub kolumn daje jedynie wielomianowy koszt wyboru przy ustalonym rzędzie rozwinięcia, zaś pozostałe bloki ogranicza Hadamard; n^(n/2)/n! jest summowalne z czynnikiem C^n. Tak powstaje ||J||[β|1+Z|+β²], również dla 1+Z=0, bez dzielenia przez blok końcowy. Przeniesienie na ciągłe miary wymaga źródłowego o(β²) dla testów wielopunktowych.

## 19 grudnia, 10:10 CET — B01 i A01

B01: pierwsza ustalona niegłówna podstawa a₁>1 leży poza CCXLVIII, we właściwej zatrzymanej karcie XLI/XC. Przy jej własnym konturze i wcześniejszej osłonie K_q uzyskano stratę c r/(T²U_*) z D₁ raz. Nie jest to najsilniejszy konkurent w dopełnieniu, a koszt jednej ustalonej grupy nie jest majorantą sumy przy zmiennych a_i,d_i. Kolejny test: jednostajna osłona pierwszej rodziny, która pozostaje poza kartą.

A01: przy (90.4), rzeczywistym doborze z XCII (92.5) i osłonie wariacji, reszta po zastąpieniu obu skupień punktami ma w dokładnej normie funkcjonałowej osłonę C[q^(−1/11)+q^(−1/2)T²/β²]=o(β²); przez Cauchy’ego i teleskopowanie stosuje się też do wielopunktowych testów dokładnego K_q. To nie jest mała wariacja różnicy miar. Same osłony mas nie dowodzą zgodności masy z Z; trzeba niezależnie odtworzyć (92.5) dla drugiego maksimum CLXXXVII §4.

## 19 grudnia, 10:30 CET — B01 oraz A01

B01: dla wiązki 0<ℓ_i=Z_i/b²≤1/5 przy dobranym poziomie CCXLIX wspólny legalny pion 4/b z CLVI kosztuje −cqb, a rozkład sumy i osłona liczności XCI pozwalają zachować wykładniczą stratę −c r/(TW), jeśli obowiązuje wejście o dokładnym K_q. Nie liczy się drugi raz D_i ani D_*. Następne: wiązka ograniczonych skal ℓ>1/5 na własnych konturach i nieskończony ogon u_i>T z XXXV.

A01: w pierwszym rodzaju grupy odpowiadającej drugiemu maksimum CLXXXVII §4 rekonstrukcja (92.5) używa danych pochodnych XCI, holomorficznej odwrotności i wyboru czasu; Markow na rzeczywistym przedziale daje maksimum, w którym można kontrolować względne zmiany mimo kasowań. Korekta q^{o(1)} nie zużywa straty q^{1/16}. Zakres warunkowy: (89.1), (89.6), (91.1)–(91.2), wspólne przedłużenie holomorficzne oraz dozwolona diagonalizacja j(q). Nie przenoszono na grupy drugiego rodzaju.

## 19 grudnia, 10:50 CET — B01 oraz A01

B01: dla ograniczonych ℓ>1/5 luka progowa przy wyborze czasu z CCXLIX pochłania dozwoloną liczność grup, lecz potrzebna jest wspólna osłona amplitudy (15) przy θ/b²→0. Nie wystarcza osobna osłona gaussowska obok obu siodeł; przy μ→1/2 wymagane kwartowe CCXX i legalny szew CLXIII–CLXVI. EXT pozostaje otwarte.

A01: nie można przenieść dawnego przedziału czasu XCII na CLXXXVII §4. Lokalny wybór powinien użyć (89.6) we właściwym oknie przy j ustalonym; następnie wybór schodkowy Q_j może zachować wspólny czas, wagę i zwycięzcę również po korekcie b_*, przy ilościowej liczności XXXV i transwersalności (80.4). Warunek (2) musi być podany i sprawdzony przed użyciem notacji q^{o(1)}. Jest to konkretna poprawka warunkowa, nie zamknięcie A01.

## 19 grudnia, 11:10 CET — B01 i A01

B01: w karcie przy μ→1/2, θ/b²→0, kwartowa wycena z CCXIX–CCXX zachowuje podpisaną amplitudę i liczy D_i raz. Szew homologiczny CLXIV–CCXX–CLXVI oraz łączniki przesunięcia X pozwalają zachować fizyczny punkt X=0. Użyto ograniczonego h, dla dużego dodatniego h działa osobny pion CLXIII; wejścia analityczności i dokładnego K_q pozostają jawne. Nie rozliczono nieskończonego zakresu u_i>T.

A01: przy rzeczywistej wielomianowej liczności XXV/XXXV i pełnej transwersalności (80.4) suma długości wykluczeń po parach na przedziale długości rzędu 1/T jest o(1/T) przy ustalonym j i małym ρ_j. Rachunek dla pełnej theta pozwala wziąć ρ_j<min(1/(80m),1/400), gdzie m jest rzędem podpoziomicowej osłony. Po zmniejszeniu okna można utrzymać odstęp pod małymi zmianami czasu bez przedwczesnego q^{o(1)}. Brak efektywnych stałych, a wynik ma jawne przesłanki. Mechanizmu nie przeniesiono na inne klasy bez weryfikacji.

**B01/R, 19 XII, 11:30.** Dla całych grup zaczynających się powyżej T suma wielomianowo ograniczonych wag ma osłonę exp(CT−crY(x)), przez rozszczepienie każdego czynnika exp(−a_jY). Na wspólnym pionie U_R=4/b_J=O(T log T) zachodzi sup qU_R x/(rY)=o(1); (36.3) z zachowanym czynnikiem (1+(Im w/U_R)^2)^(−qs) daje sumę wariacji exp(−c′r). Włączenie literalnego K_q wymaga zakresu (217.1) na tych samych argumentach i tej samej M°. Nie obejmuje grup przecinających T ani nie domyka EXT.

**B01/R, 19 XII, 11:50.** Grupa przecinająca T, o szerokości względnej o(1) z XCIX, zachowuje wszystkie a_j≥a_1r/2; poprzednia osłona pierwotnego zaniku obejmuje całą grupę bez dzielenia podpisanej amplitudy. (217.1) nie zastępuje kontroli mieszanej (101.2). Pierwszy nierozliczony nowy zakres: przegrani spoza listy zwycięzcy, z rosnącym ℓ_i>M i dT<u_i≤T, z własnymi łącznikami i tym samym M°. Sama luka r^(1/16) nie wystarcza.

**B01/R, 19 XII, 12:10.** Dla rosnącego ℓ_i przy ρ_i≤T^(−ε) nie wolno stosować CLXXIV na poziomie zwycięzcy: τ_i może uciekać do nieskończoności. Dla dużego τ_i wskazano osobny pion. W małym 0<τ_i≤τ_0, przy D_i^sc τ_i→∞, θ/ρ_i²→0 i potencjalnie nieograniczonym h_i^ex, pozostała jednostajna suma kosztów wszystkich łączników na własnym konturze, nie kolejny lemat mixed.

**B01/R, 19 XII, 12:30.** Dla małego τ_i na własnym CLXXIV odtworzono ujemny zapas na łuku oraz wiązanie dwóch innych łączników. Poprawkę O(ρ_i²) należy zostawić we współczynniku ujemnego składnika, a nie dzielić jako niezależny błąd przez τ_i. Dopuszczalność mieszanego jądra wymaga m.in. odległości drugiego argumentu od K. Połączenie z sumą przegranych i odrębna klasa ρ_i=T^(−o(1)) pozostają otwarte.

**B01/R, 19 XII, 12:50.** Dla ρ_i≤T^(−ε) liczność grup i już kontrolowane łączniki nie zjadają luki r^(1/16), przy jawnej przesłance (5) i odtworzonym normalizowaniu z CCXII. Pierwszym nadal otwartym wejściem pozostaje pełna środkowa droga CLXXIV przy h_i^ex nieograniczonym; klasa ρ_i=T^(−o(1)) nie jest objęta.

**B01/R, 19 XII, 13:10.** Na pełnej drodze CLXXIV z h_i^ex w rozliczanej grupie zanik jest kwadratowy wyłącznie lokalnie, stały na zwartym odcinku poza siodłem i logarytmiczny na pionowym końcu; nie wolno żądać globalnej straty kwadratowej. Do progu rT^4 użyto (212.2) i D_i raz, po przekroczeniu potrzebna pierwotna osłona przez dodatnią część rzeczywistą A_iY. Pozostaje niezależne uzgodnienie z pełnym EXT i osobna klasa ρ_i=T^(−o(1)).

**B01/R, 19 XII, 13:30.** W klasie ρ_i=T^(−o(1)) wcześniejszy warunek D_i^sc τ_i→∞ może nie zachodzić. Dla rzeczywistego X tor odtworzył stratę na ruchomym konturze v=t_X V. Pierwsza niepokryta kontrola to lewa część pełnej zespolonej drogi X przy wysokości H₀/δ_i oraz podtrzymanie argumentu rzeczywistego A_iY. Nie jest to pełne EXT.

**B01/R, 19 XII, 13:50.** Lewa gałąź ρ_i=T^(−o(1)) na wysokości H₀/δ_i: przy dokładnym v_s(X) odzyskano stratę co najmniej c rρ_i^a δ_i^(−1+a/2)/T również przy Re(A_iY)<0. Zostaje przeniesienie tego wyniku na pełny ruchomy kontur v, z kontrolą łączników i wariacji. Nie jest to EXT.

**B01/R, 19 XII, 14:10.** Dla ρ_i=T^(−o(1)) tor odtworzył wariację po pełnej ruchomej drodze v przy ustalonym X=Re X+iH₀/δ_i, z całkowalną potęgą na wyjściu i dokładnym K_q na dopuszczalnych argumentach. Czynnik 1/√(N√(Re X)) nie niszczy wykładniczego zapasu; koszt D_i pozostaje tylko raz. Pozostaje złożenie z globalną lewą drogą X i połączenie kart.

### 19 XII 14:30 CET — B01/R, szew lewej i środkowej karty
Dla powoli malejącej ρ_i=T^−o(1), na proponowanym łączniku i wysokiej części lewej drogi dostajemy warunkowo stratę c rρ_i^a/T względem dokładnego siodła, z pełną całkowalną wariacją v i literalnym K_q. W zewnętrznym iloczynie koszt D_i pojawia się raz; składnik v_u znosi się w dx∧dw. Wymagane są wspólne obszary holomorficzności dla skończonych podpisanych grup i (212.2) na ich rzeczywistych argumentach. Nie wnioskować z tego o domknięciu przy X₀=δ ani o rozliczeniu całej rodziny: trzeba potwierdzić dalszą homologię i zachować jedną M°.

### 19 XII 14:50 CET — B01/R, zewnętrzny szew przy X₀=δ_i
Użycie jednego zewnętrznego konturu A=1/(2δ_i) na całym powrocie, włącznie z odwróconym odcinkiem [2δ_i,δ_i], daje warunkową stratę ≳(r/T)(E+ρ_i^{1−2k}) względem własnej podpisanej wysokości. To wymaga literalnej homologii i mieszanych osłon K_q; koszt D_i wchodzi raz, ogon pionu pozostaje całkowalny z czynnikiem |w|⁻²ᵠˢ. Nie uwzględnia jeszcze pełnego zewnętrznego ogona po wszystkich grupach.

### 19 XII 15:10 CET — B01/R: rzeczywisty ogon i prawy transfer
Po zaakceptowaniu literalnych osłon (217.1) oraz XXXV (35.3) pierwotny rzeczywisty ogon sumuje się z osłoną exp(−cr) bez osobnego ponownego odjęcia D_i. Ten krok nie deformuje nieskończonej sumy. Niepokryty pozostaje prawy zespolony styk: zachowanie znaku cosinusa i wspólnej homologii dokładnego jądra przy zastąpieniu (212.2) pierwotną sumą.

### 19 XII 15:30 CET — B01/R, prawy transfer
Przy dotychczasowych przesłankach konturowych (i ścisłym cosinusie aż do punktu przełączenia) na |A_iY|=rT^4 można przejść z (212.2) na pierwotną podpisaną sumę bez nowego odcinka. Prawy koszt zaniku jest sumowalny, D_i występuje tylko raz. Nie obejmuje to grup zatrzymanych ani poprawki od interpolacji rzeczywistej perturbacji M−M°. W kolejnym kroku niezależnie sprawdzamy możliwy komutator na ruchomym obcięciu.

### 2026-12-19 15:50 CET — transport B01

Dla ustalonego czasu dokładny rozkład odciętej transformaty i reszty zawiera identyczne ±interpolowane J i kasuje je algebraicznie. Pochodne oryginalnej podpisanej wagi oblicza się przed odcięciem. Przy różniczkowaniu czasowym oddzielnych części, jeśli w ogóle jest potrzebne, pozostają zarówno ruchome końce, jak i λ′(J_{n+1}−J_n) od zmiany współczynnika interpolacji; interpolacja jest ciągła przy całkowitych wartościach rzędu, lecz nie musi być C¹. Łączenie sąsiednich wyrazów brzegowych wymaga tego samego dokładnego integrandu albo homologii śladów. Nie przypisuje się tym wyrazom −D_i automatycznie. Następna kontrola: czy końcowy wybór czasu wymaga wyłącznie pochodnych fazy skalarnej i ciągłości wyznacznika fizycznego, co omija potrzebę takiego różniczkowania macierzy. B01 pozostaje CONDITIONAL.

### 2026-12-19 15:50 CET — G03, zakres małych rang

Dla ustalonego całkowitego k≥2 największy wspólny problem nie jest już arytmetycznym pokryciem reżimów XL.1, lecz źródłowym wejściem XVIII §2 dla p/q→0. Przy B≥1 rachunek krzywizny daje skalę N_{m,t}≍m; konieczne pozostają brak zer dokładnego P_{m,t} i jednostajna osłona współczynników jego znormalizowanej krzywizny logarytmicznej na wspólnym zespolonym dysku niezależnym od m,t. Nie wynika to z dodatniej krzywizny na osi. Szczególnie trzeba objąć t=0 oraz B→∞, bez zamiany dokładnych p,m na wspólny wyższy poziom. G03 pozostaje CONDITIONAL.

### 2026-12-19 16:10 CET — B01, pominięcie pochodnej interpolacji

Końcowe przenoszenie dwóch znaków na tych samych p,q może wykorzystać wyłącznie pochodne fazy skalarnej do wyboru czasów, punktowe kasowanie, ciągłość literalnych momentów i stały znak det M° na drodze. Nie potrzeba pochodnej interpolowanej M° ani K_q. Zbędny obowiązek zastępuje precyzyjne wejście: jednostajna odwracalność i osłona dokładnego K_q dla tej samej ciągłej rodziny, również przez styki rzędów interpolacji. Nie wynika z osobnej odwracalności obu końców odcinka. Pełny EXT i błąd wyznacznikowy pozostają niezależnymi przesłankami.

### 2026-12-19 16:10 CET — G03, jednostajny dysk w XVIII §2

Dla dokładnej pojedynczej wagi i k≥2 przy B=κ(s−t)≥1 przeskalowanie y=κ(v−s) daje duży parametr M=n/B; ponieważ B≤k log(M/a₁), jednostajnie M≳n/log n także przy t=0. Dla rzeczywistego y≥−B i |z| małego zachodzi B log|1+y/(B(1−z))|≤y+2|z||y|, również przy ujemnym y dzięki |1−v/(1−z)|≤1−v+|z|v/(1−|z|) dla 0≤v≤1. Wypukłość ψ(y)≥y daje kontrolę całych rzeczywistych ogonów; nie trzeba przesuwać ich przez punkt logarytmiczny. Ograniczoną część przesuwa się przez analityczne siodło na jednym dysku; okno M^(−2/5) daje O(M^(−1/5)) w nawiasie Gaussa, a wiodący czynnik jest oddzielony od zera.

Dodatkowa kontrola koordynatora: log P=const+n log(1−z)+M S(z)+log A(z) z S=F(y*(z),z), A oddzielonym od zera i o jednostajnych pochodnych na mniejszym dysku. F(0,z)=0, F_yz(0,0)=1 i −F_yy(0,0)=D≥1+1/B dają S″(0)=1/D; zatem −(log P)″(0)=n−M/D+O(1)≥n/2−O(1). Na mniejszym dysku ||(log P)″||=O(n+M+1)=O(n); Cauchy daje jeden wykładniczy majorant dla wszystkich współczynników znormalizowanej krzywizny. To lokalne wejście dla B≥1; poprawność zastosowania kryterium Tody poza nim i wszystkie inne zakresy XL.1 nadal mają osobne przesłanki. G03 pozostaje CONDITIONAL.

### 2026-12-19 16:33 CET — G03 i B01, domknięcia lokalne

G03/R: Cauchy na wspólnym mniejszym dysku daje majorant z jednym K_* dla wszystkich współczynników; p≤ηm ogranicza 2p−2≤m−1. Po połączeniu B≥1 z osobnym przypadkiem B<1 korzystamy z p/q≤2η na literalnym m=m_r. Nie wynika stąd pokrycie pozostałych zakresów XL.1.

B01/R: dla stałego typu odniesienia jedna amplituda odniesienia i wspólne osłony obu kolejnych zaokrągleń przez XXXVI dają tę samą normę XXIII.1 dla interpolacji (1−λ)E_n+λE_{n+1}. Po wspólnej kontrakcji problemu jednorodnego wynika odwracalność wewnątrz odcinka oraz kontrola dokładnego K_q, także na przekątnej. Nie jest to wniosek z odwracalności samych dwóch końców. Niezależnie weryfikujemy dokładną osłonę obu zaokrągleń w jednej rurze oraz źródłową geometryczną normę Cauchy’ego.

B01/R (19 XII, 15:50 UTC): J_(n+1)−J_n to dokładnie jeden wyraz brzegowy tej samej pełnej funkcji. Cauchy przed obcięciem i Stirling redukują jego znormalizowany moduł do qΞ+log M_q+O(log q), z potrzebnym Ξ≤−cε na wspólnej rurze. Na końcu łuku rozwinięcie zachowuje ujemny składnik −2(1−d₀)h₀ε i log(Y_c/R_c)<0. Pełna osłona korzysta z geometrii XXXVI; przy k_c warunki d₀>1 i d₀<1 wykluczają tę pełnosumową kartę, więc odniesienie jest pierwszą wagą XLI. Pozostaje niezależna rekonstrukcja skalarnej amplitudy i geometria łączników.

B01/R (19 XII, 16:10 UTC): na karcie k>k_c skalarna osłona faktycznej amplitudy z (36.8) ma niezależny rachunek z literalnej całki i dokładnego obcięcia. Przy k=k_c (w) zbliża się do osi urojonej; poziome ramię nie ma jednostajnej krzywizny i nie można bez zmian użyć XXXVI. Pierwsza waga ma kandydacką łamaną z rzeczywistą krzywizną po obrocie; dokładna prawostronna i lewostronna homologia tej łamanej w całej rurze podlega następnej kontroli.

B01/R (19 XII, 16:30 UTC): na granicy k_c dla pierwszej wagi rekonstrukcja łącznika lewego i powrotu prawego dla dokładnej łamanej XXXI/XLI nie wytwarza dodatkowego wyrazu brzegowego; górna i dolna droga dają tę samą analityczną całkę. Niezależne oszacowanie zaniku i Gaussa na całej łamanej nadal potrzebne dla (41.2).

B01/R (19 XII, 16:50 UTC): na karcie k_c pierwszej wagi rozwiązanie siodłowe (41.2) wykorzystuje obrót na łamanej, nie poziomą krzywiznę. Otrzymano lokalne gaussowskie Q^−1/5 i odcięcie e^−cQ^(1/5) poza oknem przy wspólnym obcięciu, Q=qε. Następna kontrola ma połączyć tę amplitudę z dokładnym zewnętrznym jądrem i brakującym odcinkiem EXT, nie z modelem zastępczym.

B01/R (19 XII, 17:10 UTC): na karcie k_c pierwsza zewnętrzna skończona część i dokładne K_q rozliczone przez XXIII.3, w tym przekątna i punkty obcięcia. Wciąż potrzebna całkowalna kontrola kompletnej transformaty z J_n dla v≥V*; nie wolno szacować J_n i oryginalnej całki osobno, gubiąc kasowanie.

B01/R: na nieograniczonym pionie przy k_c dokładne kasowanie J_n rozdziela znikający wkład zdeformowany i resztę pierwszego nieodjętego rzędu. Oba n i n+1 mają wspólną całkowalną osłonę O(e^−cqε) z przyjętymi wejściami XLI/XXXVI; pozostają wszystkie fizyczne składniki EXT poza referencyjną pierwszą wagą.

19 XII (B01): kasowanie i złożenie aktualizacji z tym samym `K_q` nie daje jeszcze pełnego EXT. Przy Γ=∞ pozostaje przejście przez `x_natural=1−h_*+ih_*` i wspólny budżet zatrzymanych grup; na skośnej części z `Re w<0` nie wolno zastosować (36.7) dla początkowego odcinka. Poza tą podkartą samo położenie grupy nie uzasadnia jej usunięcia.

19 XII: rozdział przy `x_natural` odtworzono. Jednolita strata `cq/L⁴` na całym dopełnieniu okien Gaussa jest za silna przy ich brzegu; potrzebny wspólny budżet dwuskalowy (12) obejmujący koszty poszczególnych `η_i`, przełączenie i rzeczywiste masy. EXT pozostaje niezamknięte.

19 XII: warunkowy dwuskalowy budżet grup pozalokalnych: `cH⁴` bezpośrednio za oknami, `cq/L⁴` dalej. Na prawym przełączeniu z podpisanej grupy do oryginalnych składników nie zachowuje się odjęcia `−D_i`. Pierwszą dalszą kontrolą jest względna niezerowość lokalnej masy zwycięskiej grupy; zanik nie jest globalny dla dowolnych parametrów.

19 XII: względna niezerowość masy zwycięskiej grupy, w wybranym dobrym czasie i przy wejściach geometrycznych. Dla rodzaju wielomianowego na kurczącym się przedziale koszt `(ω/2)J log q`, nie `J o(log q)` bez dodatkowego dowodu. Nie utożsamiać z gotowym EXT ani z uniwersalną kontrolą wszystkich czasów.

### B01/R: jeden zwycięzca, dwa czasy (19 XII 20:10)
W karcie k=k_c, Γ=∞ kontrola względnej niezerowości tej samej zwycięskiej fizycznej grupy jest zgodna z wyborem obu dobrych czasów, o ile całkowite p,m zostaną zamrożone przed strojeniem i zachowane są wejścia XC/CIV oraz orientacja. Przełączenie po prawej na pierwotną składową nadal wymaga osobnego kosztu; nie przenosimy −Dᵢ przez przełączenie.

### B01/R: koszt po przełączeniu na surowe składniki (19 XII 20:30)
Przełączenie jest dokładną tożsamością algebraiczną. Po ustaleniu t₀>0 i dostatecznie małego zakresu zatrzymanych grup ρ₀, warunkowy koszt dalszego prawego ramienia jest q^C exp(−cqεκt₀²), bez odziedziczonego kosztu −Dᵢ. Nadal osobno sprawdzamy fizyczny łącznik i orientację dokładnie przy przełączeniu.

### B01/R: fizyczny łącznik i prawe ramię nie są tą samą drogą
Orientacja fizycznego łącznika XC §3 jest zgodna z opisem łamanej, ale rzeczywisty koniec różni się już na skali O(h_*²+u_i/L), nie O(ε). Osobny bezwzględny zapas jest potrzebny zamiast przenoszenia (17) na ten łącznik. Następna kontrola dotyczy styków obu końców z pozostałymi budżetami.

### B01/R: osobne koszty i różne kierunki dojścia
Na obu końcach fizycznego łącznika uzyskuje się warunkowo bezwzględny zapas rzędu h_* w fazie, czyli exp(−c q h_*), bez −Dᵢ. Łamana XXXI i prawa droga LIII różnią się jednak kierunkiem przy siodle, więc to nie jest jeszcze dowód sklejenia. Należy rozliczyć dokładną fazę w klinie między nimi.


### Kontrola G03/T06 — 19 XII, 20:30 UTC

- G03 (XXVI §2–3, gałąź \(p/q\to1\), \((p/q-1)/\varepsilon\to c\in\mathbb R\)): na ustalonym skończonym ukośnym wyjściu \(w=A_q+(-\kappa+i)s\) kontrola dokładnie znormalizowanej fazy \(\varphi_q(w)/s^{3/2}\) jest właściwa również przy \(s=0\). Z rozkładu \(\varphi'_q=\sqrt{(w-A_q)(w-\bar A_q)}M_q\) wynika po skalowaniu całka z czynnikiem \(u^{1/2}\), więc przy wspólnej domenie i jednostajnej zbieżności \(M_q\) można przenieść ścisłe oszacowanie \(-c_V\kappa s^{3/2}\) z modelu na dokładne wyjście. Nie dowodzi to (20.2) dla dosłownej amplitudy ani dopasowania pionów.
- T06 (XX–XXIII, \(\delta L\asymp\log\log L\)): z błędu modelu Airy’ego \(|\zeta|^{-3/2}\), \(\zeta=q^{2/3}L_A(w)\), i dwóch sprzęgających macierzy po \(O(\rho^{-1/4})\) wynika \(O((q\rho^2)^{-1})\) przy \(|L_A|=\rho\); osobno pozostaje koszt przesuniętego promienia \(O(\rho^{-1/2}e^{-cq\chi_q\rho^{3/2}})\) przy zgodnym znaku dokładnej fazy. Dla jednorodnego wiersza z hipotetycznego jądra matrycy logarytmy kończących się i wychodzących odcinków kasują się przy prawdziwym końcu, o ile użyto tej samej analitycznej gęstości i orientacji. Przy sztucznym wolnym końcu pojedynczy logarytm jest lokalnie w \(L^2\). Nie zastępuje to globalnej normy operatora Cauchy’ego na ruchomym konturze ani kompletu przesłanek (34.2).


### Kontrola 19 XII, 20:50 UTC — G03/T06

- G03: składnik obcięcia po \(n=\lfloor\gamma q\rfloor\) całkowaniach przez części traci stałą względem \(e^{q\Re w}\) również po lewej stronie, jeżeli \(\Re w+\Im w/10\ge c>0\) na górnej karcie i \(0<-\Re w<\gamma\log(10)/4\). W tym wariancie używa się tej samej funkcji meromorficznej, nie rozbieżnej lewej całki. Dotyczy skończonej zwartej tuby; bez wniosku o całych nieskończonych wyjściach, o odwracalności ani o znaku.
- T06: dla poprzecznych gałęzi wychodzących z jednego węzła osłona \(C/(s+t)\) daje jednostajny blok przez test Schura z wagą \(s^{-1/2}\). Styk po przeciwnych półstycznych w sztucznym podziale tej samej krzywej też ją spełnia; dla dwóch gałęzi wychodzących po tej samej półstycznej nie wynika z samej gładkości. Zapisane \(O(\rho^{-2})\) dla całego konturu nadal korzysta z jednostajnego odstępu nieincydentnych gałęzi na dosłownym atlasie. Ten odstęp wymaga osobnej kontroli, a malejący kąt względem linii Stokesa nie jest kątem styku konturów.

### G03/T06 — 19 XII, 21:10 UTC

- G03, \(\Delta/\varepsilon\to c\) skończone: przy dokładnym źródłowym (26.4), XX.2 i XXIII.2 wspólnie dopasowane węzły \(B_q^\pm\) pozwalają oddzielić skończoną macierz odniesienia i literalną aktualizację z dwóch nieskończonych wyjść. Istotna jest kontrola \(n>2p-2-m\) przy domykaniu momentów dla ustalonego \(q\). Po przyjęciu małej całkowitej wariacji aktualizacji suma Hadamarda daje iloraz \(1+O(e^{-cq})\) i niezerowość w tej gałęzi, nie globalny znak. Źródłowych osłon nie zastępuje sam rachunek wyznacznika.
- T06: normalne odsunięcia od regularnego wewnętrznego łuku, z przejściem w kartach Airy’ego i jednostajną nierównością cięciwy, dają kandydat na rozdzielenie nieincydentnych bloków o \(c\rho\). Usunięcie stałych dysków wokół końców pozostawia w granicznym modelu zwarte rozłączne fragmenty, co daje stały odstęp w dalekich częściach. Trwa ślepa kontrola, czy ten sam dosłowny wybór interpolacji zachowuje też wymagany znak skoku.

### T06 — niezależna kontrola interpolacji, 19 XII, 21:30 UTC

Dwa odsunięcia normalne można sklejać funkcjami odcięcia w nakładających się kartach, zachowując ich znak, jednostajną kontrolę rozmiaru i odstęp \(c\rho\). W karcie Airy’ego na \(\zeta=-x\pm i\sqrt3\rho/2\), \(x\ge\rho/2\), na odpowiednich gałęziach \(\Re[-4\zeta^{3/2}/3]\) jest dodatnia i ograniczona od dołu przez \(c\rho\sqrt{x+\rho}\). Na środku przejście do zapasu \(c\rho\) wymaga dolnej osłony pochodnej normalnej *dokładnej* fazy na obu bankach; nie wynika z interpolacji. Pełne badanie tej przesłanki i wszystkich reżimów (34.2) pozostaje otwarte. Fizyczna aktualizacja nie zawiera brzegów pomocniczej soczewki; zachowuje tę samą transformatę i identyfikację momentów poprzez odwrotną całkę Laplace’a. Wniosek o ilorazie wciąż zależy od jądra i małej wariacji.

### Rozdzielenie dalszych kontroli konturowych, 19 XII

B01: literalne LIII wymaga X₀<Xc=1−h₀ przy stałym h₀, lecz fizyczny minimalny indeks daje X₀→1, więc nie wolno sklejać gotowych asymptotyk. Przed normalizacją pełna transformata nie ma cięcia K (jedyną skończoną osobliwością czynnika momentowego jest 0); realny odcinek między podstawami kasuje się pomiędzy górą i dołem wyłącznie dla złożonej transformaty. Dopiero ponowny podział XC pozwala użyć osłon wariacji. Ich wspólna osłona dla R_i^α+H_i^α nadal jest otwarta.

T06: ścisły znak po obu stronach wnętrza łuku wynika z orientacji przy dodatnim rzeczywistym przecięciu i ciągłości niezerowego T_qM_q. Osłona jednostajna na środku nadal wymaga osobnego uzasadnienia porównania dokładnego i modelowego J_in i dziedziny znaku. Dla p/q→0 przy t=0 wypukłość daje rzeczywistą separację siodła skalarnego pełnej theta; zespolona karta bez zer i ilościowy krok Tody nadal otwarte.

A01: użycie poziomej drogi bez kontroli Re(wH′(z₀)) jest niedopuszczalne dla części zakresu k. Pochylona droga omija ten warunek lokalnie pod osłoną odcięcia (I-loc). Nie utożsamiać argumentu skalarnego z wejściem macierzowym XX.2.

### T06, B01, A01 — kontrola kolejnych przesłanek

T06: różnice dokładnego i modelowego J_in przy tych samych końcach mają osłonę O(ε/L) na wspólnym obwodzie oddalonym od zera i cięcia, bez kosztu 1/a_q. Wymaga to niezależnej weryfikacji regularności rodziny łuków i modelowej formuły przy nieruchomych dokładnych końcach. Dla małych p/q przedstawiono jednostajny dysk bez zer wielomianu P_n i normy pochodnych w zakresie b≥1; dokładne użycie kryterium i przejście do b<1 jeszcze sprawdzane.

B01: skasowanie interpolacji zachowuje fizyczny brzeg x=0, gdzie D(w)>cε dla C→0 przy w bliskim A; więc punktowa osłona bezwzględnej fazy z ujemnym wykładnikiem tu nie zachodzi. Wniosek o dolnej osłonie modułu całej oscylującej całki nadal wymaga globalnego uzasadnienia deformacji. Następny test dotyczy właściwego rozdzielenia i wariacji TV-2, nie surowego przedziału.

A01: osłony małego skoku i normy Cauchy’ego na tym samym konturze dają kontrakcję; implikacja do nieosobliwości M° przez jednorodny problem wielomianu wymaga zgodności klasy L² i dokładnych transformacji. Nawet po niej nadal brakuje punktowego oszacowania jądra przy fizycznym brzegu.

### T06 — faktyczne nakładanie małych rang; B01 i A01 — dalsze wejścia

Dla literalnej pełnej theta \(k=5/4\), \(n=2q-1\), \(b=(s-t)A'(s)/A(s)\), wypukłość daje \(A(t)\ge n e^{-b}/b\), zatem \(A(t)\ge n/(2e^2)\) na \(0<b\le2\). Kryterium ogonowe wymaga tu \(p<cA(t)\), nie arbitralnej kotwicy \(A(t)\ge C_0q\); zatem zachodzi przy \(p\le\eta n\) dla wspólnego małego \(\eta\). Część wielomianowa z \(N\ge n/3\) i ustalonymi \(R,K\) działa dla \(b\ge1\), więc obie metody rzeczywiście nakładają się na \(1\le b\le2\). Nierówność Tody wymaga \(p/N<R^2/[64(1+2K)^2]\). Sprawdzono z XVIII §2, że rekurencje mają koszt po jednej pochodnej w każdym z dwóch kroków; logarytm \(a_j=1+A_j\) majoryzuje się współczynnikowo przez \(A_j'/(1-P)\) po zastąpieniu \(A_j,A_j'\) ich majorantami. Bufor stopni wynosi \(2p-4\). Przeniesienie na całki: całkujemy ostatni wiersz z wartością w \(v>t\), a przesunięcie wiersza o \(j-1\) pozycji i mnożenie pozostałych \(j-1\) wierszy przez \(-1\) dają znoszące się znaki. Ścisłość utrzymuje kontrola zer przez Rolle’a i niezerowe początkowe Wrońskiany systemu skróconego po dzieleniu przez pierwszą funkcję. Dla pełnej theta po kolejnych ustalonych iteracjach na półosi mamy wymagany zanik wszystkich potrzebnych pochodnych na nieskończoności. To wejście małych rang, nie całe (34.2) dla \(p/q\) oddzielonego od zera.

B01: początkowa parabola do \(X_m\) i zgodność włókien są podparte osłonami skalarnymi; pozostał literalny dalszy wykres do \(X_c+i\varepsilon Y_c\) i zgodność połączenia z \(x_\natural\) po rozliczeniu interpolacji. Nie używamy domniemanej dolnej osłony całki oscylacyjnej przy zerze.

A01: przy tej samej fizycznej drodze i założonej osłonie gęstości Cauchy’ego w \(L^1\), kontrola odległości od konturu błędu daje osłonę punktowego jądra przy realnej podstawie oraz odrębną moc na pionie w nieskończoności. Nie daje samodzielnie osłony podpisanego kosztu ani identyfikacji błędu pełnego ilorazu.

## 19 XII, 22:50 UTC — dalsze ograniczenia B01 i T06

- B01, karta k=1−2/π: w dokładnym złożeniu R_i+H_i składniki interpolacji (1−α)J_n+αJ_(n+1) odchodzą algebraicznie przed oszacowaniem, także gdy θ→0. Wykres za parabolą i doszycie do x_natural poddano osłonie wyłącznie warunkowo na lokalnych nierównościach fazy i kontroli przy podstawie; osobno pozostaje podpisany blok z obu banków. Nie wolno uznać za zerowy krótkiego odcinka z różnicy ε⁵ i ε⁶ tylko dlatego, że interpolacja się skasowała.
- T06, małe rangi: przy założeniu jednostajnego dysku bez zer dla P przy b≥1, |(log P)″|≤C_b n i N_P≥m/4, kryterium Tody daje wspólny η=min{1/(10000e),R_b²/[512(1+2K_b)²],1/8}. Budżet 2p−4 w majorancie i stopień 2p−2≤m−1 zostały sprawdzone oddzielnie. Powtarzanie całkowania wymaga ścisłości wszystkich rang na całej półosi; odzyskuje ścisłość przy t dzięki dodatniej całce, nie przez założenie o brzegu. Jednostajny (16), zwłaszcza b→∞, wciąż wymaga niezależnej kontroli.
- T06, duże rangi: dla wybranej karty δ/ε→0 z qδ→∞, jeśli dokładna zewnętrzna faza ma D_q≤−2δlog v+C(δ+ε), to deformacja transformaty pełnej theta rozdziela pion oraz poziomy odcinek o tłumieniu e^(−cqε√v) dla v≥V. Całkowita wariacja ramion ma wtedy osłonę C√(qε)e^(−cqε) V^(1−2qδ)/(2qδ−1). Całkowanie potęgi jest ścisłe; przesłanki o wspólnym obwodzie i zgodności reprezentacji oraz odcinek zwarty niżej nie są zweryfikowane globalnie.

## 20 XII, 00:10 CET — T06/R i B01/R

**T06, dysk dla b≥1.** Po dokładnej zmianie y=5s^(1/4)(v−s), M=πe^(4s^(5/4)), n=bM, B=log(M/π), mamy b≤(5/4)B, zatem M→∞ jednostajnie. Lokalna faza F=b Log(1+y/[b(1−z)])−exp(ψ(y))+1, gdzie ψ(y)=B[(1+4y/(5B))^(5/4)−1]. Na rzeczywistym ogonie y≥−b wystarcza oszacowanie modułu wielomianu, bez kontynuacji logarytmu przez −b. Na ujemnym ogonie rozdzielenie −y/b≤1/2 i ≥1/2 daje b log|1+y/[b(1−z)]|≤y+η|y|; na dodatnim działa log(1+u)≤u. Zostawiamy część tłumienia exp[−M(exp ψ−1−y)] na czynnik e^(9ψ/4), także gdy y≫B. Na małym dysku w y i z pochodne są jednostajne w 1/b∈[0,1], a D₀=−F_yy(0,0)=1+1/b+1/(5B). Zespolona deformacja lokalna utrzymuje dynamikę gaussowską przy niezerowym prefaktorze, z holomorficzną resztą O(M^(−1/5)) i wykładniczymi ogonami. Różniczkowanie po z przez Cauchy’ego na mniejszym stałym dysku daje |(log P)″|≤Cn. Z F_yz(0,0)=1 i F_zz(0,0)=0 dostajemy −(log P)″(0)=n−M/D₀+O(1)≥n/3. Niezależny test b→∞ daje y*=−Log(1−z), D=1/(1−z) i niezerowy prefaktor (1−z)^(−7/4). Pozostało zestawienie z przypadkiem b<1 i literalnymi parametrami (34.2); nie dotyczy dużych rang.

**T06, część zwarta.** Łuk K_q to bank główny z Re φ=0, nie reszta z ujemnym zapasem. Na pionowym wyjściu propozycja osłony −Re φ≥c a_q(v−b_q)^(3/2) daje po całkowaniu O((qa_q)^(−2/3)) tylko przy jednostajnym prefaktorze; trzeba jeszcze oszacować pełną transformatę w pobliżu A_q, nie wolno dedukować osłony z samej geometrii. Końce wymagają modelu Airy’ego.

**B01, algebra pełnego skoku.** Po identycznych końcach obu brzegów odejmuje się h_− od h_+ i otrzymuje I_q(u,θ)=∫_ρ^(Bε²)e^(−quz)Im h_+(−z)dz z czynnikiem (−1)^(p+1)/π po normalizacji. I_q=0 dokładnie dla ρ≥Bε². W aktywnym zakresie pierwszy niezerowy wyraz Taylora daje współczynnik β_j sin(πkj) i niezupełną funkcję gamma, pod warunkami analityczności pełnego F i ustalonej karty. To nie jest bezwarunkowo mała całkowita wariacja przy θ=0. Surowa miara może być rozmiaru Z/κ; odzyskanie κ w wyrazie mieszanym i jego osłona w pełnym ilorazie nadal wymagają rachunku jądra.

## 20 XII, 00:30 CET — małe rangi T06 i lokalne osłony

**T06, małe rangi — domknięte dla pełnej theta.** Przy b<1 wypukłość i monotoniczność dają A(v)≥A(t)>(m−1)/e na całej dalszej półosi. Po przeskalowaniu z=5v^(1/4)(x−v), na |z|≤1/2 krzywizna znormalizowana przez N_v=−(log f(v+z/κ_v))″(0) jest jednostajnie e^z+o(1), N_v≥A(v)/2 dla dużego v. Rzeczywista część argumentu A(v) exp(ψ_v(z)) jest rzędu A(v), więc pełny szereg nie destabilizuje logarytmu. Cauchy daje majorantę współczynników 2^j. Kryterium Tody i powtórzenie zachowania ścisłych znaków po całkowaniu dają p≤m/(10000e). Przy b≥1 używa się wcześniej sprawdzonego dysku wielomianu P i dokładnej równości T_j[P](0)=((m−1)!)^j(s−t)^(j(j−1)) T_(j,m)(t) dla 2j−2≤m−1; także t=0. Wspólna dodatnia stała η działa dla wszystkich dostatecznie dużych m i wszystkich t≥0. W (34.2) podstawia się **m=2q**, a nie s=2q; dosłowna teza źródłowa obejmuje znacznie większe rangi i inną klasę wag, więc status głównego T06 nie ulega zmianie.

**T06, wyjścia.** Kandydat na osłonę prefaktora: f_q(a_q+iv)=(a_q+iv)^(7/4)+O_V(L⁻¹+q^(−1/5)) w jednej wybranej skali aż do A_q; strata a_q^(−1/2) trafia do reszty Gaussa, a nie modelu. Wariacja O((qa_q)^(−2/3)) wymaga niezależnej kontroli legalności i kosztu dosłownej deformacji przez z₀, także w otoczeniu szerokości ca_q, nie tylko kontroli wyrazu lokalnego.

**B01, pierwszy mieszany minor.** Na dwóch zlokalizowanych oknach czynnik κ_b wraca zarówno z iloczynu diagonalnego, jak i z iloczynu pozadiagonalnego dokładnego jądra z mianownikiem u−w. Warunkowo na osłonie obu ogonów pierwszy mieszany minor jest O(B_q A_+), nie O(B_q A_+/κ_b). To nie pozwala pominąć wyrazu O(β_i B_q), jeśli B_q≈1; trzeba go rozliczyć w reżimie dokładności o(β_i²). Nadal potrzebna osłona co najmniej dwóch punktów z realnego brzegu.

## 20 XII, 00:50 CET — wyjścia T06 i minor bb,+ w B01

T06: w wybranej karcie oba lewe łączniki literalnej deformacji transformaty mają osłonę e^(−cQ) po unormowaniu na tubie ca_q; prawy brzeg w nieskończoności tłumi e^(−Q e^R cos ψ). Rachunek W″≤−e^s cos ψ wykorzystuje znaki obu składowych H″ i daje jedno globalne maksimum na tej poziomej drodze. Wzór Cauchy’ego wolno stosować do różnicy pełnej transformaty i holomorficznego modelu, a nie osobno do ruchomych łączników z ψ=Im z₀. Nadal potrzeba kontroli dokładnego skoku przy dopasowaniu Airy’ego; weryfikacja dotyczy jednej karty.

B01: na oknach i przy względnych osłonach pochodnych dokładnego jądra, zważenie dwóch rzeczywistych punktów czynnikiem √κ_b w obu argumentach i odjęcie wiersza oraz kolumny daje czynnik |u₁−u₂|²/u_b⁴. Przy oknach q^(−2/5), u_b≈1/s, po zważeniu wkład bb,+ jest O(B_q² A_+ s⁴ q^(−4/5)), z dokładnym współczynnikiem 1/2. Małość po całym konturze zakłada odrębną lokalizację ogonów oraz B_q co najwyżej polilogarytmiczne; pełny wielomian trzech mas nie jest jeszcze rozliczony.

## 20 XII, 01:10 CET — sprzężenie B01 i jedno dopasowanie T06

B01: dla modelowego jądra Cauchy’ego dokładny wielomian z maksymalnie jednym wstawieniem rozłożonego brzegu ma postać (1+b_eff)P_±−2Re[Z(1+Z̄)R₁]+[(1−β²)R₂+2β²Re R₁]|Z|², gdzie R₁=∫R dν_b i R₂=∫|R|² dν_b po podpisanej mierze. Znika potencjalnie liniowy wyraz przy Z=−1, nie dla dowolnego Z. Jeżeli w badanym oknie R(u)=2β+O(β²), to przy Z=−1 pozostaje współczynnik −1+3b_eff przy β². Nie można uznać całego bloku brzegu za mały. Dla dokładnego jądra dodatkowy błąd wymaga względnej kontroli na oknach, a do pełnego wyniku pozostaje rachunek pozostałych rzędów szeregu i ogonów.

T06: dla jednego górnego dysku dopasowanie na okręgu z dokładną amplitudą ma algebraiczny koszt O((log q)^20/q). Korekta z klina między promieniem modelowym i fizycznym wyjściem kosztuje ρ^(-1/2)exp(−cq a_q ρ^(3/2)) **pod warunkiem dokładnego zapasu kątowego**. Tego warunku nie rozstrzyga samo dopasowanie Airy’ego; weryfikacja nie dotyczy całej rodziny skal.


## 20 XII, 03:10 CET — faza na fizycznym wyjściu Airy’ego (T06)

Niezależna kontrola lokalna na wybranej skali `δ=1−λ=o(ε)`, `a_q=Re A_q∼2ε`, `ρ=o(a_q)`. Z równań końców XXI §2, przy tej konwencji δ, `a₀=R₀(εR₀+2δ)/(2+εR₀)`; nie należy kopiować znaku z konwencji `δ_XXI=λ−1`. W reprezentacji XIX (19.2) podstawienie v=u+a₀ daje dokładnie `Re M⁽⁰⁾(A₀)=2a₀/R₀³+ε/R₀`, gdyż całka z v/(v²+b₀²)^(3/2) od a₀ do ∞ wynosi 1/R₀. Ponadto `−Im M⁽⁰⁾(A₀)=2b₀/R₀³+(ε/b₀)(1−a₀/R₀)`. Stabilność końców i M z XXI §2 kosztuje O(ε/L)=o(a_q), stąd Re M_q(A_q)=a_q/2+o(a_q), −Im M_q(A_q)=1/2+o(1).

Na dosłownym pionie w=A_q+it, T_q=i√(t(2b_q+t)). Całkując dokładną relację φ′=T_q M_q, otrzymujemy L_{A_q}(w)=t C_q(t)^(2/3), gdzie C_q(t)=(3/4)∫₀¹√(s(2b_q+ts)) M_q(A_q+its) ds. C_q(0)=√(2b_q)M_q(A_q)/2 i C_q(t)−C_q(0)=O(t) z jednostajnej regularności na ustalonej karcie końcowej. Na okręgu |L_{A_q}|=ρ mamy t=O(ρ)=o(a_q). Z wybranej gałęzi wynika arg L_{A_q}=−π/3+2a_q/3+o(a_q), w szczególności ≥−π/3+a_q/3. W zamkniętym klinie od fizycznego wyjścia do arg L_{A_q}=0 daje to cos(3 arg L_{A_q}/2)≥sin(a_q/2), więc Re φ≤−c a_qρ^(3/2). To domyka przesłankę geometryczną jednego górnego okręgu z poprzedniego wpisu na tej skali; nie domyka całej rodziny kart, dokładnego powiązania macierzowego ani T06.

A01: na literalnym pionie Re u=a_B−M faza spełnia ε⁻¹ d Re F_B/dy=−C_B+C_Be^(−M)sin y+O(ε). Duże stałe M daje ścisły ubytek względem centralnego działania już od dolnego końca; osłona absolutna wymaga oddzielnie wysokości y≥P+H_abs. Po podpisanej funkcji Hermite’a koszt −D_B pojawia się w obu osłonach, warunkowo na ilościowej osłonie dokładnego minoru z M° i jednostajnej legalności drogi w nad całym pionem oraz paskiem aktualizacji. Absolutnej osłony nie zastępuje się względną bez porównania działań. Dalszy poziomy odcinek przy P+H nadal otwarty.

S03: dla rzędu 5 blok parzysty po wspólnej normalizacji sprowadza się do macierzy [1,−u,v;−u,v,−z;v,−z,h]. Dodatkowy warunek to h>(v³−2uvz+z²)/(v−u²), przy v>u². Pivot 24 dotyczy modelu gaussowskiego, nie pełnej theta. Nie zaliczono rzędu 5 ani całego S03. Łączny stan: 22/42.


## 20 XII, 03:30 CET — kolejne fizyczne odcinki (T06, A01, B01)

**T06.** Przy wcześniej odtworzonych osłonach fazy i dokładnej amplitudy: górny fizyczny pion od okręgu Airy’ego do B₊ ma skok I+f_q exp(qφ_q) N_q e₁₂N_q⁻¹. Tutaj f_q=exp(qV_{1,q}) W_q dla literalnej transformaty pełnej theta. N_q jest analityczne przez ten odcinek i jest zbudowane z tej amplitudy. Dla r=|w−A_q|≥cρ czynnik sprzęgający jest O(1+r^(−1/2)), a Re φ_q≤−c a_q r^(3/2). Stąd normy L¹, L² i L∞ są O(ρ^(−1/2) exp(−c q a_qρ^(3/2))); długość odcinka jest ograniczona. Na konkretnej skali ρ=(log q)^(−10), a_q≈(log log q)²/log q koszt jest mniejszy od każdej ustalonej odwrotnej potęgi q. Następny odrębny fragment: górna warga soczewki, gdzie jednocześnie trzeba osłonić f_q⁻¹ i dodatnią część rzeczywistą fazy. Nie wnioskujemy o odwracalności całej macierzy.

**A01.** Poziome ramię P+H ma skalarne tłumienie absolutne; mocniejszy wybór H daje niezależnie tłumienie względem centralnego działania. Przejście do oszacowania dokładnego podpisanego minoru z kosztem −D_B nadal jest warunkowe na wspólną rodzinę fizycznych dróg w i osłonę tego samego jądra z M° po mapie (122.4). Legalność poszczególnych przesunięć nie daje jednostajności całego pasa interpolacji.

**B01.** Dla literalnego K_q, *przy* dokładnej lokalizacji, względnych osłonach pochodnych (w tym mieszanych) i małych ogonach, odejmowanie wierszy i kolumn w rzeczywistym skupieniu daje η_b^(2(r−1)) dla r≥2; odejmowanie wierszy w głównych skupieniach daje η_c^((j−1)_++(l−1)_+). Hadamard i n^(n/2)/(r!j!l!)≤(3e)^n pozwalają zsumować wszystkie rzędy przy B_q≤(log q)^M, A_±=O(1) oraz η_b=q^(−2/5)/u_b². Zachowany wielomian trzech mas nie wymaga b_eff≥0 i może zmienić znak. Dwie konieczne kontrole przed zastosowaniem: względna asymptotyka u_b z błędem O(ε) nie określa środka z dokładnością q^(−2/5); środek musi być zdefiniowany dokładnym maksimum i trzeba dowieść lokalizacji przy nim. Ponadto jednoczesne odejmowanie wymaga pochodnych mieszanych po argumencie rzeczywistym i głównym, a nie tylko oddzielnej kontroli obu bloków. Duże B_q nadal poza wynikiem. B01 pozostaje warunkowe.


## 20 XII, 03:50 CET — doprecyzowanie lokalizacji brzegu i geometrii warg

**B01.** Na aktywnym brzegu właściwy środek to dokładny pierwiastek D′_θ(u_φ)=ρ. Jeżeli −D″_θ≈u_φ⁻³ w sąsiedztwie i logarytmiczna pochodna literalnej dodatniej gęstości po zdjęciu fazy ma koszt O(u_φ⁻¹), ścisłe maksimum przesuwa się o O(u_φ²/q)=o(q^(−2/5)). Warunkowa osłona środka nie zależy od znaku b_eff. Przy założonej globalnej utracie ubytku potencjał po przeskalowaniu t=u/u_φ ma różnicę proporcjonalną do 2λ(1−1/t−log t)+2(1−λ)(2−t−1/t), niedodatnią dla 0≤λ≤1. Samo rozwinięcie na zwartych podprzedziałach t>0 nie zastępuje dowodu zewnętrznych ogonów. Mieszana pochodna modelu Cauchy’ego ma po normalizacji czynnik u_φ⁻² oraz polilogarytmiczny koszt karty głównej; dla literalnego jądra ta część wymaga osłony CI na wspólnym zespolonym otoczeniu. Przy tych osłonach odejmowanie daje iloczyn η_bη_c, nie sumę. Nadal trzeba wykluczyć lub rozliczyć reżim zbyt dużego B_q.

**T06.** Na pierwszej górnej wardze w dokładnej karcie przy ζ=−x+i(√3/2)ρ zachodzi Re φ_+>0 z fazy −4ζ^(3/2)/3 i zgodnej gałęzi. W ustalonej zakładce z regularną częścią łuku normalna pochodna jest dodatnia i oddzielona od zera; dodatnie odsunięcia rzędu ρ zachowują więc zanik także po interpolacji. Dokładny skok zawiera f_q⁻¹, nie odwrotność przybliżenia, z niezerowością uwarunkowaną tubą dokładnej transformaty. Do pełnego wniosku trzeba jeszcze zweryfikować dosłowne sklejenie w parametryzacji normalnej i wspólną gałąź w całej tubie, w tym drugą wargę i przejścia do dolnego dysku.

**A01.** Jeden dolny poziomy łącznik pod mapą (122.4) ma jawną interpolację O(1/log q) między obrazem starej a nową drogą nad końcem K′. Osłona fizycznej całki pozostaje zależna od ilościowego wejścia o tym samym aktualnym M°. Nie przenosi się na górny poziomy łącznik, piony ani nieograniczony ogon.

### B01/R — kontrola kompletności nośników, status warunkowy

Do porównania z literalnym M° w dwóch testach CV trzeba zachować dwa zewnętrzne piony pierwszej wagi. W rozpisaniu dalszej różnicy pojawiają się dwie poprawki, których nie obejmowała skrócona lista nośników: (i) odcinek między cięciami z przesunięciami ε⁵ i ε⁶, połączony z fizycznym łącznikiem od x_natural^+ do x_natural^- dla pozostałych wag; (ii) skok analitycznie przedłużonego ogona szeregu, odejmowany, gdy skok zatrzymany zastępuje się pełnym. Ich orientacje i proponowane osłony rozliczamy oddzielnie, nie przypisujemy ich do nowej dominującej masy. To wniosek z kontroli algebraicznej nośników, nie certyfikacja jednostajności całego ilorazu. W szczególności nie przyjmujemy jeszcze osłony TV z (15) dla sumy wszystkich niewygrywających rodzin po deformacji, na obu testach i pełnych ogonach. B01 pozostaje warunkowe.
