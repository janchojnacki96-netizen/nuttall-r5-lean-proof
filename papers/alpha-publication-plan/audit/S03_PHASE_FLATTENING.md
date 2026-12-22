# S03/R: znak pełnej theta od t=2 przez wyprostowanie fazy

> **Bieżący wynik (21 XII, 02:10 CET).** Ścisłe ciągłe pokrycie S03 od **2167/2000 = 1,0835**. Dawne karty oparte na wadliwej wadze 25/4 nadal nie są zaliczone; minimum 120 pozostaje otwarte.


> **Aktualizacja audytu (21 XII, 00:57 CET).** Poprawione karty z podpisaną macierzą i dokładnymi wagami dają ciągłe pokrycie od **9/8**. Poprzednich deklaracji poniżej 9/8 opartych na wadze 25/4 nadal nie zaliczamy. Dolny świadek 119 bez zmian; dokładne minimum 120 pozostaje otwarte.

Dla α=3/2, m=120 oraz każdego t w [2,277/128] wykazujemy ścisły właściwy znak wszystkich wiodących wyznaczników rozmiarów 1–100. Jest to jeden zwarty przedział, bez siatki w t. W połączeniu z wcześniejszym certyfikatem [551/256,∞) daje to wszystkie t≥2. Nie obejmuje to całego [0,2) i nie rozstrzyga dokładnego minimum.

## 1. Pełna theta: dokładne przedłużenie przez podstawienie

Niech f(s)=Φ(s^(3/2)), g(s)=I^120 f(s), X(s)=π exp(4s^(3/2)), λ(s)=X′(s), q=X(s), a=1/(12s^(3/2)). Dla rzeczywistego s rozpatrujemy η=X(v)−q w całce ogonowej g. Nie kontynuujemy dosłownej pierwotnej całki przez zespolone przesunięcie jej półosi. Definiujemy
```
V_s(η)=(Log((q+η)/π)/4)^(2/3),
h_s(η)=λ(s)(V_s(η)−s),
h_s′(η)=(1+η/q)^(-1)[1+Log(1+η/q)/(4s^(3/2))]^(-1/3).
```
Zatem Q(s)=λ(s)^120 g(s)/f₁(s) jest na osi rzeczywistej sumą całkową E[R_s(Y) T(q+Y)] dla Y~Gamma(120,1):
```
R_s(η)=(h_s(η)/η)^119 h_s′(η)
       (1+η/q)^(9/4) (1−3/(2(q+η)))/(1−3/(2q)),
T(v)=1+Σ_{n≥2} n²(2n²v−3)/(2v−3) exp[−(n²−1)v].
```
Tu h_s(η)/η=∫₀¹ h_s′(uη)du, także przy η=0. Dla |s−t|≤3/50, t∈[2,277/128], mamy |q|>150000, |arg q|<.54, Re q>125000 oraz |1/(4s^(3/2))|<.1. Nierówności dla X wynikają z Taylorowskiej osłony
4 Re(s^(3/2)) ≥ 4(Re s)^(3/2) − (3/2)(Im s)²/√(Re s)
i |4 Im(s^(3/2))|≤6√(t_max+3/50)|Im s|. W szczególności Re(4s^(3/2))>10.8. Wzór na V korzysta z tożsamości Log((q+η)/π)=4s^(3/2)+Log(1+η/q). Pierwszy log ma argument mniejszy niż .54 w module, a drugi ma Re≥0 i |Im|≤.54. Stąd dla każdego η≥0
Re[1+Log(1+η/q)/(4s^(3/2))] ≥ 1−.54²/10.8² > .997.
Wszystkie potęgi używają gałęzi zgodnych z dodatnimi wartościami na osi. Wynika stąd |h_s′|<2 na całej półosi, bez przesuwania tej półosi. Ponadto |T−1|≤100 exp[−3 Re q−3η]: dla Re v≥125000 moduł racjonalnego prefaktora ≤2n⁴ i ogon `Σ_{n≥2}2 n⁴ exp(−(n²−4)Re v)` jest <100 (już pierwszy wyraz to 32; dla dalszych stosunek następujących wyrazów jest <1/2). Całka (R_s T) jest holomorficzna przez wspólną dominację gammą razy wielomian, ponieważ |R_s(η)|≤2^121(1+η)^3, a |T|<2.

Dla 0≤η≤5000, przy u=η/q mamy Re u≥0, |u|<1/30 oraz |Log(1+u)|≤|u| po całkowaniu wzdłuż odcinka. Wzór na h_s′ daje |h_s′−1|≤1.1|u| (funkcja (1+w)^(-1/3) ma moduł pochodnej ≤(1/3)(1−1/300)^(-4/3) w odpowiednim dysku), a |h_s/η−1|≤.55|u|. Kontrola granic logarytmów tych czynników daje |log R_s|≤71|u|: używamy 119·.55/(1−.55/30) + 1.1/(1−1.1/30) + 9/4 + .001 <71. Ostatnie .001 ogranicza zmianę logarytmu ilorazu (1−3/(2(q+η)))/(1−3/(2q)), np. przez różniczkowanie względem u po odcinku. Stąd |R_s−1|≤exp(71η/|q|)−1, a całka dodatniej majoranty nie przekracza (1−71/150000)^(-120)−1 <1/16 przez nierówność Bernoulliego. Dla η≥5000 mamy (1+η)^3≤exp(η/10), ponieważ funkcja po podzieleniu przez prawą stronę maleje tam i jest <1 na progu. Koszt ogona R_s T i odjęcia 1 jest <2^243 exp(−2000) przez E exp(Y/2)=2^120, tłumienie 2Y/5≥2000 i powyższą obwiednię. Wkład T−1 na części zwartej jest również <1/1000 wraz z tym ogonem. Otrzymujemy |Q−1|<1/15 i |log Q|<1/14 w całym zewnętrznym dysku.

## 2. Pochodne fazy i odwrotność

Niech L=−log g, z gałęzią rzeczywistą na osi. W omawianych dyskach, do stałej addytywnej, zachodzi
L(s)=X(s)+471s^(3/2)+60 log s−log(1−3/(2X(s)))−log Q(s).
Dla |s−t|≤3/200, z Cauchy’ego przy promieniu 9/200 i modułu dwóch ostatnich logarytmów ≤1/14+1/80000, otrzymujemy dla H=L−X kolejno |H′|<1250, |H″|<500, |H‴|<5000 i |H⁽⁴⁾|<425000. Skrypt kontroluje te granice z jawnymi pochodnymi 471s^(3/2)+60 log s. Na tym dysku |X|>220000, |X′|>1.8⋅10⁶, |X″|>1.5⋅10⁷; |6√s|<9, |a|<1/33 i Re a>0. Stąd |X″/X′|<10, |X‴/X″|<10, |X⁽⁴⁾/X″|<100 przez wzory X″=X(6√s)²(1+a), X‴=X(6√s)³(1+3a−a²), X⁽⁴⁾=X(6√s)^4(1+6a−a²+3a³).
Dla X dokładne wyrażenia D₁=X‴/X″−X″/X′ i D₂=(log X″)″ to 6√s(a−2a²)/(1+a) oraz (6√s)²(a−2a²+8a³+2a⁴)/(1+a)². Wymierna kontrola zaburzenia przez H daje dla L: |L″/L′|<11, |L‴/L″−L″/L′|<.35 i |(log L″)″|<4. Ponadto dla rzeczywistego t, X(t)≥X(2)>257400, L′(t)>0 i √L″(t)>4300 z X″≥72X.

Niech G_t(u)=√L″(t)[L(t+u)−L(t)]/L′(t). Na |u|≤1/200 z osłony L″/L′ otrzymujemy |G_t(u)−√L″(t)u| ≤ (exp(11/200)−1) √L″(t)|u|. Na brzegu zachodzi .94·4300/200>20, więc dla |z|≤20 twierdzenie Rouchégo daje dokładnie jedno rozwiązanie u=χ_t(z) w tym dysku (licząc krotność). Rozwiązanie jest proste i zależy analitycznie od z; χ_t(0)=0, χ′_t(0)=1/√L″(t). W szczególności |χ_t(z)|<1/200 na całym |z|≤20.

## 3. Kongruencja, kontrola całej macierzy

W macierzy współczynników g(t+u+v), podstawienie u=χ_t(z), v=χ_t(w) jest zastosowaniem tej samej odwracalnej dolnotrójkątnej macierzy z każdej strony; mnożenie przez funkcję jednej zmiennej osobno z każdej strony również jest taką kongruencją z dodatnim skalarem. Po podzieleniu przez g(t+χ_t(z))g(t+χ_t(w))/g(t) otrzymujemy dokładny generator exp(−zw) exp(R(z,w)), gdzie R=zw−[L(t+u+v)−L(t+u)−L(t+v)+L(t)]. Nie ma tu modelowej zamiany funkcji g. Przechodząc od współczynników do pochodnych stosuje się jedynie dodatnią przekątną z silniami.

Dla C=L(t+u+v)−L(t+u)−L(t+v)+L(t), wyrażenie A=∂_z∂_w C jest ilorazem L″(t+u+v)L′(t)^2/[L″(t)L′(t+u)L′(t+v)]. Wybierając logarytmy przy t i całkując na odcinkach, log A równa się sumie dwóch całek D₁=L‴/L″−L″/L′ i podwójnej całki D₂=(log L″)″, odpowiednio na [0,u], [0,v] i ich iloczynie (zespolone odcinki). Wszędzie t+u+v pozostaje w dysku wewnętrznym. Stąd |log A|≤2(.35)/200+4/200². Ponieważ R ma zerowe osie, po dwóch całkowaniach |R|≤400(exp(.0036)−1)<1.45. Zatem |exp R−1|<7/2 na polidysku o promieniu 20. Ten sposób nie zakłada analityczności pierwotnej całki po zespolonej, przesuniętej półosi.

Po normalizacji przez dodatnie √(i!) współczynniki z exp(−zw) dają J=diag((-1)^i). Dla reszty u_ab=[z^a w^b](exp R−1) mamy u_a0=u_0b=u_11=0 i |u_ab|≤(7/2) 20^(−a−b). Dla każdej parzystości skrypt sumuje wiersze osłon
```
(7/2) ceil(√(i!j!)) Σ_{0≤r<min(i,j), i+j−2r≥4} 1/(r! 20^(i+j−2r)).
```
Maksima bez czynnika 7/2 są <13/50, więc oba bloki błędu mają normę <91/100. Parzysty blok jest dodatnio określony, nieparzysty ujemnie określony. Symetria i dopełnienie Schura zachowują tę bezwładność bez oszacowania wpisów mieszanych. Argument przechodzi na wszystkie wiodące podmacierze, stąd znak (−1)^{j(j−1)/2} dla j≤100. Porównania w skrypcie są dokładne; wartości dziesiętne wyłącznie informacyjne.

Odtworzenie: `python3 certificates/verify_s03_phase_flattening_rank100.py` z katalogu audytu. Commit skryptu 5e3b0bf1007d5b39d21137abfbf46928603fbba3, SHA-256 b76bab834a41b5151e5614d147660c233ecce1b782538b1f767677601a410777. Oczekiwane: dwa komunikaty PASS block norm i PASS margin. Audyt zadania S03 jako całości nadal otwarty; licznik 22/42 bez zmian.

## 4. Rozszerzenie do 31/16, z ponowną kontrolą gałęzi

Na przedziale [31/16,277/128] pozostawiamy tę samą zmianę nieliniową χ, ale nowe stałe są potrzebne w dyskach zewnętrznym 3/50 i wewnętrznym 3/200. Na zewnętrznym mamy |q|>90000, Re q>75000, |arg q|<11/20 oraz |arg s^(3/2)|<1/20. Sprawdza to ten sam Taylorowski rachunek z wykładniczą dolną sumą. Niezależnie w (1+w_s) z w_s=Log(1+η/q)/(4s^(3/2)), całka Log(1+η/q)=∫₀^η du/(q+u) pozostaje w sektorze ograniczonym przez argument 0 i −arg q. Stąd |arg w_s|<3/5, Re w_s≥0 dla η≥0. Obie gałęzie są więc jednoznaczne na całym nośniku, a |h_s′|, |h_s/η|≤1. Ponadto |A_s|≤1.001 exp(η/40000) z (9/4)/|q|≤1/40000 i modułu ilorazu amplitud. Wraz z szeregiem T dominuje to |R_s T|≤1.01 exp(η/40000). Ogon w |Q−1| od η=5000 ma koszt <10⁻⁹⁰⁰ z E exp(Y/2)=2^120 i straty exp(−(1/2−1/40000)5000).

Na η≤5000, |log h_s′|≤1.05η/|q|: całkujemy logarytmy po odcinkach w prawej półpłaszczyźnie, gdzie |1/(4s^(3/2))|<.1. Z |h_s′−1|≤exp(1.05η/|q|)−1 i uśrednienia h_s′ po odcinku dostajemy |log(h_s/η)|≤.58η/|q| (weryfikator używa exp(1.05/18)<1.07). Pełna waga ma |log R_s|≤75η/|q|, z małą poprawką od ilorazu (1−3/(2(q+η)))/(1−3/(2q)). Całkę kontroluje (1200/1199)^120−1, pełny szereg T ma błąd <100e^(−3 Re q), a razem z ogonem |Q−1|<1/9 i |log Q|<1/8. Żaden krok nie przesuwa pierwotnej półosi do zespolonej wartości s.

Na wewnętrznym dysku |q|>130000, |q′|>1050000, |q″|>9000000, |a|<.033 i Re a>.025. Cauchy stosuje się do S=log Q + log(1−3/(2q)) o module <1/8+1/50000; wraz z pochodnymi 471s^(3/2)+60 log s daje kolejno osłony |H′|<1100, |H″|<400, |H‴|<8500, |H⁽⁴⁾|<750000. Dla q korzystamy z |(1−2a)/(1+a)|<.93, wynikającej z odrębnego kontrolowania Re a i |a|² po podniesieniu do kwadratu. Łącznie |L″/L′|<11, |D₁|<.26, |D₂|<2.4. Do osłony od dołu L″ na rzeczywistej osi bierzemy q″ w **lewym końcu** (q‴>0 z B₃); tam q>149000 i a>.03. Stąd L″(t)>3200² bez przyjmowania a>.03 w całym przedziale.

Odwrócenie G_t na |u|≤1/140: względny błąd liniowy po całkowaniu po odcinku jest ≤(e^(11/140)−1)/(11/140)−1<1/20. Na brzegu mamy (3200/140)·19/20>20, więc Rouché daje |χ|<1/140 na |z|≤20. W szczególności oba przesunięcia sumują się do modułu <1/70<3/200. Dwie całki D₁ i jedna podwójna D₂ dają |log A|≤47/12250. Stąd |exp R−1|<15/4. W teście macierzowym bierzemy dodatnie wagi w_i=50+i: indywidualne maksima z zaokrąglaniem w górę są <.250889 i <.257577; oba <13/50, więc ważona osłona <39/40. Dla macierzy symetrycznej podobieństwo diagonalne i norma wierszowa ograniczają wartości własne, zatem wnioski o ścisłej określoności bloków i dopełnieniu Schura są takie same jak poprzednio. Nie jest to liniowa baza wielomianów Hermite’a z generatorem exp(−zw)B(z+w); nieokreśloność jej bloku w modelu nie jest kontrprzykładem dla tej nieliniowej kongruencji.

**Wynik:** wszystkie rzędy 1–100 mają właściwe ścisłe znaki na [31/16,∞) po połączeniu z §3 i wcześniejszym ogonem. Nadal nie obejmuje to wszystkich niższych t. Odtwarzalny skrypt `certificates/verify_s03_phase_flattening_31_16.py`, commit `87ce4735d47b1ecbdf9d544a8120ef3bbf8a6536`, SHA-256 `9ad306c063be00247702bf3718f915192d01ef0370ad9081c47bff9404c12b54`; komunikat `ALL STRICT TESTS PASSED`. Stan audytu 22/42.

## 5. Przedział [15/8,31/16]: cała norma zamiast ważenia bloków

Zachowujemy nieliniową χ i dokładną kongruencję z §3. Tym razem przesuwamy zmienną całkowania osobno w każdym składniku, co upraszcza ścisłą kontrolę amplitudy na mniejszym t. Dla s w dysku |s−t|≤1/16 wokół t∈[15/8,31/16] niech x_n=n²X(s), λ_n=6√s x_n. W podstawieniu η=X_n(v)−x_n zdefiniujmy z=η/x_n, a_n=Log(1+z)/(4s^(3/2)), W_n=λ_n[(Log((x_n+η)/πn²)/4)^(2/3)−s]. Wówczas na rzeczywistej osi i przez analityczne przedłużenie
```
g(s)=Σ_{n≥1} (f_n(s)/λ_n(s)^120) A_n(s),
A_n=E[(W_n(Y)/Y)^119 C_n(Y)],
C_n=(1+a_n)^(-1/3)(1+z)^(1/4)(1+2η/(2x_n−3)).
```
Reprezentacja jest dokładna. Na dysku |X(s)|>50000, |arg X(s)|<.54, |s^(3/2)|>12/5: dla t=15/8 mamy X(t)>90000, a liniowa droga w dysku daje zmianę 4s^(3/2) najwyżej 17/32, bo |6√s|<8.5. Sektorowy argument z §4 daje Re a_n≥0 na całej półosi η (argument 1/(4s^(3/2)) powiększa kąt o mniej niż .06 radiana). Dlatego |W_n′|≤1 i |W_n/Y|≤1. Ponadto |W_n′−1|≤(1+1/(12|s^(3/2)|))r dla r=η/|x_n| z różnicy dwóch czynników i z |Log(1+z)|≤r. Całkowanie od 0 do η poprawia ten współczynnik o czynnik 2, więc |W_n/η−1|≤.52r. Analogicznie |C_n|≤(1+r)² i |C_n−1|≤1.3r(1+r)²: odjęcie iloczynu trzy razy i pochodne na odcinkach dają kolejno koszty .035r, .25r i 1.0001r, z pozostałymi czynnikami ≤(1+r)². W pierwszej ocenie korzystamy z |1+2η/(2x_n−3)|≤1+1.0001r≤(1+r)^(7/4). Stąd koszt całego integrandu dominującej wagi względem 1 jest ≤64r(1+r)² (119·.52+1.3<64). Dominacja wielomianowa daje holomorficzność wszystkich całek A_n, a integracja dokładnych momentów Gamma daje |A₁−1|<31/200. Z kolei |A_n|≤E(1+Y/50000)²<1.01, iloraz prefaktorów dla n≥2 zawiera n^(−240) oraz wykładnik exp[−(n²−1)X], z Re X>42500. Po bezwzględnym zsumowaniu całego ogona jego koszt jest <1/1000. Wniosek: |A−1|<1/6 dla A=g/(f₁/λ₁^120), na całym dysku.

W L=X+471s^(3/2)+60 log s−log[(1−3/(2X))A]+const. obie składowe ostatniego logarytmu razem mają moduł <1/5, ponieważ |log A|≤1/6+(1/6)²/[2(1−1/6)] i |log(1−3/(2X))|<1/30000. To pozwala użyć Cauchy’ego z promieniem 1/32 na mniejszym dysku |s−t|≤1/32 **łącznie** dla obu składników logarytmicznych. Przy q=6√s, |X|>68000, 8.14<|q|<8.42, |q′|<2.23, |q″|<.61 na tym dysku, skrypt sprawdza granice |L′−X′|<1050, |L″−X″|<700 i |L‴−X‴|<40100. Dla H=log(L″/L′) i B=log L′ otrzymujemy |H′|<2/5, |B″|<4. Jawne przesłanki algebraiczne tych testów to X′=Xq, X″=X(q²+q′), X‴=X(q³+3qq′+q″), |q q′|=18,
`(log (X″/X′))′=(q q′+q″−(q′)²/q)/(q²+q′)`
i `(log X′)″=q′+q″/q−(q′/q)²`. Przejście do L wykorzystuje w mianownikach |X′|−1050 i |X″|−700, nie same |X′| i |X″|.

Na osi rzeczywistej L′>0 i L″>2400² z X(t)>90000, q²=36t i q′>0. Na |h|≤3/200 iloraz |L″(t+h)/L′(t)|<12, używając |X(t+h)/X(t)|<exp(51/400)<57/50, |q|<8.5, |q′|<2.23, przy t rzeczywistym q(t)>8.21. Po podwójnym całkowaniu Taylorowskim i Rouché, 30/[(3/200)2400]+6(3/200)<1 wystarcza, by otrzymać |χ|<3/200 na promieniu 30. Oba przesunięcia pozostają w dysku wewnętrznym, bo 2·3/200<1/32.

Dla u=χ(z), v=χ(w) zastosujmy dokładną tożsamość
```
log(1+U)=H(t+u+v)−H(t)+B(t+u+v)−B(t+u)−B(t+v)+B(t),
∂_z∂_w R=−U,   U(0,0)=0.
```
Na polidysku promienia 30 wychodzi |log(1+U)|≤.0129 oraz |U|<.013. W normie współczynnikowej Σ |R_pq|10^(p+q), podwójne całkowanie Cauchy’ego daje
`||R||_* ≤100·.013 ((3 log(3/2))²−1)<.63`.
Odejmowane 1 odpowiada dokładnie zerowemu U(0,0). Dla pojedynczego monomianu z^p w^q po pomnożeniu przez exp(−zw), macierz współczynników z normalizacją √(i!j!) jest ważonym przesunięciem: ma co najwyżej jedno niezerowe wejście na wiersz i kolumnę, wartości w module √((r+p)!(r+q)!)/r!≤100^((p+q)/2) dla i,j<100. Submultiplikatywność normy współczynnikowej i rozwinięcie wykładnika dają zatem ||K−J||₂≤exp(||R||_*)−1<.9. Cała symetryczna macierz, wraz z blokiem mieszanym, ma właściwą bezwładność przez homotopię J+s(K−J); ta sama osłona działa dla każdego wiodącego prefiksu.

**Wynik:** po połączeniu z §4 wszystkie rzędy 1–100 mają właściwy ścisły znak dla t≥15/8=1,875. Nie oznacza to jeszcze minimum 120 dla całej półosi. Lokalny skrypt `certificates/verify_s03_phase_flattening_15_8.py`, commit `3aebaf508717c54e7495eda34791f1e26dca5d1d`, SHA-256 `f9d3f76ece3cf2b35203021bf693a0a4d2ed15f78be915093893e82c6e7ae890`; dwa oczekiwane komunikaty `ALL_RATIONAL_CONSTANT_CHECKS_PASS` i `UNIFORM_OPERATOR_ERROR_LT_9_OVER_10`.

## 6. Przesunięcie z 15/8 do 7/4: zachowanie parzystych bloków

Dla t∈[7/4,15/8] używamy reprezentacji gamma z §4 z dyskiem zewnętrznym 1/12. Na nim |Im(s^(3/2))|≤7/40, Re(s^(3/2))>107/50, |X|>16000 i |arg X|≤7/10, zatem Re X>12000. To wystarcza dla obu głównych logarytmów i dla całego ogona gamma. Na odcinku 0≤v≤η wielkości 1+v/X i 1+log(1+v/X)/(4s^(3/2)) mają część rzeczywistą ≥1. Całkowanie po v daje |W/η|≤1, |W/η−1|≤.52r przy r=η/|X|. Różniczkowanie trzech czynników C z §4 i teleskopowanie dają |C−1|≤1.3r(1+r)^2, |C|≤(1+r)^2. Stąd błąd pierwszej amplitudy jest <.488 z trzech momentów Gamma(120,1). Dla n≥2 to samo ograniczenie na |C_n| daje |A_n|<2; po podzieleniu przez f₁/λ₁^120 pozostaje n^(4−240) exp(−(n²−1)Re X) razy iloraz (1−3/(2n²X))/(1−3/(2X)) o module <1.01. Suma kosztuje <.001. Tym samym |A−1|<.49 i |log A|<.7 dla pełnej theta.

Na wewnętrznym dysku 11/250 mamy |X|>22500. Cauchy dla log A i bezpośrednie pochodne log(1−3/(2X)) dają błędy L′, L″, L‴ względem X odpowiednio <1040, <1200, <69200. Po pozostawieniu tych błędów również w mianownikach dostajemy |H′|<.45 i |B″|<5 (notacja §5). Na osi L′(t)>7.89X(t) i √L″(t)>1460; na |h|≤11/500 mamy |L″(t+h)|<85X(t). Warunek Rouchégo 28/[(11/500)1460]+85(11/500)/(2·7.89)<1 daje |χ|<11/500 na |z|≤28. Zatem |U|<.023 przez tę samą tożsamość mieszaną co w §5.

Rozbijmy R na części R_e i R_o względem (z,w)↦(−z,−w). Ściśle (exp R)_e=exp(R_e) cosh(R_o). Przy a=10/28, s_k=Σ[m=0..k] 1/((m+1)(k−m+1))≤1, normy współczynnikowe części są ograniczone przez 100·.023 Σ s_k a^k po odpowiednio parzystych k≥2 i nieparzystych k≥1. Test wymierny daje ||R_e||<.300883, ||R_o||<.919256 oraz exp(||R_e||)cosh(||R_o||)−1<.97. W każdym wiodącym prefiksie rozmiaru ≤100, po normalizacji tej co w §5, blok parzysty jest więc >.03 I, a blok nieparzysty <−.03 I. Sprzężenie nie wymaga osłony: dopełnienie Schura względem dodatniego bloku odejmuje dodatnią półokreśloną macierz od ujemnego bloku, zachowując właściwą bezwładność.

**Wynik: wszystkie podpisane wyznaczniki j≤100 są ściśle dodatnie na [7/4,∞) po 120 całkowaniach pełnej theta.** Nadal nie jest to pokrycie całej półosi. Certyfikat: `certificates/verify_s03_phase_flattening_7_4.py`, commit `2f1d17b6c1f67a39280064e5bd31a905986bfffb`, SHA-256 `89c418dea19110f7ce84177a06eda26b0e9f2aefaba17406e66217aa9c3023ee`; wszystkie 30 sprawdzeń wymiernych przeszło, końcowa majoranta ≈.963239.

## 7. Współrzędna L′ i certyfikat od 13/8

Na [13/8,7/4] zastępujemy χ przez ξ określoną równaniem L′(t+ξ(z))=L′(t)+√c z, c=L″(t)>0. Normalizacja nie zmienia znaku żadnego wiodącego minora: podstawienie szeregu o dodatniej pochodnej w zerze i dzielenie przez niezerowy czynnik jednowymiarowy to trójkątna kongruencja. Dla tego samego ilorazu K z §5, z ξ zamiast χ,
`1+U=c L″(t+ξ(z)+ξ(w))/(L″(t+ξ(z)) L″(t+ξ(w)))`.
Zatem log(1+U) jest podwójną całką z (log L″)″ po tych przesunięciach. W szczególności U(z,0)=U(0,w)=0 dokładnie, a R=log K+zw zaczyna się od z²w². Nie potrzebujemy projekcji parzystości.

Dla s na dysku 3/25 wokół t, u=s^(3/2), X=π exp(4u), mamy |X|>4900, |arg X|<1 i Re u>46/25. W reprezentacji gamma z §4 wydzielamy transformację (1+119κ/X)^(-120), κ=1/2+1/(24u). Dla w=η/X w sektorze i |w|≤1/4 użyjmy F(w)=W(η)/η=[log(1+w)/w] ∫₀¹(1+σ log(1+w)/(4u))^(-1/3)dσ. Moduły członów iloczynu są oddzielone od zera przez odpowiednio 7/8 i 99/100: pierwszy przez ∫₀¹|(1+σw)^(-1)−1|dσ≤|w|/2, drugi przez osłonę |log(1+w)/(4u)|≤(1/4)/(4 Re u). Stąd bezpośrednie dwie pochodne dają |(log F)″|<6/5, a |C′|<21/10. Ponieważ (log F)′(0)=−κ i Re(κw)> .26|w|, oba wykładniki 119 log F i −119κw mają część rzeczywistą ≤−119·.11|w|. Z całkowej formuły różnicy wykładników błąd integrandu ma moduł najwyżej (2.1|w|+71.4|w|²) exp(−119·.11|w|). Całkując względem Gamma(120,1) i dzieląc przez wydzieloną transformację dostajemy <.319; odpowiednie funkcje 1/|X| są rosnące w tej skali. Od η>1225 obie funkcje ogranicza jednostajnie gamma z tempem 1/2; osobno cały ogon n≥2 ogranicza Re X>2646 i czynnik n^(−236). Każdy surowy ogon jest <10^(-200). Stąd B=A·(1+119κ/X)^120 spełnia |B−1|<8/25, |log B|<2/5; gałęzie i przedłużenie jak w §6.

Na wewnętrznym dysku 2/25, |X|>6200, a dla L−X pochodne rzędów 2,3,4 mają osłony 1100,42000,3800000. Wydzieloną transformację różniczkujemy jawnie, log B ograniczamy przez Cauchy. Podstawienie L″=X″(1+e) z |X″|>320000 daje |(log L″)″|<19. Na mniejszym dysku 1/25 mamy |(L−X)‴|<6000 i na osi √L″>850. Użycie |X(t+h)/X(t)|<7/5, |X‴/X|<600 daje w teście Rouchégo współczynnik <.993664 dla promienia z=24 i |ξ|<1/25. Stąd |U|<31/1000. Z dwoma dodatnimi indeksami w szeregu U, norma współczynnikowa R ma osłonę (100·.031 [Σ_{k≥1}(10/24)^k/(k+1)]²<.27), a norma perturbacji K−J jest <.31 we wszystkich prefiksach 1–100.

**Wynik:** wszystkie 100 wyznaczników mają właściwy ścisły znak na [13/8,∞), po złączeniu z §6. Pozostają luki poniżej 13/8, więc nie wnioskujemy minimum 120. Skrypt `certificates/verify_s03_derivative_flattening_13_8.py`, commit `37f1b9cad56f12f4cc1249c74fea874d90ddc87a`, SHA-256 `2136898e86c2ccef85899cc900fd087af65c89c551d463b26d0ee55cbe5fbfca`; odtworzono osłony bez próbkowania t. Najciaśniejsza jest odwrotność fazy, nie norma macierzy.

## 8. Zresumowana całka Gamma domyka przedział [3/2,13/8]

Używamy tej samej współrzędnej ξ co w §7. Potrzebny był budżet dla (log L″)″, nie wyższa dokładność punktowa wyznaczników. Niech θ=1/(4s^(3/2)), κ=1/2+θ/6 i Q(w)=C(w)F(w)^119 exp(119κw), gdzie F=W/η jest funkcją z §7. Na dysku |s−t|<1/10 znormalizowany wkład pierwszego składnika jest dokładnie
`B₁(s)=E[Q(Y/(X+119κ))]`, Y∼Gamma(120,1).
Tożsamość otrzymujemy najpierw dla rzeczywistego s przez dodatnie rzeczywiste podstawienie Y=(1+119κ/X)η. **Nie potrzeba obracać żadnego konturu dla zespolonego s:** obie strony są holomorficzne na tym samym dysku i zgadzają się na rzeczywistym odcinku, więc działa twierdzenie o identyczności. Istotnie |arg X|<.79, |119κ/X|<.03, |arg θ|<.11, więc argument w=Y/(X+119κ) pozostaje w prawej półpłaszczyźnie i Re(θ log(1+w))≥0. Dwie reprezentacje całkowe czynników F dają |F|≤1; |Q|≤exp(.03Y)(1+Y/1000)^2 jest całkowalną majorantą Gamma i uzasadnia holomorficzność pod całką. Dla pierwotnej reprezentacji używamy analogicznego argumentu w η z §7. Pełny ogon n≥2 ograniczony jest osobno przez n^(−236) exp(−(n²−1)Re X), z Re X>1587.

Współczynnik liniowy w log F+κw znika. W rekurencji log Q na |w|≤1/2 mamy |log(1+w)|<.7, |log(log(1+w)/w)|<.52 (bo moduł odchyłki od 1 jest <.4), |θ log(1+w)|<.112, |log J|<.04 dla J=∫₀¹(1+σθ log(1+w))^(−1/3)dσ, i |log(1+Hw)|<.70 dla |H|≤1.001. Stąd |log Q|<120, wystarcza do ogona współczynników po 16. Ścisłe zsumowanie niskich współczynników daje sup|Q|<5 na |w|=1/5. Odejmuje się wielomian stopnia 8 i całkuje skończoną resztę, bez zamiany sumy nieskończonej z całką Gamma. Rachunek daje |B−B₈|<1/9000 na dysku 1/10, z łącznym ogonem gamma <2·10^(-15) i theta <10^(-1000). Sam wielomian ma |B₈−1|<.75 na większym dysku 41/200 i <.125 na dysku 2/25. Przy Cauchym na dysku 2/25 płacimy więc koszt wysokiej pochodnej na małym promieniu **tylko** od reszty 1/9000. Jawne formuły dają |(log B)⁽⁴⁾|<400000 i |(log L″)″|<10. Odtworzenie Rouchégo dla |z|≤16 i |ξ|<1/25 używa pełnego wykładnika X′: przemieszczanie znormalizowane na brzegu >.24636, koszt celu i poprawki <.23968. W polidysku |U|<.017; dokładne zera U na obu osiach dają ||R||_*<.6 i końcowy błąd macierzowy <.9 dla wszystkich prefiksów j≤100.

**Wynik: wszystkie 100 podpisów są właściwe dla t≥3/2**, po połączeniu z §7. Niższe luki pozostają, nie orzekamy minimum 120. Odtwarzalny skrypt `certificates/verify_s03_gamma_resummed_3_2.py`, commit `598b3bc503f53e84149f4a48bc93a40e41eff7ba`, SHA-256 `b1fe12772880c114c5a034f4a51194921d72e4c32afda51418c4a08972a2eece`, komunikat `ALL_RATIONAL_TESTS_PASS` i uzupełniające kontrole sektorowe.

## 9. Rozszerzenie w lewo: brakuje osłony mieszanej

Próba na [23/16, 3/2] z tą samą normalizacją Gamma i promieniem z=16. Niezależnie odtworzono rachunek wymierny dla osłony 25 współczynników oraz budżet reszt: łączny koszt modelu B < 3/5 na dysku 1/8. Przy osłonach analitycznych modelu próg Rouchégo dla |ξ|<1/20 schodzi poniżej 0.300, a dolna granica na brzegu przekracza 0.303. To kontrola pomocnicza, **nie** certyfikat znaków na nowym przedziale. Pozostaje uzasadnić odpowiednio silny szacunek dla (log L″)″ na tubie sum przesunięć |T−t|≤1/10; przy tych promieniach wystarcza G<8. Sama nierówność |log B|<1 daje przez Cauchy’ego 61 440 000 dla czwartej pochodnej log B, więc nie kończy dowodu: potrzebna jest osłona po rozliczeniu znaków jawnego wielomianu Gamma. Dla próby od 11/8 już dodatnia majoranta 25 wyrazów przekracza 1 przy mianowniku 912; to ograniczenie oszacowania, nie wykryte zero B ani ujemny minor. Pokrycie wszystkich 100 znaków się nie zmieniło.

### Domknięcie zakresu [23/16, 3/2]

W modelu B₂₅ zachowujemy podpisane współczynniki Q do stopnia 25, całkując je przez momenty (120)ₙ/(X+119κ)ⁿ. Dla L₂₅ z dokładnym członem odniesienia tworzymy cały iloraz G₂₅=(L₂₅⁽⁴⁾L₂₅″−(L₂₅‴)²)/(L₂₅″)² przed zastąpieniem współczynników modułami. Dyski r=1/10 wokół t∈[23/16,3/2] mieszczą się w dysku 21/160 wokół 47/32. Na dysku zewnętrznym 17/100, dodatnie jetowe majoranty dają |G₂₅|<2000 i niezerowość L₂₅″. Dla stopni 0–40 rachunek przedziałowy daje normę ważoną <2.690013, zaś pozostałe stopnie kosztują <.217207 przez Cauchy’ego.

Na dyskach 1/8 reszta B−B₂₅ ma moduł <10⁻⁸. Dla sektorów wystarczą |arg X|<.96, |arg θ|<.15 i |119κ/X|<.052. Wtedy w=Y/(X+119κ) ma dodatnią część rzeczywistą, a θ log(1+w) ma nieujemną część rzeczywistą, bo |arg log(1+w)|≤|arg w|. Z dwóch reprezentacji całkowych wynika |F|≤1. Użyto osłony |Q(qY)|≤e^(.055Y)(1+HₘₐₓY/1185)² z Hₘₐₓ=501/500. Pełny ogon theta stosuje osłonę z §9, Re X>625. Skrypt dodatkowo przelicza wewnętrzne majoranty: |L₂₅″|>60000 i |L₂₅‴/L₂₅″|<10, bez przyjmowania ich jako danych. Z |log(B/B₂₅)|<3·10⁻⁸ i dysków Cauchy’ego 1/50 wynikają błędy rzędów 2,3,4 najwyżej .00015, .0225, 4.5. Podstawienie do różnicy pełnych ilorazów daje |G−G₂₅|<.000084. Zatem G<3.

Z tą samą odwrotnością |ξ|<1/20 dla |z|≤16 norma reszty macierzowej jest <.277. Kongruencja z J działa dla każdego wiodącego bloku. Razem z §8 daje to **właściwe znaki wszystkich 100 wyznaczników na [23/16, ∞)**. Na niższych odcinkach nadal są luki; nie wynika z tego jeszcze, że 120 jest minimum na całej półosi.

Odtworzenie: `python3 certificates/verify_s03_signed_gamma_23_16.py`, commit `6ce217fe956830a5060d76aab7a5fe4396cb698d`, SHA-256 `40a6e5ac9c39795c75465e7cdef9dd66d9624a9192ae7c1b83ea2a90903ed8a2`.

### Próba przedłużenia od 11/8: geometria zamknięta, norma otwarta

Dla t∈[11/8,23/16] osłona podpisanego B na dysku o środku 45/32 i promieniu .16 pozwala użyć promienia Cauchy’ego 14 w zmiennej z. Rouché z e^{(log X′)′(t)h}−1, przy |h|=.057, daje zweryfikowany zapas >.00316 i dokładną odwrotność |ξ|<.057. Suma przesunięć mieści się w |T−45/32|≤.14525. Na tej tubie |X″|>36313, a |L″−X″|<19364, więc L″ nie ma zer. Bezpośrednio odtworzono wymierne porównania: G<3.7 dałoby ||R||_*<.688<log 2; dotychczas nie ma pełnej osłony G. Sam podpisany model do stopnia 40 daje kandydacki koszt 3.23721, nie obejmuje ogona oraz błędu pełnej theta. Znaków poniżej 23/16 nie zaliczono na podstawie tej próby.

### Domknięcie od 11/8 przy modelu Gamma stopnia 50

Na poprzedniej tubie (środek 45/32, promień 581/4000) podpisany rozwój G₅₀ do stopnia 160 daje <3.237210, a osłona zewnętrzna |G₅₀|<32000 na promieniu 4/25 daje ogon <.059960. Na tym zewnętrznym dysku |B−B₅₀|<10⁻¹¹: lokalny ogon Q po stopniu 50 liczymy do Y=275 przy |Q|<700 na |w|=.4; dla dalszej części użyto osłony (1+1.003Y/725)² exp(.09Y). Cauchy na różnicy log(B/B₅₀) z marginesem 59/4000 daje poprawkę pełnego G <.000006. Wraz z poprzednią geometrią z promieniem 14 otrzymujemy |G|<3.3 i błąd macierzowy <.85. Wszystkie 100 podpisanych wyznaczników pełnej theta po 120 całkowaniach jest więc ściśle dodatnich już na **[11/8,∞)**. Niższe luki pozostają.

Odtworzony skrypt `certificates/verify_s03_gamma50_11_8.py`, commit `220f595a1df8a9d9e40607f99fde03fa9b57ddcb`, SHA-256 `a1c5b0ef49cac416fdfce222345f4eda642d946f75b58f50e1091d822f8a0a40`. Korzysta z jawnych wcześniejszych lematów reprezentacji Gamma i odwrotności, nie jest samodzielnym dowodem analitycznym.


## 20 XII — podpisana norma mieszanego jądra od 43/32

Dla pełnej theta, α=3/2, m=120, cały odcinek [43/32,11/8] przechodzi wspólny certyfikat wszystkich j≤100. Odtworzenie: `python3 -I -B audit/certificates/verify_s03_mixed_43_32_inputs.py` i `python3 -I -B audit/certificates/verify_s03_mixed_43_32.py` z katalogu planu. SHA256 odpowiednio a4a5f106b13856773fe78cfc0472c99481ef137dd5331892a61b9a0b02300fe9 i 3991ed62fd93f1b87f3594e0d93cf3d1679d89840bffeb303fcb93ab5307712a.

Dokładna reprezentacja Beta/Gamma pozostaje tą samą, co w poprzednich kartach. Na dysku |T−87/64|≤3/20: |x|>620, |arg x|<6/5 i |x+119κ|≥|x| (dodatnie Re(x·conj κ)); z tych samych sektorów wynika Re(w)≥0 i Re(θ log(1+w))≥0 dla w=Y/(x+119κ). Zatem |F(w)|≤1 i do globalnej osłony czynnika C bezpiecznie użyć (1+(201/200)Y/600)². Po odcięciu Y=230, na |w|=2/5 mamy |Q|<700 (60 współczynników log Q i geometryczny ogon z promienia 1/2); osłona wymierna exp(−161/2)<(1000/2718)^80·48/79 daje koszty <8.895e−8, <0.004726 i <1.703e−11 dla reszty lokalnej, dokładnego ogona Gamma i ogona wielomianu. Pełny szereg n≥2 ma koszt <6 exp(14−600), przez poprzednią sektorową osłonę i sumowanie składników. Zatem |B−B50|<1/200. Osłony modelu 1200, 10000, 100000 dotyczą odpowiednio L50−x na 3/20, D_ref na 6/25 i L50 na 3/20. Zapis ich wymiernych kosztów znajduje się w skrypcie wejściowym, przy oszacowaniach logarytmów przez u/(1−u). Na większych dyskach 1/5 i 6/25 granice mianownika 370 i 300 wynikają z podziału według Re T: po lewej wąski kąt daje brak straty modułu, po prawej wystarcza nierówność trójkąta.

Przy A=1/64 i H=1/20, kontrakcja w normie współczynników z wagą 10 daje ||ξ||<H. W D=ξ(z)ξ(w)∫∫G(t+aξ(z)+bξ(w)) da db zachowujemy dokładną wagę dwukrotnej średniej: dla stopnia n przesunięcia jest to (2^(n+2)−2)/((n+1)(n+2)). Podpisany model plus poprawka (log(1+E))″, E=−(log(B/B50))″/L50″, dają ||D||<11/1000. Ogon poprawki po n=79 sumuje się do nieskończoności, nie do arbitralnego stopnia; ścisły koszt <72/10^6. Podwójne całkowanie daje ||R||≤25(exp(||D||)−1), bo oba wykładniki R są ≥2. Norma macierzowa zaburzenia względem diag((-1)^j) jest <8/25, więc bez przejścia przez zero zachowuje bezwładność wszystkich wiodących bloków. Trójkątna kongruencja wraca do wyznaczników fizycznych. Łącznie z wcześniejszymi kartami [43/32,∞); poniżej 43/32 nadal luki, więc 120 nie jest jeszcze ustalonym minimum.


## 20 XII — wykładnicze odwrócenie fazy na [21/16,43/32]

Odtworzony [skrypt](certificates/verify_s03_mixed_21_16.py), uruchomienie `python3 -I -B audit/certificates/verify_s03_mixed_21_16.py`, SHA256 ce9a554bcae000204ed0b562d1f0fe26fccf874b8b92369cef29535aae978237. Środek 85/64, A=1/64, promień Gamma 3/20. Na dyskach minimum |X| jest na lewym końcu: dla a≥a₀=c₀−R mamy b²≤2R(a−a₀), a osłona Re T^(3/2)≥a^(3/2)−3b²/(8√a) daje przyrost ≥(3√a₀/2−3R/(4√a₀))(a−a₀)≥0. Reszta Gamma wykorzystuje mianownik >550 i r_w=11/25, Y*=240, γ=3/8; po zachowaniu pełnego czynnika (1+(101/100)Y/550)², budżet <0.000692<1/1400. Kąt X i |X|≥520 dają Re X>200, osłona zsumowanego ogona theta nadal <10⁻²⁰⁰ (z normalizacją ≤exp(16)). Re B50>4/5 daje |log(B/B50)|<1/1000.

Dla c=L″(t)>63500, a=L‴(t)/c∈(37/5,39/5), używamy L″(t+v)/c=exp(av+∫₀ᵛ(v−s)G(t+s)ds). Odejmuje się od (L′(t+v)−L′(t))/c dokładny model (exp(av)−1)/a, pozostawiając funkcję ω rzędu 3. Mapę ξ↦a⁻¹log(1+az/√c−aω(ξ)) stosujemy w algebrze szeregów o wadze 10, na kuli H=11/200. Normę ω i pochodnej ogranicza odpowiednio 4H³ exp(39H/5+2H²)/6 i 4H² exp(39H/5+2H²)/2; weryfikacja daje promień obrazu <0.051 i współczynnik <0.014. Bez dużego bidysku. Waga mieszana W_j=[(A+2H)^(j+2)−2(A+H)^(j+2)+A^(j+2)]/((j+1)(j+2)); oba całkowania zachowane w nieskończonej sumie ogona. ||D||<0.011 i norma operatorowa <8/25. Znaki wszystkich 100 wyznaczników po 120 całkowaniach dla pełnej theta i α=3/2 są więc potwierdzone od 21/16 wzwyż. Nie dowodzi to minimalności 120, ponieważ niżej nadal brakuje pokrycia całej półosi.

### Domknięcie [41/32,21/16] (20 XII)

Niezależnie odtworzono [weryfikator](certificates/verify_s03_mixed_41_32.py), commit `c5cadec94d033a880c9ceffb5ac5bfb5b0d0768a`, SHA-256 `360baa504840235a57316642ea01c9356231f6d1c962cb66837a4b8fd3b869f9`. Uruchomienie z katalogu repozytorium: `python3 -I -B papers/alpha-publication-plan/audit/certificates/verify_s03_mixed_41_32.py`. Zastąpiono potęgę wymierną całkowitą (γY*=108) i uzupełniono końcówki sum Taylora: (1/L₅₀″)^(j) znane przez stopień K−2−j, ogon Cauchy’ego zaczyna się od bazowego indeksu K−1; analogicznie pełne przedziały współczynników dla G₅₀, a oraz L₅₀−X. Wszystkie porównania po poprawce przeszły.

Środek 83/64, R₀=3/20, R_G=29/200 i zewnętrzny promień 17/100 dla log B₅₀. W dwóch częściach dysku R₀ osłony geometryczne dają |X+119κ|>460 i Re X>250. Argumenty X i κ kontrolują argument ich sumy, a θ dodaje najwyżej (3/2)R₀/(83/64−R₀); łączna granica <3/2 zapewnia Re(θ log(1+w))≥0 dla w=Y/(X+119κ), gdyż log(1+w)=w∫₀¹(1+sw)⁻¹ds pozostaje między argumentem w i 0. Z tym samym argumentem działa pierwotna całka po η i suma n≥2; jej koszt po normalizacji dominuje stała razy exp(20−750) z n^(−236), więc <10⁻²⁰⁰. Używamy tożsamości Gamma ustalonej na rzeczywistym odcinku i twierdzenia o identyczności, nie obrotu konturu. Parametry r_w=31/50, Y*=270, γ=2/5 i H_amp=51/50 dają |B−B₅₀|<10⁻⁵, po zachowaniu (1+H_ampY/460)² do nieskończoności. Dla |w|≤3/4, Re(log(1+w)/w)≥4/7 i |log(1+w)/w|≤(4/3)log4<2; główny log tej funkcji ma moduł <21/10. Inne czynniki są oddzielone od zera przez osłony z kodu, więc osłony Cauchy’ego dotyczą analitycznego log Q.

Dla a=L‴/L″ mamy 37/5<a<151/20 i L″>50000. W normie współczynnikowej z wagą 10 operator odwrotny ma obraz <0.055896 i współczynnik Lipschitza <0.018239; kula H=7/125 jest niezmiennicza. Podpisana całka G₅₀, nieskończony ogon Cauchy’ego i pełna poprawka (log(1+E))″ mają łączny koszt <0.014012<1/60. Otrzymujemy ||K−J||<25/34 i ścisły znak wszystkich podpisanych minorów j≤100 na [41/32,21/16]. Razem z wcześniejszymi kartami daje to [41/32,∞). Poniżej nadal są luki, więc nie stwierdzamy dokładnego minimum 120.

### Domknięcie [5/4,41/32] przez bezpośrednią różnicę mieszaną (20 XII)

[Skrypt kontroli](certificates/verify_s03_direct_mixed_5_4.py), commit `a263b0cd08534f4a5eec48a91508930f9eaf0d0f`, SHA-256 `aa2d96df5fdd2987e26241e68f02a7f7a390f928a763207454a965da4ed9c84f`, uruchomienie `python3 -I -B papers/alpha-publication-plan/audit/certificates/verify_s03_direct_mixed_5_4.py` odtworzone z kodem wyjścia 0. Wejście Gamma z poprzedniej kontroli tego odcinka: mianownik >400 na R=3/20, Re X>167, |θ|<11/50 i sektor z sumy argumentów <π/2. Odcięcie Y*=285, γ=2/5, promień w=3/4, H_amp=51/50; suma stopni 51–100, ogon lokalny, pełny ogon Gamma i wszystkie n≥2 dają |B−B₅₀|<194/10⁷. Niezależny przebieg wejścia odtworzył także Re B₅₀>8/25. Stąd |δ|<61/10⁶ dla δ=log(B/B₅₀).

Klucz: zamiast szacować czwartą pochodną δ przy małym odstępie od brzegu dysku, używamy D−D₅₀=F(t+ξ+ζ)−F(t+ξ)−F(t+ζ)+F(t), F=log(1−δ″/L₅₀″). Koeficjentowa majoranta jednej funkcji −log(1−E₊) jest dodatnia i liczona na A=1/64, A+H=5/64 i A+2H=9/64; w różnicy od górnych osłon odejmujemy dolną osłonę wartości **tej samej majoranty** w A+H. Koszt <0.001439. Dla odwrotności krzywizny modelu zapisujemy L₅₀″=X″(1+e); na promieniu 4/25 ścisłe |e|<1/4 (nie wystarcza test <1/2). Normy e i 1/X″ obejmują pełny ogon od indeksu K−1. W modelu log B₅₀ wydzielamy dokładny kubiczny wielomian Taylora, zachowując podpisane współczynniki. Osłonę części analitycznej Lref−X można brać 2000 na R=1/5 również po wycentrowaniu logarytmów: dla ostatniego terminu podwojenie osłony log nadal zostawia ponad 800 zapasu.

Na rzeczywistym odcinku c=L″>40000, a=L‴/L″ w (7,8), |a′|<5. Zatem c rośnie, a a/√c maleje (a′<a²/2); dodatni szereg dla −log(1−10a/√c)/a również maleje. W lewym końcu √c>201.6 oraz 7.30<a<7.32. Daje to kontrakcję z H=1/16: obraz <0.062364, współczynnik Lipschitza <0.027078. Podpisany model mieszany wraz z nieskończonym ogonem kosztuje <0.016539, a łącznie ||D||<9/500. Wobec ||R||<225/491 oraz exp(225/491)<8/5 końcowa norma zaburzenia jest <3/5. Znak wszystkich minorów j≤100 jest ścisły na [5/4,41/32], więc ciągłe pokrycie zaczyna się teraz w 5/4. Niżej pozostają luki, a 120 nadal nie jest ustalonym minimum.

## 20 XII, 13:10 UTC — próg BRAK-1 jest fałszywy na karcie [79/64,5/4]

W punkcie T₀=699/640 na brzegu dysku |T−159/128|≤3/20 niezależne uruchomienie [weryfikatora](certificates/verify_s03_brak1_79_64.py) potwierdziło −0.00003166825 < B(T₀)−B₅₀(T₀) < −0.00003149757; w szczególności jednostajna osłona <10⁻⁵ dla B₅₀ jest niemożliwa. To kontrprzykład do pomocniczego progu błędu, nie do dodatniości minorów. Rachunek używa arytmetyki skierowanej (mpmath.iv, 55 cyfr), osłony Cauchy’ego M=2000 na dyskach promienia 10 w zmiennej Gamma i złożonego Simpsona o błędzie ≤1/11718750. Oparty jest na reprodukowanym oszacowaniu pozostałych składników theta <10⁻²⁰⁰, a ogon Gamma <10⁻¹⁵ rozlicza osobno. Komenda: `python3 -I -B verify_s03_brak1_79_64.py`. SHA-256: `2e562326d774c8884ffced5a159ef9e6cd1fca70da97dce97835b2732228888c`.

Po zachowaniu podpisanych wyrazów 51–60, w tym samym punkcie |B−B₆₀|<1.6·10⁻⁶. Potrzebna jest jednostajna osłona B₆₀ i jej poprawki na dysku oraz sprawdzenie rzeczywistego zapasu normy mieszanej. Nie certyfikuje to nowego przedziału t. Ciągłe pokrycie od 5/4 i status nieustalonego minimum pozostają bez zmiany.

## 20 XII, 14:10 UTC — odtworzona jednostajna osłona modelu B₆₀

[Weryfikator](certificates/verify_s03_b60_gamma_disk.py) dla karty [79/64,5/4] odtworzył na całym dysku |T−159/128|≤3/20 zerową liczbę nawinięć B₆₀, |B₆₀|>23/25 i |B−B₆₀|<1/500000. Rachunek korzysta z wcześniejszej reprezentacji Gamma i osłony analitycznej pełnego szeregu theta. Odtworzony budżet wynosi <1.845·10⁻⁶, w tym DFT z 256 punktów <1.448·10⁻⁶, błąd wartości <2.561·10⁻⁷, aliasing <8.30·10⁻¹⁰ oraz ogon modelu <1.404·10⁻⁷. Skierowana kwadratura Gaussa obejmuje 16 odcinków zmiennej Y. Osobny test sprawdził rozłączność wszystkich 60 ścisłych przedziałów izolujących węzły. Polecenie: `python3 -I -B verify_s03_b60_gamma_disk.py` (mpmath, scipy). SHA-256: `d73ade3702dc7618d403b0addd19e9d038720e78dca637afa64ab339127801ec`.

Osłona pochodnej użyta w kwadraturze: na odległości najwyżej 30 od [0,320] moduł Y^119 exp(−Y)/119! jest <exp(18). Dla Re Y w przedziałach [−30,0], [0,30], [30,45], [45,60] wystarczają odpowiednio osłony |Y|≤30,43,55,68 i exp(−Re Y)≤exp(30),1,exp(−30),exp(−45). Dla s=Re Y≥60: s^119/119!≤exp(s) oraz |Y/s|^119≤exp(119·900/(2s²))<exp(18). Dyski z poprzedniej osłony Q o promieniu 100 i środkach 10,30,…,310 pokrywają całą tę rurę, więc |Q|<exp(150) i |integrand|<exp(168). Aliasing dla funkcji analitycznej B−P₁₂₀ na dysku zewnętrznym promienia 1/5 jest ograniczony przez dwie sumy Cauchy’ego od indeksu 256.

Wynik zamyka pomocniczą osłonę błędu na tej karcie, nie jej znak. Pozostają osłony modelowej krzywizny L₆₀″, jej logarytmicznej pochodnej, pełna korekta mieszana i jednostajna odwracalność mapy L′. Bez rozszerzenia przedziału dodatniości od 5/4 i bez zmiany liczby zweryfikowanych zadań.

## 20 XII, 16:50 CET — domknięcie karty [19/16,83/64] bez dalszej kwadratury Gamma

Użyto tej samej zweryfikowanej osłony Gamma na dysku o środku 159/128 i promieniu 3/20. [Nowy weryfikator](certificates/verify_s03_b60_mixed_19_16.py), commit `5809634de082164ad754b42325e64c0754aec717`, SHA-256 `3abd0b4b7d1b502831a965c7b6ea5bb5960195d90c004bf74027ba284a103a6a`. Wersję dwustopniową uruchomiono na odtworzonych podpisanych jetach stopnia 210: najpierw osłony modelowe, potem odrębnie mieszana norma i kontrakcja z jeszcze słabszymi stałymi. Komenda samodzielna: `python3 -I -B papers/alpha-publication-plan/audit/certificates/verify_s03_b60_mixed_19_16.py`.

Na dysku modelowym R=33/200 weryfikujemy B₆₀ oraz N=Y″ B₆₀²−B₆₀″ B₆₀+(B₆₀′)², gdzie L₆₀=Y−log B₆₀ z dokładną częścią Gamma Y. Przedziały na racjonalnych łukach kontrolują wartości, nie tylko węzły: krok ograniczamy osłoną lokalnej pochodnej w środku plus kwadratową resztą lub ostrzejszą globalną osłoną pierwszej pochodnej. Sąsiednie otoczki i odcinki wielokąta nie zawierają zera. Ścisła liczba nawinięć obu krzywych wynosi 0. Stąd na całym dysku L₆₀″=N/B₆₀² nie znika, |L₆₀″|>10000 oraz |G₆₀|<10⁶ przez wzór G₆₀=N″/N−(N′/N)²−2(B₆₀″/B₆₀−(B₆₀′/B₆₀)²) i zasadę maksimum. Te osłony nie korzystają z wartości rzeczywistego B poza uprzednio ustalonym dyskiem Gamma.

Klucz do szerszej karty: wystarczy waga z=25/4 zamiast 10, bo dokładnie j!≤(25/4)^(2j) dla 0≤j≤99. Ważona norma współczynników nadal dominuje normę wszystkich macierzy po przeskalowaniu przez √(j!) i nie wymaga sprawdzania dodatkowych komórek w t. Promień odwrotności H=47/1000, A=7/128 i A+2H<3/20. Monotoniczność c=L″ i a/√c dla a=L‴/c wynika z a>7, a′=G oraz osłony |G|<4.585 na potrzebnym mniejszym dysku. Odwrotny operator ma normę obrazu <0.045553 i współczynnik Lipschitza <0.01. Podpisany koszt modelu, cały ogon i rzeczywista mieszana poprawka Gamma dają ||D||<1/25. Podwójne całkowanie startuje w stopniu 2 w obu zmiennych, więc ||R||≤(25/4)²(exp(||D||)−1)/4; stąd ||K−J||<3/5. Zachowane są wszystkie ścisłe znaki po kongruencji.

Wniosek: dla pełnej theta z α=3/2 po 120 całkowaniach znaki wszystkich wiodących wyznaczników j≤100 są potwierdzone od **19/16** aż do nieskończoności, po połączeniu z wcześniejszą kartą od 5/4. Nie mówi to jeszcze, czy 120 wystarcza na całej półosi lub jest minimum: niżej pozostają luki, a 119 jest odrzucone osobnym świadkiem.

**Odtworzenie bez pamięci podręcznej:** powyższy samodzielny skrypt dla [19/16,83/64] uruchomiono od zera z kodem wyjścia 0. W przebiegu łącznym uzyskano osłonę mieszanej normy <0.032135, promień obrazu <0.045553 i stałą kontrakcji <0.01. Nie zmienia to zakresu ani warunków certyfikatu.

## 20 XII, 17:50 CET — bezpośrednia karta pełnej theta [9/8,19/16]

[Skrypt odtwarzający](certificates/s03_direct_9_8/replay.py) (Python, mpmath i SciPy; tworzy i sprząta katalog tymczasowy), commit `07b6f579d0e378785a4b787276168fde5f2eb1bd`. Komenda z katalogu repo: `python3 -I -B papers/alpha-publication-plan/audit/certificates/s03_direct_9_8/replay.py`. Zaliczone niezależnie wszystkie etapy: osłony, 513 kierowanych próbek, 1024 współczynniki, brzegi dysku oraz skończona norma mieszana i kontrakcja. Nie używamy wysokości asymptotycznego modelu B₆₀ jako przybliżenia na nowej karcie.

Środek 37/32, promień zewnętrzny 9/50, promienie próbkowania 4/25 i 77/500, zewnętrzny dysk krzywizny 157/1000. Funkcja B pochodzi z dokładnej reprezentacji Gamma przez podstawienie na osi i tożsamość analityczną. Ścisłe osłony: |X+119κ|>180, |θ|<27/100 i łączny kąt <157/100. Dla rzeczywistego Y używamy osłony |Q|≤(1+2Y/180)² exp(37Y/100), dającej normę zewnętrzną <10²⁷. Pozostałe składniki theta po normalizacji są <10⁻⁷⁵: D_n=n²X+119κ, |D_n|≥n²|X|; czynnik normalizacji jest ograniczony przez 2(1+119|κ|/|X|)^120 n^(−236) exp(−(n²−1)Re X). Na rurze Y o promieniu 35 przenosimy log z punktu rzeczywistego odcinkiem; Re(1+w)>1−35/180, Re(1+θ log(1+w))>0,93. Pochodna w kwadraturze używa zapasu promienia 25 na całym dwudziestojednostkowym odcinku. Gauss–Legendre z 80 rozłącznymi izolacjami węzłów na każdym z 32 odcinków daje błąd <2,59·10⁻³⁵, a pełny ogon Y≥640 ma koszt <1,80·10⁻³⁶.

Z symetrii sprzężenia odtwarzamy wszystkie 1024 próbki i przeliczamy przedziałową FFT. Alias współczynnika k jest osłonięty przez M (R_próbki/R_zewn)^(1024+k)/(1−(R_próbki/R_zewn)^1024); dodajemy także oba ogony i błąd węzła. SHA-256 plików pośrednich z odtworzenia: próbki `2127281cb4fbd98612c029465d3e4776eb5485f3f7e0c963ef36a054760f2146`, jety B `33e071f56980f72d9839d0a59a3950c3e0c8a437f80e2b07a42071fbd5ffa6a0`. Pierwsza próba przedziałowego Hornera traciła znaczną dokładność na zespolonych argumentach; grupowanie Estrina daje logarytmiczną głębokość i zamyka problem bez nadawania znaczenia liczbowemu brakowi w pierwszej próbie.

Na brzegu dysku 157/1000 obie krzywe B i N=Y″B²−B″B+B′² mają indeks 0 i nie znikają na osłonach całych łuków. Poprawkę łuku dla N wyznaczamy z N′ obliczonej w węźle i z pełnej osłony N″; same punkty nie wystarczają. Zatem |B|>0,89, |L″|>7000 i |G|<5300 na całym dysku. Druga przedziałowa FFT wyznacza podpisane współczynniki dokładnego G=(log L″)″ oraz L″ i a=L‴/L″ bez niestabilnego odejmowania otoczek w rekurencji dzielenia szeregu. Na mniejszym dysku użytym przez odwrotność |G|<5,514. Z a′=G i sprawdzenia |a(37/32)|<8 wynika analityczna osłona a na większym dysku; nie trzeba szacować oddzielnie jej dużych składników.

Dla A=1/32, H=61/1000 i wagi 25/4 podpisany koszt mieszany z pełnym ogonem ma normę <0,020616. Obraz kontrakcji ma promień <0,059001<H, a jej stała <0,023897. Ponieważ ||K−J||≤exp[(25/4)²(exp(||D||)−1)/4]−1<1, wszystkie 100 właściwych znaków zachowuje się na jednym przedziale [9/8,19/16]. Wraz z poprzednimi kartami pełne ciągłe pokrycie wynosi **[9/8,∞)**. Nie ustalono dokładnego minimum 120; niżej pozostają luki.


## Karta [35/32, 9/8] — niezależne odtworzenie GL/FFT

Dla pełnej theta, α=3/2, r=100 i m=120 weryfikujemy wszystkie j≤100 na [35/32,9/8], a więc po połączeniu certyfikatów na **[35/32,∞)**. Przedziały po lewej nie zostały domknięte i nie wnioskujemy, że m=120 jest minimum.

Odtworzenie: `python3 certificates/verify_s03_35_32.py` bez `-O`, z mpmath, NumPy i SciPy. [Kod](certificates/verify_s03_35_32.py), commit `1f2271a2350c72836cb9b6e5f60a3c3134d2fa73`, SHA256 `017cd2a12ba9c81985db382c54b7b908593522169e7f064aa429613dd8928e6b`. Wszystkie pięć etapów wykonano niezależnie; dołączony weryfikator pakuje ich dokładną treść i odtwarza dane od zera. SciPy dostarcza tylko punkty startowe; każde zero wielomianu Legendre’a ma ścisły przedział z przeciwnymi znakami i przedziały są rozłączne.

Środek 71/64, półdługość 1/64. Dysk analityczności 9/50; |X+119κ|>157, Re X>34, |B|<10³⁰ na dysku. Kwadratura GL80 w 38 komórkach zmiennej Gamma (nie czasu), do Y=760: błąd GL <9,05·10⁻²⁸, ogon Gamma <2,58·10⁻⁴⁵ i n≥2 <10⁻⁵⁸ po normalizacji. Dla 513 wartości na półokręgu .16 stosujemy symetrię i FFT o długości 1024 z osłoną aliasu. SHA256 próbek: `0d95a99bb9a2cdb6bbce139a6303bd485211fbd51396029fcfd5bbb2c75a6f76`; SHA256 jetów: `c3938570e3d091d0f268f42f4d78f88978f89105fbf227d0997c70cdcf62413a`.

Na |T−71/64|=.157 liczymy przybliżone lokalnie pochodne do rzędu 5 z osłoną rzędu 6, wszystkie przedziałowo, i sprawdzamy pełne łuki. B i N=B²L″ nawijają się 0 razy, |B|>4/5, |L″|>4800 i |G|<12500 na brzegu. Druga FFT na promieniu .154 daje jety G; H=.069 i W_Z=25/4. Osłona mieszana z ogonem <.028521. Kluczowa poprawka to ocena L″(35/32) **bezpośrednio z jetów B i funkcji odniesienia**: 13594<L″<13596; ogólna osłona aliasu po FFT dla samego L″ jest tam za szeroka. Promień obrazu <.067152<.069 i stała Lipschitza <.03605. Przy niezmienionym kryterium kongruencji daje to właściwe znaki wszystkich 100 wyznaczników, bez testowania samej siatki czasu. Nie korzystamy z niezależnej propozycji kwadratury Poissona i jej nierozliczonej zespolonej osłony.

**20 XII, 21:10 CET:** opublikowany samodzielny weryfikator [35/32,9/8] uruchomiono od zera. Zakończył się kodem 0, z obiema liczbami nawinięć równymi zero oraz promieniem obrazu <.067152 i stałą kontrakcji <.03605. Jest to sprawdzenie odtwarzalności, nie nowy zakres znaków.

## Karta [69/64, 35/32] – certyfikat pełnego szeregu

W tej samej próbie (α=3/2, r=100, m=120) osłony na domkniętej karcie o środku 139/128 dają wszystkie właściwe znaki j≤100. Przylega ona do poprzedniego pokrycia, więc potwierdzony przedział ciągły zaczyna się w **69/64 (1,078125)**. Minimum 120 wciąż pozostaje nieudowodnione.

Użyto GL88 na 40 odcinkach długości 20 do Y=800, z błędem <2,43·10⁻³²; ogon Gamma <2,46·10⁻³⁶, wyższe składniki theta <10⁻⁴⁹. Na promieniu .157 oba nawinięcia (B oraz B²L″) są zerowe, |B|>4/5, |L″|>3500 i |G|<10⁶. Ostatnia osłona jest jawnie tą samą, której używa druga FFT (2048 węzłów); nie zakładamy roboczego |G|<35000. Mieszana norma D z ogonem <.033108, dolna krzywizna bezpośrednia >12000, obraz inwersji <.071647<.073 oraz Lipschitz <.043602. Wszystkie bramki opierają się na przedziałach lub liczbach wymiernych, nie na testach siatki w t.

Kod: [verify_s03_69_64.py](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ff5fe79c924a667d5f9205b112698a78b1f4587f/papers/alpha-publication-plan/audit/certificates/verify_s03_69_64.py); SHA256 `a2f8223910cc2c27f14116e24101fb5d822c5497df85d119e7de1e0a072bd645`. Uruchomić `python3 verify_s03_69_64.py` bez `-O` (Python 3, mpmath, NumPy, SciPy). Przeszły wszystkie etapy na wspólnych ścisłych danych. Samodzielny pakiet uruchomiono od zera i zakończył się kodem 0, po ponownym wygenerowaniu węzłów, próbek, jetów i kontroli pełnych łuków.

## Karta [137/128, 69/64] – węższe odtworzenie GL/FFT

Dla pełnej theta, α=3/2, r=100, m=120, potwierdzono wszystkie j≤100 na [137/128,69/64]. Wraz z istniejącymi kartami daje to [137/128,∞). Szerszą kartę [67/64,69/64] rozliczono niżej.

Karta ma środek 275/256 i promień rzeczywisty 1/256. GL92 na 44 odcinkach do Y=880: błąd <6,15·10⁻³⁴, ogon Gamma <8,42·10⁻⁴¹; ogon theta <10⁻⁴³. Oba nawinięcia są zerowe i na brzegu |B|>4/5, |L″|>2700, |G|<10⁶. Przy H=.075 mieszana norma D z ogonem <.035464, dolna krzywizna lewego końca >11000. Promień obrazu <.074001, stała Lipschitza <.047661. [Kod](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/1ce69cd5d0892658861dd694cb7c7372995577d9/papers/alpha-publication-plan/audit/certificates/verify_s03_137_128.py), SHA256 `794fcc845f6c1c10602b1b5cc6a7a32c6132327bd614365adf4f822065e2594b`; wykonano wszystkie etapy na tych samych danych.

## Karta [67/64, 69/64] – potwierdzona niezależnie

Dla pełnej theta przy α=3/2, r=100, m=120 wszystkie właściwe znaki j≤100 są potwierdzone na tej domkniętej karcie. Z kartami sąsiednimi daje to **[67/64,∞)**; nie dowodzi minimum 120.

Środek 17/16, promień rzeczywisty 1/64. GL100 na 50 odcinkach do Y=1000: błąd <4,59·10⁻⁴⁵, ogon Gamma <8,67·10⁻⁵⁵, ogon theta <10⁻⁶⁰. Oba nawinięcia są zerowe; ścisłe bramki na brzegu: |B|>1/3, |L″|>2300, |G|<7·10⁷. Osłonę odniesienia Y_ref przeprowadzono na osobnym dysku o promieniu 3/10. Norma mieszana <.046591, lewa krzywizna >10000, promień obrazu <.081772 przy H=.083, Lipschitz <.068891. Wszystkie etapy na zgodnych danych przeszły; oddzielny czysty replay pakietu trwa.

[Kod](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/d4f4611bcd99af7389a1d65f9b94f0766639dbb2/papers/alpha-publication-plan/audit/certificates/verify_s03_67_64.py), SHA256 `fbdbaa41ef52993d28e165496f43849bde784a791415f9aaf6b8fb2e9769f67b`. Czysty replay poprzedniej karty [137/128,69/64] zakończył się kodem 0.

## Korekta: ostatni krok przejścia do macierzy, waga 25/4

Po pomnożeniu monomianu z^p w^q przez exp(−zw), wpis o indeksach (k+p,k+q) ma moduł √((k+p)!(k+q)!)/k! po normalizacji. Dla p=q=2, k=97 jest to **9702**, większe niż (25/4)^4. Warunek j!≤W^(2j) dla pojedynczych współczynników nie dominuje więc operatora po splocie z exp(−zw). Konkretny kontrprzykład do użytej implikacji: U=−z²w²/2000 ma współczynnikową normę z wagą 25/4 mniejszą niż 1, ale macierz exp(−zw)(1+U) różni się od J w pozycji (99,99) o 9702/2000>1 i odwraca jej znak. To kontrprzykład do osłony, nie do znaku pełnej theta.

Prawidłowa prosta osłona z wagą 10 wynika z ograniczenia każdego czynnika rosnącej silni przez 100 (§5). Obliczone jety, kontrole holomorficzności i osłony mieszane/inwersji w wadze 25/4 pozostają użytecznymi etapami pomocniczymi; nie wystarczają do oznaczenia znaku. Dla następnej karty [65/64,67/64] radialny sup i Rouché nie dają jeszcze wymaganej normy współczynnikowej, a samo przejście do niej z wagą 25/4 również nie rozwiązuje problemu macierzowego.

Dalsza naprawa: użyć rzeczywistej normy skończonej macierzy z dokładnymi współczynnikami i prawidłowymi wagami przesunięć, albo odrębnej kontroli bloków. Nie zamieniamy powyższych testów na wnioski o minimalności.

## Osobna karta z prawidłową wagą 10: [79/64, 5/4]

Odzyskano niezależną wersję weryfikatora B₆₀ (bez wagi 25/4) dla środka 159/128, A=1/128. W tym wariancie inwersja w wadze 10 daje obraz <.066656 przy H=.067, Lipschitz <.025228, a mieszany D <1/50. Dokładne wagi przesunięć są ≤10^(p+q); wobec ||R||≤25(exp(D)−1)<25/49 wynikający błąd operatorowy jest <.7. Daje to wszystkie właściwe znaki j≤100 i przy połączeniu z dotychczasową częścią t≥5/4 pokrycie **t≥79/64**. Nie odzyskuje żadnej z kart z błędną wagą 25/4.

[Kod](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f3ca5c44ee66dda5ce66e5c4e62fc4a7837ebaac/papers/alpha-publication-plan/audit/certificates/verify_s03_b60_mixed_79_64.py), SHA256 `5d57c99c7030b3c50a5e7cf6a4367ab2f636e29c2ab1cebe5b4e73f318d729ec`, uruchomienie `python3 -I -B verify_s03_b60_mixed_79_64.py`. Samodzielne powtórzenie od zera przeszło z kodem 0.


## Rozszerzona karta B₆₀, waga 10

Ta sama osłona Gamma na dysku promienia 3/20 o środku 159/128. Przy A=1/100, H=17/250 i wadze 10, odtworzona norma mieszana D<1/40 (uzyskano <.020515), promień obrazu <.067353<H i stała Lipschitza <.026584. W macierzy 100×100 wagi przesunięć są ≤10^(p+q). Podwójne całkowanie daje ||R||≤25(exp(D)−1)<25/39; walidacja wymierna sprawdza exp(25/39)<2. Zatem ||K−J||<1 zachowuje wszystkie ścisłe znaki na [3943/3200,4007/3200]; karta przecina potwierdzone t≥5/4. To daje ciągłe pokrycie **t≥3943/3200**. Nie oznacza dokładnego minimum 120.

[Kod](certificates/verify_s03_b60_w10_3943_3200.py), commit `3020042d5d02c3e4b633b574e816b6aa469635b9`, SHA256 `d8bdec169d7942e014748687fd6a24a17c6d2963b9520402de69eabb7c891bfd`. Weryfikacja `python3 -I -B verify_s03_b60_w10_3943_3200.py` (wyłącznie biblioteka standardowa); samodzielny przebieg wszystkich etapów z kodem 0, przy utrzymanej wcześniejszej osłonie Gamma.


## Potwierdzony punkt t=37/32: podpisany model diagonalny

Dla pełnej theta, α=3/2 i m=120, **wszystkie właściwe znaki j≤100 są potwierdzone w t=37/32**. To odrębny ścisły wynik punktowy, nie przywraca całej karty [9/8,19/16] ani nie łączy punktu z zakresem t≥3943/3200.

Z wejściowych certyfikowanych jetów B (SHA256 `33e071f56980f72d9839d0a59a3950c3e0c8a437f80e2b07a42071fbd5ffa6a0`) odwrotność i pochodną logarytmu ograniczamy resztą iloczynu w skończonej algebrze. Po dokładnej inwersji L' zachowujemy podpisane współczynniki logarytmu generatora. W zmiennych z=10Z, w=10W odseparowujemy −100 ZW i wyraz −10⁴b Z²W². Wyrazy liniowe w jednej zmiennej znikają dokładnie z tożsamości różniczkowej L'(t+ξ(z))=L'(t)+√c z. Reszta S ma normę współczynników <3/8 (otrzymana osłona <.370978), 0<b<52/10⁶. Model exp(−zw−b(zw)²) ma przekątną (−1)^k d_k, gdzie d₀=d₁=1 oraz d_(k+1)=d_k−2bk d_(k−1). Przez indukcję ilorazy są w [989/1000,1]; ich iloczyn daje d_k>.59 dla k≤99. Każde przesunięcie w przeskalowanych Z,W ma normę ≤1 na macierzy 100×100, więc perturbacja ma normę <exp(3/8)−1<.46. Zachowuje to bezwładność każdego wiodącego bloku także przy niezerowych sprzężeniach różnych parzystości. Wszystkie asercje weryfikatora przeszły z kodem 0.

[Kod](certificates/verify_s03_point_37_32_signed.py), commit `3b43df6bf56273691b2ae6977d726990c409f871`, SHA256 `77b24fce753332dfbbd4136e90ab0156660220e22fd51df793b9a99f36fb7cc5`. Odtworzenie od danych: w pustym katalogu roboczym uruchomić `s03_direct_fft_9_8_gates.py`, `s03_direct_fft_9_8_samples.py`, `s03_direct_fft_9_8_jets.py` z `certificates/s03_direct_9_8` (tylko trzy pierwsze etapy starego replay; Python z mpmath i SciPy). Następnie, z tego samego katalogu zawierającego wygenerowany `s03_direct_fft_9_8_jets.json`, uruchomić `python3 -I -B /ścieżka/do/verify_s03_point_37_32_signed.py`. Walidator porównuje SHA256 wejścia i sam korzysta wyłącznie z biblioteki standardowej.


## Naprawiona karta [9/8,19/16], 21 XII 00:50 CET

Wszystkie ścisłe znaki rozmiarów 1–100 pełnej theta (α=3/2, m=120) potwierdzono na **[9/8,19/16]**. Jest to osobny przedział: między 19/16 a początkiem ciągłego ogona 3943/3200 nadal pozostaje luka. Nie przywracamy innych kart ze starą normą i nie wnioskujemy o dokładnym minimum 120.

[Paczka certyfikatu](certificates/s03_9_8_signed_matrix_certificate.zip), commit `01193bb58c302c03f3ed61b4558d68b34a3c7598`, SHA256 `21eb2e45bab28c2042d390e49ba91445cd36d6f4198a6644edd3c2366553ebe1`. Wszystkie zgodności SHA256 wejść, wymierne bramki Poissona i Cauchy'ego, punktowe podpisane macierze oraz trzy osłony transportu odtworzono z kodem 0 poleceniem `python3 -I -B s03_9_8_replay.py` po rozpakowaniu (Python z NumPy, bez `-O`). Nie uruchamiano ponownej regeneracji C++; użyto zarchiwizowanych niskopoziomowych danych Cauchy’ego. W centrum istnieje też niezależny weryfikator punktowy oparty na innym zestawie jetów, opisany wyżej.

Punktowe macierze w 2269/2000, 37/32 i 47/40 używają dokładnego Lagrange’a, podpisanego logarytmu mieszanego i wymiernej osłony reszty równania Eulera dla wykładnika. Poprawność obu bloków parzystości z uwzględnieniem perturbacji całej macierzy wystarcza do bezwładności wiodących prefiksów: blok nieparzysty po odjęciu dopełnienia Schura pozostaje ujemny. Sprawdzone transporty: [9/8,143/125] koszt <.402 i margines >.523; [183/160,187/160] koszt <.528 i margines >.594; [93/80,19/16] koszt <.294 i margines >.650. Nakładki mają szerokość 1/4000 i 1/160.

Promień holomorficzności G= (log L″)″ wynoszący 3/25 stosujemy **tylko do rzeczywistego przesunięcia środka t**. Funkcja `gshift` domyka współczynniki stopni 0..198: dla współczynnika j powyżej ostatniego znanego k=N−1 osłona ma początek M_G·binom(N,j)(a/R_G)^(N−j)(r/R_G)^j, a iloraz kolejnych składników jest ograniczony przez (a/R_G)(N+1)/(N+1−j)<1. Następnie r=2H tylko waży **skończoną** listę. Ponieważ ξ nie ma wyrazu stałego, po podstawieniu wyrazy stopnia większego niż 198 nie wnoszą nic do ilorazu przez (Z^100,W^100). Nie potrzebujemy dostępu do G na pełnym dysku a+2H. W tym ilorazie transport to dokładne mnożenie K_t = K_c exp(R_t−R_c) generatorów, a dla monomianu p,q operator S_p K_c S_q^T. Użyte maksimum norm przesunięć przy p,q≥2 to 9702/10000; żadna osłona z wagą mniejszą niż 10 nie jest używana.


## Domknięcie luki [19/16,3943/3200], 21 XII 00:57 CET

**Ciągłe pokrycie wszystkich właściwych znaków j≤100 po 120 całkowaniach pełnej theta przy α=3/2 zaczyna się teraz od t=9/8.** Połączono poprawiony przedział [9/8,19/16], rozszerzoną kartę środka 47/40 z półpromieniem czasu 1/50 ([231/200,239/200]), nową kartę środka 97/80 z półpromieniem 1/50 ([477/400,493/400]) i uprzednio ścisły ogon od 3943/3200. Przecięcie z ogonem ma szerokość 1/3200. Nie przywracamy dawnych kart poniżej 9/8 i nie potwierdzamy jeszcze minimum 120.

Na pierwszej karcie zachowano podpisane osłony macierzy ze środka 47/40 z marginesem >.650; rozszerzenie ma koszt transportu <.637. Na drugiej karcie wykonano wymierną translację wejścia z tych samych 1024 współczynników Cauchy'ego o dokładne 3/80 i zmniejszono promień referencyjny z 7/50 do 41/400. Zachowano 720 współczynników (716 dla G); ograniczenie całego ogona translacji wykorzystuje iloraz kolejnych wyrazów <1 we wszystkich potrzebnych stopniach. Środek 97/80 przeszedł kontrolę obu parzystości (margines >.746). Przy H=.084 dowiedziony promień odwrotności jest <.081746, a koszt transportu <.309. Oba przedziały są ciągłe i nie są siatką próbek w t.

[Pakiet łączący](certificates/s03_signed_bridge_9_8.zip), commit `c5da9301e279a46b3f8239ce78f434aa22f8c86f`, SHA256 `457d0546c6c3cfff852b4cf8797dfbce711f7a5c46f8236886bf858ea20a1d48`. Rozpakować i uruchomić `python3 -I -B replay_bridge.py /ścieżka/do/s03_9_8_signed_matrix_certificate.zip`. Pakiet sprawdza SHA256 starej paczki, odtwarza przesunięte jety z danych, sprawdza podpisane macierze i wszystkie ścisłe nakładki. Czyste odtworzenie przeszło z kodem 0 bez kompilacji.

## Karta 279/250–113/100: podpisany transport

**21 XII, 01:15 CET.** Odtworzenie wymierne nowej karty [279/250,113/100] potwierdza wszystkie 100 znaków pełnej theta (α=3/2, m=120). Centrum 1123/1000: przesunięcie −23/2000 z lewych jetów wejściowych. W obu blokach podpisanych marża >0,48, koszt transportu dla szerokości 7/1000 <0,397. Karta przecina dotychczasowy ogon od 9/8, zatem nowe ciągłe pokrycie to t≥279/250=1,116. Poniższe luki nadal wykluczają wniosek o minimum 120; ścisły dolny świadek dla 119 pozostaje ważny. 22/42.

Pakiet: [s03_signed_left_279_250.zip](certificates/s03_signed_left_279_250.zip), SHA256 `c4ee48b6c99b9e5cc44fb8b8afa77addd95200a6d4553b05f676473e980372d1`. Replay: `python3 -I -B replay_left.py /ścieżka/do/s03_9_8_signed_matrix_certificate.zip`. Odtworzenie korzysta z zarchiwizowanych jetów, bez ponownej kwadratury MPC; stara waga 25/4 nie uczestniczy w tym certyfikacie.

## Transport kwartykowy do 1107/1000

**21 XII, 01:35 CET:** niezależny rachunek wymierny potwierdza wszystkie 100 znaków na [1107/1000,9/8] dla pełnej theta, α=3/2, m=120. Przy centrum 279/250 ścisłe marginesy obu bloków przekraczają 0,46, a koszt ruchu po wydzieleniu współczynnika (2,2) jest mniejszy niż 0,431 także przy osłonie 1 dla wag przesunięć. Pozostałe prążki mają p,q≥2 i pq≥6, więc norma mieszanego antyróżniczkowania kosztuje co najwyżej 100/6. Przedział przecina poprzedni ciągły ogon od 279/250. Pokrycie t≥1,107; poniżej pozostają luki, a 119 całkowań nadal nie wystarcza. 22/42. T06: niezależna kontrola kotwicy dla ustalonych p,m zapisana w CROSS_REVIEW.md bez zaliczenia całości zadania.

Pakiet [s03_signed_quartic_1107.zip](certificates/s03_signed_quartic_1107.zip), SHA256 `d20f94a529ceff4d83f2f2dc42296cb8d010c12eec0812f7ad14aae4c7b0c4ba`. Odtworzenie: `python3 -I -B replay_left.py /ścieżka/do/s03_9_8_signed_matrix_certificate.zip`. Zarchiwizowane jety, bez ponownej kwadratury i bez kompilacji.

## Prążki podpisane: karta 1093/1000–1107/1000

**21 XII, 01:50 CET:** na karcie [1093/1000,1107/1000] niezależnie odtworzono wszystkie 100 znaków pełnej theta (α=3/2, m=120). Centrum 11/10 ma ścisłą marżę >0,404433284; po skończonym obcięciu wysokich potęg obu odwrotności i wydzieleniu prążków (2,2), (2,3), (3,2), koszt ruchu <0,354024759. Oba podpisane bloki zachowują margines >1/20. W członie różnicowania podstawienia pozostawiono zwykłą bezpieczną normę; ostrzejsza waga dotyczy zmiany współczynników G i samej normy D. Domknięty prawy koniec jest dokładnie początkiem poprzedniego ogona. Pokrycie t≥1,093, luki niżej nadal otwarte; ścisły świadek dla 119 bez zmian. 22/42.

Pakiet: [s03_signed_bands_1093.zip](certificates/s03_signed_bands_1093.zip), SHA256 `60b1b6bdc95353a15004bc7a2be97c200a1837aa8e8bf9491e68595422124d12`. Odtworzenie: `python3 -I -B replay_from_original.py /ścieżka/do/s03_9_8_signed_matrix_certificate.zip`. Dwa odziedziczone wejścia są sprawdzane przez SHA256; bez ponownej kwadratury, Lean ani kompilacji.

## Karta 2167/2000–2189/2000 — różnicowanie obciętych potęg

**21 XII, 02:10 CET:** karta z centrum 543/500 i promieniem 7/1000 nie przeszła osłony perturbacji (0,4815 przy marży 0,3561); nie jest to świadek złego znaku. Niezależna karta z centrum 1089/1000 i promieniem 11/2000 przeszła na oryginalnych jetach: centralna marża >0,366, koszt całej perturbacji <0,335, ścisła pozostała marża obu bloków >31/1000. Dowód mieszanej różnicy wykorzystuje pochodną wzdłuż odcinka między dwiema odwrotnościami, z obcięciem pozostałych czynników do stopnia 98, gdy różnicowany czynnik ma stopień ≥1. Przedział [2167/2000,2189/2000] przecina poprzedni ogon na t≥1093/1000. Dla pełnej theta, α=3/2, m=120 zweryfikowano wszystkie 100 znaków od t=1,0835; niżej pozostają luki. 22/42. W T06 rozliczono gałąź λ_*∈(0,1), ε→0 pod danymi skończonego RHP, bez zatwierdzania całego zadania.

Pakiet [s03_signed_bands_2167_2000.zip](certificates/s03_signed_bands_2167_2000.zip), SHA256 `ba3ca9fcfb2f5df571670da350ab36efbd987e7515bd31a2410b1d31947adab6`. Odtworzenie: `python3 -I -B replay_1089.py /ścieżka/do/s03_9_8_signed_matrix_certificate.zip`. Bez ponownej kwadratury ani kompilacji.
