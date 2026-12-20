# S03/R: znak pełnej theta od t=2 przez wyprostowanie fazy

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
