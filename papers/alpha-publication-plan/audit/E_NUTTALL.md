# Tor E · dziennik

Pierwsze zadanie: **N01**. Recenzent: **C**. Stan: pierwsze zadanie dostarczone w zwykłym Chat Pro, najwyższy dostępny poziom. Wynik i recenzja nie są jeszcze zatwierdzone.

## N01 · Poziom $2r$

Z twierdzenia 4.1 o ograniczeniach liniowych uzyskać $T_{p,2r}(t)>0$ dla wszystkich $1\le p\le r$, $t\ge0$. Sprawdzić przesunięcia, Andréiefa, dopełnienie Schura przy $p=r$, zakres certyfikatów i brak luki między małymi a dużymi rzędami. D03 służy wyłącznie do porównania zakresów. W połączeniu z F01 wynika stąd $m_\Phi(r)\le2r$.

## N02 · Granica 2

Zweryfikować w LimitTwo dolną osłonę $2-\frac{3}{\sqrt{\log\log r}}$ dla wszystkich dostatecznie dużych rzędów. Sprawdzić konwencję minimum i stałe, a dostępną deklarację porównać w D03. Dołączyć N01. Ta ścieżka nie wymaga N04.

## N05 · Dolny trójkąt

Z D02 i N01 wyprowadzić tożsamość bloku z $T_{p,m}(0)$ po odwróceniu kolumn. Zweryfikować parzystość indeksów ujemnych, obydwa użycia lematu o minorach i dziedziczenie ścisłych znaków. Odzyskać zakres $2n+1-r+p\le m\le2n+2r-1$. Dla $n\ge r$ dolny koniec wynosi co najmniej $2p+1$. Sprawdzić ręcznie $r=1$, $n=r=5$ i brakujący znak przy $n=r-1$. Wynik docelowy obejmuje całą przekątną.

## N03 · Deficyt I

Dla $L_r=\log r-\log\log r-\log\pi$ wykazać $\Delta_r\ge2r/(L_r+1+\eta)$ dla każdego ustalonego $\eta>0$ od pewnego rzędu. Sprawdzić §10 części I, zaokrąglenia i mocniejszy wniosek o ścisłych znakach potrzebny w N06. Samo oszacowanie deficytu nie wystarcza do N06.

## N04 · Deficyt II

Sprawdzić warunki na rzeczywistym konturze, niezerowość mianownika, pełną resztę rozwinięcia wyznacznika oraz przeciwne znaki dla tego samego rzędu w (22) z Tempo.tex. Kryterium końcowe to $\Delta_r\le2r/(L_r+1-\eta)$ przy dodatnim mianowniku. Oceniać dowód analityczny. Porównanie z wcześniejszymi deklaracjami należy do D03.

## N06 · Pas asymptotyczny

Po N03 i kontroli mechanizmu N05 dla $q=n-\lfloor(r-p)/2\rfloor$ wykazać jednocześnie $2q\le2n+1-r+p$ oraz wystarczający rozmiar dla każdego $p\le r$ w pasie z §12.2. Sprawdzić obie parzystości, jednolity próg w $p$ i zależność od $\delta$. Na rysunku zachować oznaczenie asymptotyczne. N04 nie jest potrzebny.

## S01 · Certyfikaty

Po D02 odtworzyć obie kolumny minimów dla $1\le r\le81$ na całej półosi. Dla $d=m_\Phi-m_{12}$ uzyskać 73 zera, trzy wartości $+1$ przy 48–50 i pięć wartości $-1$ przy 75–79. Niezależnie potwierdzić trzeci składnik w ośmiu wyjątkach. W każdym dodatnim minimum potrzebne jest wykluczenie poziomu niższego.

## S02 · Duże rzędy

Alfa III, IV i VI. Oddzielić wspólną asymptotykę od dowodu różnicy najwyżej dwa. Sprawdzić pary sąsiednich rzędów i cztery warunki w zerze, a następnie oszacowania dla $d\ne0$ i $|d|=2$ z §11.2. Po podzieleniu przez $R$ uzyskać gęstość zero, bez wniosku o skończoności wyjątków. Silna hipoteza pozostaje otwarta.

## S03 · Inne wykładniki

Alfa VII–X. Zweryfikować w kolejności z §11.2 pary minimów $(4,0),(201,120),(6,2),(3,0)$ i konwencję znaku. Osobno po T03 i T06 sprawdzić (38.9), a przy całkowitym $\alpha\ge2$ założenia (25.4). Rozdzielić wyniki dla wszystkich rzędów i od pewnego rzędu.

### N01 · zgłoszony zakres analityczny i niezamknięte pokrycie

Pierwsza kontrola odtworzyła argument analityczny dla r≥10¹¹ z bezpośrednią ścisłością w t=0. Nadal wymaga recenzji. Dla całego r≥1 pierwszym konkretnym otwartym wejściem są dane skończonego pokrycia: końce zaakceptowanych bloków, obie parzystości, osłona ogona i nierówności Schura. Sama deklarowana tabela zasięgów nie jest weryfikacją. Do recenzji przekazano obie części osobno. Nie użyto RH ani Deficytu II.

Archiwum jest już dostępne koordynatorowi. Walidację logów wykonano; trwa ponowne wykonanie weryfikatora skończonych bloków, nieprzeliczonego jeszcze w tej kontroli. Status warunkowy pozostaje.

Ponowne wykonanie siedmiu zadań zakończyło się powodzeniem; status całego N01 przechodzi do recenzji, bez akceptacji do czasu weryfikacji przesłanek matematycznych.


### N05 · pierwsze odtworzenie, przed recenzją

Dodatniość potrzebnych bloków wynika z $T_{p,m}(0)>0$ dla $2n+1-r+p\le m\le2n+2r-1$, $1\le p\le r$. Odwrócenie kolumn w macierzy rozszerzonych momentów daje dokładnie podpisany wyznacznik, a dwukrotne przejście od kolejnych do dowolnych minorów pozwala wybrać parzyste kolumny i parzyste wiersze. Warunek ścisły nie wynika z ciągłości; przejście do wyższego poziomu korzysta z całki ściśle podpisanego wyznacznika mieszanego, z brzegiem $t=0$ objętym już przez przesłankę. Dla $n\ge r$ wykorzystuje się $m\ge 2p+1$. Pozostaje niezależne odtworzenie i kontrola zakresu N01 przy małych rzędach. Na przekątnej $n=r-1$ sam N01 nie dostarcza znaku $T_{r,2r-1}(0)$; nie rozszerzamy na nią twierdzenia.


### N01 · zatwierdzony ścisły poziom $2r$

Dla pełnej $\Phi$, każdy całkowity $r\ge1$, $1\le p\le r$ oraz $t\ge0$:
$$T_{p,2r}(t)>0.$$
Przesunięcie to $\Phi_j(t)=j^{-1/2}\Phi_1(t+\tfrac12\log j)$. Po odwróceniu wierszy znak podpisanego wyznacznika pochodzi z całki Andréiefa z uporządkowanymi argumentami i dodatnim Vandermonde’em w $e^{4u}$. W gałęzi krytycznej $p=r$ trzeba kontrolować dopełnienie Schura z członem $-S_\ell$ i odróżniać warunki parzystości na progach; nie wystarcza osłona dla $p<r$. Dwie niezależne kontrole odtworzyły rachunek analityczny dla $r\ge10^{11}$, także przy $t=0$. Zakres od 33 do $10^{11}-1$ pokrywa siedem świeżo odtworzonych zestawów, w tym osobne bloki Schura. Dolny zakres do 32 pokrywają trzy świeżo odtworzone tabele i osobny analityczny ogon; dla $r=1$ bezpośrednio wszystkie składniki theta są dodatnie. Połączenia są domknięte; początki w $t=0$ mają ścisły margines normowy. Szczegóły odtworzenia i sumy kontrolne: [REPRODUCIBILITY.md](REPRODUCIBILITY.md).

Źródło: [ograniczenia liniowe, Twierdzenie 4.1, §4.2 i dodatki](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/linear-bounds/PL/main.tex). Z F01 wynika $m_\Phi(r)\le2r$. To nie dowodzi równości, silnej hipotezy ani Deficytu II.

### N03 · poprawka §7 i sprawdzone fragmenty §10

Dla cięcia K od sprzężonego końca do górnego końca A, oznaczając stronę lewą plusem, można wziąć L_K(w)=∫_K ds/(s−w). Wtedy exp L_K=(w−A)/(w−conj(A)), L_K(∞)=0, a skok L_{K,+}−L_{K,−}=2πi daje γ_+=iγ_−. Argumenty po obu stronach zakrzywionego K nie są bezwzględnie równe ±π. Jest to lokalna poprawka uzasadnienia gałęzi; nie zmienia modułu γ ani osłon macierzy. Argument §10 dla ustalonego δ>0 daje a≥c_δ/(log q)^2: z zaniku a w twierdzeniu przeciwnym wynika ε→0, λ→1, R→2, u→1; wtedy ekstremum W przy X=π i tożsamość εR/2=1/(W+log u+1−C) dają dolną osłonę różnicy odwrotności (δ+o(1))/(log q)^2. Przy ρ=(log q)^−3 iloczyn osłony skoku i normy Cauchy’ego daje O(log^12(q)/q)+O(log^(15/2)(q) exp(−c q/log^(11/2)(q))). Ten bilans korzysta z geometrii konturu i dodatniego punktu odniesienia jako osobnych przesłanek; nie uznajemy całego N03 na podstawie samej poprawki ani nie wnioskujemy o drugim kierunku deficytu.

### N06 · niezależny rachunek dyskretny

Niech F(q)=q+floor(q/L_δ(q)). Dla dużych q, 0<(x/L_δ(x))′<1, więc F(q+1)−F(q)∈{1,2}. Przy r≤F(n) i q=n−floor((r−p)/2), mamy q≥n/2−o(n) jednostajnie po p≤r. Od końców p=r lub p=r−1 (w obu q=n) schodzimy o dwa w p, obniżając q o jeden: F(q) nie zmniejsza się o więcej niż dwa. Stąd p≤F(q) dla wszystkich p. Ponadto 2q=2n−(r−p)+((r−p) mod 2)≤2n+1−r+p. Zatem po ścisłym twierdzeniu analitycznym N03 wystarczą jego znaki na poziomie 2q, przeniesione do poziomów z N05. Jest to rachunek warunkowy względem N03, bez potrzeby N04; nie daje jawnego progu n.

### N02 · VERIFIED: granica 2 bez N03 i N04

Na cc90e116 obie kontrole potwierdziły transfer wszystkich potrzebnych cof_{0j} dla A_q i A_{q+1} w tej samej normalizacji, z czynnikiem ograniczonym, nie 1+o(1). Ekstrapolacje poziomów o 1 i 2 są odrębne, odpowiednio dla wyrazu Geronimusa i brzegowego λ_q; poprawka gamma dla drugiej jest ograniczona i dąży do 3 log 2. Nie twierdzimy nic o wszystkich q² kofaktorach. Z r_q=q+floor(q/√loglog q)+2 i porażki na poziomie 2q mamy m(r_q)≥2q+1. Odstęp kolejnych r_q jest najwyżej 2 dla dużych q. Dla r_q≤r<r_{q+1} zatem 2r−m(r)≤2 floor(q/√loglog q)+5≤3r/√loglog r od pewnego r, co z N01 daje m(r)/r→2. Brak jawnego progu z części oscylacyjnej; nie jest to ścisła asymptotyka deficytu.

### N05 · VERIFIED: dwie ścieżki, ten sam dolny trójkąt

D(n,r)>0 dla wszystkich n≥r≥1. Pełny test kolejnych bloków w macierzy Toeplitza zużywa m≥2n−2r+2h+1 dla bloków h×h. Test wybrany w nocie jest oszczędniejszy i wystarczy do parzystych wierszy i kolumn: najpierw wybieramy parzyste kolumny, wymagamy ostatnich p spośród nich na kolejnych p wierszach zaczynających się od a≤2r−1−p. Aby pokazać ich znak, bierzemy prostokąt tych p wierszy i wszystkich kolejnych kolumn od 2(r−p) do 2r−2, transponujemy i stosujemy kryterium pierwszych h kolumn na kolejnych h wierszach. W oryginale są to bloki zaczynające się od (a,b), b≥2(r−p), h≤p; odwrócenie kolumn daje dokładnie T_{h,2n+b−a+h}(0). Stąd m≥2n+1−p+h≥2n+1−r+h i m≤2n+2r−1. Dla n≥r ten dolny próg jest ≥2h+1. N01 i ścisła trwałość przez całkowanie dają wejście, również t=0. Przy n=r−1 pełny test wymaga po jednym znaku na h, ale oszczędniejszy tylko T_{r,2r−1}(0); nie wyprowadzamy go z N01 ani nie uznajemy go za konieczny dla samej tezy.

### N06 · CONDITIONAL: oba opisy granicy pasa

Przy ścisłym N03 dowód z oszczędniejszego N05 obejmuje całkowite r≤F_δ(n), F_δ(x)=x+x/L_δ(x). Funkcja F_δ jest ostatecznie rosnąca, więc dokładny dolny indeks to ceil(F_δ⁻¹(r)). Jawny warunek wystarczający to n≥r−floor(r/(L_δ(r)+1)); wynika z monotoniczności L_δ i nie jest na ogół dokładną odwrotnością. Ani dowód, ani odwrócenie nie ustalają liczbowego początku zakresu. N04 i RH nie są przesłankami.

### N03 · VERIFIED: rzeczywista kotwica, ścisły znak i deficyt

Na [części I, rewizja cc90e116](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/deficit-asymptotics/Dowod_deficytu.tex) niezależnie odtworzono trzy rozłączne etapy. Rzeczywista redukcja Andréiefa wykorzystuje cztery identyczne czynniki podpisu, więc znak otrzymanej całki jest właściwy. Osłona wartości bezwzględnej ogona działa warunkowo po zamrożeniu pozostałych węzłów: jeden wspólny wielomian i całkowalne logarytmy odległości dają dolną osłonę referencyjną, a po sumowaniu po p=O(q) można usunąć obcięcie. Dla X≥A₀q i p≤4q/3, w zachowanym fragmencie jest tylko pierwsza waga i średnia iloczynu (1−u_i/Y) dla Y~Gamma(2q,1) ma ścisły zapas; to dostarcza dodatniego punktu X=A₀q. Dla p≤q/2 i X≥π osobny argument kongruencji ma lukę g=2q−p−j≥q i perturbację normy O(B/q)+O((1+B/q)e^{B−qa₂/B}), bez mnożnika wymiaru.

W pozostałym zakresie: dokładna redukcja Mellina, poprawiony skok z §7, kontrola pełnej wagi w prawej półpłaszczyźnie, a≥c_δ/log²q, ρ=log⁻³q, dopasowanie Airy’ego i kontrakcja z normą Cauchy’ego O(ρ⁻²) dają niezerowość także na obu końcach przedziału [π,A₀q]. Transport znaku zaczyna się od niezależnego dodatniego punktu, a ścisłość przy t=0 nie wynika z samej ciągłości. Ostatecznie dla ustalonego δ>0 i wszystkich dostatecznie dużych q, T_{p,2q}(t)>0 dla każdego t≥0 i każdego p≤q+floor(q/L_δ(q)). Dla η>0 wybór δ<η pozostawia zapas rzędu r/log²r i absorbuje sufit, dając 2r−m(r)≥2r/(L₀(r)+1+η). Nie jest to druga nierówność ani dokładna asymptotyka.

### N06 · VERIFIED: dodatkowy pas, bez Deficytu II

Mocna postać N03 jest już sprawdzona, więc rachunek przesunięcia poziomu z poprzedniego wpisu daje D(n,r)>0 dla dowolnego ustalonego δ>0, wszystkich dostatecznie dużych n i r≤n+floor(n/L_δ(n)), łącznie z ostatnim całkowitym rzędem. W szczególności n=r−1 działa od pewnego r; dla małych r nie ustalono pełnego zakresu. Jawny próg odwrotny i dokładne odwrócenie pozostają różnymi rzeczami. Na wykresie pas powyżej przekątnej ma opis asymptotyczny bez jawnego początku.

### N04 · REVIEW: proponowany dokładny mianownik przy ujemnym a

W §3 Tempo.tex pierwszy problem to odwracalność rzeczywistej macierzy momentów z dokładnej pierwszej wagi F(w), nie z asymptotycznego modelu. Kandydat: zapisać F jako dodatnią stałą razy (w−1/d)w^(−2q)Γ(qεw+5/4)X^(−qεw). Bieguny są na niedodatniej osi rzeczywistej, więc wolno osobno deformować ten składnik w pasie |a|≤Cε³ z zachowaniem dodatniego przecięcia z osią. Pełny szereg J nie opuszcza d Re w>1. Na pionie w=a+iy ujemny wkład od a<0 jest O(|a|/y²), z dodatniej części całki M(w) pozostaje cε/(1+y); daje to ujemną fazę silniejszą niż sam znak a. Wiersz jednorodny i ρ=ε⁸ dają proponowaną kontrakcję O(1/(qε³²))+O(ε⁻²⁰e^(−c qε¹³)). Wniosek jeszcze nie przyjęty: trzeba niezależnie sprawdzić dane wszystkich gałęzi, skoki, wykładniki i dosłowną tożsamość konturu na całym łączącym przedziale przy tym samym całkowitym p.

Pierwsza kontrola proponuje również pełny bilans perturbacji, β/ε→B=2 log 2 i o(ε₀²), oraz oba przeciwne znaki ilorazu dla tego samego p z pięciu kandydatów. Dwie niezależne kontrole dzielą niezerowość mianownika i rozwinięcie wszystkich stopni, zamiast zakładać wynik siebie nawzajem. Brak nowego wniosku o drugiej nierówności do czasu zgodnej recenzji.

### N04 · jawna osłona potrzebna do złożenia
Niezależna recenzja reszty rozdziela (A1) niezerowość pierwszego wyznacznika dla ustalonego p na całym odcinku oraz (A2) błąd C² pierwszej kolumny z dokładnego modelu rzędu O(q⁻¹ε⁻ᴹ) w rurce szerokości cε⁶. A1 nie implikuje A2. Przy tych wejściach osłona obejmuje stopnie j≥3, wyraz mieszany, β/ε→2 log 2 i oba czasy dla tego samego p. Bez końcowego sprawdzenia (A2) na nośniku i w tej samej normalizacji zadanie nie jest zamknięte.

### N04 · rachunek normy poza skokami do końcowej recenzji
Jeśli kontur z §3 ma część zwartą o ograniczonej długości i dwa piony z osłonami skoków z (5), przy ρ=ε⁸ otrzymuje się oprócz kontroli supremum także ‖Δ‖₂=O(q⁻¹ε⁻ᴹ): na części zwartej używa się długości, na dalekim pionie całkowalności kwadratu wielomianu razy exp(−cqετ). Kontrakcja z osłoną O(ρ⁻²) daje ‖E₋−I‖₂=O(q⁻¹ε⁻ᴹ′). Stąd ‖E₋Δ‖₂≤‖Δ‖₂+‖E₋−I‖₂‖Δ‖∞. Dla punktu w odległości d≥cε⁶ pochodna rzędu k jądra całki Cauchy’ego ma normę L² najwyżej Cₖd^(−k−1) na części zwartej i Cₖd^(−k−1/2) na pionach. Zatem E−I i pochodne do rzędu 2 są O(q⁻¹ε⁻ᴹ″). Dla N na tej samej stronie różnica logarytmów wag jest O(1/(qε)) na K, zaś całka z |dz/T₊| jest ograniczona; po włączeniu T(w) otrzymujemy co najwyżej stratę potęgową od d i brak wzrostu na nieskończoności. Model dla f₀ jest jawny. Do końcowej recenzji: potwierdzić separację rurki nie tylko od K, ale od każdej rzeczywistej gałęzi błędu, i zgodność tej samej kolumny z jądrem perturbacji. Rozróżnienie skali mas: |ν|(I₊∪I₋)=O(ε^(3/2)), a wzór dla m₊ ma dodatkowy czynnik ε^(1/2), ponieważ |S″|≍1/ε mimo Re S″→1/B.

### N04 · końcowe złożenie matematyczne, VERIFIED

Źródła: Tempo §§2–10 oraz Deficyt I §§7–9 na cc90e11642c088c7df70389228095200184a0dc6. Jawnie używamy promienia $\rho=\varepsilon^8$ w §3 Tempo. Konstrukcja I §8 ma brzegi na $O(\rho)$ od łuku również w kartach i na interpolacjach. Dla $\Gamma$ odległość od $K$ jest co najmniej $c\varepsilon^6$: przy tej samej wysokości różnica wynosi co najmniej $\varepsilon^6$, a nachylenie wykresu jest ograniczone. Poza dyskami i wzmocnionej rurce zachowujemy zatem ten sam rząd odstępu od brzegów, bo $\rho=o(\varepsilon^6)$. Do okręgów stosujemy to samo oszacowanie; do pełnych pionów mamy mocniejszą poziomą różnicę $x_*-a=2B^2\varepsilon^3+O(\varepsilon^4)$. Przywrócenie wyjścia do pionu odbywa się wewnątrz lokalnego modelu, nie wprowadza dodatkowego zewnętrznego brzegu po prawej. Wniosek dotyczy tej konkretnej drogi, nie dowolnej deformacji.

Przesuwamy tylko wagę pierwszego składnika, z biegunami na niedodatniej osi, nie szereg Dirichleta. Łączniki zanikają przez Stirlinga. Położenie $a=O(\varepsilon^3)$ umożliwia na pełnych pionach osłonę $\Re M(a+iy)\ge c\varepsilon/(1+y)$, więc tłumienie jest $e^{-cq\varepsilon\min(\tau^{3/2},\tau)}$. Osobno sprzężenie dodaje potęgowy koszt przy końcach, a całkowanie od $\tau=1$ do nieskończoności daje wykładniczo małą normę, bez mnożenia normy maksimum przez nieskończoną długość. Dla $\Delta=J_E-I$ otrzymujemy $\|\Delta\|_2+\|\Delta\|_\infty=O(q^{-1}\varepsilon^{-16})$. Norma $C_-$ to $O(\varepsilon^{-16})$; iloczyn dąży do zera. Jednorodny wiersz odpowiadający znikającym momentom znika przez kontrakcję, zatem rzeczywisty dosłowny mianownik nie zeruje się ani na żadnym z dwóch końców, ani wewnątrz okna, przy tym samym całkowitym $p$.

Dla niejednorodnego błędu $E$ gęstość $E_-\Delta$ ma normę $O(q^{-1}\varepsilon^{-16})$: druga część $(E_--I)\Delta$ jest $O(q^{-2}\varepsilon^{-48})$. Pochodne do rzędu 2 jądra Cauchy'ego kosztują na części zwartej $O(\varepsilon^{-6j-6})$, na pionie $O(\varepsilon^{-3j-3/2})$. Po przemnożeniu przez model $N$ i zastosowaniu Cauchy'ego do jego pochodnych mamy błąd pierwszej kolumny $O(q^{-1}\varepsilon^{-36})$ w normie $C^2$. To ta sama kolumna na zewnątrz soczewki, która występuje w dokładnym skończonym rozwinięciu Fredholma. Zamiana dokładnej wagi w funkcji Szegő na $w^{7/4}$ kosztuje tylko $O(q^{-1}\varepsilon^{-M})$: na łuku odejmujemy wartość różnicy logarytmów w najbliższym punkcie, więc przez iloraz różnicowy pod całką pozostaje całkowalny czynnik $1/T_+$. Nie wyprowadzamy normy $C^2$ z samej niezerowości.

Dla tej osłony przechodzi pełna kontrola reszty: odejmujemy powtarzające się wiersze w obydwu oknach, poza nimi korzystamy z wykładniczo małej wariacji. Hadamard i $1/j!$ dają sumowalne ograniczenie geometryczne stopni $j\ge3$, niezależnie od rosnącego $p$. Osłona $O_{\log}(q^{-1/5})=o(\varepsilon^2)$ zachowuje rzeczywisty znak wyrazu mieszanego. Moduły mas zespolonych mają dodatkowy czynnik $\varepsilon^{1/2}$ (z $|S''|\asymp\varepsilon^{-1}$) względem normy wariacji. Z dokładnego ilorazu elementów jądra $\beta/\varepsilon\to B=2\log2$, nie $2B$. Pięć faz modulo $2\pi$ w granicy ma promień pokrycia $3B-\pi$, który leży ściśle pomiędzy 0 i $B$. Po wyborze jednego całkowitego $p$ zmienia się tylko rzeczywisty czas w oknie; faza zmienia się monotonicznie, $d\log |Z_*|/d\arg Z_*=\varepsilon_0(1+O(\varepsilon_0))$. Nieparzyste trafienie ma ujemny iloraz z zapasem $(B^2-(3B-\pi)^2+o(1))\varepsilon_0^2$, parzyste ma dodatni iloraz $4+o(1)$. Mianownik ma stały niezerowy znak na tej drodze, więc jeden z oryginalnych testów jest ujemny niezależnie od znaku mianownika. To daje (22); nie ma założenia RH.

Dla małego, ustalonego $0<4t_0<\eta/2$ i $q=\lfloor r-r/(L_r+1-\eta/2)\rfloor$ mamy $L_q=L_r+o(1)$ i $p=q+q/(L_q-4t_0+o(1))$. Warunek $p\le r$ sprowadza się do $r-q\ge r/(L_q+1-4t_0+o(1))$; zachodzi ze stałym zapasem w mianowniku. Zachowanie znaków po całkowaniu daje $m(r)>2q$, więc $\Delta_r<2(r-q)\le 2r/(L_r+1-\eta/2)+2\le2r/(L_r+1-\eta)$ dla dużych $r$. Z N03 mamy $\Delta_r\ge2r/(L_r+1+\eta)>0$ i wolno odwrócić osłony. Wynika $2r/\Delta_r=L_r+1+o(1)$, a stąd $(2-m(r)/r)\log r\to2$ i $m(r)/r\to2$. Nie otrzymujemy liczbowego rzędu startowego ani dokładnej tabeli minimów. To audyt matematyczny, nie wznowienie ani zamknięcie formalizacji.

### S01 · pełna reprodukcja IV–VI i ślepa kontrola

We wszystkich 81 rzędach minima pary i pełnej sumy potwierdzają ścisły sukces na całej półosi oraz, poza poziomem 0, ujemny świadek poziomu poprzedniego. Dla plateau użyto świadka od jego początku i ścisłego pokrycia wszystkich rozmiarów do końca. Odtworzono 73 zera różnicy m_Φ−m_12, +1 dla 48–50 i −1 dla 75–79. Pięć niezależnie uruchomionych testów trójskładnikowych pokrywa wszystkie osiem wyjątków i dodatkowo rząd 74: minima odpowiednio 57 (48–50), 94 (74–76), 95 (77), 97 (78), 99 (79). Wszystkie rzędy pozostają skończonym sprawdzeniem, bez wniosku poza 81.

W strefie zwartej Schur daje dodatnią określoność części symetrycznej znormalizowanych bloków; homotopia do I przenosi znak na wyznaczniki wszystkich rozmiarów. W ogonie wymagane x=π exp(s)≥r+2 (s=4t). Sprawdzono przejście przy obu krańcach: s=26/8 daje x>81, ale x<82; dla r=80 i 81 stosuje się s=27/8. Niezależna recenzja mechanizmu, archiwów i punktowych znaków po obu stronach 70/71 nie jest drugim wykonaniem całego Arb. Reprodukcja wszystkich pokryć pochodzi z pełnego przebiegu oryginalnych programów. Osobna kwestia D02: przypięcie źródeł publicznie.

### S02 · granica lokalnego argumentu

W lokalnych współrzędnych przy A=U=0 dokładna tożsamość Desnanota–Jacobiego daje V=0 bez dzielenia. Przy zachowaniu osłon pochodnych i obszaru 0≤w≤ψ(a)=(2+o(1))a², A_drugie=a−G+O(ρa); G≤0 wyklucza ujemny znak, także dla a=G=0. G>0 wymaga jeszcze zbadania położenia fizycznego punktu. Dla słabszej tezy o różnicy ≤2 oraz ilościowego zliczania pozostają jawne przesłanki: III §§11–14 (wspólna lokalizacja na przesuniętych poziomach i wykładnicza osłona ogona na zespolonej rurze), IV §2 (jednostajna kontrola rosnącego rzędu rozwinięcia), a dla silniejszego zliczania VI §§7–8. Nie przenosić skończonego S01 na duże rzędy. Silna hipoteza otwarta.

### S02 · porównanie pełnego ogona w pasie krytycznym

Dla q≈r i ε≈(log q)^(-1), przy dozwolonych przesunięciach całkowitych poziomu o O(1), odtworzono oddzielny kontur Γ₃ z Re w≥cε³, odstęp od konturu błędu rzędu ε⁶ i zapas fazy cqε⁴. Algebra Fredholma na rozłącznej oznakowanej sumie dróg: odejmowanie pary usuwa wszystkie wyrazy bez ν₃, a przy |K|≤P=(log q)^M pozostałe mają sumę ≤C||ν₃|| exp(C'P²) przez Hadamarda i Stirlinga. Zanik exp(−cqε⁴) pochłania ten koszt, także po ograniczonych przesunięciach. Odtworzono przedłużenie na ustalony zespolony dysk dla x=4qεt przez f_x(w)=f(w)e^(-xw), a pochodne z Cauchy’ego na mniejszym dysku. Nie rozszerzać osłony ilorazu na małe p: tam stosuje się bezpośredni znak. Pozostają IV §2 i §8 dla ilościowej rachuby i VI §§7–8 dla silniejszego zliczania. Nie jest to rozstrzygnięcie silnej hipotezy.

### S02 · zliczanie przypadków |d|=2

Przy danych III niezależnie odtworzono rosnące N≈(log r)^6 i zapas błędu (Stirling, Airy i mały skok), normalizację przesuniętych testów oraz holomorficzne rozwiązanie (A,V−U)=(0,0) blisko (h,z)=(0,−1/2). Z tego potencjalne wyjątki leżą w e^(-(log r)^5) od krzywej dla całkowitych (n,p). Lemat arytmetyczny: zaokrąglony wyznacznik całkowity znika, a przesunięcia 2πi zachowują e^v i rozdzielają f(v), co przy interpolacji wyklucza więcej niż O(L²) punktów na przedziale logarytmicznym. Geometryczne sumowanie L² daje O((log R)²); każda para odpowiada najwyżej dwóm rzędom. Wynik zachowuje jawne wejścia III. Mocniejsze zliczanie wszystkich d≠0 wymaga oddzielnie minora fazy, eliminacji i kontroli wspólnych zer z VI; nie rozwiązuje silnej hipotezy.

### S02 · zakres mocniejszego zliczania

VI §§7–8: odtworzono rachunek skali m=floor(L^(1/94)), dwóch relacji całkowitych i kontroli krotności. Istotne są b₃=floor(√(D₃/2)) i b₂=floor(D₂/2), bez wspólnego pierwiastka; m^88=o(L), a 93/94<95/96 daje zapas na sumowanie skal. Warunkowy rezultat liczy wszystkie niezerowe różnice jako ≤exp((log R)^(95/96)). Nie sprawdzono niezależnie V-F1–F2 (serie fazy z równania siodła i ilościowa wysokość/wspólny mianownik współczynników do stopnia rosnącego), ani V-R1–R3 (jednostajne pokrycie wszystkich dopuszczalnych ogonów wykresami z błędem e^(−L⁵), holomorficzne rozwinięcia i wspólne osłony). Twierdzenie nie oznacza skończonej liczby wyjątków ani dowodu silnej hipotezy.

### S03 · pierwsze dwie pary

Dla α=1/2, r=3: pełna theta bez całkowania przez twierdzenie Sry o ścisłym znaku do rzędu 4. Recenzja pary raportuje przedział T₂,₃(0)⊂(3.66159,3.66172)·10⁻⁹ z osłoną Simpsona i ogona. Z parzystości pełnej sumy i znaków pochodnych pominiętych wag wynika Φ₁₂′(0)>0; dla pary podpisany T₃,₃(t)=−P′(t)T₂,₃(0)+O(1) jest ujemny blisko zera. Dla m=4 raport pokrywa 0<√t≤1/5 przez Bernstein/Cauchy (497 i 489 dodatnich współczynników), [1/5,1] przez 400/400 zamkniętych komórek Taylora dla m=0 i ogon √t≥1 przez dokładny test wielomianowy przy m=0. Do niezależnej reprodukcji poza rozmową brakuje powtarzalnego zapisu uruchomienia; nie wpisywać jako pełne zamknięcie S03.

Dla α=3/2, r=100: podpis najwyższego rzędu dodatni; świadki źródłowe to pełna theta m=119 przy t=7/128 i para m=200 w zerze. Raport historyczny obejmuje 582 komórki pełnej sumy i 688 komórek pary na górnych poziomach, z osobnymi testami ogona i brzegowej zmiennej √t dla pary. Odczytano 164 sumy SHA-256 archiwum, lecz nie odtworzono żadnego z czterech rozstrzygających przebiegów Arb; (201,120) nie zaliczono. To odrębne od testów przy α=1 i od dużorządowej silnej hipotezy.

### S03 · α=4, r=4: ścisły dolny świadek pary

Dla P(t)=Φ₁₂(t⁴), H=I²P, mamy H″=P, P′(0)=P″(0)=P‴(0)=0 i P⁽⁴⁾(0)=24Φ₁₂′(0). W rogu macierzy 4×4 jedyny niezerowy wpis w ostatnim wierszu to P⁽⁴⁾(0); komplementarny minor 3×3 ma wyznacznik −P(0)³. Podpis rzędu 4 jest dodatni. Zatem T₄,₂(0)=−24 Φ₁₂′(0) Φ₁₂(0)³<0, a znak utrzymuje się po prawej od zera. Z zachowania regularności przy całkowaniu wynika m₁₂,₄(4)≥3. Zgłoszono też górne osłony Bernsteina, kontrolę ogona oraz argument antyprzekątnej na krótkim odcinku, ale do niezależnej weryfikacji potrzebne są kod lub wersjonowany artefakt, marginesy po odjęciu reszt i jawny transfer znaków z m=0 na m=3 na przesuniętej półosi. Tego odtworzenia nie zaliczono. (6,2), α=5/2, r=5, nadal w toku.

- S03, dalszy krok: technicznie przerwany dwuprzypadkowy przebieg nie dał podstaw do zaliczenia (6,2). Dla (3,0) najpierw odtwarzamy górne certyfikaty osobno. Dolny świadek nie zależy od działania skryptu. Jeżeli dolne ograniczenie antyprzekątnej 0,44ʲ i całkowity koszt 23·0,0014 zostaną odtworzone na wymaganym odcinku i dla każdego j≤4, sam zapas liczbowy jest dodatni, bo 0,44⁴>23·0,0014. Nie zastępuje to potwierdzenia obu osłon.

### S03 · (3,0): przeniesienie indeks po indeksie, bez fałszywej przesłanki

Ścisły lemat całkowania oparty na układzie Czebyszewa wymaga na danej półosi **wszystkich** początkowych podpisanych Wrońskianów do rzędu j, nie tylko j-tego. Pośrednie minima T_(j,j−1)>0 na całej otwartej półosi (argument antyprzekątnej przy zerze, przesunięty lemat poza nim) wystarczają przez indukcję po j: dla j=1 dodatni jest sam P i wszystkie jego całki; na poziomie m=j−1 wszystkie niższe rzędy są ścisłe z indukcji, a rząd j z odrębnego testu. Dopiero wtedy stosuje się pełny lemat do rzędu j, aby otrzymać wszystkie m≥j−1. Zatem na m=3 otrzymuje się wszystkie cztery ścisłe znaki. Zapas antyprzekątnej dla j=4 po odjęciu wszystkich pozostałych wyrazów wynosi dokładnie 0,00528096 przy podanych osłonach źródłowych.

Pakiet źródłowy Alfy VIII z 16 grudnia, SHA-256 fc481b4fc14d987c9458245643cdc171a0ad10a39865a25043bbe103fed199cf; raport kontroli manifestu 108 plików. Oryginalny pakiet python-flint 0.9.0: endpoint/quarter/{bounds,checkextra,pfar,pmiddle,param}.py, asercje włączone. Raport dołącza pomocnicze dodatnie marginesy dla u≤0,201 i dokładne testy wielomianowe dalekiego ogona, ale nie nowy przebieg oryginalnego pmiddle.py na [1/5,1]. Archiwalny run.txt pozostaje dowodem historycznego wykonania, nie świeżą reprodukcją. Nie zaliczono całego S03; osobno rozpoczęto świadki dla (6,2).

### S03 · Alfa IX, α=5/2, r=5: dolne świadki (6,2)

Raport świeżego przebiegu w arytmetyce przedziałowej rozróżnia dwie konstrukcje. Dla pełnej theta przy u=1/50 i m=1, po dodatniej normalizacji, wyznacznik jest B+CG₁; C>0, 0<G₁<13 i osłona B+13C<−1,167343·10⁻⁷ daje znak ujemny. Dla pary przy m=5: T₄,₅(0)>1,3444778122·10⁻⁸ oraz Φ₁₂′(0)>0, a P'''(t)~(15/8)Φ₁₂′(0)t^(-1/2)→+∞. W rozwinięciu po narożniku T₅,₅(t)=−P'''(t)T₄,₅(t)+O(1), gdzie kofaktor dąży do dodatniej wartości w 0. Wystarczy ciągłość kofaktora do znaku, bez potrzeby argumentu że wolno go zastąpić wartością w 0 z błędem O(1). Otrzymano odpowiednio ścisłe świadki dla m_Φ≥2 i m₁₂≥6 przy zaakceptowaniu osłon przedziałowych. Koordynator sprawdził implikację znaku; skrypty wymagają przypięcia i niezależnego przebiegu. Górne znaki all j≤5 na całej półosi pozostają oddzielnymi zobowiązaniami, a historyczny rank/run.txt ich nie zastępuje.

### S03 · lokalny górny certyfikat pełnej theta, α=5/2, r=5

Raport świeżej reprodukcji dla m=2 i 0<u=t^(5/2)≤1/25: dla j≤4 bez transferu z m=0, przez szereg parzystej Φ oraz momenty I^jf(0), z resztą po stopniu 440; w j=4 dzieli się przez dokładny czynnik t. Dla j=5 po kongruencji (λt)^10 T₅,₂=A+BG₁+CG₁²+DG₂, λ=2/5. Przy fizycznych 0≤uG₁<0,33 i 0≤uG₂<0,13 wystarcza sześć wielomianów Bernsteina (kwadrat w pierwszym argumencie i liniowy drugi); raport obejmuje 2118 współczynników po uwzględnieniu reszty. Koordynator sprawdził algebraiczny współczynnik skali λ^(-10) po podzieleniu przez u⁴=t^10 i rachunki marginesów reszty, nie powtórzył jeszcze pełnego skryptu ani osłon momentów. Nie jest to przebieg oryginalnego rank/two.py. Dla m=2 pozostaje u>1/25, dla pary m=6 nadal górny certyfikat na całej półosi.

### S03 · następny odcinek pełnej theta dla m=2

Dla α=5/2 i u=t^(5/2)∈[1/25,1/10] zgłoszono świeży certyfikat 25 zamkniętych komórek i wszystkich pięciu rozmiarów z użyciem podpisanej kongruencji, nie ekstrapolacji poprzednich sześciu wielomianów. Podana dominacja po podpisach >0,9 daje dolną osłonę T_{j,2}>0,9^j/|det Q_j|², jeżeli wszystkie bloki Q_j są odwracalne i zweryfikowany jest właściwy podpis. Z raportowanych górnych ograniczeń |det Q_j| wynika arytmetycznie podana skala dolnych granic; koordynator nie powtórzył jeszcze wszystkich 125 przedziałów ani założeń o Q_j. Kolejny odcinek: u∈[1/10,1/4]. Nie zmieniono statusu całej pary (6,2).

### S03 · certyfikat przedziałowy [1/10,1/4] dla pełnej theta

Dla α=5/2, m=2 zgłoszono 38 zamkniętych komórek pokrywających wymierne [39/100,29/50] w t i 190 testów w pięciu rzędach. Każda dolnotrójkątna Q ma dokładne współczynniki dwójkowe i niezerowe przekątne. J_j Q_j H_j Q_j^T ma dodatnie przekątne i dominację z zapasem >0,72 po doliczeniu obu reszt, stąd wszystkie jego wartości własne mają część rzeczywistą >0,72, wyznacznik jest dodatni przez pary sprzężone, a jego moduł przekracza 0,72^j. Dodatni kwadrat det Q_j nie zmienia podpisu. Koordynator sprawdził implikację i arytmetykę podanych marginesów, nie przeliczał jeszcze 190 testów. Kolejny odcinek [1/4,1/2] wymaga osłon lokalnych ważnych poza dyskiem szeregu w u. Górna granica m=6 dla pary pozostaje odrębna.

### S03 · pełna theta m=2, odcinek [1/4,1/2]

Raport świeżego rachunku lokalnego dla α=5/2 obejmuje 76 komórek w pięciu segmentach oraz wszystkie j≤5, bez rozwinięcia globalnego poza dyskiem w u. Dla znaku wystarcza ścisła dominacja każdego wiersza po przemnożeniu przez J. Korekta ilościowa: δ_j z raportu to minimum dla wiersza j, nie dla całego bloku. W j=5 nie wolno użyć 0,74^5 jako wspólnego marginesu. Po dodatnim skalowaniu wierszy przez (0,72,0,66,0,64,0,63,0,74) odwrotnościami macierz ma margines >1 na każdym wierszu, stąd poprawna dolna osłona podpisanego wyznacznika przekracza 0,72·0,66·0,64·0,63·0,74/(2,5·10¹¹)² > 2,26·10⁻²⁴. Ta korekta nie zmienia znaku. Do niezależnego odtworzenia pozostaje skrypt i jego osłony analityczne; odcinek >1/2 i górna granica dla pary nie są objęte.

### S03 · nowa osłona dla u≥1/2

Raport s03_a25_m2_u050_100_polytransfer.py (SHA-256 59644a8c3f6e77993f645d9c2ad2abc8fc141748ba258defa9a17fe26dc9721b) używa wielomianów pochodnych pierwszej składowej oraz pełnej reszty względnej <10⁻¹³ dla m=0, j≤5, u≥1/2, następnie przenosi znak na m=2. Przebieg zgłoszono jako CERTIFIED; niezależna kontrola nieukończona. Dodatniość globalna poziomu m=2 wymaga F01 lub dokładnej tożsamości całkowej z kontrolą znaku poza krótkim zakresem Taylora; w osłonie liczbowej sprawdzić czynnik j! lub jawny zapas. Nie utożsamiać odcinkowych marginesów z globalną dodatnią stałą.

### S03 · skorygowany transfer F01

Nieujemność wkładu spoza lokalnego przedziału wymaga F01. Przy ścisłym znaku wszystkich początkowych wrońskianów m=0 na półosi i lokalnej ścisłości w każdym punkcie, dwa transfery dają ścisły znak m=2 na tej samej półosi. Uzupełniono koszt reszty do j! M^j: raport skryptu s03_F01_transfer_correction.py podaje PASS dla poprzednich granic na zwartym u∈[1/2,1]; nie obowiązują one na nieskończoności. Przesłanką pozostaje faktyczny certyfikat wielomianowy m=0; cała S03 niezaliczona.

### S03 · para m=6, początek półosi

Zgłoszono odtworzenie momentów M₁,…,M₆, podpisów wszystkich j≤5 łącznie z 0 i osłony reszt po kongruencji dla 0<t≤1/200. Zakres u≤(1/200)^(5/2) pokrywa początek starego rank/two.py przy u=10⁻⁷ bez zaokrąglenia. Dawnego przebiegu do 1/25 nie wykonano w tej kontroli. Potrzebna kontynuacja dla pary i niezależna reprodukcja; S03 pozostaje otwarte.

### S03 · para m=6, od 10⁻⁷ do 1/25

Zgłoszono niezależną bezpośrednią procedurę (bez transferu m=2 i bez uruchomienia historycznego rank/two.py): wszystkie podpisy j≤5 w 83 z 83 komórek, bez utraty styku z certyfikatem od zera, z deklarowaną resztą pochodnych rzędów 0–8 <10⁻³³. Skrypt s03_a25_pair_m6_eta_004_direct.py, SHA-256 a45f30f5be336859734315ce2e622a9d893fa7cca8a25f0558222c7e5ccfa6fe. Potrzebne niezależne sprawdzenie plików oraz osobny zakres u>1/25.

### S03 · para m=6, [1/25,1/10]

Raport odrębnego przebiegu: 50 zamkniętych komórek po 1/400 na [11/40,2/5] w t, 250/250 testów podpisu, reszty pochodnych 0–8 <10⁻³³ (błędy momentów osobno). Przeliczone dokładnie: (11/40)^5<(1/25)^2, (2/5)^5>(1/10)^2, a [11/40,2/5] nachodzi na poprzednie [1/200,7/25]; styk t=7/25 nie wymaga wspólnej kongruencji. Nie jest to niezależny rerun nowego skryptu ani pokrycie u>1/10.

### S03 · para m=6, [1/10,1/8]

Zgłoszono bezpośredni nowy przebieg na t∈[39/100,11/25]: 20 komórek, 100 testów j≤5, nowe kongruencje, 400 współczynników i reszty pochodnych 0–8 deklarowane <10⁻³³ poza osobno ujętą niepewnością momentów. Sprawdzone dokładnie: (39/100)^5<(1/10)^2, (11/25)^5>(1/8)^2 i 16(77/150)^5<(19/25)^2. Zakres odtwarza styk z poprzednim [11/40,2/5]. Nie uruchomiono tu niezależnie skryptu ani nie zweryfikowano dalszego u.

### S03 · para m=6, [1/8,1/4]

Raport 58/58 komórek na [43/100,23/40] w t, po 1/400, i 290/290 podpisów. Dokładne końce sprawdzone: 64·43^5<100^5 i 16·23^5>40^5; 43/100+58/400=23/40 i styk z poprzednim t≤11/25 jest przykryty. Nowa metoda: lokalne rozwinięcia z dwóch dokładnych składników i przedziałowy transport g,…,g^(5), a szereg u tylko dla inicjalizacji. Deklarowane reszty pochodnych <10⁻⁷⁰, transportu <10⁻⁶⁰. Niezależny rerun i zakres u>1/4 nadal otwarte.

### S03 · para m=6, [1/4,1/2]

Raport 76/76 nowych komórek i 380 testów na [57/100,19/25] w t; dokładnie 57/100+76/400=19/25, (57/100)^5<(1/4)^2 i (19/25)^5>(1/2)^2. Poprzednie pokrycie do 23/40 nachodzi na początek. Poprzednia niepewność momentów nie wystarczała; nowy przebieg deklaruje błąd <6,69·10⁻⁵² i jawny transport z g^(6)=P. Pełny niezależny rerun i u>1/2 pozostają otwarte.

### S03 · para m=6 na nieograniczonym ogonie

Nowy raport bierze y=πe^(4u), E=e^(−3y). Rekurencja wynika z 2t∂t=5u∂u i ∂u y=4y; delegowane sprawdzenie wielomianów rozdziela część E=0 i wszystkie wyrazy E^h, h≥1 dla j≤5, na u≥1/2, y≥23. Zgłoszony najgorszy błąd względny <2·10⁻¹⁴. Transfer F01 jest legalny dla rzędu do pięciu, bo wszystkie przednie wrońskiany są ścisłe na całej półosi od styku, a potrzebne funkcje są całkowalne po kolejnych całkowaniach. Ze zwartym atlasem kandydacko pokrywa całą półoś dla pary; to nie oznacza niezależnego odtworzenia wszystkich artefaktów ani zaliczenia S03.

### S03 · manifest (6,2) dla α=5/2 i r=5

Raport statycznej kontroli: 50 plików, 287 komórek dla pary, 139 dla pełnej sumy, oba ogony od u=1/2 i oba dolne świadki. Zgłoszono poprawienie dolnego świadka pełnej sumy przy u=1/50 poprzez kontrolę rzeczywistego G₁, a dla pary nowy konkretny punkt t=10⁻²⁰ na m=5. F01 jest już zweryfikowanym lematem projektu; dla tego zastosowania trzeba osobno potwierdzić odpowiedni wariant ścisły, regularność i całkowalność oraz niezależnie odtworzyć certyfikaty. Statyczny manifest nie jest takim przebiegiem. Nie zmienia statusu całego S03.

### S03 · ponowne obliczenie dolnych świadków

Raport ponownego wykonania dwóch świadków z nowo obliczonymi momentami oraz osobnym skryptem kontrolnym. Dla pary m=5 t=10⁻²⁰ otrzymano T_(5,5)≈−1,95924·10⁻⁵; niezależny mechanizm graniczny używa g^(8)=−P''' i dodatniego kofaktora rzędu 4. Dla pełnej sumy m=1 u=1/50 bezpośrednia osłona całki daje G₁∈(1,2155;1,2455) i B+C G₁<0. Czynnik w⁻¹⁵ jest dodatni: suma indeksów wierszy i kolumn to 20, minus pięć wspólnych czynników w. F01 wyklucza wcześniejsze poziomy przez zachowanie słabego znaku; nie jest niezbędny do rachunku samych znaków. Pozostają niezależne kontrole certyfikatów górnych.

### S03 · pełna suma α=5/2, m=2, lokalny certyfikat przy zerze

Zgłoszone odtworzenie rang 1–5 na [0,1/25], po naprawie przedziału momentów w teście j≤4: z 0≤ogon≤U trzeba dodać [0,U], nie sam punkt U. Poprawiony przebieg zachował dodatni margines j=2 >0,00111960. Rozwinięcie g=M₂−M₁t+a₀t²/2+a₂t⁷/42+O(t¹²), a₀>0>a₂, daje T₄(0)=0 i T₄(t)/t→−120a₀³a₂>0. Dwa zgłoszone budżety Cauchy’ego mają podane rzędy wielkości (około 1,025·10⁻³⁷ i 1,495·10⁻¹³). To jest tylko lokalny górny certyfikat pełnej sumy; pozostałe przedziały oraz para m=6 wymagają osobnego odtworzenia.

### S03 · trzy środkowe przedziały pełnej sumy α=5/2

Raport ponownego uruchomienia 25+38+76=139 komórek, po 5 podpisów na komórkę (695 testów), dla pełnej sumy m=2. Zgodność podpisów (+,−,−,+,+) wymaga oprócz dominacji zachowania znaków przekątnych w kongruencji względem części odniesienia. Nakładki podano w zmiennej t; przeliczenie na u=t^(5/2) nie zmienia porządku. W pierwszym teście osłona 2⁻⁸⁰ wymaga ostrzejszego ograniczenia |g|<2¹⁴ zamiast przytoczonego |g|<2²²; zgłoszono ponowne sprawdzenie wszystkich pochodnych do 8. W dwóch kopiach testowych ogony dodano jako [0,U_j]; obie ponownie przeszły. Pozostał górny odcinek u≥1/2 i niezależna kontrola górnego certyfikatu pary.

### S03 · nieograniczony ogon pełnej sumy α=5/2 i wniosek o minimum

Oryginalny test i oddzielny weryfikator zgłosiły pomyślny przebieg dla j≤5, m=0, u≥1/2. Normalizacja zachowuje znak; względny błąd od drugiego składnika i całego ogona n≥3 jest <10⁻¹³. Sprawdzono rekurencję używając 2t∂t=5u∂u; majoranta dla n≥3 to szereg geometryczny po n (iloraz ≤(4/3)^20e^(−7·23)<1/2 dla wszystkich użytych stopni), a teleskopowanie kolumn uwzględnia wpisy mieszane. Dwa zastosowania F01 dla t≥2^(−2/5) przenoszą ścisły znak z m=0 do m=2; odcinek styku należy do obu zakresów. Po złożeniu z [0,1/25], [1/25,1/2] i wcześniej odtworzonym dolnym świadkiem m=1, pełna suma ma minimalną wartość m=2 dla α=5/2 i r=5. Nie oznacza to zaliczenia całej pary (6,2) ani całego zadania S03. Dane obliczeniowe trzeba zachować z logami do audytu publikacyjnego.

### S03 · początkowy certyfikat pary α=5/2, r=5, m=6

Raport odtwarza wszystkie rzędy j≤5 dla 0≤t≤1/200, również brzeg i kierunkowe przedziały ogonów momentów. Lokalne rozwinięcie w F01 przy t=0 wymaga tylko reszty o(h^(j−1)); silniejsza O(h^j) nie została tu wykazana. Lokalny certyfikat jest bezpośredni i nie potrzebuje F01 do swego dowodu. Następny przedział zaczyna się dokładnie w t=1/200; jeszcze go nie uruchomiono w tej recenzji.

### S03 · drugi certyfikat pary α=5/2, m=6

Na [1/200,7/25] raportuje się 83/83 komórek, 415 znaków i niezależną kontrolę osłon oraz obu styków. Inkluzja M_panel+[-2⁻⁶⁰,2⁻⁶⁰]+[0,2⁻¹⁰⁴] mieści się w szerszych przedziałach skryptu, a osłona ogona daje 2exp(−70)/59<2⁻¹⁰⁴. Podpisy wszystkich j≤5 przeszły; następny zakres zaczyna się w 11/40<7/25. Sam jego styk nie zalicza dalszych komórek; para jako całość jeszcze nie jest zamknięta.

### S03 · dwa kolejne odcinki pary α=5/2, m=6

Zgłoszono ponowne wykonanie 50/50 komórek na [11/40,2/5] i 20/20 na [39/100,11/25], łącznie 350/350 znaków. Zakładka tych odcinków to [39/100,2/5]; poprzednia [11/40,7/25], następna [43/100,11/25]. Uwzględniono dodatni ogon sześciu momentów jako przedział, reszty pochodnych do 8 oraz wyznaczniki kongruencji. Nie uruchomiono w tej recenzji dwóch ostatnich zwartych odcinków ani nieskończonego ogona pary.

### S03 · ostatnie dwa zwarte odcinki pary α=5/2, m=6

Zgłoszono odtworzenie 58 i 76 komórek na [43/100,23/40] i [57/100,19/25], wszystkich 670 podpisów rang 1–5. Zakładka [57/100,23/40] zawiera t dla u=1/4; dokładne (303/400)^5<(1/2)^2<(19/25)^5 umieszcza styk u=1/2 wewnątrz ostatniej komórki. Z poprzednimi przedziałami daje to zwarte pokrycie od zera do styku. Sam styk nie rozstrzyga nieograniczonego ogona; minimalność 6 dla pary jeszcze niezaliczona w tym odtworzeniu.

### S03 · nieograniczony ogon pary i dokładne minima (6,2)

Dla u≥1/2 i y=πe^(4u)>23 niezależny raport odtwarza dokładne testy wielomianowe dla wszystkich j≤5 przy m=0. Rekurencja do k=8 zachowuje zarówno P_k(u,y), jak i 4e^(−3y)P_k(u,4y); kontrola mieszanych wyrazów przy e^(−69)<2⁻⁹⁹ daje koszt względny <10⁻¹³. Sześć kolejnych zastosowań F01 zachowuje ścisłość na półosi od t₀=2^(−2/5). Dokładne 4·303⁵<400⁵ i 4·19⁵>25⁵ potwierdzają styk wewnątrz ostatniej komórki. Razem ze zwartymi certyfikatami i dolnymi świadkami porażki pary przy m=5 i pełnej sumy przy m=1 daje to minima 6 i 2 dla α=5/2, r=5. Różnica wynosi cztery dla tego przykładu; nie jest to twierdzenie dla α=1 ani dla wszystkich rzędów. Pozostałe przykłady S03 nadal otwarte.

### S03 · α=4, r=4: własny certyfikat zamiast pmiddle

Raport uzyskuje ścisły znak wszystkich j≤4 dla pary przy m=0 na całym u=t⁴≥1/5. Dokładna osłona wyrazów mieszanych jest <1/90 osłony pierwszego składnika; elementarne u≤y/32 ma zapas, bo minimum πe^(4u)/u to 4πe>32. Cała półprosta pozwala trzykrotnie zastosować F01 i uzyskać m=3 od t=5^(−1/4), z oboma badanymi stykami. Źródłowy pmiddle.py nie uzyskał nowego PASS (brak python-flint). Nie zaliczono u<1/5 ani całego przykładu (3,0).

### S03 · α=4, r=4: górna osłona przy zerze

Raport odtwarzający certyfikat dla pary m=3 na 0≤u=t⁴≤1/5 zgłasza 134 zamknięte komórki i 536 ścisłych podpisów wszystkich j≤4 (również przy t=0). Trzy momenty liczono z symetryczną osłoną błędu paneli i jednostronną dodatnią osłoną ogona. Styk t=5^(−1/4) znajduje się ściśle w komórce [66/100,67/100], a oba certyfikaty zachowują tam ścisłości. Razem z poprzednim półnieskończonym zakresem daje pokrycie dla górnego świadka m≤3 pary; nie rozstrzyga minimalności ani wartości pełnej theta.

### S03 · dokładne minimum pary przy α=4, r=4

Dla P(t)=Φ₁₂(t⁴)=a₀+a₁t⁴+O(t⁸) podpisany Hankel z I²P w zerze ma wyznacznik czwartego rzędu −24a₀³a₁. Oba momenty znikają z wyznacznika przez rozwinięcie po ostatnim wierszu. Sprawdzenie wymierne przez wzór Machina i szereg wykładniczy potwierdza a₀>0, a₁>0 (a₁ ok. 8,265·10⁻⁸); błędny znak pozostaje dla małych dodatnich rozdzielonych węzłów. F01 wyklucza także m=0,1, bo z nich doszlibyśmy do m=2 zachowując znak. Dwa górne certyfikaty m=3 dają z tym dokładnie m=3 dla pary. Pełna theta w tym przykładzie nadal niezaliczona.

### S03 · pełna theta przy α=4, r=4 bez całkowania na 0≤u≤1/5

Parzystość Φ daje Φ(t⁴)=a₀+a₂t⁸+…, więc T₂,T₃,T₄ są dokładnie zerowe przy t=0. Sprawdzono wiodące współczynniki podpisanych determinantów: −56a₀a₂, 18816a₀a₂², −63221760a₀a₂³ przy potęgach t⁶,t¹⁰,t¹². Raport wyłącza te potęgi, a znak reszty na z=t⁸∈[0,1/25] kontroluje przedziałowym certyfikatem Bernsteina, zachowując pełny ogon n≥25 przez osobną osłonę Cauchy’ego. Dodatniość jest ścisła dla t>0, również na styku u=1/5; przy zerze wystarcza słaby warunek brzegowy. To nie jest jeszcze minimum 0 na całej półosi; pozostaje niezależna kontrola u≥1/5.

### S03 · pełna theta na nieograniczonym odcinku i dokładna para (3,0)

Dla α=4, r=4 i u=t⁴≥1/5 pełne podpisane wyznaczniki przy m=0 rozłożono przez dokładną rekurencję Pᵢ=(t^i f^(i))/A składnika. Osłona głównego wyznacznika w przesuniętych zmiennych u−1/5, y−699/100 ma nieujemne współczynniki; rzeczywisty punkt styku spełnia y=πe^(4/5)>699/100, ale y<7. Wielomianowe rozwinięcie mieszane n=2,3 oraz analityczna kontrola całego n≥4, z zachowaniem czynnika 5^[j(j−1)], dają łączny koszt <1/10 głównej osłony dla wszystkich j≤4. Styk jest ścisły i pokrywa się z certyfikatem przy zerze. Minimalna liczba całkowań wynosi **3 dla pary, 0 dla pełnej theta**; para używa poprzedniego ścisłego dolnego świadka przy m=2. Przykład α=4, r=4 jest zamknięty; twierdzenia dla α=1, asymptotyka oraz inne przykłady nie wynikają z niego.

### S03 · mapa świadectw dla α=3/2, r=100

Alfa X, równanie hundred10, deklaruje (201,120) dla I^m po podstawieniu t^(3/2), nie przed podstawieniem. Wymagane są: ujemny T_(100,119) pełnej theta przy t=7/128, górne pokrycie dla pełnej theta przy m=120, ujemny T_(100,200) pary przy t=0, górne pokrycie dla pary przy m=201. Górne pokrycia wymagają wszystkich rang j≤100 na całej półosi. Zidentyfikowano historyczne half/high.py, h100.txt, pair.py, lp3h.txt, runpair100.py, pp100.txt. Liczby zaakceptowanych komórek w starym logu nie rozliczają nieograniczonego ogona. Nie przypisano żadnemu z czterech świadectw świeżego zaliczenia; dolny pełnej jest w toku.

## 19 grudnia, 09:30 CET — S03, pierwszy dolny świadek α=3/2,r=100

Sprawdzano T₁₀₀,₁₁₉[pełna theta](7/128)<0. Rachunek w 200 i 320 cyfrach na środkach źródłowych przedziałów daje ujemny setny podpisany iloraz, ale bez ścisłego certyfikatu. W oddzielnej próbie z bezpośrednimi momentami i pochodnymi pierwszych 14 ilorazów rozstrzyga znak; 15. ma osłonę [−3,626884·10⁻¹⁸³, 5,592170·10⁻¹⁸³]. Zawiera zero, zatem nie dowodzi żadnego znaku tego ilorazu ani setnego. Następna próba: stała kongruencja / zmiana skali i walidacja całej reszty. Nie zaliczono dolnego świadka ani żadnego z pozostałych trzech.

## 19 grudnia, 09:50 CET — S03, ścisły dolny świadek pełnej theta

Dla α=3/2,r=100: T₁₀₀,₁₁₉[Φ(t^(3/2))](7/128)<−10^(−4943). Przy F01 jest to m_pełna(100)≥120. W niezależnej od archiwalnych momentów reprodukcji uzyskano 119 momentów i 80 pochodnych; użyto 32 paneli Clenshawa–Curtisa, analitycznej i kierunkowej kontroli obu rzeczywistych ogonów oraz 1200 próbek Cauchy’ego z kontrolą aliasingu dla pochodnych. Po stałej dolnotrójkątnej kongruencji walidator sprawdził całkowitoliczbowo margines każdego wiersza >399/400. Wtedy Gershgorin na wszystkich początkowych blokach po przemnożeniu wierszy przez docelowe znaki daje żądane znaki 1…99 i przeciwny znak przy 100. Sprawdzono również dolną osłonę modułu samego wyznacznika. Koordynator niezależnie uruchomił kontrolę osłon i dokładny walidator na zapisanych przedziałach. Otwarty górny świadek m=120 pełnej oraz dolny/górny pary m=200/201.

## 19 grudnia, 10:10 CET — S03, dolny świadek pary

Dla α=3/2,r=100,m=200,t=0: T₁₀₀,₂₀₀[Φ₁₂(t^(3/2))](0)<−10^(−22689). Podstawienie t=s² daje 199 potrzebnych momentów M₂,…,M₂₀₀, z osobnymi całkami obu składników i dwoma kierunkowymi ogonami. W 10 pierwszych panelach pierwotnie brakowało M₂₀₀, co uzupełnia niezależny rachunek tych samych paneli. Dokładna kongruencja i dominacja >999/1000 we wszystkich 100 wierszach zostały ponownie sprawdzone na zapisanych przedziałach; z F01 wynika m_para≥201. Brak górnych świadectw dla m_para=201 i m_pełna=120.

## 19 grudnia, 10:30 CET — S03, początek górnego świadectwa

Otwarta próba górnego świadectwa pełnej theta α=3/2,r=100,m=120: nie odebrano jeszcze kompletnego wyniku z niezależnym odtworzonym zakresem komórek. W momencie sprawdzenia rozmowa nadal generowała. Żadnego pokrycia górnego nie zaliczono; dwa dolne progi pozostają odtworzone.

## 19 grudnia, 10:50 CET — S03, górny m=120 bez kompletnych danych

Przebieg zgłosił początek raportu o wszystkich 100 znakach w t=0 oraz na krótkim pierwszym odcinku, ale nie ma jeszcze kompletnej odpowiedzi z końcem tego odcinka ani pliku/logu pozwalającego niezależnie sprawdzić przedziały. Wysłano prośbę o odzyskanie krótkiego, dokładnego raportu; rozmowa przyjęła prośbę i rozpoczęła generowanie. Nie zaliczono ani punktu, ani żadnej komórki.

## 19 grudnia, 11:10 CET — S03, kontynuacja po limicie

Poprzednia rozmowa pokazała komunikat o maksymalnej długości i nie zachowała kompletnego raportu górnego. W tym samym projekcie uruchomiono pojedynczą kontynuację toru E z przekazaniem dwóch już sprawdzonych dolnych świadków, przypiętego źródła i otwartych certyfikatów. Pierwsze zadanie zawężono do literalnego punktu t=0 dla pełnej theta m=120, bez przypisywania znaku pozostałym komórkom ani grodzenia całej półosi. Poprzednią rozmowę pozostawiono jako archiwum.

**S03/R, 19 XII, 11:30.** W t=0, α=3/2, pełna theta m=120: parzystość Φ daje dokładne zera pochodnych f, gdy rząd nie jest wielokrotnością 3. Znak j=1 wynika z dodatniości składników. Dla j=2 kryterium to 119 J_119²>118 J_118 J_120. Próba przedziałowa toru E zgłosiła iloraz [1.00333313,1.01039703], lecz nie rozstrzygnęła j=3; log nie był jeszcze odtworzony przez koordynatora. To nie jest górny certyfikat.

**S03/R, 19 XII, 11:50.** Niezależny replay 72×48 przedziałowej kwadratury od zera, z dokładnie izolowanymi węzłami, kontrolą rzeczywistego nieskończonego ogona i całkowitoliczbowym wyznacznikiem, odtworzył podpisane dodatnie znaki j=3,4,5 w t=0 (α=3/2, pełna theta, m=120). Marginesy wobec dodatniego iloczynu przekątnej: odpowiednio >2^−21, >2^−40, >2^−64. Z tych samych momentów odtworzono dokładną kontrolę j=2; j=1 wynika analitycznie. Żaden wniosek o j≥6 ani t>0.

**S03/R, 19 XII, 12:10.** Dla α=3/2, pełnej theta i m=120 odtworzono momenty J_98…J_120 od zera oraz dokładną trójkątną kongruencję: wszystkie wiersze macierzy wymiaru 12 mają podpisany zapas dominacji >9/10. Każdy wiodący blok zachowuje tę dominację i ma podpisany wyznacznik >0 w t=0 (homotopia do podpisanej przekątnej bez utraty nieosobliwości). To rozszerza kontrolę w zerze do j=12, nie pokrywa j≥13 ani dodatnich t.

**S03/R, 19 XII, 12:30.** W pełnej theta dla α=3/2, m=120, t=0 niezależnie odtworzono 79 momentów J_42…J_120 ze ścisłymi osłonami i kongruencję wymiaru 40. Każdy z prefiksów j=13…40 ma prawidłowy znak, a minimalny znormalizowany margines pełnego wymiaru jest >1−2^−299. Następny niepokryty rozmiar to j=41; przy j=61 wchodzi dokładne f(0), a od kolejnych rzędów również pochodne. Wynik nie przenosi znaku na dodatnie t.

**S03/R, 19 XII, 12:50.** Dla pełnej theta α=3/2, m=120 odtworzono wszystkie 120 momentów i osobno Φ(0) z pełnym ogonem. Przy j=61 ostatni element ma indeks k=120 i jest Φ(0), nie momentem. Dokładna kongruencja i podpisana dominacja w każdym prefiksie j=41…61 mają właściwe znaki; poprzednie pakiety certyfikują j≤40. Nie ustalano j≥62 ani t>0, a więc nie potwierdzono jeszcze górnej granicy na półosi.

**S03/R, 19 XII, 13:10.** Dla t=0, α=3/2, m=120 pełnej theta, odtworzono ścisłe znaki j=62…80. Źródłowe 120 momentów i Φ(0) są identyczne z przedziałami z niezależnego replayu j=41…61. Pochodne przeliczono ponownie metodą Stirlinga–Toucharda i zweryfikowano ich zawieranie w przedziałach generatora; pozostałe 26 z 39 indeksów pochodnych zeruje dokładnie parzystość Φ. Wpis powyżej k=119 ma czynnik (−1)^(k−120). Ścisły błąd ogona pochodnych <2^−1950; zapas dominacji macierzy 80 >1−2^−299. Nie ma wyniku dla j≥81 ani t>0.

**S03/R, 19 XII, 13:30. Punkt t=0 zamknięty, górne świadectwo nadal otwarte.** Przy α=3/2, pełnej theta i m=120 podpisane wyznaczniki w t=0 są ściśle dodatnie dla wszystkich 1≤j≤100. Dla j=81…100 niezależnie odtworzono 27 przedziałów pochodnych metodą Stirlinga–Toucharda i 52 zera z parzystości, przy zgodności wszystkich 120 momentów oraz Φ(0) z wcześniejszym niezależnym odtworzeniem. Dla indeksów k=120…198 zastosowano znak (−1)^(k−120), a błąd pochodnych całej theta <2^−4400. Walidator potwierdził wszystkie 20 prefiksów i margines przekątniowy >9/10, także po wygenerowaniu kongruencji od nowa. To wyłącznie punkt t=0; do m=120 jako minimum brakuje osłony dodatnich t. Górny dowód dla pary pozostaje otwarty.

**S03/R, 19 XII, 13:50.** Od domkniętego t=0 do jawnego dodatniego odcinka: wszystkie podpisane wyznaczniki j≤100 dla pełnej theta α=3/2 po 120 całkowaniach są ściśle dodatnie na [0,2^−1375]. W tej samej Q kontrola S′(0) zachowuje kompensację i daje normę wierszową <2^9; osłona Cauchy’ego dla reszty drugiego rzędu (bez analogicznej kompensacji) daje <2^2749 t². Oba niezależne rachunki całkowitoliczbowe potwierdziły pozostały margines >0,563707 na całym przedziale. To nie jest praktyczny krok siatki ani górny certyfikat na półosi; następne podejście ma osłaniać wyższe, już skonjugowane współczynniki lub odtworzyć komórkę archiwalną z nową bazą.

**S03/R, 19 XII, 14:10.** Przy pełnej theta α=3/2, m=120, potwierdzono ścisły znak wszystkich prefiksów j≤100 na [0,1/512]. W osłonach 44 wyższych pochodnych najpierw wykonano dokładną kongruencję, zachowując kompensację, dopiero potem sumowano moduły; ogon Taylorowski skontrolowano osobno. Margines podpisanej dominacji pozostaje >0,328530. Granica 1/256 nie przechodzi tym samym skalarno-normowym budżetem przy stałej Q, co nie dowodzi zmiany znaku. Następna komórka wymaga przesuniętej bazy. Półprosta i górny dowód dla pary nadal otwarte.

### 2026-12-19 16:30 CET — S03 pełna theta α=3/2, r=100, m=120

Niezależnie odtworzony certyfikat znaków wszystkich początkowych wyznaczników 1≤j≤100 na [1/32,25/256] obejmuje 17 komórek, 18 dokładnych styków (w tym brzegi) i najmniejszy dolny margines >0,191367452. Jeżeli H_j jest literalną macierzą, certyfikat daje (−1)^{j(j−1)/2} det H_j(t)>0 na każdym z tych odcinków. Dane wejściowe używają uprzednio skontrolowanych 120 ścisłych przedziałów momentów pełnego szeregu (z kierunkowym zaokrągleniem mpmath.iv). Nowe pochodne 179–258 odtworzono niezależnie formułą Toucharda/Stirlinga, nowe współczynniki źródłowe 101–180 osobnym rachunkiem całkowitym. Pełne odtworzenie GMP wszystkich przesuniętych współczynników 17 komórek jest zgodne bajt w bajt, a wszystkie budżety wymierne oraz styki przeszły. Na dysku |t|≤1/2 zachowano osłonę pełnej analitycznej theta <2³⁰; dodatni margines obejmuje rzeczywisty nieskończony ogon, nie sam wielomian. Z poprzednim [0,1/32] daje [0,25/256]. Nie uznajemy jeszcze innego zgłoszonego rozszerzenia ani wyniku dla całej półosi.

S03/R: po 25/256 sprawdzono 12 kolejnych komórek do 71/512, jednym zestawem źródłowych przedziałów. Wszystkie 12 wymiernych budżetów i 13 styków przeszły kontrolę; minimalny margines przekracza 0,250715265347. Wszystkie współczynniki przesuniętych przedziałów odtworzono GMP, zgodność wyjść bajt w bajt. Odrzucona próba [71/512,9/64] nie jest ujemnym wyznacznikiem: nie przeszedł jej ówczesny budżet błędu.

S03/R: po 71/512 odtworzono trzy domknięte komórki ze wspólną bazą Q37 i środkiem 143/1024. Jacobi i oszacowanie pełnej nieskończonej sumy Gaussa dają na |t|≤1/2 normę <2^18; użyto ostrożniej 2^23 i dokładnej rzadkości 3|q. Sprawdzono trzy wymierne budżety oraz dwa styki; minimalny margines >0,211218820695. GMP odtworzył 25/25 norm i centralny margines; pełne odziedziczone dane i 181 norm źródłowych zgodne z uprzednio sprawdzonymi. Dalszy pakiet przelicza się oddzielnie. Nie wnioskujemy minimum z samego zwartego przedziału.

S03/R: jawna majoranta 2^18 i rzadkość pochodnych, nowe bazy Q38 i Q39, budżety wymierne, dokładne styki 148/1024 i 149/1024, 50/50 współczynników i oba środki niezależnie odtworzone. Źródło 120 momentów, 259 pochodnych oraz wszystkich 181 norm początkowych zgodne z wcześniejszym sprawdzonym pakietem. Dalsze niezaliczenie [9541/65536,9542/65536] jest brakiem osłony przy tej bazie, nie ujemnym wyznacznikiem.

S03/R: majoranta pełnej theta na |t|≤1/2 <2^10 przez 23 wymierne pasy i jawny nieskończony ogon. Zgodne wszystkie odziedziczone przedziały i normy, baza Q39, 25 norm i środek są identyczne z uprzednio niezależnie odtworzonymi. Sprawdzono trzy nowe komórki [9541/65536,9621/65536] wraz ze stykami, a także 14 wysokich pochodnych niezależnym rachunkiem Toucharda. Minimalny ścisły margines >0,006426104027. Dalsza odrzucona komórka to przeszkoda budżetu, nie kontrprzykład.

S03/R – drugi koniec półosi: podstawienie s=(w^(3/2)+v)^(2/3) utrzymuje argument pełnej theta w sektorze z Re X≥x/2. Czynnik e^x dla 120 całkowań ma na dysku 1/(1000b) względną osłonę <2^1200 (górna suma wszystkich wag n^−236 i dolna pierwsza waga na [1/x,2/x]). Centrowanie i skalowanie przez √(x″) daje błąd względem e^(-ζ²/2) <2^−31000 na |ζ|≤128; Cauchy i moniczna kongruencja Hermite’a zachowują wszystkie podpisane prefiksy j≤100. Analiza i dokładny odtworzony rachunek potwierdzają jawny, bardzo zachowawczy próg 1000; wynik niezależny od danych kwadratury przy zerze.

S03/R: dla t≥39 względny koszt amplitudy <2^8 na tym samym dysku zespolonym, dzięki porównaniu pełnej sumy przez n^−236 z dodatnim odcinkiem pierwszej wagi. Ucięta Gamma ma co najmniej połowę masy przez Markowa. Cauchy na dysku 14 i znormalizowane Hermite’y (normy l1 <2^12) dają błąd wiersza <1/16 i poprawny podpis wszystkich prefiksów. Bez użycia danych przy zerze; nie obejmuje całej półosi.

### S03/R: `t≥27/4` dla pełnej theta, `α=3/2,m=120,j≤100`
Zamiast osobnej kontroli 199 pochodnych: dokładna funkcja tworząca `e^(−su) H(s+u)` po kongruencji Hermite’a, gdzie `H=A exp(−D)` i `D` ma zera współczynników rzędów 0–2. Wiersz błędu ≤ `100 ||H−1||₂₀ < 3/4`. Dla zespolonego dysku zachowana pełna theta; `Σ n^(−236)<2`, względna amplituda <256; przejście od iloczynów silni do wagi 20 i zachowanie znaku przez odwracalną homotopię sprawdzone niezależnie. Wszystkie wymierne porównania i log odtworzone. Nie ma wniosku dla `(9621/65536,27/4)`, nie ustala to minimum.

### S03/R: ścisła dodatniość od `t=15/4`
Dokładny ogon fazy stopni ≥3 z rozwinięcia `exp(4((t+h)^(3/2)−t^(3/2)))` zastępuje osłonę Cauchy'ego `2x`. Na dysku promienia `1/(100b)` pełna względna amplituda <13 dzięki pełnej sumie `Σ n^(−236)<236/235` oraz dolnemu odcięciu gamma z Chernoffem. `sqrt(x)>3490000` i dokładny wierszowy budżet <4/5. Kowariancja i homotopia znaku jak przy `27/4`. Poprawiono nieścisłe zaokrąglenie osłony amplitudy na `<0.007454129`; próg wynika z dokładnych ułamków, bez zmiany. Otwarte `(9621/65536,15/4)`.

### S03/R: od `43/16` bez czynnika 100
Dla ustalonych `i,k` podstawienie `a=i−n`, `j=i+k−2a` wyznacza różne składniki dwumianu. Suma jest ≤`99^(k/2) 2^k`, więc norma wiersza ≤`||B_t−1||₂₀`, zamiast `100 ||B_t−1||₂₀`. Dla `t≥43/16` dokładna osłona amplitudy `<3/4` w ważonej normie, reszty fazy `<3/25`; łączny błąd `<87/88`. Pełny nieskończony ogon zachowany. Niezależna kontrola tożsamości, dysku, osłon gamma, monotoniczności majorant i rzeczywistego logu. Porażka testu przy `21/8` dotyczy tylko tej konkretnej majoranty. Środek nadal otwarty.

### S03/R: punkt `t=1` w luce środkowej
Utrzymano pełną theta (`α=3/2,m=120,j≤100`). Po dodatnim skalowaniu `λ=6πe⁴` i pierwszą wagą: 120 momentów (40 paneli, dokładność Gaussa-Legendre'a do stopnia 575, osobno węzły osłonięte nawiasami), 79 pochodnych (przedziałowy formalny szereg wykładniczy). Każdy ogon theta, całki i kwadratury dodany jawnie. Przedziałowo odtworzono 199 wejść, a odrębna całkowitoliczbowa kongruencja daje ścisłą dominację dla wszystkich 100 prefiksów z marginesem >`1−10⁻¹²` w przeskalowanej macierzy. Zły znak z wcześniejszego pilota nie jest świadkiem; nie potwierdził się w ścisłym rachunku. Punkt nie rozstrzyga znaków na innych częściach luki.

### S03/R: ścisłe otoczenie t=1, pełna theta, α=3/2, m=120
Normalizacja i dyadyczna dolnotrójkątna kongruencja Q są zamrożone w t=1. Z tożsamości h'_k=−λ h_(k+1) dostajemy 136 jawnych wyrazów transportu; 136 nowych pochodnych f rzędu 79–214 odtworzono dla n=1,2,3 z ogonem n≥4 ograniczonym metodą Cauchy'ego. Użyto uprzednio odtworzonych 199 przedziałów t=1 o identycznym SHA256. Ustalone kontrolki macierzowe dotyczą wszystkich podpisanych minorów wiodących, a nie tylko pełnego rozmiaru. Na zespolonym dysku |z−1|≤1/20 osłona normy wierszowej jest <2^1007; dotyczy tylko reszty po 136 wyrazach. Dla |t−1|≤1/3800 ścisły końcowy zapas po odjęciu jawnych norm i reszty jest >1/20. Pokrycie: `[0,9621/65536] ∪ [3799/3800,3801/3800] ∪ [43/16,+∞)`. Nie stanowi to jeszcze dowodu m(100)=120.

### S03/R: pięć stykających się komórek wokół t=1
Dla pełnej theta, α=3/2 i m=120, cztery nowe środki `t=1+k/4096` dla `k∈{−4,−2,2,4}`, każdy z promieniem 1/4096. Przy wcześniejszej centralnej komórce dają łącznie `[4091/4096,4101/4096]` dla wszystkich j≤100. Po skorelowanym transporcie 200 wyrazów w podstawie Hankla wykonuje się nową odwracalną kongruencję dolnotrójkątną w każdym środku. Rzeczywiste przedziały dla π i e⁴ są użyte przed kongruencją; z `p≤200` jawnie liczy się przesunięte stopnie 0–6, a wyższe osłania `||V_p||∞<2^(p+1)`. 64 nowe pochodne f (215–278) obejmują resztę n≥4 przez Cauchy'ego. Wszystkie cztery zapasy końcowe >0,13; sam koszt pierwszego stopnia ogranicza zasięg stałej bazy, nie jest kontrprzykładem. Pokrycie z pozostałymi certyfikatami to `[0,9621/65536] ∪ [4091/4096,4101/4096] ∪ [43/16,∞)`. Minimum nieudowodnione.

### S03/R: osobny ścisły certyfikat t=1/2 dla wszystkich j≤100
Dla pełnej theta przy α=3/2, m=120 wyprowadzono i niezależnie odtworzono 120 znormalizowanych całek ogonowych i 79 pochodnych w t=1/2, bez dziedziczenia danych t=1. Dla każdego momentu: 288 węzłów Legendre'a z dyadycznymi nawiasami, 50 paneli, błąd kwadratury <2^−1100, dodatni rzeczywisty ogon <2^−4000, osobny wkład n≥9 <2^−1180. Dla pochodnych: osiem składników i kontrola nieskończonego ogona metodą Cauchy'ego <2^−680. Kongruencja trójkątna sprawdzona dokładnie na liczbach całkowitych; ścisły podpis wszystkich minorów j=1,…,100, z najniższym marginesem >1−2^−200. Pokrycie: `[0,9621/65536] ∪ {1/2} ∪ [4091/4096,4101/4096] ∪ [43/16,∞)`. Punkt nie certyfikuje żadnego przedziału i nie rozstrzyga minimum.

### S03/R: ruchoma baza i otoczenie t=1/2
Wszystkie podpisane minory wiodące j≤100 dla pełnej theta, α=3/2, m=120 są dodatnie na `[239/480,241/480]`. Po zamrożeniu normalizacji w t₀=1/2 użyto `R(x)=I+xT`, `x=λ(t−t₀)`. Dolnotrójkątne T zbudowane z dokładnych dyadycznych środków w S₁ pozwala skasować dominujący liniowy składnik przez `TJ+JTᵀ=S₁°`, z resztą pierwszego stopnia <2^−300. Osobno rozliczono dwa następne współczynniki, stopnie 4–302 i kompletną resztę analityczną po stopniu 300, korzystając z 300 nowych pochodnych z nieskończonym ogonem theta. Użycie rzeczywistych osłon `a=||T||∞`, `b=||Tᵀ||∞` zamiast dwóch granic 5 daje promień 1/480 z zapasem >3/50. Pokrycie `[0,9621/65536] ∪ [239/480,241/480] ∪ [4091/4096,4101/4096] ∪ [43/16,∞)`. Minimum nadal otwarte.

### S03/R — pełna theta w otoczeniu t=2, 19 XII

Dla \(\alpha=3/2, m=120\), niezależnie od pakietów dla \(t=1/2\) i \(t=1\), odtworzono 512 dodatnich węzłów i wag Gaussa–Laguerre’a, 120 momentów, wszystkie pochodne potrzebne do \(h_{358}\), dokładne normy i test znaku. Błąd rzeczywistej kwadratury osłonięto przez wielomian Taylora stopnia 1023 (z czynnikiem \(v^{q-1}\)) i osobne ogony powyżej 4096; pełny ogon theta \(n\ge2\) jest zawarty w przedziałach. Na danych odtworzonych od podstaw sprawdzono niższy trójkąt \(Q\) i osobno propozycję \(Q\) wygenerowaną z dyadycznych środków. Obie dają dodatni podpis wszystkich 100 prefiksów i margines po ruchomym przekształceniu \(>4/5\) na \([1.99999999,2.00000001]\). Pierwszy stopień perturbacji jest ograniczony osobno; budżet stopnia drugiego zawiera \(TS(0)T^{\mathsf T}\). Ocenianego promienia nie należy mylić z granicą dodatniości. Pokrycie pozostaje rozłączne: \([0,9621/65536]\cup[239/480,241/480]\cup[4091/4096,4101/4096]\cup[2-10^{-8},2+10^{-8}]\cup[43/16,\infty)\). Nie ustalono globalnego minimum przy \(r=100\).

### S03/R — ścisłe rozszerzenie pojedynczego przedziału przy t=2, 19 XII

Przy \(\alpha=3/2,m=120\) zweryfikowano wszystkie \(1\le j\le100\) na \(2\pm 45/10^9\), tj. promień 4,5 razy większy niż w pakiecie bazowym. Jest to nadal mały przedział, nie domknięcie żadnej z czterech głównych luk. Dolny świadek \(m=119\) pozostaje bez zmian.

Niech \(z=\lambda(t-2),\ A(z)=e^zf(2+z/\lambda)/f_*\), gdzie \(f_*\) to wartość pierwszej wagi w \(2\). Mamy \(|A|<2\) na \(|z|\le240\): dla \(s=z/\lambda,\ u=(2+s)^{3/2},\delta=4(u-u_0)\) korzystamy z \(|s|\le 3/25000,\ 250000<x<258000\). Na tym dysku \(|u'|<2.13,\ |\delta''|<3\), więc \(|u-u_0|<1/3000,\ x|\delta-z/x|\le E<.006\), gdzie \(E=258000(3/2)(3/25000)^2\). Ponieważ \(x|\delta|\le b=240.006\), dokładne \(X=xe^\delta\) daje \(|X-x-z|\le E+b^2/[2(250000-b)]<1/8\) oraz \(|X-x|<241\). Znormalizowana amplituda pierwszego składnika ma moduł mniejszy od \((1001/1000)^3\), z trzech czynników \(e^{u-u_0},X/x,(2X-3)/(2x-3)\). Dla \(n\ge2\) względna amplituda jest ograniczona przez \(2n^4e^{-(n^2-1)\Re X}\); używając \(n^4\le16^{n-1}, n^2-1\ge3(n-1),\Re X>4\), suma jest mniejsza od \(2/255<1/100\). Wspólnie z \(e^{1/8}<8/7\) dostajemy żądaną osłonę.

W \(S^{(161)}\) wszystkie indeksy wejściowe są \(\ge120\). Dla \(P_i(v)=\sum_aQ_{ia}v^a\), dokładny element to \(e^{-z}P_i(1-D)P_j(1-D)(D-1)^{41}A(z)\). Łączny stopień operatora nie przekracza 239. W dysku Cauchy’ego o promieniu \(R=240-\rho\), dla \(|z|\le\rho\le1/10\), suma współczynników ważona \(d!/R^d\) jest ograniczona przez \(\|Q\|_\infty^2\int_0^\infty e^{-s}(1+s/R)^{239}ds\) na wpis, stąd norma wierszowa po uwzględnieniu \(2e^\rho\) jest mniejsza od \(2^{1474}\). Użyto dokładnie sprawdzonego \(\|Q\|_\infty<2^{729}\), \(e^\rho<8/7\) oraz \(R/(R-239)\le 240/(1-\rho)\). Ruchoma kongruencja ma \(\|T\|_\infty,\|T^{\mathsf T}\|_\infty\le2\). Dokładne normy z pakietu bazowego dają przy \(\rho=1/10\) budżet wielomianowy \(<0.134\), a reszta \((1+2\rho)^2\,2^{1474}\rho^{161}/161!<10^{-4}\). Margines po perturbacji przekracza \(4/5\); \(\lambda (45/10^9)<1/10\). Ruchoma macierz jest odwracalna (\(\|\rho T\|_\infty\le.2\)). Bez testów znaku zmiennoprzecinkowego.

### S03/R — konkretny kontrcertyfikat dla testu normowego modelu kwadratowego

Model \(h_k^G=\exp((Aq-\kappa q^2)/x)\), \(q=120-k,\ A=9/4-\kappa,\ \kappa=1/2+1/(24u),\ u=t^{3/2}\), ma poprawne podpisy wszystkich minorów. Ściślej, \(h_{i+j}^G=f_0d_id_j\zeta^{ij}\) z \(f_0=\exp((120A-120^2\kappa)/x)\), \(d_i=\exp((-Ai+240\kappa i-\kappa i^2)/x)\), \(\zeta=\exp(-2\kappa/x)\). Dla \(\zeta\in(0,1)\) weźmy \(P_i(v)=\prod_{k<i}(v-\zeta^k)\). Wiersz o współczynnikach \(P_i\) jest ortogonalny w modelu do monomianów rzędów \(j<i\) przez dokładne \(P_i(\zeta^j)=0\); pivot wynosi \(P_i(\zeta^i)\), podpis \((-1)^i\). Wiersz \(Q_G\) dzieli współczynnik kolumny \(a\) przez \(d_a\sqrt{f_0|P_i(\zeta^i)|}\). Dolnotrójkątna kongruencja daje \(Q_GM_GQ_G^{\mathsf T}=J\), bez aproksymacji.

Natomiast proponowany warunek \(\|Q_G(M_\theta-M_G)Q_G^{\mathsf T}\|_\infty<1\) **nie zachodzi już przy \(t=2\)**. Dokładnie zweryfikowano \(E_{84,82}>0.56\) oraz \(E_{84,84}<-0.92\), numeracja od zera, gdzie \(E=Q_GM_\theta Q_G^{\mathsf T}-J\); sama suma tych dwóch modułów przekracza 1.48. Weryfikacja wykorzystuje przedziały dla pełnej theta z odtworzonego pakietu bazowego, dyadyczną arytmetykę 2400 bitów z zaokrągleniem na zewnątrz, wzór Machina dla \(\pi\), całkowity pierwiastek i jawny ogon szeregu wykładniczego. To kontrprzykład dla **testu wystarczającego w tej bazie**, nie dla znaku: przy \(t=2\) wszystkie 100 podpisów są potwierdzone inną kongruencją. Bez nowego pokrycia czasowego.

Sama bliskość jednej wagi wspólnej dla wszystkich indeksów także nie wystarcza: \(\mathcal W(y)=1-\eta+\eta e^{-y/R}\) jest dodatnia i dowolnie bliska 1 na \(|y|\le R\), ale rozszerzona transformata Mellina daje mieszaninę dwóch potęg o dodatnim, zamiast pożądanym ujemnym, minorze stopnia 2. Rozwinięcie formalnej wagi do stopnia \(L\) w \(x^{-1}\) daje sekwencję wielomianową w \(q\) stopnia najwyżej \(2L\) (transformata \(y^d\mapsto(q)_d\)), więc przy \(L\le49\) przybliżona macierz rzędu 100 jest osobliwa. Potrzebna będzie strukturalna poprawka bazy/modelu albo kontrola bezwładności mniej zachowawcza od tej konkretnej normy.

### S03/R — test parzystości w tej samej bazie także nie przechodzi

Dodatnia określoność parzystego bloku i ujemna określoność nieparzystego bloku wystarczałyby do podpisów wszystkich wiodących minorów: po permutacji w każdym wiodącym bloku mamy macierz \([P,B;B^\mathsf{T},-N]\) z \(P,N>0\), a dopełnienie Schura to \(-N-B^\mathsf{T}P^{-1}B<0\). Nie trzeba ograniczać \(B\). Nie wynika stąd warunek konieczny.

Dla rzeczywistej pełnej theta i dokładnej bazy \(Q_G\) z poprzedniego dopisku to złagodzenie nadal nie pomaga. W \(G=Q_GM_\theta Q_G^\mathsf{T}\) przy \(t=2\) dokładne przedziały dają \(0<G_{82,82}<1/5,\ 0<G_{84,84}<0.08,\ G_{84,82}>0.56\). Stąd minor na parzystych indeksach \(82,84\) (od zera) ma \(\det<0.016-0.3136<-0.29\). To **niewiodący** minor bloku w przekształconej bazie, nie ujemny podpis pierwotnego wiodącego wyznacznika. Blok parzysty jest rzeczywiście nieokreślony, więc jego dodatniości nie odzyska się przez lepszą osłonę normy ani przez kongruencję ograniczoną do parzystych indeksów. Wciąż możliwa jest inna trójkątna baza, mieszająca obie klasy i zachowująca wiodące bloki.

## 19 XII, 22:50 UTC — S03/R: transport LDL i ścisła osłona rzędu 2

Na rzeczywistym pełnym jądrze α=3/2, przy x=π exp(4t^(3/2)), λ=x′, t≥2, niech f=Φ(t^(3/2)), g_q=I^q f oraz h_k=(-1)^k g_120^(k)/(f_1 λ^(k−120)), gdzie f_1 jest pierwszym składnikiem. Odtworzono:
    
    h_k h_(k+2) − h_(k+1)^2 ≤ −17/(18x) · h_k²   (0≤k≤118).

Kontrola: log f_1 = const + 9t^(3/2)−x+log(1−3/(2x)); ostatni człon ma ujemną drugą pochodną, a x″=(36t+3/√t)x, więc (log f_1)″≤−36tx przy x>250000. Dla f/f_1−1=E suma różniczkowana na x≥250000 ma E′<0, 0<E″<2560e^(−3x): po odjęciu n=2 kolejne wyrazy osłania np. 4n⁸exp(−(n²−1)x), o ilorazie <1/2 dla n≥3. Daje to −(log f)″≥35tx i −(log f)′>λ/2. Dla miary ∝s^(q−1)f(t+s)ds, q≥2, jednowymiarowa nierówność Brascampa–Lieba daje −(log g_q)″≥E[ab/(a+b)], a=−(log f)″(t+s), b=(q−1)/s². Malejący iloraz względem Gamma(q,λ/2) (pochodna jego logarytmu jest ujemna) daje E[s²]≤4q(q+1)/λ². Monotoniczność względem a i Jensen dla 1/(1+cs²) jako funkcji s² dają dolną osłonę 35tx/[1+35q(q+1)/(9(q−1)x)]>34tx dla 2≤q≤120. To daje nierówność powyżej dla q=120−k i ścisły znak wiodących rzędów 1–2 na t≥2.

Dokładny generator: M_x=−M⁺+cM−b(NM+MN), b=(1+1/(12t^(3/2)))/x, c=1−5/(4x)−2/(2x−3)+120b, N=diag(0,…,99). Jeśli istnieje LDL, definiując K=L⁻¹M_xL⁻ᵀ otrzymujemy d′_i=K_ii i (L⁻¹L′)_ij=K_ij/d_j dla i>j. To nie daje przedłużenia LDL przez zero pivota. W nienormalizowanych momentach wystarczyłaby niezależna osłona współczynników Jacobi |a_i(t)|≤Kλ(t) na maksymalnym przedziale, bo (log|d_i|)′=−a_i. Osłona nie wynika z samego Turána: ciąg (1,1,9/10,7/10,2/5) ma trzy ścisłe nierówności rzędu 2, lecz jego Hankel 3×3 ma det=1/1000 (zły znak). Nadal brak pokrycia wszystkich j≤100 na prawej luce.

## 20 XII, 00:10 CET — S03/R: pierwszy współczynnik Jacobi

Dokładnie a₁/λ=(h₀h₃−h₁h₂)/(h₀h₂−h₁²)−h₁/h₀. Dla h_(120−q)=E_{Γ(q,1)}W tożsamość przez części E_{Γ(q+1,1)}W−E_{Γ(q,1)}W=E[Y W′]/q, a druga różnica jest średnią całki W″ między dwiema niezależnymi inkrementacjami Exp(1). To sprawdza strukturę różnic, bez kontroli wyższego pivota. Proponowane ostre stałe dla 2≤t≤43/16 (J7–J8, 700λ) zależą od liczbowych osłon pochodnych wagi i odpowiadającego im ogona Gamma; stałe odnotowane do ślepej kontroli. W równaniu Toda osłona a₁ kontroluje wyłącznie β₁, nie β₂. Bez nowego pokrycia dla j≥3.

## 20 XII, 00:30 CET — S03/R: kandydat na dowód dla rzędu 3

Dla H₃ z momentów h_k kongruencja trójkątna z wierszami (1,0,0), (1,−1,0), (1,−2,1) zachowuje det i daje momenty A_j=E_{Γ(120,1)} W^(j), gdzie W=e^y f(t+y/λ)/f₁(t). Tożsamość pochodzi z całkowania przez części przeciw y^119 exp(−y), którego kolejne pochodne generują różnice dokładnych gęstości Gamma. Schur daje A₀(DE−F²), D=A₂−A₁²/A₀, E=A₄−A₂²/A₀, F=A₃−A₁A₂/A₀. Wystarczy A₂<0, A₄>A₂²/A₀; nie trzeba oszacować F dla samego znaku. Proponowane osłony 0.96<A₀, −1.07<x A₂<−.75, 1.8<x²A₄ dają −det H₃>.432/x³ poprawnym rachunkiem wymiernym. Jeszcze nie zatwierdzamy liczb: do sprawdzenia (R3.4)–(R3.5), w tym człony brzegowe dalekiego ogona po całkowaniu przez części i pochodne n≥2. Z przyjętymi stałymi propozycja a₂/λ∈(.9,1.1) wymaga osobno A₁,A₃,A₅. Ślepa kontrola uruchomiona, nie zwiększamy zweryfikowanego zakresu wszystkich rang.

## 20 XII, 00:50 CET — S03/R: niezależnie potwierdzony znak rzędu 3

Ślepa recenzja i ponowny rachunek rozstrzygnęły znak na całym [2,43/16] dla pełnej theta, α=3/2, m=120. Zachowujemy konserwatywną wersję sprawdzoną przy odcięciu Gamma w y=260, bez niepotrzebnych założeń o piątej pochodnej.

Piszemy δ=1/x, s=t+y/λ, X=πexp(4s^(3/2)), G=log W₁=y−X+x+9(s^(3/2)−t^(3/2))+log[(1−3/(2X))/(1−3/(2x))]. Na 0≤y≤260 mamy X/x<1.0011 i √(s/t)<1.00004. Różniczkując X z v=6√s, używa się 0.018<v′/v²<0.030: xX_yy∈(1.018,1.032), x²|X_yyy|<1.10, x³|X_yyyy|<1.19. Kolejne wielomiany w a=v′/v² to 1+a, 1+3a−a², 1+6a−a²+3a³. Pochodne członu 9s^(3/2) dla j=2,3,4 są ≤0.1 δ^j. Do osłony log(1−3/(2X)) wystarcza Cauchy na dysku |(y′−y)/x|≤1/4: |4(s(y′)^(3/2)−t^(3/2))|<.26, więc |log(1−3/(2X(y′)))|<2δ, a koszt pochodnej co najwyżej 2j!4^j δ^(j+1). Daje to G″∈[−1.04δ,−1.01δ], |G‴|≤1.12δ², |G⁽⁴⁾|≤1.25δ³, 0<G′(0)<2.26δ i |G′|≤272.66δ. Pełne formuły Bella dają −1.04δ W₁≤W₁″≤−.70δ W₁ i W₁⁽⁴⁾≥1.19δ²W₁. Masa Q=E[W₁;Y≤260]>.85, bo G≥−.141 lokalnie.

Monotoniczność potęgi oraz exp(z)−1−z≥z²/2 dają globalnie W₁<1.001. Pozostałe składniki spełniają 0≤W_≥2≤20exp(−3x) przez dokładny iloraz poszczególnych składników. Całkowanie przez części przeciw gęstości Gamma ρ, z ||ρ^(j)||₁≤2^j, ogranicza wkład **całego szeregu** do 20·2^j exp(−3x)<10⁻¹⁰⁰ dla j≤4. Przy y=260, W₁ oraz pochodne do 3 mają moduł <1; dla y≥260 mamy |ρ^(j)|≤2^jρ oraz ρ(260)≤Pr(Y>260). Po przeniesieniu pochodnych, wraz ze wszystkimi członami brzegowymi, błąd |R_j|≤(2^j−1+1.001·2^j)Pr(Y>260)+10⁻¹⁰⁰. Otrzymujemy |R₂|<3.3·10⁻²⁰ i |R₄|<1.3·10⁻¹⁹.

Z A₀≥Q, |A₂|≤1.04δ Q+3.3·10⁻²⁰ oraz A₄≥1.19δ²Q−1.3·10⁻¹⁹ wynika E=A₄−A₂²/A₀>3.9·10⁻¹⁸. Jednocześnie A₂<−3.9·10⁻⁹. Zatem −det H₃>1.2·10⁻²⁶ przez zapis A₀(DE−F²); dodatnia normalizacja zachowuje znak. Nie orzekamy o j≥4 ani o ostrzejszym a₂, którego tu nie potrzeba.

## 20 XII, 01:10 CET — S03/R: znak rzędu 4 na całej prawej luce

W tym samym ścisłym zakresie α=3/2, m=120 i 2≤t≤43/16 dokładna kongruencja różnicowa daje [A_(i+j)] dla j=4. Blok parzysty E=[[A₀,A₂],[A₂,A₄]] jest dodatnio określony, blok nieparzysty O=[[A₂,A₄],[A₄,A₆]] ujemnie określony. Dla dowolnego rzeczywistego sprzężenia C, O−CᵀE⁻¹C≼O<0; dlatego det H₄≥det E·det O. To kryterium stosujemy do dokładnej bazy różnic, nie do wcześniejszego Q_G.

W kontroli przez wspólną masę Q=E[W₁;Y≤400]>.9697, z δ=1/x i G=log W₁, niech a=−G″/δ, h=G′/δ. Na y≤400 mamy 1.015≤a≤1.04, |h|≤H=2.26+1.04y. Granice dla G^(3),…,G^(6) po podzieleniu przez δ^(j−1) to 1.12,1.21,1.35,1.54, wyprowadzone z jawnych pochodnych potęgi 3/2 i rekurencji Bella dla jej wykładniczej; do małego logarytmu wystarcza ten sam dysk Cauchy’ego o promieniu x/4 co przy j=3. Dla wszystkich momentów względem wspólnej miary Q⁻¹W₁ρ·1_[0,400] używamy osłony 1.033 razy dokładny moment Gamma. Otrzymujemy, dla odciętej całki, u=−A₂/(δQ)>.9477, u≤1.04; v=A₄/(δ²Q)∈(2.668,3.252); z=−A₆/(δ³Q)>12.37. W szóstej pochodnej zachowujemy 15(G″)³ i koszt dodatnich 45(G′)²(G″)², pozostałe składniki kontrolowane pełnymi formułami Bella. To daje uz−v²>1.1 na wspólnej masie, bez dzielenia przez nieznany pivot.

Pełne całki: Chernoff przy 400 daje Pr(Y>400)<1.4·10⁻⁵⁹. Po przeniesieniu do 6 pochodnych na gęstość Gamma, z wartościami granicznymi w 400 i globalną osłoną W₁<1.001, moduł błędu ≤200Pr(Y>400). Cały szereg od n≥2 ograniczony jak przy j=3 (do sześciu pochodnych po przeniesieniu na gęstość; nadal <10⁻¹⁰⁰). Po podzieleniu przez Q δ³ łączny koszt <10⁻³⁰. Zatem det E>1.5 Q² δ², det O>1.1 Q² δ⁴, i det H₄>x⁻⁶. Ze znaku podpisu (−1)^6=+1 wynika nowy znak czwartego minora. Nie wynika z tego znak j≥5 ani globalne minimum 120.


## 20 XII, 03:30 CET — S03, znak rozmiaru 5 na [2,43/16]

Dla pełnej theta przy α=3/2 i dokładnie m=120, niech A_j=E[W^(j)] względem Γ(120,1) w dokładnej bazie różnicowej z kontroli rozmiaru 4. Podział macierzy H₅ na indeksy (0,2,4;1,3) daje blok parzysty E₃=[A_(2i+2j)] i znany ujemnie określony blok nieparzysty O₂. Wystarczy E₃>0, ponieważ E₃−C O₂⁻¹ Cᵀ≥E₃ i det O₂>0.

Dla pierwszego składnika przy y≤400 stosujemy jedną miarę o masie Q>0.969 i skalę δ=1/(πe^(4t^(3/2))). Blok parzysty po wyłączeniu Q oraz diag(1,δ,δ²) jest [1,−u,v;−u,v,−z;v,−z,h]. Kongruencja C₀=[1,0,0;1,1,0;3,6,1] przekształca idealne wartości (u,v,z,h)=(1,3,15,105) w diag(1,2,24). Wyrazy liczymy w tej samej ważonej mierze w zmiennych a=−G″/δ i H=|G′|/δ, G=log W₁. Z dokładnego G=y+(9/4)ξ−(e^ξ−1)/δ+log[(1−3δe^(−ξ)/2)/(1−3δ/2)], gdzie ξ=4[(t+δy/(6√t))^(3/2)−t^(3/2)], otrzymujemy a∈[1.015,1.04], H≤2.3+1.04y, |G^(k)|≤2.3 δ^(k−1) dla 3≤k≤8. Dla logarytmu wolno użyć koła promienia 1/(4δ) w y: z |δy|≤0.2516 na kole i pochodnej ξ w zmiennej δy wynika |ξ|<0.26; logarytm z ilorazu ma moduł <4δ. W pozostałych członach stosuje się pochodne potęgi i rekurencję Bella bez utraty potęgi δ.

Odtworzenie wymierne używa dokładnych momentów (120)^(overline j), sumy po partycjach Bella i wspólnej kongruencji C₀. W szczególności dolny budżet S₂₂ po podstawieniu z=a−1∈[.015,.04] ma stały człon ≥24; współczynniki dwóch ujemnych składników δ(G′/δ)² i δ³(G′/δ)⁶ ograniczają od dołu −115 i −18. Reszty pochodnych rzędów 4, 6 i 8 kosztują odpowiednio <.0049, <.078 i <1.16 przed mnożnikami kongruencji. Otrzymujemy S₂₂>13.87; pozostałe osłony |S₀₁|<.108, |S₀₂|<.031, S₁₁>1.706, |S₁₂|<1.657. Wyjście y>400 rozlicza Chernoff i całkowanie przez części ze wszystkimi wartościami brzegowymi; dla Γ(120,1) ogon <1.4·10⁻⁵⁹, |ρ^(j)|≤2^jρ na wyjściu. Analogiczne całkowanie przez części przenosi pochodne ogona theta na gęstość, bez obcinania sumy n≥2; z f_n/f₁≤ n²(2n²X−3)/(2X−3)·exp(−(n²−1)X), X≥250000, wynik <10⁻¹⁰⁰. Po skalowaniu i C₀ oba ogony zmieniają każdy wpis o <10⁻¹⁹. Pivoty >1.694 i >12.24 oraz det E₃>20Q³δ⁶ zamykają znak rzędu 5.

Niezależne odtworzenie: `python3 audit/certificates/verify_s03_rank5.py` z katalogu tego planu daje `S03_J5_RATIONAL_PASS` (SHA-256 `1102adba50ae91d6928d546f8813be1ff506597efa5bccc2c5ab9dd38c6d1e80`). To rozszerza dowód na przedziale do wszystkich j≤5, ale **nie** zwiększa sumy pełnych zadań ani zakresu wspólnego dla j≤100.

**Kandydat j≤32, niezweryfikowany.** Zaproponowana ruchoma baza Hermite’a ma generator macierzowy exp(−ν st) F(s+t), gdzie F(z)=exp(−μz+ν z²/2) E[W(Y+√x z)], rozumiany co najmniej jako skończony jet. Kongruencja formalna jest zgodna z różnicowym Hankelem. Podany budżet .977228 dla 32 nie jest wpisany jako certyfikat: potrzebne są jawne majoranty wszystkich współczynników F, odtworzenie zmienionej skali dla obu ogonów i rekurencja wymierna. Zażądano weryfikatora w treści do niezależnego odtworzenia. Dla 33 zgłoszona porażka jednej majoranty nie jest ujemnym minorem.


## 20 XII, 03:50 CET — odtworzona wspólna kontrola S03 dla j≤32

**Wynik lokalny pełnej theta:** α=3/2, m=120 i każdy t∈[2,43/16], wszystkie podpisane wiodące minory rozmiarów 1–32 są ściśle dodatnie. Rachunek nie rozcina przedziału t. Test wymierny odtworzony w `python3 audit/certificates/verify_s03_hermite_rank32.py` z katalogu planu; `ALL_RANKS_1_TO_32_NORM_TEST_PASS`, SHA-256 `78980e017dd3fd4895ea3c922be910bd18224aadad31fdea758a71c7b4c8a1df`. Dokładna majoranta to mniej niż 49/50, prezentacyjnie 0.977227994442, plus oba ogony poniżej 10⁻¹⁸. Poniżej przesłanki analityczne odtworzone osobno, nie wnioskowane z przejścia skryptu.

1. Po różnicach Laguerre’a i skalowaniu diag(x^(i/2)) ciąg momentowy ma jet M(z)=E[W(Y+√x z)], x=π exp(4t^(3/2)), Y~Γ(120,1). Pracujemy tylko z formalnym jetem do rzędu 62: wszystkie użyte różniczkowania można rozumieć jednostronnie przy y=0, a użyte wyrazy brzegowe przy 0 znikają, bo gęstość ma zero rzędu 119. Wielomiany moniczne z generatorem exp((u−μ)z+νz²/2), μ=√x ℓ′(120), ν=−xℓ″(120), ℓ=log W₁, dają po kongruencji dwuzmienny jet exp(−νst)F(s+t), F(z)=exp(−μz+νz²/2)M(z). Przez R_i=√(F(0)ν^i i!) stała F(0) daje dokładnie J=diag((-1)^i). Wiodące bloki zachowują kongruencję dzięki jej trójkątności.

2. Niech s=t+y/(6√t x), X=π exp(4s^(3/2)), p=6√s/(6√t x), a=1/(12s^(3/2)), w=3/(2X). Z X′=Xp, p′=ap², a′=−3a²p, w′=−wp wynika ℓ′=1−Xp+p d(w), d(w)=9/4+w/(1−w). Pochodne X i pd są opisane przez X^(k)=Xp^k B_k oraz (pd)^(k−1)=p^k S_{k−1}, gdzie B₁=1, B_{k+1}=(1+ka)B_k−3a²B′_k oraz S₀=d, S_{k+1}=(k+1)a S_k−3a²∂_aS_k−w∂_wS_k. Rekurencja dla licznika po pomnożeniu przez (1−w)^(k+1) jest zwykłą regułą iloczynu. Dla 0≤y≤1200 mamy 1≤xp≤r, 1≤X/x≤(1−1200r/250000)⁻¹, 1/55≤a≤1/33 i 0<w≤3/500000. Pierwsze dwie osłony wynikają z √(1+h)≤1+h/2 i e^v≤1/(1−v), a pozostałe bezpośrednio z krańców s. Wstawiając te przedziały i współczynniki modułami do rekurencji, otrzymujemy C_k≥x^(k−1)|ℓ^(k)|. Dla k=2 dodatkowo −xℓ″=xXp²(1+a−S₁/X), z |S₁|<1 dla podanych a,w, stąd ν>1.018. C₂<1.04, ℓ′(0)=d(w(0))/x>0, oraz |μ|<1.

3. Dla Z=|Y−120|, na Y≤1200, po odjęciu μz−νz²/2 współczynniki logarytmicznego jetu ograniczają: (C₂/500)Z dla k=1, (C₃/500000)Z dla k=2 i C_k/(k!500^(k−2)) dla k≥3. Pierwsze dwa wynikają z twierdzenia o wartości średniej między Y i 120, pozostałe z pochodnych powyżej. Jeżeli te dodatnie majoranty oznaczymy przez γ_k, wykładniczy jet ma majorantę p₀=1, n p_n=Σ kγ_k p_{n−k}. Pod jedną miarą Gamma parzyste momenty Z są dokładne, nieparzyste ogranicza Cauchy–Schwarz przez sąsiednie parzyste. Główna część współczynników F/F(0) kosztuje zatem najwyżej E[p_n(Z)]·(1.011/.969): górne ograniczenie W₁ można wziąć nawet 1.001 globalnie z wcześniejszego wzoru G i nierówności ξ≥y/x, e^ξ≥1+ξ+ξ²/2; dolne F(0)>.969 wynika z ℓ′(0)>0, ℓ″≥−1.04/x i E[Y²]=14520. Rozwinięcie exp(−νst)F(s+t) daje w normie wierszowej współczynniki √(i!j!) binom(i+j−2r,i−r)/r!, gdy odrzucimy czynnik ν^(−(i+j−2r)/2)≤1; skrypt wszystkie pierwiastki w majorancie zaokrągla w górę.

4. Ogon Gamma: dla Y>1200 stosujemy Chernoffa T<10⁻³⁴⁸, ρ(1200)≤Pr(Y>1200) i |ρ^(k)(y)|≤(1.1)^kρ(y) z Leibniza. Wartości W₁^(k) na brzegu są mniejsze od 2 przez rekurencję Bella; globalne W₁≤1.001 wystarcza do reszty całki. Po całkowaniu przez części koszt wynosi ≤10000T, łącznie z członami brzegowymi dla każdego k≤62. Dla nieskończonej reszty theta n≥2 używamy dokładnego f_n/f₁, monotoniczności W_n z logarytmicznej pochodnej oraz ∫|ρ^(k)|≤2^k, co daje <10⁻⁴⁰⁰ przed kongruencją. Po niej suma modułów współczynników każdego wielomianu jest ≤i! exp(35)/5^i (Cauchy dla dodatniej majoranty exp(2z+z²) przy z=5). Wraz z x≤4·10⁸, F(0)>.969 i czynnikiem 32 na normę wierszową daje to <10⁻¹⁸ także po odjęciu stałego wkładu ogonów do F(0). Półnorma nie jest warunkiem punktowym: w każdym wiodącym bloku droga J_j+s(K_j−J_j), 0≤s≤1, pozostaje odwracalna, więc jej wyznacznik ma znak det J_j.

**Osobna kontrola rzędu 6:** zgłoszona próba oparta o 0.999<−G″/δ<1.003 jest niepoprawna: δ⁻²ξ″ ma dodatnią granicę, a dokładny człon −G″/δ zawiera e^ξ(ξ″/δ²+(ξ′/δ)²). Wcześniejsze widełki [1.015,1.04] nie są tym zarzutem podważone. Tej alternatywnej próby nie zaliczamy, choć znak j=6 wynika już z niezależnego certyfikatu j≤32. Obszar wspólny dla wszystkich j≤100 i dokładne minimum 120 nadal nie są rozszerzone. Łącznie 22/42.

### S03/R — niezależne rozszerzenie certyfikatu Hermite’a do 37

Parametry pozostają α=3/2, m=120 i 2≤t≤43/16. Schemat kongruencji i tożsamość skończonych jetów z poprzedniego podpunktu pozostają bez zmian. Zwiększamy odcięcie Gamma do M=1600 oraz kontrolujemy pochodne do p=74. Nierówności weryfikuje `certificates/verify_s03_hermite_rank37.py`.

- Zapisz Y~Gamma(120,1), Z=Y−120 i ℓ=log W₁. Na pasie [0,M] ścisła kontrola −xℓ″>509/500 wynika z xp≥1, X/x≥1, a≥1/55, |S₁|<1. To daje tę samą dolną granicę dla ν. Niezależnie, na całej półosi, z y≤xξ i ilorazu amplitud mamy ℓ(y)≤(113/50)ξ−xξ²/2. Maksimum tej paraboli i e^u≤1/(1−u) dają W₁<1.000011. Pozostałe granice Cₖ pozostają wynikiem tych samych rekurencji, z nowym M.
- Dla części głównej F′(0)=√x E[W₁(ℓ′(Y)−ℓ′(120))]. Na [0,M] rozwijamy ℓ′ z resztą C₃Z²/(2x²); liniowy człon mnoży E[W₁Z;Y≤M]. Zamiast brać moduł Z przed całkowaniem, odejmujemy W₁(120). Ponieważ E Z=0, pozostaje tylko korekta odcięcia i E[(W₁−W₁(120))Z;Y≤M]. Środkowy wkład jest co najwyżej Wmax[(113/50+120C₂)E Z²+C₂ E|Z|³]/x z twierdzenia o wartości średniej. Korekta odcięcia jest ≤4MT, gdzie T jest wymierną majorantą Chernoffa: dla stałego tiltu h=1−120/M mamy P(Y>M+s)≤T e^(−hs), stąd E[Y;Y>M]≤(M+1/h)T. Przed normalizacją współczynnik liniowy zawiera jeszcze czynnik C₂/√x, a resztę ogranicza C₃ Wmax E Z²/(2x^(3/2)). Skrypt dzieli jawnie przez dolną granicę F(0); wynik dla lokalnego współczynnika jest <0.000152. Wkład pochodnych na y>M i składników n≥2 pozostaje w osobnym budżecie po kongruencji.
- W sumie współczynnikowej nie odrzucamy ν^(−k/2). Używamy (500/509)^⌊k/2⌋ i dodatkowego czynnika 99112/100000 dla nieparzystego k; jego kwadrat przekracza 500/509. Ten krok oraz centrowanie nie zmieniają macierzy, tylko obniżają jej majorantę.
- Kontrola ogonów: ten sam rachunek przez części z |ρ⁽ᵏ⁾|≤(11/10)^kρ na y≥M oraz ścisłymi ocenami pochodnych na M daje ≤10⁵T dla wszystkich p≤74. Dla n≥2 pełna suma ma ≤64·2^p exp(−3x)<10⁻¹⁵⁰⁰. Czynniki po kongruencji i normalizacji są ograniczone przez 2·38·10⁶⁸·(4·10⁸)^37/0.969; 2 uwzględnia korektę stałego współczynnika. Skrypt potwierdza łączny błąd ogonów <10⁻¹⁸. Nie ma końcowych wyrazów w zerze dla p≤74, bo gęstość Gamma zanika tam do rzędu 118 włącznie.

**Wynik:** majoranta normy wierszowej dla j=37, wraz z ogonami, jest <953/1000. Wszystkie wiodące minory dla 1≤j≤37 mają zatem właściwy ścisły znak na całym [2,43/16]. Dla 38 sama majoranta przekracza 1; to nie jest kontrprzykład. Bez zmiany pokrycia wszystkich j≤100 i bez zmiany liczby zweryfikowanych zadań (22/42).

Certyfikat: commit `0ec54ab6c3257f704fb1e5500968351d4f9c65de`; SHA256 pliku `e00a72a5080da7eee1d83882cd1aead8ff37ee0620f34f2b535a0e76a73d34a3`.

### S03/R — ważone bloki parzystości, bez kontroli bloku mieszanego

Warunki są te same: α=3/2, pełna theta, 120 całkowań, 2≤t≤43/16. Zachowujemy dokładną skończoną kongruencję Laguerre’a–Hermite’a. Zmienia się kryterium znakowe: w symetrycznej macierzy K=J+E przestawiamy współrzędne w porządku parzyste–nieparzyste, tak że

    K = [[I+E_ee, E_eo], [E_eo^T, -I+E_oo]].

Dla obu ograniczeń E_ee i E_oo oddzielnie wystarczy dowolna dodatnia waga w z wagową normą wierszową <1. Jest to norma macierzy podobnej przez diag(w), więc ogranicza moduły wartości własnych. Symetria gwarantuje, że A=I+E_ee jest dodatnio określona, a D=−I+E_oo ujemnie określona. Dopełnienie Schura D−E_eo^T A^(−1)E_eo pozostaje ujemnie określone niezależnie od wielkości E_eo. Nie zerujemy w rachunku wpisów mieszanych; wystarczy, że nie potrzebują osłony. Te same własności przechodzą na wszystkie początkowe podmacierze, zatem znak wyznacznika jest (−1)^⌊j/2⌋=(−1)^{j(j−1)/2} dla każdego j w certyfikowanym zakresie.

Macierz nieujemnych osłon B powstaje ze wzoru (H11′) opisanego wyżej, z dokładnym czynnikiem ν^(−k/2) ograniczonym wymiernie. W obu blokach k jest parzyste. U_ij=ceil(10²⁶ B_ij)+1 ogranicza 10²⁶|E_ij| od góry, łącznie z dwoma ogonami: rachunek sprawdza, że już nieważona osłona całej normy ogonów jest <10⁻²⁶, więc jest także osłoną pojedynczego wpisu. Iteracja całkowitoliczbowa jedynie proponuje dodatnią wagę. Końcowe nierówności U w < 10²⁶ w są sprawdzane na dokładnych ułamkach. Jeśli z kolei (U−2)w > 10²⁶ w w którymś bloku, to B ma w nim promień spektralny >1; to bariera konkretnej majoranty, nie zły znak rzeczywistego wyznacznika.

Na nowym pomocniczym zakresie 0≤y≤2000 sprawdzamy od nowa stałe C_k i użyte przedziały parametrów. Osłony ogona gamma używają T=(1000/2718)^(2000−120)(2000/120)^120<10⁻⁶⁶⁰ oraz 2∑(11/10)^q+2(11/10)^p<10⁷; pochodne w zerze nie występują dla p≤118. Osłona całego szeregu n≥2 po całkowaniu przez części jest ≤64·2^p exp(−3x)<10⁻¹⁵⁰⁰. Po kongruencji i dzieleniu przez rzeczywiste F(0)>0.969, skrypt uwzględnia dodatnie skale x^{i/2}, współczynniki Hermite’a i zmianę stałej bazowej. Oddzielnie sprawdza, że łączny koszt jest mniejszy niż 10⁻²⁶; zaokrąglamy go w górę w każdym wpisie jeszcze przed ważeniem.

**Wynik niezależnego odtworzenia:** j=56 przechodzi (górne osłony około 0.914270 dla parzystych i 0.966542 dla nieparzystych; porównanie z 1 jest wymierne). Pokrywa to wszystkie j≤56. Dla j=57 dolna osłona promienia spektralnego macierzy majorant bloku parzystego to około 1.020869. Nie rozstrzyga to znaku j=57. Cały przypadek j≤100 nadal otwarty, bez zmian w liczniku 22/42.

Certyfikat: `certificates/verify_s03_hermite_parity56.py`, commit `5e003b5d74f5c0ecdcdad6c3ce3317849ba7d8fe`, SHA256 `17280647ba698465e32911225885a5da80f88bd1503de2781b4a4bde8831518a`. Uruchomienie Python 3 bez dodatkowych pakietów. Oczekiwane wiersze: `56 ... parity test True` i `57 ... parity test False`.

### S03/R — bezpośredni jet po rzędzie 60 i skorelowana osłona b₂,b₄

Dla ustalonego t zamrażamy λ=6√t x oraz x i f₁(t). Dla małego rzeczywistego u podstawiamy y=λv w definicji Ψ₁₂₀(t+u/λ)=1/119! ∫₀∞ v¹¹⁹ f(t+u/λ+v)dv. Gdy W(s)=exp(s)f(t+s/λ)/f₁(t), dostajemy dokładnie

    exp(u) Ψ₁₂₀(t+u/λ) = λ^(−120) f₁(t) E[W(Y+u)].

To tożsamość różniczkowalnych funkcji w otoczeniu u=0, nie zamiana pochodnych na Laguerre’a przez części. Dla każdego ustalonego rzędu w małym rzeczywistym otoczeniu t > 0, pochodne poszczególnych składników f_n są ograniczone przez wielomiany w n, X i s oraz czynnik exp(−n²X), X=π exp(4s^(3/2)). To wynika indukcyjnie z reguły łańcuchowej (ujemne potęgi s są tu ograniczone, s≥t/2); daje wspólną całkowalną majorantę po y i sumowalną po n, więc można różniczkować dowolny skończony jet. Przejście z pochodnych Ψ do pochodnych exp(u)Ψ jest dokładną dolnotrójkątną kongruencją (generator obu zmiennych zawiera exp(s+r)=exp(s)exp(r)), ze skalą λ i dodatnim wspólnym czynnikiem. Nie ma bariery geometrycznej przy p=120. Dla głównego składnika całkowanie przez części służy wyłącznie do budżetu ogona y≥Y_*; człony są tam na Y_*, nie w 0.

Dla n≥2 człony w 0 są jawnie wliczone. Po p całkowaniach przez części mamy dokładnie sumę członów (z odpowiednimi znakami) ρ^(k)(0) W_n^(p−1−k)(0) i całkę z ρ^(p); ρ^(k)(0)=0 dla k<119 i (−1)^(k−119) binom(k,119) w pozostałych przypadkach. Na |u|≤1 gałąź s^(3/2) jest analityczna i |4[(t+u/λ)^(3/2)−t^(3/2)]|≤2/x, skąd |X(t+u/λ)−x|<3. Z bezpośredniego wzoru na W_n mamy |W_n(u)|≤8 n⁴ exp[x−n²(x−3)]. Dla n≥2 i x≥250000 różnica wykładnika jest ≤−3x/2−(n−2), a nadwyżka wykładnicza pozwala sumę wszystkich polinomialnych prefaktorów ograniczyć przez 64 exp(−x); np. n⁴≤16 exp(2(n−2)) i mocniejsza strata −3(n−2) również wynika z tego samego wykładnika. Osłona Cauchy’ego na dysku o promieniu 1 daje dla sumy |W_n^(h)(0)|≤64 h! exp(−x). Na półosi monotoniczność dla każdego n≥2 ogranicza funkcję przez wartość w 0. Niezależnie całka |ρ^(p)|≤2^p z reguły Leibniza i całek gęstości Gamma o mniejszych dodatnich kształtach. Weryfikator zatem używa bezpiecznego budżetu 64(2^p+p(p!)²)2^(−x), który obejmuje również p≥120.

Ostrzejsze współczynniki: dla Z=Y−120, U=√x(ℓ′(Y)−ℓ′(120)), V=x(ℓ″(Y)−ℓ″(120)), T_k=x^(k/2)ℓ^(k)(Y), dokładne liczniki wynoszą 2b₂=E[W₁(U²+V)] oraz 24b₄=E[W₁(U⁴+6U²V+3V²+4UT₃+T₄)] dla pierwszej wagi przed normalizacją. Na y≤Y_* w V odcinamy człon liniowy xℓ‴(120)Z z resztą w module ≤C₄Z²/(2x²). W UT₃ odcinamy x²ℓ″(120)ℓ‴(120)Z z resztą ≤(C₃²/2+C₂C₄)Z²/x²; dla tej ostatniej nierówności w pierwszym iloczynie reszt używa się T₃(Y), nie T₃(120), a pozostałą różnicę T₃ kontroluje C₄. Oba liniowe człony mnoży mała podpisana średnia E[W₁ Z;Y≤Y_*]. Korzystamy z E Z=0, odejmując W₁(120); utracony koniec ma koszt ≤Wmax(Y_*+120)T, ponieważ E[Z;Y>Y_*]≤(Y_*−120+1/h)T, h=1−120/Y_*. Pozostałe składniki ograniczamy momentami E Z²=120, E Z⁴=43920, E|Z|³≤2296. Po podzieleniu przez A_min=.969 daje to jawne wymierne b₂sharp i b₄sharp z kodu. Nie używamy żadnego twierdzenia o ich rzeczywistym znaku.

Po kongruencji nie ważymy ponownie błędów ogonów: traktujemy je jako symetryczną macierz i ograniczamy normę operatorową zwykłą normą wierszową. Tę osłonę dodajemy do ważonego oszacowania części głównej, które również ogranicza jej normę operatorową. W teście użyto Y_*=2300, pochodnych do 136 i skierowanego zaokrąglenia w górę. **Rzędy 1–62** mają właściwy ścisły znak na całym [2,43/16], po 120 całkowaniach pełnej theta przy α=3/2. Osłony dla 62 to w przybliżeniu 0.889716 i 0.944593; sprawdzenie znaku porównań z 1 jest wymierne. Przy 63 obecna górna osłona bloku parzystego przekracza 1, co nie jest kontrprzykładem ani wykazaniem, że żadna waga nie wystarczy. Zasięg jednoczesny wszystkich j≤100 nie zmienia się. Stan audytu 22/42.

Certyfikat: `certificates/verify_s03_hermite_direct_jet62.py`, commit `74b9005ddf379918d2043e6398af366ea6adbb52`, SHA256 `b35bf4fdfd2a397bf8b620847feef69f6f653024fd9b13c74dbf86aa5114c2c5`. Oczekiwane wiersze po uruchomieniu w Python 3: `N 62 ... PASS True`, `N 63 ... PASS False`.

### S03/R — trzeci moment podpisany i j≤63 na [2,43/16]

W rachunku b₆, będącego współczynnikiem z Bell₆(U,V,T₃,T₄,T₅,T₆), poprawiamy składnik 20U³T₃ przed wzięciem modułu. Rozkład z U₀=√xℓ″(120)Z i T₃₀=x^(3/2)ℓ‴(120) ma główny iloczyn U₀³T₃₀ proporcjonalny do Z³. Pozostałą różnicę rozdzielamy jako (U³−U₀³) T₃ + U₀³(T₃−T₃₀). Na obciętej części y≤L mamy |U|,|U₀|≤C₂|Z|/√x, |U−U₀|≤C₃ Z²/(2 x^(3/2)), |T₃|≤C₃/√x oraz |T₃−T₃₀|≤C₄|Z|/x^(3/2). To daje resztę w module ≤[(3/2) C₂² C₃²+C₂³ C₄]|Z|⁴/x³. W części głównej E Z³=240, a koszt zastąpienia W₁(Y) przez W₁(120) kontrolują wspólnie E Z⁴ i E|Z|⁵. Z ogonem obciętym używamy stałego tiltu h=1−120/L: P(Y>L+s)≤T exp(−hs), więc E[|Z|³;Y>L]≤T[(L−120)³+3(L−120)²/h+6(L−120)/h²+6/h³]. Dla L=2150 to mniej niż 10¹⁵T. Pozostałe jedenaście sum w skrypcie (łącznie z poprawianym składnikiem) wynikają wprost z wielomianu Bella i C₂–C₆. Stosujemy dokładny bezpośredni jet oraz wcześniejszy osobny rachunek wyrazów brzegowych ogona theta, także dla p=120–126. Niezależne wykonanie certyfikatu daje rezerwy >21/2000 i >27/400 dla j=63. Dla j=64 zakodowana nieujemna majoranta bloku nieparzystego ma promień >26/25; nie mówi to o znaku wyznacznika.

Skrypt `certificates/verify_s03_hermite_rank63.py`, commit `de38c091f97d34a6470302de97a68e97e8cf85e4`, SHA-256 `adbe87084aba2f5bc34ef80b0c7b37532d576deb5f1af8d23e6bfdd0815f2a03`.

### S03/R — prawa część przedziału: wszystkie rzędy do 100 od 277/128

Przy tych samych α=3/2 i m=120 przenosimy dokładny jet i kryterium obu bloków na jeden zwarty przedział [277/128,43/16], bez tworzenia siatki. Na nim x=πexp(4t^(3/2))>1040000. Weryfikator sprawdza wymiernie 16(277/128)^3>(12+73/100)^2 i dolną granicę wykładniczą z obciętego szeregu o dodatnich wyrazach, z π>157/50 oraz e>2718/1000. Używamy 1019≤√x, nadal a∈[1/55,1/33], ν>509/500, F(0)>.969, ale bazy potęg z poprzedniego rachunku dla 250000 nie zachowujemy w osłonach log-jetów. Dla C₂ bezpośrednie |S₁|<1 i a≤10/339 dają ścisłą osłonę wraz z nowymi X/x i xp. W teście używamy jedynie poprawy b₂,b₄, więc dowód jest niezależny od nowej poprawy b₆.

Rozliczamy p≤198. W ogonie gamma przy L=3400 używamy T<10⁻¹²⁰⁰ oraz sumy kosztów IBP <10¹¹, z rzeczywistymi pochodnymi w L. Nie ma IBP dla głównej wagi przy zerze. Dla reszty theta osłona obejmuje zarówno całkę z ρ^(p), jak i wszystkie niezerowe człony końcowe, tym samym wcześniejszym argumentem Cauchy’ego na |y|=1: 64(2^p+p(p!)²)2^(−x)<10⁻¹⁵⁰⁰. Weryfikator sprawdza rzeczywisty koszt po kongruencji Hermite’a (normy współczynników do potęgi 99, dodatnie skale i F(0)), nie tylko przed nią. Zachowujemy skierowane zaokrąglenia w górę. Po oddzielnym ważeniu bloków górne osłony wynoszą około .911532 i .945683, przed pomijalną dodaną normą ogonów; porównanie z 1 jest dokładne. W szczególności zakres jest jednoczesny dla każdego 1≤j≤100 i zawiera oba końce.

Z wcześniejszym ogonem dla t≥43/16 łączymy ten wynik do [277/128,∞) dla **wszystkich j≤100**. Nie dowodzi to, że 120 jest minimum: pozostają luki od lewej strony i między okolicą t=2 a 277/128. Próba przy 69/32 z prostszą osłoną 950000 dla x nie przechodzi przy j=100; to nie jest kontrprzykład. Stan całego audytu pozostaje 22/42.

Skrypt `certificates/verify_s03_hermite_rank100_right.py`, commit `dc087089536288a03cacc4424cd75584664169a7`, SHA-256 `c6d7ca165f61e302d66e258a6bbb6e5fb4c9bc4e460d42cf811d257093efed3c`; oczekiwany wiersz `N 100 ... PASS True`.

### S03/R — rząd 64 na pełnym pasie i przesunięcie certyfikatu j≤100

W Bell₆ używamy ostrzejszej osłony składnika 10 T₃². Dla g₃(y)=x²ℓ‴(y) mamy |g₃(y)−g₃(120)|≤C₄|Y−120|/x. Jeśli |g₃(120)|≤G, to po podzieleniu przez rzeczywiste F(0) główna część kwadratu ma osłonę G²/x **bez** mnożnika W_max/A_min, ponieważ 0≤E[W₁;Y≤L]≤F(0). Dopiero część mieszana i kwadrat reszty korzystają z tego mnożnika i momentów |Z| i Z². Dla 2≤t≤43/16 bierzemy G=1091/1000 oraz ściśle x>257400, sprawdzone szeregiem e^y i tożsamością Machina. Współczynniki pozostałych składników Bell₆ zachowują osłony poprzedniego kroku. Po dwóch ogonach i kongruencji niezależny replay daje dla j=64 maksymalne osłony bloków <.933 i <.990043. Zatem znak wszystkich j≤64 jest ścisły na całym [2,43/16]; nic z tego nie zakłada małości bloku mieszanego.

Dla pełnych 100 rzędów, w jednym zwartym przedziale [551/256,43/16], mocniejsze stałe to x>960500, √x≥980, a≤1/37 i G=1082/1000. Pierwsza wynika z 4(551/256)^(3/2)>12.6307 oraz wymiernych dolnych przybliżeń π i szeregu wykładniczego; wszystkie porównania są w skrypcie. W osłonie G wykorzystujemy B₃=1+3a−a²≤1+3/37 i przy y=120, xp≤1+10/((14/5)x), bez zakładania znaku S₂. Centralny limit y≤3400, p≤198 oraz obie osłony ogonów pozostają sprawdzone, także dla niezerowych członów brzegowych θ. Przy j=100 uzyskano osłony około .949541 i .985581, a porównania z 1 są wymierne. Razem z poprzednim ogonem dowodzi to właściwych znaków wszystkich j≤100 na **[551/256,∞)**. Nie domyka obszaru niższych t ani dokładnego minimum 120. Stan 22/42.

- Rząd 64: `certificates/verify_s03_hermite_rank64.py`, commit `eef4a95988ff953fc24df19448a724120ca9d706`, SHA-256 `6f6c2c230523594c59b7eed4b8f085fc7e9932a79cb57beda6059f3b9bc3318d`.
- Całe j≤100 na nowym zakresie: `certificates/verify_s03_hermite_rank100_right_refined.py`, commit `6c37ed88c6671d0617b9f649a309065621ea2f81`, SHA-256 `f90ede6362c99c69f304b9cae416e2e07043fd52b9d515cec9ddd11b1aad9895`.
