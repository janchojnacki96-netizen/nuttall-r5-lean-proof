# Tor A · dziennik

Pierwsze zadanie: **F01**. Recenzent: **D**. Stan: pierwsze zadanie dostarczone w zwykłym Chat Pro, najwyższy dostępny poziom. Wynik i recenzja nie są jeszcze zatwierdzone.

## F01 · Definicja minimum

Z G00, LXVII i tożsamości CXLI, CXCVI wyprowadzić zgodność konwencji znaków na węzłach i dla wrońskianów. Sprawdzić ciągłość przy zerze, wykluczenie identycznie zerowych wyznaczników, dopuszczalne zera najwyższego rzędu, zachowanie znaku po całkowaniu i kierunek nierówności dla minimum. Oddzielić słaby znak od ścisłego w zerze.

## F02 · Normalizacja

Z G02 odtworzyć przekątną $h^i/i!$, potęgę $h^{r(r-1)}$ i znak wyznacznika. Rozwinąć skończony zestaw pochodnych do $2r-2$ i wykazać zbieżność do współczynników $e^{-uv}$. Podać osłonę normy gwarantującą znak dla ustalonego $r$. Nie przenosić jej na rosnący rząd bez osobnej kontroli.

## F03 · Momenty i Toda

Wyprowadzić gęstość, iloczyny opadające i oba warianty nierówności wariancyjnej dla $m\ge3$. Sprawdzić $m=2r-1$ oraz pierwszy brakujący moment przy $2r-2$. Tożsamość Tody wyprowadzić bez dzielenia przez wyznacznik, który może zniknąć. Porównać dla $p=1,2,3$.

## D01 · Rewizje

Zastąpić w wykazie źródeł sześć odsyłaczy do ruchomej gałęzi main wersjami przypiętymi po sprawdzeniu treści. Punktem odniesienia dla [ograniczeń liniowych](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/linear-bounds/PL/main.tex) jest cc90e11. Wynik kontroli ma przypisać każdemu twierdzeniu konkretny plik, numer i SHA.

## D02 · Brakujące źródła

Ustalić wersje Regularizacja_G00-G08.pdf, Alfa III, IV, VI–X i noty o przekątnej. Dla każdej pozycji podać publiczne źródło lub samodzielny dowód w dodatku, z numerami stron i sumą kontrolną. Bez tego oznaczyć odpowiednie G01–G03, S01–S03 lub N05–N06 jako zależne od materiału roboczego.

## D03 · Porównanie treści

Dla W5, ograniczenia liniowego, LimitTwo i obu części deficytu porównać opublikowane deklaracje z tezami artykułu. Zapisać wersję źródła, nazwę, hipotezy, zakres i ewentualne różnice. Korzystać wyłącznie z istniejących plików i raportów. Gdy brak deklaracji, odnotować to i ocenić argument matematyczny w odpowiednim zadaniu. Nie uruchamiać Lean, kompilacji, importów ani CI.

## R01 · Dokładnie jedno całkowanie

Z F01 i uzasadnienia matematycznego znaków opisanych w MainClaim przejść do $m_\Phi(5)\le1$. Osobno odtworzyć $W_5(\Phi;0)<0$ z kontrolą ogona i ciągłością na prawo od zera. Potwierdzić pokrycie 51 przedziałów wraz ze stykami. Zamknąć po otrzymaniu obu nierówności dla tej samej definicji.

## G01 · G05-E1 i E4

Po D02 zweryfikować zbieżność szeregu i rozwinięcie wyznacznika. Udowodnić dominację właściwego składnika przy $m=M_r$ i świadka złego znaku przy każdym skoku na $M_r-1$. Obsłużyć $M_r=0$ i odcinki stałości. Osobno sprawdzić skrajne ilorazy w E4 i dokładne $2r-2$.

## G02 · G05-E2

W §§4.4–4.5 sprawdzić jedną konstrukcję dla całej sekwencji, zbieżność na zwartych zbiorach zespolonych, dodatniość i oba rzędy $2n,2n+1$. Z $A_{\lfloor r/2\rfloor}$ wyprowadzić wszystkie przykłady, w tym oba podciągi ilorazu bez granicy. Nie przypisywać tych przykładów klasie theta.

### F01 · pierwsze wyprowadzenie przekazane do recenzji

Dwukrotne zlewanie węzłów daje znak wyznacznika po podzieleniu przez dwa dodatnie czynniki Vandermonde’a. Przejście odwrotne wymaga analityczności i wykluczenia tożsamościowego zaniku, a we wnętrzu niższe rzędy muszą mieć ścisły znak. Dowód indukcyjny wykorzystuje całkowanie po kolejnych przedziałach różnic znormalizowanych funkcji. Węzły brzegowe przechodzą przez ciągłość jądra, nie przez założenie pochodnych w zerze. Zachowanie SR przy całkowaniu wynika z Andréiefa: macierz wskaźników 1_{s≥x} na węzłach uporządkowanych ma wyznacznik 0 albo 1. CXLI i CXCVI wymagają dodatkowej kontroli odpowiednio mianownika i granicy w nieskończoności. Przekazano do niezależnej kontroli m.in. parzystość rzędu zera i niezerowość końcowego wyznacznika.


### F01 · zatwierdzony zakres (18 grudnia 2026)

Przy ciągłości w $0$, analityczności dla $t>0$ i **nieznikaniu tożsamościowym każdego** $T_j$, $1\le j\le r$, słabe $SR_r$ odpowiada ścisłemu znakowi $T_j(t)>0$ dla $j<r$ i słabemu $T_r(t)\ge0$ dla $t>0$. Zlewanie obu list węzłów daje wszystkie słabe znaki. Jeżeli pierwszy zerujący się niższy rząd to $j$, eliminacja ostatniej kolumny daje funkcję $u$ z dokładnym rzędem zera $n$, a wyraz wiodący wrońskianu ma rząd $n-j+1$, parzysty. W minorze rzędu $j+1$ z kolumnami $u,u'$ i $j-1$ zlanymi wierszami punkty $(s,2s)$ i $(-s,s)$ dają przeciwne znaki: w drugim przypadku uwzględnia się permutację $(-1)^{j-1}$. To wyklucza zero niższego rzędu, lecz nie najwyższego.

W drugą stronę normalizacja przez pierwszą funkcję i odejmowanie kolejnych wierszy redukują wyznacznik wartości do całki z wyznacznika pochodnych ilorazów. Niższe początkowe wrońskiany są dodatnie; ostatni krok wymaga tylko nieujemnej analitycznej funkcji, która nie znika tożsamościowo. Argument stosuje się dwukrotnie: najpierw do podpisanych pochodnych, potem do przesuniętych funkcji. Dla $r=1$ wystarcza słaby znak funkcji. Węzły brzegowe przechodzą przez ciągłość wartości jądra; nie wnioskujemy o ścisłości ani o istnieniu $T_j(0)$.

Przy skończonych całkach wzór Andréiefa składa jądro z macierzą wskaźników o determinantach 0 lub 1; wszystkie rozwinięcia permutacyjne są całkowalne przy $\int_0^\infty |g|<\infty$. Kolejne poziomy zachowują słabe $SR_r$, a minimum jest niemalejące względem rzędu. To nie dowodzi jego skończoności. W CXLI iloraz wymaga oddzielnie ścisłego mianownika w zerze i poziomu $r+1$; w CXCVI trzeba oddzielnie sprawdzić ścisłe niższe rzędy, właściwą zmianę znaku i zanik ilorazu na prawym ogonie. Kontrprzykład dla osłabienia niedegeneracji: $g(t)=e^{-t}$ spełnia słabe $SR_3$, lecz $T_2\equiv0$.

Źródło: [LXVII, (67.1) i §§1–2](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_LXVII.md). Ustalenie zatwierdzono po niezależnym odtworzeniu oraz porównaniu argumentów; nie korzysta z twierdzeń asymptotycznych ani testów skończonych.


### F02 · zatwierdzone (ustalony rząd)

Dla dodatniej $f$ o pochodnych do rzędu $2r-2$, $\ell=\log f$, $h=(-\ell^{\prime\prime})^{-1/2}$, w macierzy współczynników dwóch zmiennych zamrażamy punkt i skalę. Z reguły Leibniza
$A=f(t)^{-1}LHL^\mathsf{T}$, gdzie $H_{ij}=f^{(i+j)}(t)$ i $L_{ii}=h^i/i!$. Wyznacznik otrzymuje czynnik $h^{r(r-1)}/(f(t)^r\prod_i(i!)^2)>0$. Do potrzebnego stopnia logarytm jądra ma postać $-uv+\sum_{k=3}^{2r-2}h^k\ell^{(k)}(u+v)^k/k!$. W obciętej algebrze szeregów norma sumy modułów współczynników jest podmultiplikatywna. Jeżeli $\eta=\sum_{k=3}^{2r-2}2^k|h^k\ell^{(k)}|/k!$, różnica od współczynników $e^{-uv}$ ma normę nie większą niż $e(\exp\eta-1)$. Dodatkowa kongruencja przez $\operatorname{diag}(\sqrt{i!})$ zamienia macierz graniczną na $J=\operatorname{diag}((-1)^i)$; dla tej macierzy norma wierszowa błędu jest ograniczona przez $(r-1)!\,e(\exp\eta-1)$. Gdy jest mniejsza od 1, odcinek od $J$ pozostaje odwracalny, więc znak wyznacznika się nie zmienia. Jeśli znormalizowane pochodne zanikają w ogonie, $\eta\to0$ dla ustalonego $r$. Nie wynika stąd wspólna kontrola dla $r\to\infty$ ani znak przed ogonem. Dla $r=1$ wystarcza $f(t)>0$.


### F03 · zatwierdzone

Dla ciągłej dodatniej $f$, przy skończonych momentach i $g_m=I^mf$, gęstość dla $u=s-t>0$ wynosi $u^{m-1}f(t+u)/((m-1)!g_m(t))$. Dla $Z=1/u$ i $0\le j\le m-1$, $(-1)^jg_m^{(j)}/g_m=(m-1)_{\underline j}\mathbb E Z^j$. Dla $m\ge3$, podpisane $T_{2,m}\ge0$ jest równoważne $(m-2)\operatorname{Var}Z\le(\mathbb E Z)^2$ oraz $(m-1)\operatorname{Var}Z\le\mathbb E Z^2$; ostre znaki odpowiadają sobie. Pełna reprezentacja w rzędzie $r$ obejmuje wszystkie momenty przy $m\ge2r-1$. Dla $r\ge2$, $m=2r-2$ problem dotyczy wyłącznie ostatniego wpisu: całka momentu zawiera $f(t+u)/u$ i jest rozbieżna przy ciągłej $f$ i $f(t)>0$, lecz znormalizowany wpis jest skończony i równy $f(t)/g_m(t)$. Nie wolno pisać $0\cdot\infty$. Dla $f(0)=0$ moment może zbiegać (np. $f(s)=se^{-s}$); z samego zera nie wynika zbieżność.

Tożsamość Desnanota–Jacobiego dla bloku Hankela rzędu $p+1$, po zróżniczkowaniu determinantów przez zmianę ostatniego indeksu, daje $T_pT_p^{\prime\prime}-(T_p^\prime)^2=-T_{p-1}T_{p+1}$, bez dzielenia i przy zerach. Minus pochodzi z iloczynu znaków rzędów $p-1,p+1$; sprawdzono jawnie dla $p=1,2,3$. Wymagana regularność sięga $2p$ pochodnych, w zerze prawostronnych. Źródło: [G03](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/README.md#g03).

### D01 · zatwierdzone

Dwie niezależne kontrole potwierdziły mapowanie sześciu odsyłaczy. Wszystkie przepisano na rewizję `cc90e11642c088c7df70389228095200184a0dc6`: ograniczenia liniowe §2, Tw. 4.1 i Lemat 1.1 z §6.1; Limit Two §1 i §13; Deficyt I §10, Wniosek 2; Deficyt II §1, wzór (1). Numer wewnętrznego odsyłacza planu zmieniono z 6.2 na 10.2; numer cytowanego Tw. 6.2 w artykule bez zmian. Identyfikacja rewizji nie zatwierdza pozostałych dowodów.

### R01 · pierwszy dowód przekazany do niezależnej recenzji

Na poziomie 0 znak W5 pełnej thety w zerze leży pomiędzy −3993243730834984210 a −3993243730834984209. Pierwsze 24 składniki z rekurencji P_{k+1}=(1−4y)P_k+4yP_k' i osłona Cauchy’ego reszty do k=8. Ciągłość daje ujemność również w punkcie dodatnim; dla równomiernych węzłów konfluencja po podzieleniu przez h²⁰ daje ten sam znak. Na poziomie 1 wykorzystano 255 ścisłych znaków pivotów na 51 stykających się komórkach z przypiętego certyfikatu dfaede6d37bb019d97a223d500cbade407e0f994, wraz z osłoną pełnego szeregu i granicą przy x=0 (t→∞, nie t=0). Oba kierunki dają m_Φ(5)=1 w pierwszym odtworzeniu; status REVIEW do niezależnego przejścia obu kierunków.

### G01 · pierwszy dowód E1/E4, w recenzji

Dla naprzemiennej sumy e^(−λ_i t) Cauchy–Binet daje podpisany znak (-1)^d, gdzie d=Σ(i_j−j). Przy ilorazach λ_{i+1}/λ_i≥10⁴ stosunek znormalizowanych czynników Vandermonde’a jest ≤2^d i liczba partycji indeksowych ≤2^(d−1). Wobec tego wkład poza bazą ogranicza 2s/(1−4s), a poza bazą i jednym pierwszym przesunięciem 8Es/(1−4s) przy rozmiarze tego przesunięcia E. W E1 λ_i=10^(4(i−1)) i c_{i+1}/c_i=(10⁴)^(M_i−2(i−1)−1/2); sukces na M_r i ujemny świadek w pierwszym rzędzie osiągającym każdy nowy poziom M dowodzą minimalności również na odcinkach stałości. W E4 oba skrajne stosunki q_i^(−5/8) i q_i^(−3/8) są dopuszczone bez wspólnego górnego ograniczenia q_i; zachodzi m_f(r)=2r−2. Nie zakłada się analityczności niecałkowanej funkcji w zerze. Rachunek jest czysto matematyczny; weryfikacja dowodu i publiczna identyfikacja źródła nadal osobne.

### R01 · VERIFIED po ślepej recenzji

Niezależny dowód potwierdził dokładnie dwa kierunki dla tej samej pełnej thety i definicji minimum. Znak W₅(Φ;0)<0, z udowodnioną resztą pełnego szeregu, daje naruszenie warunku na rozdzielonych dodatnich węzłach. Po jednym całkowaniu kongruencja daje właściwe ścisłe znaki wszystkich pięciu podpisanych wrońskianów na całej półosi: domknięcie styków 51 komórek, osłony ogona i dodatni czynnik dla każdego skończonego t≥0. Nie podstawia się t=0 w miejsce x=0 odpowiadającego t→∞. Wniosek m_Φ(5)=1 dotyczy wyłącznie rzędu 5, nie każdej funkcji theta ani nie rozstrzyga S01.

### G01 · E1 i E4: samodzielny dowód dla wszystkich rzędów

Niech $Ih(t)=\int_t^\infty h(u)\,du$ i $m_f(r)$ będzie minimum dla znaków $(-1)^{j(j-1)/2}$ na wszystkich rozdzielonych węzłach w obu zmiennych, $j\le r$.

- **E1:** $M_1=0$, $M_{i+1}-M_i\in\{0,1,2\}$, $q=10^4$, $\lambda_i=q^{i-1}$, $c_1=1$, $c_{i+1}/c_i=q^{M_i-2(i-1)-1/2}$. Wtedy $m_f(r)=M_r$.
- **E4:** $\lambda_1=c_1=1$, $q_i=\lambda_{i+1}/\lambda_i\ge Q=10^4$, $q_i^{-5/8}\le a_i=c_{i+1}/c_i\le q_i^{-3/8}$, bez górnego ograniczenia na ilorazy. Wtedy $m_f(r)=2r-2$.

W obu tezach używamy jednej funkcji $f(t)=\sum_{i\ge1}(-1)^{i-1}c_i e^{-\lambda_i t}$. W E1 i E4 odpowiednio $c_{i+1}/c_i\le 1/100$ i $\le Q^{-3/8}=:s<1/30$. Szereg zbiega jednostajnie do funkcji dodatniej: względnie do $e^{-t}$ reszta jest najwyżej $s/(1-s)$ (w E1 użyj $1/100$ zamiast $s$). Całkowanie wyrazowe daje czynnik $\lambda_i^{-m}$ dla $I^mf$. Dla $t>0$ wszystkie pochodne są lokalnie jednostajnie zbieżne.

Dla podpisanego wrońskianu rzędu $j$, podzielonego przez dodatni moduł składnika bazowego $J=(1,\ldots,j)$, Cauchy–Binet daje szereg $Z$. Zbiór $U=(i_1<\cdots<i_j)$ ma znak $(-1)^d$, $d=\sum_\ell(i_\ell-\ell)$, i moduł równy
$$R_U\prod_{\ell=1}^j\prod_{i=\ell}^{i_\ell-1}
a_i q_i^{2(\ell-1)-m} e^{-(\lambda_{i+1}-\lambda_i)t},
\qquad
R_U=\prod_{a<b}\left(\frac{1-\lambda_{i_a}/\lambda_{i_b}}{1-\lambda_a/\lambda_b}\right)^2.$$
Nieskończoną wersję otrzymujemy przez obcięcia: kwadrat Vandermonde’a jest najwyżej $\prod_{i\in U}\lambda_i^{2j-2}$, więc absolutna suma dominuje się przez potęgę odpowiedniej sumy modułów pochodnej. Przy nieprzesuniętym prawym indeksie $b$ czynniki $R_U$ są równe 1; przy innych ograniczenie mianowników przez $-\log(1-x)\le2x$ daje $\log R_U\le4d/(Q-1)$, zatem $R_U\le2^d$. Dla $d=1$ przesunięty jest tylko ostatni indeks, więc wtedy $R_U\ge1$; **nie** używamy tej dolnej osłony ogólnie na zmiennej siatce. Dla $d\ge1$ jest co najwyżej $2^{d-1}$ możliwości (podziały $d$ są szczególnymi kompozycjami). Jeśli każdy krok w iloczynie jest najwyżej $b<1/4$, to $|Z-1|\le2b/(1-4b)$. Jeśli pierwszy krok ostatniej pozycji wynosi $E$ i pozostałe kroki są najwyżej $b$, to każdy niebazowy składnik zawiera $E$, stąd $Z\le1-E+8Eb/(1-4b)$.

W E1 dla $m=M_r$, $j\le r$ krok jest najwyżej $q^{-1/2}$, bo $M_i-2(i-\ell)\le M_\ell\le M_r$. Przy skoku w $j$, na poziomie $M_j-1$ i w czasie $1/\lambda_{j+1}$ wszystkie wcześniejsze pozycje zachowują osłonę $1/100$, bo $M_\ell\le M_{j-1}\le M_j-1$. W ostatniej pozycji pierwszy krok daje $E=\sqrt q\exp(-(1-1/q))$, a dalsze dają co najwyżej $\sqrt q\exp(-(q-1))\le1/100$. Dlatego $Z\le1-11E/12<0$. Świadek rzędu z początku odcinka stałości stosuje się do wszystkich późniejszych rzędów tej stałości; dla $M_r=0$ dolna granica jest automatyczna.

W E4 dla $m=2r-2$, $j\le r$ każdy krok jest najwyżej $s$, bo wykładnik $2(\ell-1)-m$ jest niedodatni. Dla $j\ge2$, $m=2j-3$, $t=1/\lambda_{j+1}$ pierwszy krok ostatniej pozycji ma $E\ge q_j^{3/8}/e>10$. Wcześniejsze pozycje mają wykładnik najwyżej $-1$, a następne kroki ostatniej pozycji są osłonięte przez $q_i^{5/8}e^{-(q_i-1)}\le q_i^{-3/8}$. Zatem $Z\le 1-2E/3<0$. Kontrolujemy resztę względem tego samego $E$, także przy nieograniczonym $q_j$.

Na górnym poziomie wszystkie pochodne do $2r-2$ zbiegają bezwzględnie i jednostajnie włącznie z zerem: w E1 od $i\ge r$ iloraz kolejnych modułów jest najwyżej $q^{-1/2}$, a w E4 każdy moduł jest najwyżej $c_i$. Nie zakłada się gładkości samego $f$ na brzegu. Przez ścisłe kryterium F01 (kolejny argument Czebyszewa najpierw dla pochodnych, potem przesunięć) górny znak dotyczy rozdzielonych węzłów, także z brzegiem. Dolny znak przenosi się przez zlanie węzłów w dodatnim czasie i wyklucza nawet słabą regularność. Wszystkie jeszcze niższe poziomy wyklucza zachowanie znaków przez całkowanie: po odjęciu kolejnych wierszy wyznacznik zintegrowanego jądra jest całką wyznacznika po rozłącznych uporządkowanych przedziałach. Wynik więc jest dokładny zarówno dla słabej, jak i ścisłej definicji. Nie przenosi się na dowolne obcięcie szeregu.

### G02 · E2: dowolnie duże skoki na parach rzędów

Niech $A_0=0$ oraz $A_n$ będzie niemalejącym ciągiem nieujemnych liczb całkowitych, bez ograniczenia skoków. Przy $q=10^4$, $\lambda_i=q^{i-1}$, $c_1=1$ i dowolnych $D_n\ge0$ (każde skończone) wybieramy
$$b_{2n-1}=-A_n-D_n,\quad b_{2n}=A_n,\qquad c_{i+1}/c_i=q^{b_i-2(i-1)-1/2}.$$
Dla $f(t)=\sum_{i\ge1}(-1)^{i-1}c_ie^{-\lambda_i t}$ zachodzi $m_f(r)=A_{\lfloor r/2\rfloor}$, dla wersji słabej i ścisłej. Jest to jedna funkcja wspólna wszystkim rzędom. Nie jest to realizacja dowolnego ciągu bez warunku stałości na parze $2n,2n+1$.

Sumy początkowe $b_i$ są niedodatnie; stąd $c_i\le q^{-u^2+u/2}$ dla $u=i-1$. Przy każdym ustalonym $k,m$ moduły współczynników $k$-tej pochodnej $I^mf$ są osłonięte sumowalnym $q^{-u^2+(k-m+1/2)u}$. Zatem wszystkie potrzebne szeregi zbiegają także w zerze. Osobno $|f(t)-e^{-t}|\le e^{-qt}/99$. Wybór $D_n=q^{4n}$ daje $c_{2n},c_{2n+1}\le q^{-q^{4n}}$, więc dla $|z|\le R$ całą parę osłania $2q^{-q^{4n}} e^{Rq^{2n}}$; konstrukcja może dać funkcję całkowitą.

Używamy dokładnie normalizacji i osłony Vandermonde'a z G01. Krok w pozycji $\ell$ ma moduł $q^{b_i-2(i-\ell)-1/2-m}e^{-(\lambda_{i+1}-\lambda_i)t}$. Grupujemy kolejne indeksy **w obrębie tej pozycji**: pełna para nieparzysty–parzysty ma sumę $b_i$ równą $-D_n$, dlatego daje najwyżej $q^{-1}$; nieparzysty bez pary daje najwyżej $q^{-1/2}$. Dla parzystej pozycji $\ell=2h$ najpierw wydzielamy krok $i=\ell$; on daje najwyżej $q^{-1/2}$ jeśli $m\ge A_h$. Przy $m=A_{\lfloor r/2\rfloor}$ te osłony obejmują wszystkie rozmiary $j\le r$. Z sumy po $d$ wynika dolny zapas $47/48$ względnie do bazowego składnika, na całej półosi. Nie ograniczamy każdego kroku osobno: pojedynczy późny krok parzysty może być duży.

Jeśli $A_n>A_{n-1}$, bierzemy rozmiar $2n$, $m=A_n-1$ i $t=0$. Tylko pierwszy krok ostatniej pozycji ma wartość $E=\sqrt q=100$ poza osłoną. Występuje on w każdym niebazowym składniku; dla $d=1$ wkład wynosi co najwyżej $-100$, a reszta od $d=2$ jest osłonięta przez $8(1/100)E/(1-4/100)=E/12$. Zatem znormalizowany znak jest najwyżej $1-100+100/12=-272/3$. Przez ciągłość i zlanie węzłów otrzymujemy porażkę także dla rozdzielonych węzłów; przez zachowanie znaku przez całkowanie odpada każdy niższy poziom. Dla odcinka stałości i rzędu nieparzystego korzystamy ze świadka przy pierwszym osiągnięciu wartości $A_n$; gdy $A_n=0$, dolna granica jest automatyczna. Przejście górne do węzłów jak w G01.

Dla obcięcia do $N\ge1$ składników słabe minimum to $A_{\min(\lfloor r/2\rfloor,\lfloor(N-1)/2\rfloor)}$. Dowód: świadek przy $2n$ pozostaje tylko jeśli $2n+1\le N$, z reszty ubywają składniki; wyznacznik rzędu $N$ zawiera sam wyraz bazowy, a większe są zerowe ze względu na rangę. W wersji ścisłej formuła działa do rzędu $N$, a dalej minimum jest nieskończone. W szczególności parzyste obcięcie może usunąć ostatni skok.

### D02 · zlokalizowano źródła tabeli 1024

Odczytano pakiet z generatorami i tekstem dowodu, nie tylko samą tabelę. Dotyczy wyłącznie pierwszego modu theta, bo po u=4t funkcja jest dodatnią wielokrotnością (−D−1/4)exp(5u/4−πe^u). Znaki w t=0 mają kontrolować całą półoś przez szczególny lemat G08.T3 i indukcję z zachowaniem ścisłości niższych rzędów; m=0 wymaga osobnego argumentu. Nie jest to zasada dla pełnej theta ani dowolnej skończonej sumy. Wymagane świeże przeliczenie, oddzielna kontrola G08.T3 oraz publiczna przypięta kopia programu.

### D03 · zgodność przypiętych deklaracji z tezami publikacji

| Zakres | Rewizja i deklaracja | Dokładny zakres |
|---|---|---|
| Rząd pięć | dfaede6d37bb019d97a223d500cbade407e0f994 · W5.nuttall_r5 | Pięć ścisłych znaków dla poziomu 1 i t≥0. Równość minimum wymaga ponadto ujemnego W5 na poziomie 0 z R01. |
| Ograniczenia liniowe | 968c92cada4f54321ea7af586581c687d378d01f · eventually_strictReverseSignRegular_psi_two_mul, eventually_kernelIntegrationOrder_le_two_mul | Duże r na poziomie 2r; exists_reverseSignRegular_psi i kernelIntegrationOrder_attained dają istnienie dla każdego r, nie poziom 2r. Pełna teza matematyczna w N01. |
| Granica 2 | 968c92cada4f54321ea7af586581c687d378d01f · Nuttall.kernelIntegrationOrder_tendsto_two | Dokładna granica 2; ilościowa stała 3 jest osobnym wynikiem matematycznym N02. |
| Deficyt I | 65fb4a9b652ecf5000c61cc2c27257387487e2b3 · eventually_deficit_second_order_of_actual_stopped_geometry | Dla każdego η>0 ostatecznie Δ≥2r/(L+1+η); osobny DeficitISecondOrderSignBridge.lean dla ścisłych znaków. |
| Deficyt II | c96d397ef026bc83e88001399d850544dbe74c41 · eventually_tempo_deficit_upper_of_negative_witness, tendsto_tempo_reciprocal_deficit_error_of_negative_witness | Nierówność, asymptotyka i wynikające granice z jawnym hWitness. N04 zamknięty w audycie matematycznym, ale bezwarunkowy typ nie został znaleziony w tych deklaracjach. |

Plan publikacji, blob f8c70c9993d5aead0493ad252e6606f151a29ccd. Odczyt typów potwierdzony niezależnie; nie jest nową kompilacją ani audytem aksjomatów. Dolny trójkąt N05 i asymptotyczny pas N06 opisane w dzienniku E.

### G03 · kontrola braku minimum dla sumy

Dla f_k(t)=exp(−kt), k=1,2, każde całkowanie ogonowe daje k^(−m)f_k. Każde jądro f_k(x+y) ma rząd jeden, więc spełnia słabą regularność znakową wszystkich rzędów już dla m=0. Natomiast dla sumy po m całkowaniach tego samego argumentu g, podpisany Wrońskian rzędu 2 wynosi g′²−gg″=−2^(−m)exp(−3t)<0: nie istnieje poziom m spełniający słabą regularność znakową rzędu 2. Równoważnie, dla rosnących x₁<x₂ i y₁<y₂ wyznacznik jest dodatnią stałą razy iloczyn dwóch niezerowych wyznaczników tych samych dwóch wykładniczych, obu o tym samym znaku; podpis rzędu 2 zmienia znak. Jest to tylko jedna z części G03.

G03, niezależna recenzja: dla węzłów x₁=y₁=1 oraz x₂=y₂=2 signed minor to dokładnie −2^(−m)e^(−8)(1−e^(−1))². Stąd m_(f+g)(r)=∞ dla wszystkich r≥2, podczas gdy każdy składnik ma minimum 0. To dodatni kontrprzykład w wersji słabej, nie wniosek o klasie superwykładniczej. Inne części G03 są otwarte.

### G03 · XLIX, lokalny próg w przypadku V>0

Sprawdzono pochodną 1/Γ w −N, równą (−1)^N N!, i lokalny budżet przy m=μ+O(1), j=r+O(1). Z (49.7) prawa kolumna b ma skalę Λ d^(−2(s−1−b)) i po normalizacji wspólny wiodący kierunek W z odchyleniem O(r^(−1/8)). Wyraz z k≥2 prawymi kolumnami wymaga ≥k−1 kolumn błędu (dwa W zerują wyznacznik). Suma najmniejszych k różnych odstępów to k(k−1)/2, więc wkład podzielony przez Λ jest O(r^((k−1)(2+1/20−k−1/8))) w oknie (49.12). Dla k=2 wykładnik wynosi −3/40, a dla k≥3 jest jeszcze mniejszy. Parzystość j i wybór m z ograniczonego bloku Vandermonde’a dają ściśle ujemny podpis *pod tymi wejściami*. Nie uznano całego XLIX.1: do kontroli (49.7) z pochodnymi po v na zespolonych otoczeniach węzłów, i osłony górne poza oknem j=r+O(1).

### G03 · prawy moment i zakres górny dla j≥m+D₀

Odtworzenie lokalne (49.7) używa koncentracji logarytmów i osobnej porównywalności normalizacji Z_b(a). Dla porównania średnich po przesunięciu użyto ograniczenia pochodnej logarytmu mnożnika na obciętym uporządkowanym stożku i asocjacji: oba czynniki Vandermonde’a, Δ(s) i Δ(log s), mają nieujemne mieszane pochodne logarytmu. Kontrolę osobliwości przy s_i=0 zapewnia w pierwotnym pomiarze Q_x/(z_i−x)≤1/z_i dla d≥1. Dla N,C≈r dokładne G(N,C)=(C/(C−1))^N−1 zmienia się o O(1/r) po ustalonym przesunięciu parametrów. To pozwala ograniczyć pochodną log Z_b i uzyskać wymagane stałe dla x=a wraz z wejściem zespolonym; nie przedłużać koncentracji na d stałe. Przy d≥D₀ górny koszt zależny od d jest wypukły, bo jego druga pochodna to ψ₁(d+c+b)+m/(d+c+b)². Wystarcza kontrola końców: d=D₀ dobrane z V/(D₀+c+b)<1/2 i d=r−m przy m=ceil(μ+C₁). Niedomknięty pas: wszystkie 1≤j<m+D₀ (w tym j−m=O(1)), dla całej półosi; odsyłacz XL/XLII §7 wymaga oddzielnego audytu. Nie jest to pełne zaliczenie G03.

### G03 · mały pas rzędu: skalarna kontrola a osłona operatorowa

Przy j≤m+D₀ uzyskano h≥ε na karcie siodłowej i sprawdzono warunek obcięcia N>2j−2−m. Dla k=1 odtworzono skalarny potencjał i spadek fazy w pobliżu w=−2. Osobna przesłanka to jednostajna odwracalność macierzy odniesienia oraz kontrola znormalizowanego jądra (odwrotność w parze z wektorami momentowymi) na wszystkich ruchomych wyjściach, także przy końcach obcięcia. Dopasowanie Airy’ego z ρ_A=b¹² daje skalę (qb¹⁸)⁻¹, ale nie ogranicza samo przez się normy Cauchy’ego. Pod warunkiem osłony q^o(1) i zaniku miar z aktualizacji Fredholma wynika iloraz 1+o(1) i brak zmiany znaku do dodatniego ogona. Bez tej osłony nie zaliczono pasa ani G03.

### G03 · kandydat na osłonę operatorową XL §3

Dopasowanie na dyskach b¹² i spadek na wyjściu dają skalę (qb¹⁸)⁻¹; zaproponowana norma operatora Cauchy’ego to O(b⁻²⁴), co wystarczyłoby, bo qb⁴⁸→∞ w rozpatrywanym reżimie. Na odciętej drodze skok jest górnotrójkątny: po sprzężeniu przez N dokładnie anihiluje N(s)e₁. W równaniu Cauchy’ego pierwszej kolumny można więc zastąpić N(w)e₁ przez [N(w)−N(s)]e₁, lokalnie usuwając osobliwość przy obcięciu. Nie przenosi się tego na obie kolumny. Pełna osłona pozostaje otwarta do niezależnej kontroli operatorów między stykającymi się fragmentami na dwóch skalach, ze zgodnymi bankami i orientacją; sama odległość od K w odciętej części nie daje tej kontroli.

### G03 · weryfikacja pierwszego styku

W lokalnej karcie Airy’ego po przeskalowaniu fizycznego promienia (rzędu b^(35/3)) kąt okrąg–wyjście wynosi π/2+O(b^(32/3)). Odległość dwóch lokalnych punktów jest ≥c(s+t), gdzie s,t są odległościami wzdłuż ich gałęzi od styku. Po wspólnym skalowaniu zmiennej z czynnikami pierwiastkowymi dla norm L², blok krzyżowy jest ograniczony przez jądro 1/(s+t). Test Schura z wagą s^(−1/2) daje π i nie zależy od b; znak orientacji nie wpływa na normę. Brzeg soczewki i wyjście są także kątowo oddzielone w tej samej karcie. To nie dowodzi globalnej normy O(b⁻²⁴): trzeba oszacować pary niesąsiednie także po wyjściu ze wspólnej karty i w przejściu Mb≤|w−a|≤η.

### G03 · blok wyjście–łuk w pośrednim klinie

Dla Mb≤t,s≤η górne wyjście i właściwa gałąź K leżą po przeciwnych stronach prostej Re(w−a)=0, z odległościami ≥ct i ≥cs; drugie wynika z kontroli fazy i pochodnej kątowej (39.5). Stąd |w_out−w_K|≥c(t+s). Dla brzegu soczewki osłona utrzymuje się po normalnym odsunięciu z kontrolą pochodnej interpolacji; same słowa o zrobieniu soczewki nie dają tej ostatniej osłony. Carleman daje O(1) dla konkretnego bloku. Do sprawdzenia przejście |w−a|≈b ↔ Mb i połączenie z częścią zewnętrzną przy η.

### G03 · połączenie skali b z pośrednim klinem

W nakładce koło Mb rozdzielone gałęzie kosztują jądro O((r+s)^(-1)). Kawałków jednej gałęzi nie rozdziela się sztucznym dodatnim odstępem: używa się jednego miejscowego operatora Hilberta lub Carlemana. Dla bliskich brzegów soczewki trzeba sprawdzić porównanie z przesuniętym jądrem Cauchy’ego przy wspólnej, regularnej interpolacji; sam moduł 1/|s−t+iε| dawałby sztuczną stratę. Zaproponowana konstrukcja daje lokalną normę O_M(1), nie normę na odcinkach przy zewnętrznym η.

### G03 · styk z zewnętrzną poziomicą przy η

Na η/2≤|w−a|≤2η wykorzystano jedną dokładną poziomicę oraz wspólne normalne odsunięcia. Dolna połowa wynika ze sprzężenia i odwrócenia orientacji. Lokalny ubytek fazy przy brzegu ma osłonę cηb^(35/3); bliskie łuki obsługuje operator przesuniętego jądra Cauchy’ego, rozdzielone przez osłonę odległości i test Schura. Norma bloku jest O_η(1); kolejny audyt musi objąć pary z nieograniczonym radialnym wyjściem i dokładne przycięcia.

### G03 · radialne wyjścia

Recenzja rozdziela warunkowe normy ogon–ogon O(1+|log b|), ogon–zwarta część O(b^−2) i własne współliniowe części przez Hilberta. Anulowanie punktów obcięcia dotyczy pierwszej kolumny i zakłada mały skok. Brak wspólnej normy dla niesąsiednich par zwartych; sama rozłączność nie daje potęgowej separacji.

### G03 · centralne brzegi w części zwartej

Dwa normalne brzegi środkowej karty mają deklarowaną separację rzędu δ_b=b^(35/3) i normę O(1) przez przesunięte jądro Cauchy’ego z ograniczoną różnicą przy regularnej parametryzacji; qδ_b→∞. To jedna para, nie kontrola wszystkich pozostałych oddziaływań.

### G03 · przeciwne soczewki końcowe

Z (39.3) dla wszystkich par brzegu E+–E− przy skali b uzyskano odległość ≥b i długości O_M(b). Bez przekątnej Plemelja daje to przez Hilberta–Schmidta O_M(1). Pozostają niesąsiednie karty zewnętrzne O± względem centralnej C.

### G03 · bloki O±–C

Na jednej poziomicy i przy wspólnej normalnej interpolacji audyt uzyskuje O(1) dla O±–C: jedna gałąź korzysta z norm singularnych przy sztucznym cięciu, rozłączne przeciwległe karty ze stałego odstępu. Brak globalnego zestawienia wszystkich par oraz użycia pełnej normy przy obcięciach.

### G03 · przeciwne bloki okrąg–soczewka

Przy separacji ≥b z lokalnej geometrii i długościach O(b^(35/3)), O_M(b), kwadrat normy Hilberta–Schmidta jest O_M(b^(32/3)), a norma O_M(b^(16/3)); rachunek dotyczy obu kierunków i odbicia. Dokładne wejście separacji wymaga zakresu skalowanej karty E_∓ i normalnego przesunięcia; nie wnioskuje się z samej rozłączności. Do rozliczenia m.in. D–D, D–I/O/C oraz E–O/C i I–C.

### G03 · D–D, D–I, D–O, D–C

Przy fizycznym promieniu δ_b=b^(35/3) i odstępie 2b+O(δ_b) między przeciwnymi okręgami norma bloku wynosi O(δ_b/b)=O(b^(32/3)). Dla D–I odległość od okręgu na pierścieniu r=2^jMb wynosi ≥c_M r, a długość O(r), więc suma wkładów do ∫|dz|/|z−a|² wynosi O(1/b) z szeregu geometrycznego, nie O(log(1/b)/b). Norma O(b^(16/3)); dotyczy obu znaków. D–O, D–C: stała dodatnia separacja i ograniczona długość drugiej karty dają O(b^(35/6)). Osobno pozostają bloki niezwiązane z okręgami i weryfikacja globalnego złożenia.

### G03 · pozostałe główne typy bloków

Rozdzielenie zakresów promieniowych i długości O_M(b), O(η), O(√κ) daje kandydackie osłony E–O, E–C i I–C; przeciwległe O mają stałą separację dla ustalonych η,κ. Pięć typów D,E,I,O,C daje 15 par nieuporządkowanych, wszystkie wpisane do tabeli. Nie jest to złożenie operatora: pozostają wszystkie niesąsiednie podkarty dyadyczne I i wspólne odsunięcie obu brzegów tej samej połowy O, także przy zmianie parametryzacji.

### G03 · suma podkart dyadycznych I

Dla niesąsiednich skal dokładna separacja rzędu max(r_j,r_k) i długości O(r_j), O(r_k) dają normę Hilberta–Schmidta O(2^(−|j−k|/2)). Dla bloku głównego i dwóch sąsiednich używa się regularnych parametrów obu normalnych brzegów oraz Hilberta, Carlemana i przesuniętego Cauchy’ego. Test Schura na macierzy norm bloków daje O(1) niezależnie od liczby pierścieni, a sztuczne cięcia nie powodują dodatkowych wyrazów Plemelja. Wniosek wymaga wspólnych regularnych odsunięć; nie obejmuje złożenia dwóch brzegów zewnętrznej karty O.

### G03 · obie strony tej samej karty O

Wspólna parametryzacja długością łuku zachowuje orientację i normalną przy I–O oraz O–C. Konstrukcja dodatniej gładkiej szerokości i osłona jej pochodnych w skali δ_b dają kandydackie O(1) w obu kierunkach poprzez przesunięte jądro i ograniczoną resztę; brak składnika Plemelja pomiędzy rozłącznymi brzegami. To uzupełnia lokalny zapis XL, ale nie stanowi jeszcze globalnego złożenia (w tym radialne ogony i cięcia).

### G03 · złożony operator geometryczny XL

Rozłączny podział na stałą liczbę rodzin, z podkartami I potraktowanymi łącznie, prowadzi do normy O(b⁻²), a z b²≳1/log q do O(log q) w rozpatrywanym reżimie XL. Największy koszt daje blok ogony–zwarta część; radialne ogony między sobą mają koszt O(1+|log b|). Sztuczne końce nie tworzą mas punktowych, lecz druga kolumna może mieć logarytm. Usuwalność dla jądra korzysta osobno z anulowania E(s)n(s)=0 dla pierwszej kolumny. Wynik geometryczny nie zastępuje kontroli małego skoku.

### G03 · rachunek małego skoku

Przy obu kartach Airy’ego osłony to K_q/(qb²⁴) na okręgach oraz K_q exp(−cqχ_q b¹⁸) na soczewce i krótkich wyjściach. Iloczyn z O(b⁻²) jest o(1) przy źródłowych skalach b,χ i K_q=q^{o(1)}. Pierwsza niezweryfikowana przesłanka to holomorficzne (31.2) na poszerzonej rurze z niezerową dokładną amplitudą i kontrolą jej pochodnej logarytmicznej. Dla ogonów (31.3) daje L¹, nie L∞ skoku; odcięte momenty aktualizuje się osobno.

### G03 · poszerzona rura dla k=1

Z (39.9) i deformacji XL §2 raport otrzymuje względny błąd O((qε)^(-1/5)) na rurze o szerokości porównywalnej z b⁶ dla obu sprzężonych końców. Przy tej przesłance niezerowość wynika z błędu <1/2, a Cauchy na dysku promienia cb⁶ daje błąd pochodnej logarytmicznej O(b⁻⁶(qε)^(-1/5))=o(1). Wniosek nie uogólnia automatycznie odcinka łączącego na k≥2 i nie zastępuje kontroli pełnej miary resztowej z dokładnym jądrem.

### G03 · skala ogona przy kurczących się kartach XL

Przy radialnym obcięciu t_c∼b⁴ lokalna faza ma skalę b^(1/2)t_c^(3/2)∼b^(13/2). Dla k=1, na krótkim odcinku długości cb⁶ w rurze z niezerową amplitudą, daje to dolną osłonę wariacji c b⁶ exp(−Cqb^(13/2)). To wyklucza użycie stałego c_*>0 z (31.3) jednostajnie przy b→0, nie przeczy słabszemu zapisowi XL §2. Z osłonami (39.6), (40.4) i deformacją dalekiego ogona otrzymuje się górny rząd exp(−cqb^(13/2)); reszta radialna zawiera całkowalną potęgę (|w|/|A|)^(-qε²). Dokładne jądro z XXIII.3 ma koszt q^{o(1)}, a Hadamard i j^{j/2}/j!≤e^j dają błąd o(1) bez kosztu wykładniczego w p. To dotyczy mechanizmu k=1 i wymaga odwracalności macierzy odniesienia. Dosłowne XL.1 dla k≥2 pozostaje do odtworzenia z nieliniową H_L.

### G03 · nieliniowy łącznik przy górnym końcu

Dla ustalonego k≥2 raport oblicza dokładny prefaktor e^(νz₀)H_L′(z₀)/sqrt(w(H_L′−H_L″)(z₀)). Prawy koniec długiego łącznika zachowuje stratę cqb² w pełnym wykładniku, a błąd lokalny ma rząd (qε)^(-1/5). Osłona analogiczna dla lewego końca i ucięcia Taylora pozostaje zależna od jednostajnych (39.9),(40.4); nie zaliczono całej powiększonej rury ani dolnego końca.

### G03 · kontrola lewego końca dla k≥2

Przy danych (39.2)–(39.3) raport rozlicza skasowanie składników rzędu ε, uzyskując w A wartość −2h+O(h^(3/2)+h²log²(1/h)) i koszt O(b⁴+b⁶)=o(h) na powiększonej rurze. Zaokrąglony stopień obcięcia N=2p−m+⌊qε²⌋ zachowuje dodatkową potęgę na radialnym wyjściu, co pozwala przejść do (40.4); dla całkowalności trzeba zachować rzeczywisty, zaokrąglony wykładnik. To uzupełnia osłonę lewego końca łącznika, nie całą amplitudę na środkowych kartach i obu nakładkach.

### G03 · sklejenie amplitudy dla ustalonego k≥2

Dolna karta jest sprzężeniem górnej; orientacje gaussowskie i znak pierwiastka zgadzają się przez kontynuację od w>0. Zmiana skończonej drogi przy tych samych końcach daje dokładnie zero. Na nakładce cb≤π−arg(w)≤2δ względny budżet jest C(qε)^(-1/5)+q^M exp(−cqh) przy poprzednich wejściach skalarnych i małym δ. Bufor cb⁶ daje czynnik b⁻⁶ w oszacowaniu pochodnej. Nie zaliczono pełnej macierzy ani nieskończonego ogona dla k≥2.

### G03 · pełna macierz przy jawnych wejściach

Raport wiąże dokładne momenty, rzeczywistą parametryzację i rozkład M=M°+ΔM. Przy wejściach fazowych i kontroli pierwszej kolumny z XXIII (23.3) wariacja jest O(exp(−cqb^(13/2))), jądro q^{o(1)}, a pełne rozwinięcie przez Hadamarda ma majorantę geometryczną (j^{j/2}/j!≤e^j), bez dodatkowego kosztu wymiaru p. Daje to det M/det M°=1+o(1) przy odwracalnej M°. Pozostaje pełny zakres i przeniesienie podpisu, a nie kolejny rachunek Fredholma.

### G03 · pokrycie parametrów i punkt kotwiczący

Raport uzasadnia przejście od niezerowości w poszczególnych zakresach do podpisu po jednej ciągłej fizycznej macierzy, bez żądania ciągłości M°. Pokrycie granicy λ=2, ε→0 korzysta z poprzedniego G03/R; dla λ→2, ε→e>0 sprawdzono margines geometrii i obcięcia, ale jednostajne osłony dokładnego przedłużenia z XXXII §§1–3 nie zostały odtworzone niezależnie. XXXII.2 źródłowo ma λ∞<2. Oddzielnie pozostają odziedziczone XVIII–XXV (ścisły znak ogona) i XXVI (λ∞≤1). Całe XL.1 niezaliczone.

### G03 · dodatnia granica ε w XXXII

Literalny warunek 2(λ−1)<2 nie pokrywa λ→2. Raport zastępuje go 2(λ−1)≤3 i zwiększa stopień obcięcia (B_*≥12), bez powiększania stałej C₁ z osłony przedłużenia. Dla ustalonego dodatniego limitu e pozostają zależności od ścisłej geometrii (c₂,c₄>0); nie twierdzi się jednostajności przy e↓0.

### G03 · ścisły kąt konturu przy dodatnim e

Dla λ→2, ε→e>0 raport uzyskuje c₂,c₄ na właściwych drogach. Przy a=0 wyjście radialne ma zerowy zapas i trzeba odchylić je w lewo, co pozwala zachować ścisłość na odpowiedniej karcie. (30.6) przenosi się tylko na ustalone zwarte fragmenty; daleki ogon wymaga niezależnego rachunku dokładnego (30.7).

### G03 · dokładne (30.7), także na odchylonym wyjściu

Dla ustalonego e>0 i λ→2 użyto dokładnych równań końców J₀=0, J₁=2λ, a nie ich wartości granicznych. Jednostajne rozwinięcie G′=λ/w+O(w⁻²) z ustalonego obwodu, normalizacja w nieskończoności i ograniczoność Re ℓ dają D_q=2(λ−1)log|w|−Re ℓ+O(1/|w|). Przy a=0 graniczny koniec 2i ma M(2i)=1/2−i; na odchylonym wyjściu D_q≤3 log v+C także przy przechodzeniu a_q przez zero. Nie jest to jeszcze zanik ważonej transformaty, który wymaga literalnej osłony XXXII §2 po odchyleniu.

### G03 · tłumienie dalekiego odchylonego wyjścia

Dla λ→2, ε→1, a=0 raport uzyskuje od ustalonej wysokości V osłonę ważonej transformaty e^(−q/4)v^(−q/4). Odchylenie daje Re w≤−cv, lewy promień x omija biegun x=1, a gałąź logarytmu jest ustalona. Po uwzględnieniu v^(3q) wystarcza B_*/2>3 w tym rachunku dalekiego ogona; wybór B_*=8 nie zastępuje większego obcięcia, jeśli będzie potrzebne na części zwartej. Daje całkę O(e^(−cq)); nie dowodzi zgodności odcinka A_q–V ani całego XL.1.

### G03 · odcinek zwarty przy a=0

Przy dokładnych końcach i (32.5) raport rozdziela lokalne dojście do końca A_q (bez stałej ujemnej straty aż do końca) od odchylonej części zwartej z wykładniczym zanikiem. Zachowuje dokładną amplitudę i tę samą transformatę na sztucznym podziale w V, również dla a_q zmieniającego znak. Nie oznacza niezależnego dowodu (32.5). Następne wejście G03 to jedna rzeczywista kotwica XVIII §2/XXV §3 przy rosnących rangach i w literalnym zakresie XL.1.

### G03 · kotwica rzeczywista i małe rangi dla ustalonej rodziny

Raport odtwarza znak na ogonie przy A(t)≥8192p dla dużego t, stąd A(t)≥8192r dla p≤r, oraz niezależną kontrolę małych rang p≤ηm na całej półosi przy dużym m. Zależności od ustalonej rodziny, w szczególności od ustalonego całkowitego k≥2, nie dają jednostajności w k→∞. Pozostaje zakres p>ηm_r, A(t)<8192p, w którym niezerowość wymaga innych kart XXVI/XXXI/XXXII/XXXIX–XL.

### G03 · rozbicie zakresu λ∞≤1 w XXVI

Raport rozdziela dodatni limit ε, λ∞<1 przy zanikającym ε i narożnik (1,0), z właściwymi progami liczby momentów. Standardowe J=⌊qε⌋ działa poza narożnikiem; w nim wybór n=⌊γq⌋ daje potrzebny zapas zakresu momentów, nie dowodzi jednak małości pełnych członów brzegowych. Przed dalszym złożeniem brak niezależnej, jednostajnej (21.4) dla dokładnej pojedynczej wagi, szczególnie wraz z lewym przedłużeniem przy θ→1. Osobno pozostają osłony przekształconych całek i pierwszej kolumny w narożniku.

## 19 grudnia, 09:30 CET — G03, amplituda w ustalonym reżimie

Dla ustalonego całkowitego k≥2, ε→e>0 i λ∞≤1 otrzymano w stałych zwartych otoczeniach siodeł w prawej półpłaszczyźnie wspólną normę O((qε)^(−1/5)) względnej dokładnej pojedynczej amplitudy, również gdy θ→1. Lewy szew i człony brzegowe mają koszt O(exp(−cq)) po wyborze M₀ przy zapasie w Re w; po prawej Re(wH″)≤0, a −e^s cos ψ daje wklęsłość, z gaussowską stratą rzędu (qε)^(1/5) poza oknem (qε)^(−2/5). Dolną część kontroluje dokładne sprzężenie. Nie jest to norma jednostajna przy e→0 ani dowód globalnego warunku dla dokładnej macierzy.

## 19 grudnia, 09:50 CET — G03, człony brzegowe w narożniku

XXVI: przy n=⌊γq⌋ znoszą się człony w x=0; jeden krąg Cauchy’ego osłania pochodne do n. Na skończonej drodze, przy γ<r_*c₀/10 i u_*<γ log(10)/2, po normalizacji całkowita suma brzegowa i reszta są O(e^(−cq)), niezależnie od δ/ε. Przesłanki zależne od zwartej drogi nie obejmują wyjścia v≥V. Oddzielne prace: główna amplituda (21), a potem (26.4) na wyjściach.

## 19 grudnia, 10:10 CET — G03, główna całka w narożniku

Dla (λ,ε)→(1,0) w skończonej drodze dokładne siodło fazy H_L, osłona lewego ramienia i prawa deformacja dają w oknie (qε)^(−2/5) mnożnik Gaussa oraz wspólną względną osłonę O((qε)^(−1/5)) dla górnej i dolnej drogi. Poza oknem strata rzędu exp(−c(qε)^(1/5)). Przy ε≥1/(kL) jest to O(q^(−1/5)(log q)^(1/5)); nie trzeba warunku na stosunek δ/ε. Nie obejmuje (26.4) na wyjściach ani całej niezerowości.

## 19 grudnia, 10:30 CET — G03, odchylone wyjścia XXVI

Przy ustalonych γ,d>0 podział w x_c=1/2, osłona Cauchy’ego z r_c=1/4 i n=⌊γq⌋ dają (26.4) w całym v≥V. Po zachowaniu tego samego G_q i ℓ_q znormalizowana gęstość ma wspólną osłonę 2exp(−cq)(v/V)^(−cq); obie wariacje są O(exp(−c′q)). Nie należy rozszerzać jej na γ,d malejące z q. Osobno potrzebna zgodność dokładnego jądra (23.3) i aktualizacja macierzy.

## 19 grudnia, 10:50 CET — G03, aktualizacja macierzy w narożniku

XXVI §4: podział w x_c=1/2 zachowuje tożsamość momentów i normalizację G_q,ℓ_q. Skok zeruje na miejscu właściwą pierwszą kolumnę; zastąpienie licznika przy obcięciu przez iloraz różnicowy pozwala uzyskać ograniczenie na obu wyjściach, również w punkcie styku i na przekątnej. Przy hipotezach XXIII.2 oraz odwracalności skończonej M° z osłoną ogona O(exp(−cq)) wszystkie rzędy aktualizacji dają iloraz 1+O(exp(−cq)). Wykazano zastosowanie, nie pełny niezależny lemat XXIII.1 dla literalnej M°.

## 19 grudnia, 11:10 CET — G03, jednorodna kontrakcja

Dla narożnika (λ,ε)→(1,0) hipotetyczny wektor z jądra literalnej M° daje wiersz wielomianu i transformaty Cauchy’ego z zanikiem po wykorzystaniu momentów. Modele buduje się bez niejednorodnego rozwiązania; przy osłonie danych skalarnych i geometrii skok daje kontrakcję na L². Logarytmy na sztucznych obcięciach są w L² i nie zostawiają residuów. Jednorodny wiersz znika, co wyklucza osobliwość M° bez założenia niezerowości pełnej macierzy. Pozostaje kompletność przypadków w XL.1.

### 19 XII 14:30 CET — A01/R, przypadek II: z normy transportu do pełnego ilorazu
Przy wspólnej, już odwracalnej M° i mieszanych osłonach na wspólnych powiększonych domenach fizycznych teleskopujemy po prawych zmiennych Fredholma. Dla stopnia n wzrost Hadamarda n^(n/2) z dodatkowym n od teleskopowania przegrywa z n!. Suma daje C_A T^(2D) ε_q, bez dzielenia przez 1+Z ani odwracania zachowanego bloku; β²≳T⁻² i ε_q≤exp(−c_jR+o_j(R)) dają o(β²) przy schodkowym wyborze progów. Warunkowe na jednostajnych (146.2), (23.3), CI(101.2) po normalizacji i ograniczonej normie bloku końcowego. Dalekie ogony nie są częścią wykładniczego transportu: pozostają wspólne i są usuwane osobno. Nie zamyka A01.

### 19 XII 14:50 CET — A01/R, jedna mieszana para przy wyjściu
Przy jednej zmiennej końcowej i jednej prawej pierwsza kolumna trójkątnego skoku jest niezmieniona; postać wielomianowa testu usuwa pozorną przeszkodę holomorficzności na wyjściu, w ustalonym etapie j i poza głównym łukiem. Zachowano fizyczny mnożnik (122.4). Nadal potrzebna osobna jednostajna osłona wzrostu na brzegu używanym w (146.2), nie wynika ona z samego anulowania.

### 19 XII 15:10 CET — A01/R: obwiednia testu na brzegu, ustalony j
Dla jednej zmiennej końcowej i jednej prawej wzrost testu to co najwyżej O_j(log T) w logarytmie; po uwzględnieniu zapasów ścisłej przewagi i deformacji dostajemy po podzieleniu przez β² osłonę exp(−(δ_j+c_side,j)R+o_j(R)). Wniosek jest warunkowy na (23.3) na obu powiększonych domenach i na źródłowym (146.2). Nie stwierdzono dodatniego zapasu wspólnego dla wszystkich j; potrzebny jest porządek schodkowy progów.

### 19 XII 15:30 CET — A01/R, zakres (146.2) po kontroli źródła
Stały etap i holomorficzność testu nie gwarantują identyfikacji fizycznych pochodnych po rozcięciu drogi. (176.4) szacuje całą podpisaną dyferencję holomorficzną; wypisany w GAPS komutator bez dodatkowej homologii pozostawia otwarty przypadek d≥1. W modelu d=0 konkretny komutator znika. Nie używać wyników warunkowych z tego toru jako domknięcia A01.

### 2026-12-19 15:50 CET — A01, wspólna droga zamiast różniczkowania końców

Dla ustalonego argumentu końcowego e czynnik normalizujący w zmiennej w anuluje się dokładnie w minorze 2×2: po pomnożeniu przez exp(q(2G(w)−ℓ)) dostajemy, z dokładnością do stałej zależnej od e, wielomian P(e,e)P(w,w)−P(e,w)P(w,e) stopnia ≤2p−2, gdzie P to surowe jądro z jedną M°. Przy m=2q oraz p<q wystarcza to do zaniku na zamknięciach pierwotnych pionów przy ustalonym q, lecz nie jest osłoną asymptotyczną. Na wspólnej fizycznej drodze różniczkowanie pomocniczej wagi a daje (−∂ₐ)^d e^(−aY)=Y^d e^(−aY). Gdy H(a,b)+C(a,b)=F_phys(a) reprezentuje pełny rozkład, H odpowiada drodze lokalnej, a C pełnemu homologicznie zgodnemu uzupełnieniu, wszystkie mieszane pochodne z dodatnim rzędem względem b sumują się do zera. To usuwa komutator na poziomie dokładnego rozkładu, nie dowodzi osłony samego uzupełnienia.

Na wspólnym dysku w logarytmicznej współrzędnej wagi x=log(a/a₁)/T, |x−ξ_B|≤4/T², wariant mieszany potrzebuje względnej straty na lokalnych bokach i jedynie bezwzględnego exp(−cR+o(R)) dla wszystkich dalszych uzupełnień. Dopiero po tej kontroli (176.4) stosuje się raz do złączonej holomorficznej reszty i daje −D_B w obydwu wyrazach. Tam, gdzie Re P_B−D_B≤−δR i D_B≥0, oba wyrazy są o(β²) dla β≳T⁻¹ oraz R≫log T; nie trzeba wymagać mocniejszej względnej postaci (146.2) od każdej dalekiej części. Nadal brak pełnej bezwzględnej osłony dla wszystkich zespolonych wag na wspólnym dysku z faktycznymi uzupełnieniami, a nie tylko dla rzeczywistych węzłów. A01 pozostaje CONDITIONAL.

### 2026-12-19 16:10 CET — A01, osobna część przejściowa

Na wspólnym dysku w logarytmicznej wadze rotacja a/a_B jest ≤4/T. Proponowana kontrola odległych końców XC–LXXIX wykorzystuje dodatni cosinus na dalekim prawym końcu i osobne tłumienie na lewym początku/wysokim pionie; odzyskany −D_B jest jednokrotny przez (176.4). Nie można jednak traktować całego lewego pionu jako części bezwzględnej: ograniczony dolny odcinek przejściowy wymaga dokładnej względnej straty od Re P_B na wspólnym dysku i jednego prawidłowo sklejonego szwu. Nie wpisujemy (146.2) jako zaliczonego. Wcześniejsze ujmowanie J_n jako obowiązkowego dla każdego prawego bloku było zbyt szerokie; zakres odcięcia trzeba zidentyfikować z literalną reprezentacją.

### 2026-12-19 16:33 CET — A01: dolny pion przejściowy

Część skalarna na nieruchomym dolnym odcinku ma zapas na pełnym logarytmicznym dysku po odseparowaniu od siodła; dodatnie minimum przy ustalonym etapie j pochłania rotację a/a_B rzędu O(1/T). Zachowany jest warunek wejściowy: rzeczywista droga w na odcinku i łącznikach, z budżetem B(X)+O_j(T⁻²) oraz stratą poza siodłem. To właśnie deklaruje LXXIX §2; wyprowadzenie dla literalnego konturu nadal oczekuje na niezależną kontrolę. Nie zamyka całego (146.2).

G03/R (19 XII, 15:50 UTC): przy p/q→1 i ε→e>0 suma brzegowa z XXI §3 ma jednostajny wykładniczy zanik względem siodła na ustalonej zwartej drodze po prawej od osi. Dla J=⌊qε⌋ dysk przy −M₀ daje |h^(j)|≤C_M j!/(cε)^j; j!≤(qε)^j. Po ustaleniu drogi wybór stałego M₀ pokonuje geometryczną sumę i wkład fazy; J−2p+2+m≥qε/2. Dotyczy jednowagowej karty; pozostaje reszta (21.4) i przejście do pełnego konturu.

G03/R (19 XII, 16:10 UTC): po sumie brzegowej zrekonstruowano dokładną całkę dla jednej wagi w (21.4) na tym samym zwartym konturze i p/q→1, ε→e>0. Pozioma droga przez siodło zachowuje Re D≥u*/2, ścisły spadek i znormalizowany błąd O(q^−1/5). Wynik korzysta z geometrii XXI §2; nie obejmuje przywrócenia wysokich pionów w XXI §4 ani pełnego XL.1.

G03/R (19 XII, 16:30 UTC): w λ→1, ε→e>0 wysokie piony przy jednej fizycznej wadze i tym samym J dają wykładniczo małą wariację; rzędy momentów pozostają <2p−1, a sprzężenie daje rzeczywiste macierze. Z dokładną odwracalnością XX.2 i osłoną K_q z XXIII aktualizacja wyznacznika ma iloraz 1+O(e^−cq)>0. Sam iloraz nie dostarcza dodatniej kotwicy; wejścia XX.2/XXIII i kotwica są sprawdzane oddzielnie.

G03/R (19 XII, 16:50 UTC): sklejenie dla λ→1, ε→e>0 korzysta z XXIII.2 także w punktach obcięcia i na nieskończonym przedłużeniu. Po rzeczywistym ilorazie bliskim 1 znak testu zadaje kotwica XVIII §2/XXV §3 na literalnej randze i tym samym, niekoniecznie parzystym m_r. Jest to wykluczenie zer w jednej gałęzi, pod podanymi wejściami analitycznymi. Nie obejmuje całej alternatywy XL.1.

G03/R (19 XII, 17:10 UTC): w dodatkowej gałęzi ε→0 i Δ/ε→∞ odtworzono dokładne przedłużenie Taylora i wykładniczo małą resztę w transportowanej końcówce przez n=⌊γq⌋ całkowań przez części. Do niezależnej certyfikacji pozostaje dokładny Gauss XXVI §2 i osłona ukośnych nieskończonych wyjść; pełnego XL.1 nie zaliczono.

G03/R: w gałęzi λ→1, ε→0, Δ/ε→∞ niezależny zwarty rachunek Gaussa zachowuje ν=1−i/10, Re(Dν²)≥c i błąd O_log(q^−1/5). Nie jest to wynik dla nieograniczonych ukośnych wyjść XXVI §3 ani pełne XL.1.

19 XII (G03 i A01): skośne wyjścia XXVI §3 po skasowaniu przy zerze dają całkowalny `exp(−c q)(v/V)^(−c q)` dla tej samej wagi i zachowują wszystkie momenty przy `n=⌊γq⌋`. Pozostaje kontrola XX.2/XXIII.2 na dokładnej macierzy odniesienia. W A01 dopasowano zewnętrzne ramiona `w` do obu krawędzi `v=±h₂` z tym samym kosztem podpisanym; globalne wstawienie `X_m,U_-` nadal nieprzyjęte.

19 XII: G03 w gałęzi `Δ/ε→∞` domyka użycie XX.2/XXIII.2 dla tych samych momentów, warunkowo względem osłon skalarnych. Nie jest to całe XL.1. A01: bilans `X_m,U_-` dla globalnie zdefiniowanego minoru z jawnym marginesem nie uzasadnia (146.2) dla dowolnych lokalnych testów H∞; ich holomorficzne przedłużenie na drogę zewnętrzną nie jest dane.

19 XII: G03, gałąź `0<λ∞<1, ε∞=0` ma całkowalną osłonę wysokich pionów `O(exp(−cq))` przy dokładnej wadze i obcięciu `J`; pozostają skończony kontur i jego jądro. A01: lokalny Cauchy zachowuje `−D_B` z kosztem `o(R)` lokalnie, ale nie przedłuża dowolnego testu H∞. Fizyczną wersję należy sprawdzić dla konkretnego globalnego minoru.

19 XII: dla G03, `0<λ∞<1, ε∞=0`, dokładny skończony kontur spełnia wejścia XXI i XX.2 dla tej samej wagi i literalnego J. Nadal trzeba połączyć małą wariację ze ścisłą osłoną dokładnego jądra na częściach dołączanych. A01: dla wskazanego fizycznego minoru powrót do wielomianu pozwala przejść przez sztuczne wyjścia normalizacji; warunkiem pozostaje zakres źródłowej osłony XXIII na całej drodze.

### A01/R: domena osłony XXIII.2 (19 XII 20:10)
Oszacowanie na zewnętrznych drogach obejmuje węzeł tylko po sprawdzeniu, że oba argumenty oddalone są od głównego łuku o co najmniej T^−8. Węzły na skali ρ=T^−10 nie łapią się pod samo (23.3); potrzebna lokalna zszywka, wspólna amplituda i norma Cauchy'ego dla faktycznego konturu. Nie kwalifikujemy pełnego A01 jako zamkniętego.

### A01/R: sztuczne węzły a fizyczna droga (19 XII 20:30)
Zszycie na literalnej amplitudzie usuwa sztuczny skok, lecz samo przejście od L² do osłony punktowej przy węźle ρ=T^−10 pozostaje otwarte. Na rozpatrywanej drodze odsuniętej o ε⁵∼T^−5 od K taki węzeł nie jest jednak potrzebny do osłony XXIII przy d=T^−8. Jeżeli potrzebna będzie osłona w samym węźle, wystarczy (oprócz rzeczywistej analitycznej zszywki) jednostajna długość lokalna konturu, skończenie wiele poprzecznych przecięć okręgu rzędu ρ i wielomianowo osłonięte mnożniki sektorowe. Wtedy całkowanie po okręgu przenosi osłonę Cauchy'ego E/√dist do wnętrza z kosztem O(E/√ρ), gdyż kątowa osobliwość 1/√|θ−θ₀| jest całkowalna. Konkretne przesłanki geometryczne pozostają do sprawdzenia.

### A01/R: lokalna osłona węzła poza głównym łukiem
Dla przecięcia sztucznego okręgu Airy'ego z wyjściem lub brzegiem soczewki poza K, rozważono zszywkę na dokładnym f_q i przeniesienie skoków na odległość r_ν=c₀χρ ≳ (log q)^−11. Z osłony L² gęstości dostajemy punktowo koszt O(E_q/√r_ν) tylko przy jednostajnej kontroli przesuniętych skoków i operatora Cauchy'ego; nie rozciągamy tej konstrukcji na przecięcie z K.

### A01/R: kontakt z K nie jest przesłanką dla fizycznego minoru
Dokładne zszycie przy styku sztucznych krawędzi z K nie wymaga wspólnej osłony punktowej na samym K dla tego wyniku. Fizyczny minor idzie poza kartą węzłową. Następny etap to kontrola wejść koniecznych na literalnym konturze, zamiast silniejszego twierdzenia na całej karcie.


### Kontrola A01 — 19 XII, 20:30 UTC

Najwęższy cel dla konkretnego fizycznego minoru to osłona \(e^{o(q/\log q)}\) znormalizowanego jądra na zwartym fragmencie drogi i na okręgu obejmującym cięcia. Jeżeli \(w^2g_{e,q}(w)\) jest jednowartościowy i holomorficzny na zewnętrzu wraz z nieskończonością, zasada maksimum przenosi osłonę z okręgu z czynnikiem \(V^2/|w|^2\). Odwracalność i sam stopień wielomianu nie dają żądanej osłony: dla \(M=\operatorname{diag}(1,\eta)\) surowy minor równy jest \((w-e)^2/\eta\). Otwarta jest weryfikacja dosłownej pierwszej transformaty z pionem, łącznikiem oraz obiema obciętymi całkami interpolacji XLI (41.2), w tej samej zespolonej domenie.


### A01 — 19 XII, 20:50 UTC: interpolowane odcięcie a jądro na okręgu

Rozwinięcie Taylora pod pionem kasuje dokładnie dolny koniec osobno dla \(N=n,n+1\), więc także dla wypukłej interpolacji. W reżimie \(0<k<1-2/\pi\) osłona na dysku odcięcia \(\exp(O(\log q)+O(q^{1-\xi}))=e^{o(q\varepsilon)}\) jest dostateczna; nie trzeba zastępować jej nieudowodnionym \(q^C\). Na górnym końcu po normalizacji główna suma kosztów pionu \(-u(1-X_c)+2\varepsilon(\pi/2-Y_c)\) pozostaje ścisła przy źródłowym zapasie karty \(d_1<1\). Na pełnym okręgu \(|w|=V\) nie wolno używać tego samego odcięcia: przy ujemnej osi \(\tan(\arg w/2)\) przestaje być ograniczona, a znak \(-u(1-X_c)\) się odwraca. Wymagana osobna kontrola jądra na okręgu, nie rozszerzenie lokalnej osłony amplitudy.

### A01 — 19 XII, 21:10 UTC

Odtworzono zależne przejście dla zewnętrza: przy małym dokładnym skoku, osłonie operatora i dodatniej odległości pełnego okręgu od konturu błędu reprezentacja Cauchy’ego kontroluje \(R-I\) oraz \(R'\); ograniczona kolumna \(RN_qe_1\) i jej pochodna kontrolują jądro i przekątną na okręgu. Zewnętrzne \(|w|^{-2}\) nie wymaga już osobnego modelu siodłowego. Identyfikacja z \((M^\circ)^{-1}\) jest dopuszczalna dopiero po niezależnym wykluczeniu osobliwości macierzy odniesienia; małość skoku dla dokładnej pierwszej wagi pozostaje wymaganym wejściem.

### A01 — małość skoku a ewaluacja jądra przy ruchomej kotwicy

Jeżeli kotwica zmienia wyłącznie argument minoru, jej podejście do \(K\) samo w sobie nie zmienia skoku pomocniczego problemu. Nie daje to jednak osłony wartości jądra przy kotwicy. Jeżeli ruch kotwicy wymusza również przesunięcie brzegu soczewki na odległość \(b_q\ll\rho\), nie wolno zachować starego zapasu \(q\rho^{3/2}\) bez nowego dowodu. Budżet Airy’ego dla niezmienionej soczewki nadal wymaga zespolonej wersji (41.2) dla jednej literalnej pierwszej wagi na całej rurze.

