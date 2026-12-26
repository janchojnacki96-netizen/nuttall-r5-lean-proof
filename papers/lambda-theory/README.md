# Teoria lambda (Λ) — plan badań

**Status:** 26 grudnia 2026 · druga seria, audyt wewnętrzny i artykuł do recenzji · PR #242 otwarty.  
**Zakres:** 8 etapów A–H, 63 zadania.  
**Zależności:** [ogólna teoria regularizacji — PR #241](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/241), [R5 — formalizacja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/NuttallR5.lean), dotychczasowe badania nad dodatniością D(n,r) i kongruencją trójkątną. Korzystanie z wyników innych gałęzi wymaga wskazania konkretnego twierdzenia, jego założeń i wersji źródłowej; plan nie przyjmuje automatycznie wyników roboczych za dowiedzione.

## Lambda XIV · pierwsze wyrównanie dwóch momentów

[Test i dowód kryterium](LAMBDA_XIV.md) · [Dwie fazy i pełne wiersze](LAMBDA_XIVb.md) · [Certyfikat](check_lambda_XIV.py) · [Kontrola](KONTROLA.md) · [Wykres](Lambda_XIV_DNR.png)

**Wynik do recenzji bez twierdzeń tensorowych.** W XIV b dodatkowa powolna faza w wadze Guinand–Weila rozszerza zakres o 3 306 111 759 pełnych wierszy względem XIII c. Przy zachowaniu wyniku VII c mamy dwa pasy.

| Co jest ustalone | Zakres dodatniości $D(n,r)$ |
|---|---|
| Każda kolumna $n\ge0$ | $1\le r\le9\,575\,083\,084\,445$ z XIV b |
| Każdy rząd $r\ge1$ | $0\le n\le12\,363\,153\,437\,128$ z VII c |

![Dwa pasy DNR i powiększenie zmiany względem XIII c](Lambda_XIV_DNR.png)

**F9 bez zewnętrznego porównania pozostaje otwarte.** Z dwóch macierzy Grama w XIII (15) wydzielamy punkt $v_k$ na odwróconej osi, gdzie zgadzają się pierwsze momenty i spełniony jest warunek masy z XIV (7). Przy braku punktu przyjmujemy $v_k=1$. Osobne strojenie fazy i amplitudy z Tempa prowadzi do następującego kryterium.

Wystarczy znaleźć dowolnie długie bloki kolejnych nierówności $v_{k+1}\le v_k$. W XIV §9 dowodzimy, że w każdym bloku 19 150 166 168 893 porównań dostatecznie daleko na ogonie występuje najwyżej jeden wzrost. Początek tego zakresu nie jest jawny. §10 pozwala użyć wyłącznie skończonych porównań wymiernych w każdym kroku, również przy wyjściu od bloku Deficytu I.

Dla nowej krzywizny $J_k$ dolna granica ciągu $|J_{k+1}-J_k|$ w sensie liminf jest mniejsza od $3\cdot10^{-51}$. Do wykluczenia wszystkich par trzeba wykazać jej równość zeru. Górna granica jest analityczna. Nie jest to błąd numeryczny. Dla dawnej średniej w XIII (2) otrzymujemy w XIV §8 jawny zakres $S_k(u)>0.24$ od $10^{12}$ do $\lfloor(H^2/0.98436)^3\rfloor$ włącznie, gdzie $H=3\,000\,175\,332\,800$. Liczbowe ograniczenia korzystają ze skończonej weryfikacji Platta i Trudgiana.

## Lambda XIII · dwa wiersze Tody i dokładna arytmetyka theta

[Test i brakująca nierówność](LAMBDA_XIII.md) · [Ograniczenie metody samych znaków](LAMBDA_XIIIb.md) · [Dowód dla wierszy DNR](LAMBDA_XIIIc.md) · [Wykres](Lambda_XIII_DNR.png) · [Kontrola](KONTROLA.md)

**Bez obu twierdzeń tensorowych.** W projekcie dowodu z XIII c, przy użyciu skończonej weryfikacji Platta i Trudgiana oraz wzoru Guinand–Weila, otrzymujemy

$$
 \boxed{D(n,r)>0\quad\text{dla każdego }n\ge0,\quad 1\le r\le9\,571\,776\,972\,686.}
$$

To o 16 690 108 061 pełnych wierszy więcej niż w nocie z 25 grudnia. Zachowujemy osobno pełne kolumny do $n=12\,363\,153\,437\,128$ z VII c. Wykres pokazuje sumę tych dwóch zakresów.

**F9 pozostaje otwarte w wersji samodzielnej.** W XIII (1)–(4) wystarcza $S_k(u)\ge-1$ dla nieskończenie wielu $k$. Liczymy średnią wyznaczników rozmiaru dwa z trzech kolejnych momentów. Przy hipotetycznym zerze poza prostą dominująca para wnosi ujemny wyraz niezależnie od fazy. Różne maksima rozdziela odwrócona skala. W XIII §8 wykazujemy $S_k(u)>0.24$ dla $10^{36}\le k\le(9\cdot10^{24})^3$. Jest to skończony zakres indeksu testu.

**Punkt wyjścia XIII.** W XIII §5 z jednego bloku pochodnych Deficytu I po kongruencji i dzieleniu trójkątnym odzyskujemy równoważny test. XIII b pokazuje na jawnym jądrze, że same znaki, parzystość i Toda dopuszczają ujemne $D(1,20)$. Potrzebujemy ilościowego porównania dla właściwej theta. Konkretne zadanie to kontrola sumy wyznaczników różnic dwóch form w XIII (15), już tylko dla $0<v_j<0.9847/(2H^2)$ przy $H=3\,000\,175\,332\,800$. Wcześniejszy argument z użyciem tensorów pozostaje osobną drogą w XII b.

## Lambda XII · suma po liczbach pierwszych i wniosek dla DNR

[Próg 1 i certyfikat](LAMBDA_XII.md) · [Stała waga theta i porównanie tensorowe](LAMBDA_XIIb.md) · [Wykres sumy](Lambda_XII_suma.png) · [Zakres testów](KONTROLA.md)

**Dwa poziomy zależności.** W wersji do recenzji z wykorzystaniem zewnętrznych twierdzeń ArithmeticBound oraz GainLowerBound rozdział XII b daje dla dowolnych całkowitych $n\ge0,r\ge1$
$$
 D(n,r)\ge\left(\frac{\beta_0}{900^n(n!)^2}\right)^r>0,\qquad
 \beta_0=\xi(1/2)/8.
$$
Nie przyjmujemy końcowego twierdzenia o zerach. Wyprowadzamy dla jednej hipotetycznej pary nadmiar liczb pierwszych z pełnej theta i dopasowujemy przedziały do wymagań wspomnianych twierdzeń. Ich część tensorowa pochodzi z [openai/math, rewizja 25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis). Szczegóły zależności i kolejność kwantyfikatorów są w XII b §5. Nie formalizowaliśmy w Lean własnego przejścia.

**Wariant bez porównania tensorowego.** W XII otrzymujemy kryterium $G_{1/50}(x)<1$ na całej osi. Dla $x\le3\cdot10^{23}$ wyprowadzamy tę nierówność z wykorzystaniem skończonych danych o zerach. Samodzielne wykluczenie nadmiaru z XII b (7) dla wszystkich skal pozostaje otwarte. Zakres kolumn z VII c zachowujemy oddzielnie. Poniższe starsze statusy F9 opisują drogę bez twierdzeń tensorowych.

## Lambda XI · faza, straty i odwrócenie skali

[Bloki Tody i faza](LAMBDA_XI.md) · [Test jednej funkcji](LAMBDA_XIb.md) · [Znaczenie dokładnego wzoru theta](LAMBDA_XIc.md) · [Kod](check_lambda_XI.py)

**F9 bez porównania tensorowego pozostaje otwarte.** Oznaczamy $L=\log R$ i $U=\sqrt{kt}$. Niech $\ell_1\ge\ldots\ge\ell_k\ge0$ będą częściami ujemnymi wartości własnych formy X (5) po normalizacji z X §1. Do domknięcia wystarczy ograniczyć największą stratę $\ell_1$ przez potęgę $L$ na nieograniczonym ciągu przy $U=\alpha L$ dla jednej ustalonej stałej $\alpha>0$ z zakresu XI. Projekt dowodu daje następujące wyniki.

| Droga | Co można ograniczyć bez RH |
|---|---|
| $U=L$ | Co najwyżej $O(k/L)$ wartości własnych ma stratę większą od $L^{11}$. |
| $U=L/10$ | Średnia $k^{-1}\sum_j\ell_j$ jest co najwyżej $C L$. |
| $U=L^{1/3}$ | Ta sama średnia dąży do zera, z ograniczeniem $C/L^{1/3}$. |

Mechanizm strojenia fazy z Tempa zastosowany do funkcji zbudowanych z pełnej theta pozwala wyizolować każdą ustaloną parę zer poza osią rzeczywistą zmiennej $w$. Jej wpływ na najgorszy kierunek przetrwa przejście do skończonego bloku. XI (1) opisuje także kolejne wartości własne. Dlatego kontrola średniej nie wystarcza do wykluczenia pierwszej utraty znaku.

W XI b obie części znakowe średniej theta są dokładnie równe. Dla $h=1/200$ są mniejsze niż $0.01$ do $u=1.5\cdot10^{23}$ z wykorzystaniem wyniku Platta i Trudgiana. Gdy pozwalamy zmieniać czas, dochodzimy do $1/u=0$ z zerowym wykładnikiem dla $h=1/200+cu$ przy $c\ge1/(4(3\cdot10^{12})^2-1)$. Pozostaje wykazać to dla dowolnie małych $c>0$. W XI b (5)–(7) jest równoważne zadanie na sumach po potęgach liczb pierwszych. W XI c zmienione jądro służy wyłącznie badaniu stabilności argumentu. Żaden z tych wyników nie dodaje pełnych kolumn DNR.

## Lambda X · próba domknięcia F9

[Nowy rozdział](LAMBDA_X.md) · [Test kontrolny](check_lambda_X.py)

Łączymy wartości brzegowe scałkowanego jądra, krzywizny Tody i funkcję $H$ z IV. Dla bloku rozmiaru $k$ przy czasie dążącym do zera istotny jest iloczyn $kt$. Dla małych $kt$ otrzymujemy dodatniość bez zakładania RH. Dla $k=\lfloor R/(2\log R)\rfloor$, $t=(\log R)^2/k$ w projekcie dowodu z X §8 zachodzi

$$
\lim_{R\to\infty}\frac{\log(1+\widetilde\epsilon)}{\log R}=8\sup_\rho|\Re\rho-1/2|.
$$

Tutaj $\widetilde\epsilon$ mierzy stratę znaku w normie z X §1 dla formy X (5). To inna wielkość niż deficyt liczby całkowań. Do wyzerowania granicy Lambda wystarczyłoby wykazać wzrost wolniejszy od każdej dodatniej potęgi $R$. Nie wyprowadzono tego z Deficytu I ani Tempa. F9 pozostaje otwarte. Ten rozdział powstał po artykule PDF i po audycie I–IX. Nie zwiększa zakresu pełnych kolumn.

## Zakres uzyskany przed XII bez porównania tensorowego

[Artykuł po polsku, PDF](Lambda_PL.pdf) · [Źródło XeLaTeX](Lambda_PL.tex) · [Dowód najmocniejszej wersji](LAMBDA_VIIc.md) · [Testy i audyty](KONTROLA.md) · [Stan F9](LAMBDA_VIII.md)

**Pełne kolumny.** W normalizacji z [VI §1](LAMBDA_VI.md), dla całkowitych indeksów, otrzymujemy w projekcie dowodu

$$
\boxed{0\le n\le12\,363\,153\,437\,128,\quad r\ge1\quad\Longrightarrow\quad D(n,r)>0.}
$$

W ustalonej kolumnie $n$ nie ma żadnego ograniczenia na rząd $r$. Wynik wykorzystuje skończoną weryfikację zer [Platta i Trudgiana](https://arxiv.org/pdf/2004.09765#page=2) do wysokości $3\,000\,175\,332\,800$. Nie zwiększa tej wysokości. Dla ostatnich dziesięciu indeksów do liczby zweryfikowanych zer z VI mamy nadal tylko wniosek o dostatecznie dużym $r$ z tego argumentu. Brak dowodu dla wszystkich $n$.

| Wersja | Górna granica $n$ przy każdym $r\ge1$ | Co daje poprawę |
|---|---:|---|
| [VII](LAMBDA_VII.md) | 11 464 000 000 000 | Ustalenie kształtów wszystkich pozostałych par w rozwinięciu Schura. |
| [VIIb](LAMBDA_VIIb.md) | 12 363 153 437 037 | Kontrola różnicy wykładników za pomocą nieprzecinających się mostów Browna. |
| [VIIc](LAMBDA_VIIc.md) | 12 363 153 437 128 | Zliczenie par według wysokości, kontrola parzystości liczby ujemnych czynników i [certyfikat wielomianowy](check_lambda_VIIc.py). |

**Siedem pozycji otwartych po pierwszej serii.** G6, G8, H5 i H7 wykonano w niżej opisanym zakresie. H1 i H2 mają dowody do recenzji na jawnych dziedzinach. W F9 przeprowadzono próbę i wyodrębniono brakujące oszacowanie. Globalny znak bez zewnętrznego porównania tensorowego pozostaje otwarty.

| Pozycja | Co jest dostępne | Ograniczenie |
|---|---|---|
| [F9](LAMBDA_VIII.md) | Zakres znaku $\Im(F'/F)$, dodatnia określoność macierzy z pochodnych $H$ do wymiaru $300\,000\,000\,000$ dla $t\ge10^{-11}$ oraz wzór na liczbę zmian przy jednej pierwszej parze. | Brakuje oszacowania dla nieograniczonego wymiaru albo dla $v\downarrow0$ w VIII (2). |
| [G6](LAMBDA_G6.md) | $0.004649<K(1/50)<0.004657$ i $W_j(K)(t)>0$ dla $1\le j\le199$, $t\ge0.493974$. [Progi osobne dla każdego rzędu](G6_progi.txt). | Wykorzystano 200 początkowych zer z LMFDB i ograniczenie ogona. |
| [G8](LAMBDA_G8.md) | Dziesięć twierdzeń w Lean o blokach, gęstości i zmianach znaków. | Formalizacja obejmuje część kombinatoryczną VI. |
| [H1](LAMBDA_IX.md) | Kongruencja wszystkich rzędów, postać normalna przy niezerowej krzywiźnie, oszacowanie normy i wyznacznik Fredholma. | Lokalna zmiana analityczna. Niezerowość wymaga dodatkowego warunku. |
| [H2](LAMBDA_IX.md) | Dziedziny, brzeg naturalny theta, całkowanie na spirali, powrót do alfa i przykład braku regularizacji na brzegu. | Założenia zależą od jądra. Brak uniwersalnej reguły zachowania znaku. |
| [H5](KONTROLA.md) | Audyt wewnętrzny zależności i korekty I, IIIb, IV oraz stałej w zliczaniu zer. | Brak zewnętrznej recenzji i audytu pierwszeństwa. |
| [H7](Lambda_PL.pdf) | Dziewięć stron artykułu o pełnych kolumnach. Rozdzielono dowody, wnioski warunkowe, kontrprzykłady i problem otwarty. | Wersja do recenzji, z kodem i odsyłaczami do szczegółów. |

**Testy G1–G5 i G7.** [Modele, fazy i pełna theta](LAMBDA_G.md) obejmują m.in. zmianę znaku $W_5(\Theta)$ dla $3.558321479<\pi e^{4x}<3.558321480$. Przy $\alpha=1$ przed całkowaniem warunek znakowy zawodzi już dla rzędu 5. Wrońskiany $\Theta$, $\Psi_1$, $K$ i macierze pochodnych $H$ mają różne definicje. Tego zera nie przenosimy na $D(n,r)$.

## Punkty wyjścia z pierwszej serii

| Rozdział | Co wynika z rachunku | Granica wniosku |
|---|---|---|
| [I. Spirala i krzywizna](LAMBDA_I.md) | Dla pełnej theta bez całkowań wyznacznik rzędu 2 ma zero na dostosowanym konturze dokładnie przy $0<\lambda<1/2$. | Dla zespolonego parametru kontrolujemy fazę po normalizacji. |
| [II. Macierz R5 i Mellin–Barnes](LAMBDA_II.md) | Dla każdego $r$ i $Y=\pi e^{4t}$ otrzymujemy właściwy znak wrońskianu po jednym całkowaniu przy $Y\ge 2r-1/2$, a bez całkowań przy $Y\ge2r+3/2$. | Są to jawne warunki wystarczające na ogonie w zmiennej ciągłej. |
| [III. Eliminacja, Toda i Lax](LAMBDA_III.md) | Przy wspólnym argumencie znormalizowany wyznacznik jest wielomianem w $1/\lambda$ stopnia co najwyżej $(r-1)^2$. Daje to dokładną średnią po czwórkach. | W średniej występuje istotna poprawka fazy. |
| [IIIb. Brzeg i deficyt](LAMBDA_IIIb.md) | Poza co najwyżej przeliczalnym zbiorem dodatnich $\alpha$ zachodzi $\liminf m(r)/r\ge2$. | Nie stosować do ustalonego $\alpha$ bez sprawdzenia wyjątków. W szczególności nie do $1/2$ i $1$. |
| [IV. Bieguny i indeks ujemny](LAMBDA_IV.md) | Dwa testy równoważne RH. Jeden używa przedziałów bez zer, drugi macierzy z pochodnych w jednym punkcie. | Otwarte pozostaje wykazanie nierówności (10) dla wszystkich stopni. |
| [V. Rosnący rząd na spirali](LAMBDA_V.md) | Dla każdego $0<c<1/2$ na ogonie wolno wziąć jednocześnie $j\le cY$ i $m\le\delta Y$, gdzie $Y=\pi e^{4x}$, $t=x^{1/\lambda}$. | Wspólne progi zależą od $c$ i zwartego zbioru parametrów. Nie są jeszcze policzone. |
| [VI. Kryterium wprost dla D(n,r)](LAMBDA_VI.md) | Wystarczą dowolnie długie wspólne bloki stałych ścisłych znaków w pierwszych $N$ kolumnach dla każdego $N$. Jeśli na pierwszym okręgu występuje tylko jedna nierzeczywista para punktów i brak punktów rzeczywistych, para ta wymusza dolną gęstość ujemnych wyrazów co najmniej $1/4$ w konkretnej kolumnie. | Uzyskano też dodatniość dla dostatecznie dużego $r$ w pierwszych 12 363 153 437 138 kolumnach z wykorzystaniem wyniku Platta i Trudgiana. Próg nie jest obliczony. |

**Jak czytać status.** **P** oznacza projekt dowodu w podanym zakresie, **C** wynik częściowy, **O** otwarty cel matematyczny. **Z** i zaznaczone pole oznaczają wykonanie oraz sprawdzenie zadania technicznego w opisanym zakresie. Status Z przy audycie oznacza przeprowadzenie przeglądu wewnętrznego. Nie nadajemy w ten sposób statusu zewnętrznie zweryfikowanego dowodu żadnemu z rozdziałów analitycznych.

**Zależności.** I używa definicji G00 i G06, II dosłownej normalizacji R5 i parzystości z I. III zawiera rachunek algebraiczny. IIIb korzysta z I. IV wyprowadza reprezentacje z własności funkcji dzeta. V korzysta z I i II, VI z II i IV. VII, VIIb i VIIc rozwijają VI. VIII korzysta z IV, VI i szacunków z VII. IX wylicza osobno warunki przejścia do alfa. [Testy i kontrola zależności](KONTROLA.md) podają zakres sprawdzeń i kolejne zadania.

## Cel i kryteria sukcesu

1. **Cel podstawowy, niezależny od RH:** ogólna teoria zespolonych deformacji potęgowych, zespolona kongruencja trójkątna, kontrola analityczności, zer wyznaczników i regularizacji na jawnie określonych dziedzinach. Odzyskanie teorii rzeczywistej w zakresie jej faktycznych założeń.
2. **Cel rozszerzony:** wykorzystanie tej teorii do badania dodatniości D(n,r) i wykluczania nierzeczywistych biegunów jądra dualnego, bez zakładania RH. Jest to odrębny, otwarty problem; jego rozstrzygnięcie nie jest warunkiem ukończenia podstawowej teorii.

## Notacja i zasady

- $\alpha>0$ — dotychczasowy rzeczywisty parametr deformacji.
- $\lambda=\alpha+i\beta$, $\beta\in\mathbb R$ — zespolony parametr deformacji (w tym katalogu). Nie utożsamiać go z innymi parametrami oznaczonymi $\lambda$ w PR #241.
- $g_\lambda(t)=f(t^\lambda)$, $t^\lambda=\exp(\lambda\log t)$ dla $t>0$. Gdy argument jest zespolony, stosować określoną gałąź logarytmu lub jego powierzchnię Riemanna.
- Osobno oznaczać zmienną zespolonej kongruencji $z$, parametr transformaty $s$ i całkowity rząd macierzy $r$. Interpolacja elementu diagonalnego nie jest automatycznie przedłużeniem wymiaru macierzy.
- Rozpatrywać jądro Nuttalla, jądro Sry, modele wykładnicze i jądro dualne oddzielnie. Weryfikować dokładną normalizację, dziedzinę i orientację każdego jądra.
- Statusy zadań: otwarte, projekt dowodu, dowód z założeniami, zweryfikowane, sfalsyfikowane. Zadanie wolno zamknąć tylko z odsyłaczem do wyniku i spisem zależności; wynik negatywny również może zamknąć właściwie sformułowane zadanie.
- Poniżej zachowano oryginalną treść zadań z 17 grudnia. Bieżące oznaczenia dotyczą tylko zakresu uzasadnionego we wskazanym tekście.

## A — Fundamenty zespolonej teorii lambda (7)

**Cel:** poprawnie zdefiniować deformację i jej rachunek na dziedzinach zespolonych.

- [ ] **Λ.A1** [P · IX](LAMBDA_IX.md) — Ustalić dziedziny wspólnej holomorficzności $g_\lambda(t)$ dla klas badanych jąder, w tym zależność od zakresu $t$.
- [ ] **Λ.A2** [P · I](LAMBDA_I.md) — Ustalić gałęzie logarytmu, cięcia i ewentualną monodromię; sformułować tożsamości na pokryciu logarytmicznym.
- [ ] **Λ.A3** [P · I](LAMBDA_I.md) — Zbadać symetrię $\lambda\leftrightarrow1/\lambda$ i prawo składania deformacji; sprawdzić warunki, w których nie występuje zmiana gałęzi.
- [ ] **Λ.A4** [P · I](LAMBDA_I.md) — Zbadać symetrię $\lambda\leftrightarrow\overline\lambda$ przy sprzężeniu argumentów oraz rzeczywistości jądra.
- [ ] **Λ.A5** [P · I](LAMBDA_I.md) — Wyprowadzić wzory na pochodne dowolnego rzędu z użyciem operatora Eulera i macierzy trójkątnych.
- [ ] **Λ.A6** [P · I](LAMBDA_I.md) — Zdefiniować zespolone całkowanie i regularizację: dopuszczalne kontury, zbieżność, niezależność od deformacji i człony brzegowe.
- [ ] **Λ.A7** [P · IX](LAMBDA_IX.md) — Odzyskać dotychczasową teorię alfa dla $\beta=0$; zestawić założenia i wskazać wyniki, które faktycznie się przenoszą.

Punkt wyjścia, na dziedzinie poprawnej kompozycji, dla $E=t\,d/dt$:

$$
E^kg_\lambda(t)=\lambda^k(E^kf)(t^\lambda).
$$

**Ryzyko:** przy $\beta\ne0$ argument biegnie po spirali logarytmicznej. Dla dowolnego niezerowego $\beta$ nie pozostaje na całej półosi w ustalonym wąskim sektorze wokół osi dodatniej. Nie zakładać zbieżności zwykłych całek ogonowych ani istnienia wspólnego otwartego otoczenia $\lambda=1$ dla całej półosi.

**Kryterium zakończenia A:** jawny atlas dziedzin, rachunek pochodnych i całek, zasady składania oraz poprawna specjalizacja rzeczywista.

## B — Zespolona kongruencja trójkątna (8)

**Cel:** przenieść mechanizm R5 na analizę zespoloną i dowolny ustalony rząd.

- [ ] **Λ.B1** [P · II](LAMBDA_II.md) — Odtworzyć literalną macierz R5 z repozytorium i jej dokładne normalizacje, następnie przedłużyć jej elementy analitycznie.
- [ ] **Λ.B2** [P · II](LAMBDA_II.md) — Przedłużyć macierz transformacji trójkątnej i ustalić miejsca jej odwracalności.
- [ ] **Λ.B3** [P · II](LAMBDA_II.md) — Uogólnić kongruencję na dowolny całkowity rząd $r$.
- [ ] **Λ.B4** [P · II](LAMBDA_II.md) — Ustalić granicę po odwróceniu nieskończoności do zera; sprawdzić współczynniki i skale.
- [ ] **Λ.B5** [P · IX](LAMBDA_IX.md) — Wyznaczyć zespolone sektory zbieżności, jawne marginesy kątowe i ewentualne zjawiska Stokesa.
- [ ] **Λ.B6** [P · II](LAMBDA_II.md) — Oszacować błąd względem macierzy diagonalnej w normie macierzowej.
- [ ] **Λ.B7** [P · II](LAMBDA_II.md) — Wyznaczyć obszary bez zer wyznaczników z kontrolą czynników normalizacji.
- [ ] **Λ.B8** [P · V](LAMBDA_V.md) — Zbadać jednostajność względem $r$, zależność dopuszczalnego promienia od rzędu i ograniczenia metody.

Roboczy model graniczny, do uzgodnienia z literalną normalizacją R5:

$$
\mathcal D_r=\operatorname{diag}_{0\le k<r}\frac{(-1)^k}{\Gamma(k+1)}.
$$

Dla kongruencji $A_r(z)=c(z)T_r(z)H_r(z)T_r(z)^{\mathsf T}$ obowiązuje tożsamość algebraiczna

$$
\det A_r=c^r(\det T_r)^2\det H_r.
$$

W analizie zespolonej jest to transpozycja, nie sprzężenie hermitowskie. Jeśli $c$ i $\det T_r$ są niezerowe, zera wyznaczników odpowiadają sobie lokalnie z krotnościami. W dowolnej podmultiplikatywnej normie macierzowej warunek

$$
\|\mathcal D_r^{-1}(A_r(z)-\mathcal D_r)\|<1
$$

jest wystarczający do odwracalności $A_r(z)$, ale sam nie wyklucza zer funkcji $\xi$.

**Kryterium zakończenia B:** dokładna kongruencja oraz rygorystyczne sektory niezerowości dla ustalonego $r$; rozstrzygnięcie zakresu możliwej jednostajności w $r$.

## C — Gamma i reprezentacja Mellina–Barnesa (8)

**Cel:** uzyskać naturalną zespoloną reprezentację całej struktury kongruencji, nie jedynie interpolację silni.

- [ ] **Λ.C1** [P · II](LAMBDA_II.md) — Przedłużyć elementy przekątnej przez gamma i zbadać niejednoznaczność interpolacji indeksów.
- [ ] **Λ.C2** [P · II](LAMBDA_II.md) — Powiązać przekątną z residuami funkcji gamma.
- [ ] **Λ.C3** [P · II](LAMBDA_II.md) — Zbudować reprezentację całego jądra przez całki Mellina–Barnesa.
- [ ] **Λ.C4** [P · II](LAMBDA_II.md) — Zweryfikować powiązanie literalnej kongruencji z niezupełną funkcją gamma.
- [ ] **Λ.C5** [P · II](LAMBDA_II.md) — Udowodnić dopuszczalność deformacji konturów i zanikanie całek brzegowych.
- [ ] **Λ.C6** [P · II](LAMBDA_II.md) — Sklasyfikować bieguny, residua, dziedziny zbieżności i poprawki asymptotyczne.
- [ ] **Λ.C7** [P · II](LAMBDA_II.md) — Zbadać, czy przedłużenie indeksów ma naturalną, jednoznacznie scharakteryzowaną postać.
- [ ] **Λ.C8** [P · IX](LAMBDA_IX.md) — Zbudować reprezentację operatorową dla dowolnego rzędu wraz z warunkami istnienia właściwych wyznaczników.

Punkty wyjścia:

$$
\operatorname{Res}_{s=-k}\Gamma(s)=\frac{(-1)^k}{k!},\qquad
e^{-w}=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}\Gamma(s)w^{-s}\,ds
$$

dla $c>0$ i początkowo $w>0$ (rozszerzać tylko na uzasadnione dziedziny).

$$
\mathcal M[f](s)=\int_0^\infty t^{s-1}f(t)\,dt,\qquad
\mathcal M[g_\alpha](s)=\frac1\alpha\mathcal M[f](s/\alpha)
$$

dla rzeczywistego $\alpha>0$ w odpowiednim pasie zbieżności. Dla zespolonego $\lambda$ podstawienie daje kontur spiralny, nie automatycznie tę samą całkę po osi dodatniej. Udowodnić równoważność konturów lub wyprowadzić poprawki.

Źródła klasycznego aparatu: [DLMF, gamma](https://dlmf.nist.gov/5), [DLMF, niezupełna gamma](https://dlmf.nist.gov/8), [DLMF, transformata Mellina](https://dlmf.nist.gov/2.5).

**Kryterium zakończenia C:** ścisłe reprezentacje integralne z konturami, warunkami i kontrolą reszt; osobny wynik o możliwości interpolacji indeksów.

## D — Symetryczna teoria eliminacji (8)

**Cel:** oddzielić wkład deformacji od wewnętrznej struktury jądra, korzystając z odwrotności, sprzężenia oraz wcześniejszego aparatu kongruencji.

- [ ] **Λ.D1** [P · III](LAMBDA_III.md) — Uogólnić symetrię odwrotności na zespolone $\lambda$ i ustalić jej właściwą dziedzinę.
- [ ] **Λ.D2** [P · III](LAMBDA_III.md) — Wyprowadzić i sprawdzić eliminację dominującego składnika dla rzędu drugiego.
- [ ] **Λ.D3** [P · III](LAMBDA_III.md) — Uogólnić eliminację na dowolny rząd i ustalić, jakie informacje są tracone.
- [ ] **Λ.D4** [P · III](LAMBDA_III.md) — Połączyć tożsamości eliminacyjne z kongruencją trójkątną.
- [ ] **Λ.D5** [P · III](LAMBDA_III.md) — Sprawdzić zgodność z faktoryzacją Laxa, wraz z osobliwościami i normalizacją.
- [ ] **Λ.D6** [P · III](LAMBDA_III.md) — Wyprowadzić zespolony układ Tody w dziedzinach, gdzie potrzebne ilorazy i logarytmy są określone.
- [ ] **Λ.D7** [P · III](LAMBDA_III.md) — Opracować eliminację kolejnych składników wykładniczych; ująć remisy i wielokrotności.
- [ ] **Λ.D8** [P · III](LAMBDA_III.md) — Analizować pozostałości oscylacyjne i granice możliwości detekcji biegunów.

Badana orbita parametrów:

$$
\lambda,\quad\bar\lambda,\quad 1/\lambda,\quad 1/\bar\lambda.
$$

Dla lokalnie niezerowego $f$, $L=\log f$ i wspólnego argumentu $x$, roboczy wzór krzywizny:

$$
C_\lambda(x)=x^2L''(x)+(1-1/\lambda)xL'(x),\qquad
\frac{\lambda C_\lambda+C_{1/\lambda}}{\lambda+1}=x^2L''(x)
$$

przy $\lambda\ne0,-1$ i zgodnych gałęziach. Tożsamość nie daje znaku prawej strony bez niezależnej kontroli składników.

**Kryterium zakończenia D:** jawny mechanizm eliminacji, wykaz jego zakresu oraz kontrprzykłady dla nieuzasadnionych implikacji znakowych.

## E — Zespolona teoria regularizacji (8)

**Cel:** znaleźć właściwy zespolony odpowiednik teorii deficytu.

- [ ] **Λ.E1** [P · I](LAMBDA_I.md) — Zdefiniować kontrolę niezerowości wyznaczników, fazy i ewentualnie sektora wartości; odróżnić ją od regularności znakowej.
- [ ] **Λ.E2** [P · I](LAMBDA_I.md) — Rozszerzyć operatory całkowania na ustalone kontury zespolone.
- [ ] **Λ.E3** [P · V](LAMBDA_V.md) — Kontrolować pochodne, całkowania i warunki brzegowe dla dowolnego rzędu.
- [ ] **Λ.E4** [P · I](LAMBDA_I.md) — Zdefiniować i zbadać koszt regularizacji zależny od $\lambda$, rzędu i dziedziny. Nie zakładać automatycznej ciągłości całkowitoliczbowego minimum.
- [ ] **Λ.E5** [P · IX](LAMBDA_IX.md) — Zbadać krytyczny przypadek $\lambda=1$ i rozróżnić utratę dominującej asymptotyki od rzeczywistej osobliwości analitycznej.
- [ ] **Λ.E6** [P · IX](LAMBDA_IX.md) — Zbadać prostą $\lambda=1+i\beta$; kontrolować spirale, wzrost i kontury.
- [ ] **Λ.E7** [P · IX](LAMBDA_IX.md) — Zbadać, czy zespolona deformacja konturu pozwala ominąć przeszkodę asymptotyczną przy $\lambda=1$; ustalić ewentualne twierdzenie o niemożliwości.
- [ ] **Λ.E8** [P · I](LAMBDA_I.md) — Wyprowadzić warunki, przy których można przenieść wynik na oś rzeczywistą ze znakiem, nie tylko niezerowością.

**Kryterium zakończenia E:** precyzyjnie zdefiniowany koszt, jego dziedzina, twierdzenia o stabilności i ograniczenia; brak automatycznego wnioskowania o dodatniości z holomorficzności.

## F — Jądro dualne i bieguny (9)

**Cel:** zbudować ścisły pomost między kongruencją a położeniem biegunów odwrotności funkcji związanej z $\xi$.

- [ ] **Λ.F1** [P · IV](LAMBDA_IV.md) — Ustalić definicję, normalizację i zespoloną dziedzinę analityczności rzeczywistego jądra dualnego.
- [ ] **Λ.F2** [P · IV](LAMBDA_IV.md) — Wyprowadzić rygorystyczną reprezentację przez bieguny, residua i reszty konturowe bez RH.
- [ ] **Λ.F3** [P · IV](LAMBDA_IV.md) — Ustalić kongruencję dla składników wykładniczych i wykładniczo-wielomianowych.
- [ ] **Λ.F4** [P · IV](LAMBDA_IV.md) — Eliminować dominujące bieguny rzeczywiste przy jawnym oddzieleniu klastrów.
- [ ] **Λ.F5** [P · IV](LAMBDA_IV.md) — Opracować mechanizm wykrywania hipotetycznych biegunów zespolonych; uwzględnić konkurencyjne składniki.
- [ ] **Λ.F6** [P · IV](LAMBDA_IV.md) — Uwzględnić wielokrotności, remisy części rzeczywistych i degeneracje.
- [ ] **Λ.F7** [P · IV](LAMBDA_IV.md) — Kontrolować nieskończony ogon i uzasadniać zamianę granic, pochodnych, sum oraz wyznaczników.
- [ ] **Λ.F8** [P · IV](LAMBDA_IV.md) — Wyprowadzić ścisłe kryterium wykluczające bieguny zespolone i jego relację z RH.
- [ ] **Λ.F9** [O · XIV §§9–10](LAMBDA_XIV.md), [XIII (4)](LAMBDA_XIII.md), [XII](LAMBDA_XII.md), [XII b](LAMBDA_XIIb.md) — Wykazać istnienie dowolnie długich bloków bez wzrostu w XIV albo uzyskać $S_k(u)\ge-1$ na nieograniczonym ciągu indeksów albo uzyskać próg 1 z XII na całej osi bez zewnętrznego porównania.

Punkt odniesienia:

$$
F(s)=\frac{\xi(\tfrac12+\tfrac{\sqrt{s}}2)}{\xi(\tfrac12)},\qquad
R(s)=\frac{F'(s)}{F(s)}.
$$

Symetria $\xi(\frac12+w)=\xi(\frac12-w)$ pozwala zdefiniować $F$ jako funkcję całkowitą za pomocą szeregu w $s$, niezależnie od znaku pierwiastka. Zera $F$ odpowiadają wartościom $4(\rho-\frac12)^2$.

**Cel testowy:** $\operatorname{Im} R(s)<0$ dla $\operatorname{Im}s>0$ poza zerami $F$. Nierzeczywiste zero powodowałoby biegun $R$ z dodatnim całkowitym residuum i zmianę znaku części urojonej w jego otoczeniu. Symetria sprzężenia pozwala wtedy wykluczyć także dolną półpłaszczyznę. Przy RH kierunek w drugą stronę wynika z odpowiedniego iloczynu kanonicznego (jego rząd, zbieżność i normalizację należy uzasadnić).

Nie jest to nowy dowód RH ani wynik z samej kongruencji. Udowodnienie globalnego warunku znaku jest zasadniczym otwartym celem. Wykluczenie nierzeczywistych zer $F$ odpowiada RH po wykorzystaniu znanych własności $\xi$ na osi rzeczywistej.

**Kryterium zakończenia F:** kompletna reprezentacja i kryterium z dowiedzionymi implikacjami. F9 pozostaje zadaniem rozszerzonym, które może nie zostać rozwiązane.

## G — Numeryka, kontrprzykłady i certyfikacja (8)

**Cel:** testować każdy mechanizm przed uznaniem go za twierdzenie.

- [x] **Λ.G1** [Z · G](LAMBDA_G.md) — Modele z pojedynczym składnikiem wykładniczym.
- [x] **Λ.G2** [Z · G](LAMBDA_G.md) — Modele z wieloma biegunami rzeczywistymi.
- [x] **Λ.G3** [Z · G](LAMBDA_G.md) — Modele z nierzeczywistymi biegunami, również wielokrotnymi, z bardzo małym wkładem oscylacyjnym.
- [x] **Λ.G4** [Z · G](LAMBDA_G.md) — Mapy zer i faz wyznaczników w płaszczyźnie $\lambda$ z rozróżnieniem domen poprawności.
- [x] **Λ.G5** [Z · G](LAMBDA_G.md) — Obliczenia dla literalnego jądra Nuttalla.
- [x] **Λ.G6** [Z · G6](LAMBDA_G6.md) — Obliczenia dla literalnego jądra dualnego bez zakładania pełnej rzeczywistości biegunów.
- [x] **Λ.G7** [Z · G](LAMBDA_G.md) — Certyfikacja przedziałowa i zespolona, jawne błędy obcięcia oraz arytmetyki.
- [x] **Λ.G8** [Z · G8](LAMBDA_G8.md) — Formalizacja kluczowych lematów w Lean i niezależna weryfikacja zależności.

Każdy eksperyment powinien podawać definicje, parametry, precyzję, źródło danych, kod odtwarzający wynik i zakres ważności. Wynik numeryczny nie jest globalnym dowodem. Obszary udowodnione, warunkowe i jedynie testowane rozróżniać na wykresach.

## H — Domknięcie i zastosowania (7)

- [ ] **Λ.H1** [P · IX](LAMBDA_IX.md) — Domknąć ogólną zespoloną teorię kongruencji.
- [ ] **Λ.H2** [P · IX](LAMBDA_IX.md) — Domknąć ogólną teorię lambda.
- [ ] **Λ.H3** [P · IX](LAMBDA_IX.md) — Powiązać teorię z ogólną teorią deficytu i udokumentować specjalizacje.
- [ ] **Λ.H4** [P · VIIc](LAMBDA_VIIc.md) — Wyprowadzić zweryfikowane zastosowania do dodatniości D(n,r), z dokładnymi indeksami i zakresami.
- [x] **Λ.H5** [Z · KONTROLA](KONTROLA.md) — Przeprowadzić audyt wszystkich założeń, ze szczególną kontrolą zależności od RH.
- [ ] **Λ.H6** [C · XIV](LAMBDA_XIV.md), [XIV b](LAMBDA_XIVb.md), [XIII](LAMBDA_XIII.md), [XIII b](LAMBDA_XIIIb.md), [XIII c](LAMBDA_XIIIc.md), [XII b](LAMBDA_XIIb.md) — Niezależnie skontrolować lokalizację pierwszego wyrównania, zliczanie przesunięć i certyfikat z dwiema fazami, a także rozdzielenie maksimów, argument o znakach dla modelu i cztery etapy oszacowania kąta. Osobno sprawdzić zgodność XII b (7) z oboma twierdzeniami tensorowymi.
- [x] **Λ.H7** [Z · PDF](Lambda_PL.pdf) — Przygotować publikację z rozdzieleniem wyników bezwarunkowych, warunkowych, kontrprzykładów i problemów otwartych.

## Stan prac i brakujący krok w wariancie samodzielnym

Żeby zamknąć F9 drogą z VIII §3, wystarczyłoby znaleźć ciąg $v_j\downarrow0$ taki, że $v_j I(1/v_j)\le o(1)$. Uzyskana z samego pasa krytycznego granica górna $v+1/v$ rośnie przy $v\downarrow0$. Jedna para nierzeczywista wymusiłaby dodatnią granicę dolną. Alternatywą jest oszacowanie częstości zmian i zer w VI, twierdzenie 1, dla **każdego** ustalonego $n$. Zwiększanie tylko $r$ lub tylko czasu w VIII nie wystarczy.

| Etap | Zadań | P | C | O | Z |
|---|---:|---:|---:|---:|---:|
| A | 7 | 7 | 0 | 0 | 0 |
| B | 8 | 8 | 0 | 0 | 0 |
| C | 8 | 8 | 0 | 0 | 0 |
| D | 8 | 8 | 0 | 0 | 0 |
| E | 8 | 8 | 0 | 0 | 0 |
| F | 9 | 8 | 0 | 1 | 0 |
| G | 8 | 0 | 0 | 0 | 8 |
| H | 7 | 4 | 1 | 0 | 2 |
| **Razem** | **63** | **51** | **1** | **1** | **10** |

**Warunek końcowy projektu podstawowego:** zweryfikowane, niesprzeczne definicje, dowody lub precyzyjne wyniki negatywne w zadaniach podstawowych, audyt oraz gotowy materiał publikacyjny. Brak dowodu RH nie unieważnia projektu podstawowego. Cel rozszerzony można uznać za osiągnięty wyłącznie po pełnym bezwarunkowym dowodzie kryterium wykluczającego nierzeczywiste bieguny i audycie jego implikacji.
