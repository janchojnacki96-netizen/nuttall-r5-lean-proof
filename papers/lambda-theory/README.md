# Teoria lambda (Λ) — plan badań

**Status:** plan otwarty, wersja początkowa (17 grudnia 2026).  
**Zakres:** 8 etapów A–H, 63 zadania.  
**Zależności:** [ogólna teoria regularizacji — PR #241](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/241), [R5 — formalizacja](../../W5/NuttallR5.lean), dotychczasowe badania nad dodatniością D(n,r) i kongruencją trójkątną. Korzystanie z wyników innych gałęzi wymaga wskazania konkretnego twierdzenia, jego założeń i wersji źródłowej; plan nie przyjmuje automatycznie wyników roboczych za dowiedzione.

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
- Wszystkie poniższe zadania są początkowo otwarte. Wzory orientacyjne nie są certyfikatami nowych twierdzeń.

## A — Fundamenty zespolonej teorii lambda (7)

**Cel:** poprawnie zdefiniować deformację i jej rachunek na dziedzinach zespolonych.

- [ ] **Λ.A1** — Ustalić dziedziny wspólnej holomorficzności $g_\lambda(t)$ dla klas badanych jąder, w tym zależność od zakresu $t$.
- [ ] **Λ.A2** — Ustalić gałęzie logarytmu, cięcia i ewentualną monodromię; sformułować tożsamości na pokryciu logarytmicznym.
- [ ] **Λ.A3** — Zbadać symetrię $\lambda\leftrightarrow1/\lambda$ i prawo składania deformacji; sprawdzić warunki, w których nie występuje zmiana gałęzi.
- [ ] **Λ.A4** — Zbadać symetrię $\lambda\leftrightarrow\overline\lambda$ przy sprzężeniu argumentów oraz rzeczywistości jądra.
- [ ] **Λ.A5** — Wyprowadzić wzory na pochodne dowolnego rzędu z użyciem operatora Eulera i macierzy trójkątnych.
- [ ] **Λ.A6** — Zdefiniować zespolone całkowanie i regularizację: dopuszczalne kontury, zbieżność, niezależność od deformacji i człony brzegowe.
- [ ] **Λ.A7** — Odzyskać dotychczasową teorię alfa dla $\beta=0$; zestawić założenia i wskazać wyniki, które faktycznie się przenoszą.

Punkt wyjścia, na dziedzinie poprawnej kompozycji, dla $E=t\,d/dt$:

$$
E^kg_\lambda(t)=\lambda^k(E^kf)(t^\lambda).
$$

**Ryzyko:** przy $\beta\ne0$ argument biegnie po spirali logarytmicznej. Dla dowolnego niezerowego $\beta$ nie pozostaje na całej półosi w ustalonym wąskim sektorze wokół osi dodatniej. Nie zakładać zbieżności zwykłych całek ogonowych ani istnienia wspólnego otwartego otoczenia $\lambda=1$ dla całej półosi.

**Kryterium zakończenia A:** jawny atlas dziedzin, rachunek pochodnych i całek, zasady składania oraz poprawna specjalizacja rzeczywista.

## B — Zespolona kongruencja trójkątna (8)

**Cel:** przenieść mechanizm R5 na analizę zespoloną i dowolny ustalony rząd.

- [ ] **Λ.B1** — Odtworzyć literalną macierz R5 z repozytorium i jej dokładne normalizacje, następnie przedłużyć jej elementy analitycznie.
- [ ] **Λ.B2** — Przedłużyć macierz transformacji trójkątnej i ustalić miejsca jej odwracalności.
- [ ] **Λ.B3** — Uogólnić kongruencję na dowolny całkowity rząd $r$.
- [ ] **Λ.B4** — Ustalić granicę po odwróceniu nieskończoności do zera; sprawdzić współczynniki i skale.
- [ ] **Λ.B5** — Wyznaczyć zespolone sektory zbieżności, jawne marginesy kątowe i ewentualne zjawiska Stokesa.
- [ ] **Λ.B6** — Oszacować błąd względem macierzy diagonalnej w normie macierzowej.
- [ ] **Λ.B7** — Wyznaczyć obszary bez zer wyznaczników z kontrolą czynników normalizacji.
- [ ] **Λ.B8** — Zbadać jednostajność względem $r$, zależność dopuszczalnego promienia od rzędu i ograniczenia metody.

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

- [ ] **Λ.C1** — Przedłużyć elementy przekątnej przez gamma i zbadać niejednoznaczność interpolacji indeksów.
- [ ] **Λ.C2** — Powiązać przekątną z residuami funkcji gamma.
- [ ] **Λ.C3** — Zbudować reprezentację całego jądra przez całki Mellina–Barnesa.
- [ ] **Λ.C4** — Zweryfikować powiązanie literalnej kongruencji z niezupełną funkcją gamma.
- [ ] **Λ.C5** — Udowodnić dopuszczalność deformacji konturów i zanikanie całek brzegowych.
- [ ] **Λ.C6** — Sklasyfikować bieguny, residua, dziedziny zbieżności i poprawki asymptotyczne.
- [ ] **Λ.C7** — Zbadać, czy przedłużenie indeksów ma naturalną, jednoznacznie scharakteryzowaną postać.
- [ ] **Λ.C8** — Zbudować reprezentację operatorową dla dowolnego rzędu wraz z warunkami istnienia właściwych wyznaczników.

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

- [ ] **Λ.D1** — Uogólnić symetrię odwrotności na zespolone $\lambda$ i ustalić jej właściwą dziedzinę.
- [ ] **Λ.D2** — Wyprowadzić i sprawdzić eliminację dominującego składnika dla rzędu drugiego.
- [ ] **Λ.D3** — Uogólnić eliminację na dowolny rząd i ustalić, jakie informacje są tracone.
- [ ] **Λ.D4** — Połączyć tożsamości eliminacyjne z kongruencją trójkątną.
- [ ] **Λ.D5** — Sprawdzić zgodność z faktoryzacją Laxa, wraz z osobliwościami i normalizacją.
- [ ] **Λ.D6** — Wyprowadzić zespolony układ Tody w dziedzinach, gdzie potrzebne ilorazy i logarytmy są określone.
- [ ] **Λ.D7** — Opracować eliminację kolejnych składników wykładniczych; ująć remisy i wielokrotności.
- [ ] **Λ.D8** — Analizować pozostałości oscylacyjne i granice możliwości detekcji biegunów.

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

- [ ] **Λ.E1** — Zdefiniować kontrolę niezerowości wyznaczników, fazy i ewentualnie sektora wartości; odróżnić ją od regularności znakowej.
- [ ] **Λ.E2** — Rozszerzyć operatory całkowania na ustalone kontury zespolone.
- [ ] **Λ.E3** — Kontrolować pochodne, całkowania i warunki brzegowe dla dowolnego rzędu.
- [ ] **Λ.E4** — Zdefiniować i zbadać koszt regularizacji zależny od $\lambda$, rzędu i dziedziny. Nie zakładać automatycznej ciągłości całkowitoliczbowego minimum.
- [ ] **Λ.E5** — Zbadać krytyczny przypadek $\lambda=1$ i rozróżnić utratę dominującej asymptotyki od rzeczywistej osobliwości analitycznej.
- [ ] **Λ.E6** — Zbadać prostą $\lambda=1+i\beta$; kontrolować spirale, wzrost i kontury.
- [ ] **Λ.E7** — Zbadać, czy zespolona deformacja konturu pozwala ominąć przeszkodę asymptotyczną przy $\lambda=1$; ustalić ewentualne twierdzenie o niemożliwości.
- [ ] **Λ.E8** — Wyprowadzić warunki, przy których można przenieść wynik na oś rzeczywistą ze znakiem, nie tylko niezerowością.

**Kryterium zakończenia E:** precyzyjnie zdefiniowany koszt, jego dziedzina, twierdzenia o stabilności i ograniczenia; brak automatycznego wnioskowania o dodatniości z holomorficzności.

## F — Jądro dualne i bieguny (9)

**Cel:** zbudować ścisły pomost między kongruencją a położeniem biegunów odwrotności funkcji związanej z $\xi$.

- [ ] **Λ.F1** — Ustalić definicję, normalizację i zespoloną dziedzinę analityczności rzeczywistego jądra dualnego.
- [ ] **Λ.F2** — Wyprowadzić rygorystyczną reprezentację przez bieguny, residua i reszty konturowe bez RH.
- [ ] **Λ.F3** — Ustalić kongruencję dla składników wykładniczych i wykładniczo-wielomianowych.
- [ ] **Λ.F4** — Eliminować dominujące bieguny rzeczywiste przy jawnym oddzieleniu klastrów.
- [ ] **Λ.F5** — Opracować mechanizm wykrywania hipotetycznych biegunów zespolonych; uwzględnić konkurencyjne składniki.
- [ ] **Λ.F6** — Uwzględnić wielokrotności, remisy części rzeczywistych i degeneracje.
- [ ] **Λ.F7** — Kontrolować nieskończony ogon i uzasadniać zamianę granic, pochodnych, sum oraz wyznaczników.
- [ ] **Λ.F8** — Wyprowadzić ścisłe kryterium wykluczające bieguny zespolone i jego relację z RH.
- [ ] **Λ.F9** — Podjąć próbę dowodu tego kryterium bez RH; jawnie oznaczyć brakujące lematy, nie zakładać postulowanego znaku.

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

- [ ] **Λ.G1** — Modele z pojedynczym składnikiem wykładniczym.
- [ ] **Λ.G2** — Modele z wieloma biegunami rzeczywistymi.
- [ ] **Λ.G3** — Modele z nierzeczywistymi biegunami, również wielokrotnymi, z bardzo małym wkładem oscylacyjnym.
- [ ] **Λ.G4** — Mapy zer i faz wyznaczników w płaszczyźnie $\lambda$ z rozróżnieniem domen poprawności.
- [ ] **Λ.G5** — Obliczenia dla literalnego jądra Nuttalla.
- [ ] **Λ.G6** — Obliczenia dla literalnego jądra dualnego bez zakładania pełnej rzeczywistości biegunów.
- [ ] **Λ.G7** — Certyfikacja przedziałowa i zespolona, jawne błędy obcięcia oraz arytmetyki.
- [ ] **Λ.G8** — Formalizacja kluczowych lematów w Lean i niezależna weryfikacja zależności.

Każdy eksperyment powinien podawać definicje, parametry, precyzję, źródło danych, kod odtwarzający wynik i zakres ważności. Wynik numeryczny nie jest globalnym dowodem. Obszary udowodnione, warunkowe i jedynie testowane rozróżniać na wykresach.

## H — Domknięcie i zastosowania (7)

- [ ] **Λ.H1** — Domknąć ogólną zespoloną teorię kongruencji.
- [ ] **Λ.H2** — Domknąć ogólną teorię lambda.
- [ ] **Λ.H3** — Powiązać teorię z ogólną teorią deficytu i udokumentować specjalizacje.
- [ ] **Λ.H4** — Wyprowadzić zweryfikowane zastosowania do dodatniości D(n,r), z dokładnymi indeksami i zakresami.
- [ ] **Λ.H5** — Przeprowadzić audyt wszystkich założeń, ze szczególną kontrolą zależności od RH.
- [ ] **Λ.H6** — Rozstrzygnąć, co można rzeczywiście wykazać w kwestii wykluczania biegunów zespolonych; próba pełnego dowodu jako cel rozszerzony.
- [ ] **Λ.H7** — Przygotować publikację z rozdzieleniem wyników bezwarunkowych, warunkowych, kontrprzykładów i problemów otwartych.

## Kolejność i stan prac

Priorytet początkowy: **A → B → C → F**. Tory D, E oraz G rozwijać w miarę potrzeb, nie odkładając kontrprzykładów do końca. Tor H podsumowuje rezultaty. W pierwszej kolejności A1–A2 i B1 (literalna macierz), następnie A5, A3–A4 i C1–C3. Wczesne modele G1–G3 mogą ujawnić przeszkody jeszcze przed rozbudową teorii.

| Etap | Zakres | Zadania | Zweryfikowane |
| --- | --- | ---: | ---: |
| A | Fundamenty | 7 | 0 |
| B | Kongruencja | 8 | 0 |
| C | Gamma i Mellin–Barnes | 8 | 0 |
| D | Symetryczna eliminacja | 8 | 0 |
| E | Regularizacja zespolona | 8 | 0 |
| F | Jądro dualne | 9 | 0 |
| G | Numeryka i certyfikacja | 8 | 0 |
| H | Domknięcie | 7 | 0 |
| **Razem** | | **63** | **0** |

Proponowana organizacja kolejnych prac: pliki LAMBDA_I.md, LAMBDA_II.md itd.; w każdym identyfikatory zadań, dokładna treść twierdzeń, założenia, dowody, kontrprzykłady, odsyłacze i następne kroki. Aktualizować checklistę i tabelę dopiero po uzyskaniu odpowiedniego świadectwa.

**Warunek końcowy projektu podstawowego:** zweryfikowane, niesprzeczne definicje, dowody lub precyzyjne wyniki negatywne w zadaniach podstawowych, audyt oraz gotowy materiał publikacyjny. Brak dowodu RH nie unieważnia projektu podstawowego. Cel rozszerzony można uznać za osiągnięty wyłącznie po pełnym bezwarunkowym dowodzie kryterium wykluczającego nierzeczywiste bieguny i audycie jego implikacji.
