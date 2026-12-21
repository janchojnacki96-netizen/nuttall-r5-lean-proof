# Plan niezależnego audytu teorii alfa

[Instrukcja dla dota](INSTRUKCJA_DLA_DOT.md) · Audyt matematyczny bez uruchamiania Lean. D03 obejmuje wyłącznie lekturę istniejących źródeł i wcześniejszych raportów. Brak formalizacji nie blokuje akceptacji dowodu matematycznego.

18 grudnia 2026 · [Plan publikacji](Plan_publikacji_Alfa.md) · [PDF](Plan_publikacji_Alfa.pdf) · 12 rozdziałów

**Pierwszy cel** to ustalenie, czy można bez dodatkowych założeń przejść od znaków po całkowaniu do $D(n,r)>0$ dla $n\ge r\ge1$. Równolegle trzeba sprawdzić wspólne oszacowanie (34.2) oraz dowody obu stron deficytu. Te trzy zadania mają różne przesłanki. Luka w jednym nie unieważnia automatycznie pozostałych.

## 1. Stan początkowy i reguły zamykania

Punktem odniesienia jest [wersja 6 z PR #243](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca471ca3c16e06b274e0c71e2c909273931eda22/papers/alpha-publication-plan/Plan_publikacji_Alfa.md). Porównano zakres twierdzeń z [rejestrem G00–G11](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/README.md), [listą kontroli G07](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/STATUS.md#audyt), [audytem wewnętrznym 1–8](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/AUDYT_1_8.md) i [planem A–C](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/PLAN_ABC_PO_CXCVIII.md) z PR #241 na rewizji b14e321. Numery rzymskie oznaczają notatki Alfa z tej rewizji.

**To plan pracy.** Puste pola oznaczają brak udokumentowanej niezależnej akceptacji danej tezy w zakresie publikacji. Istniejące obliczenia i formalizacje pozostają dowodami w zakresie, który faktycznie obejmują. Nie uruchamiano ponownie całego zestawu testów ani kompilacji Lean podczas tworzenia tego rejestru.

| Istniejący materiał | Co zachować | Co jeszcze trzeba sprawdzić |
|---|---|---|
| [W5.nuttall_r5](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/NuttallR5.lean) | Znaki dla $I\Phi$ do rzędu 5 | Osobny świadek na poziomie 0 i przeniesienie znaków do definicji minimum |
| CXCVIII, CCXXXII, CLXXXIII | W planie odnotowano odtworzenie 11 minimów, 71 wpisów, 138 znaków i testu dwóch wag | Kompletność pokrycia, brzeg i zależności analityczne |
| G07, A, B i C6 | Obliczenia pomocnicze, audyty wewnętrzne, spis zależności | Niezależny dowód oszacowań jednostajnych i zakresu reguł |
| [Deficyt I](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/968c92cada4f54321ea7af586581c687d378d01f) i [Deficyt II](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/c96d397ef026bc83e88001399d850544dbe74c41) | Użyć zamkniętych deklaracji i ich logów na wskazanych rewizjach | Dopasować dokładny typ końcowy do artykułu. [PR #239](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/239) nadal wymienia otwarte przesłanki |
| [Sra, PR #240](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/0b2d7fbec7609c367e77b9ad69b953a3d91742ff) | Osobny argument przy $\alpha=1/2$ | Zweryfikować łańcuch użyty w etapie 72 bez przenoszenia wyniku z sąsiednich wykładników |

### Kolejność i decyzje

1. **Najpierw** wykonać D01–D03, F01, N01 i H01. Otworzyć też kontrolę końcowych deklaracji w N02–N04. Brak pliku blokuje tylko odpowiednią ścieżkę.
2. **Następnie** sprawdzić N05–N06 i R01, a po H01 przejść do H02–H04. Osobno można badać G01–G03 i skończone certyfikaty C01.
3. **Przed ogłoszeniem klasyfikacji** przyjąć każdy wiersz T01–T06. Dla twierdzenia 1 wystarczy osobna ścieżka H04 wraz z kryterium F01. Weryfikacja statystyk i algorytmów może przebiegać niezależnie od mapy.
4. **Na końcu** przegląd E01–E03. Dla niezamkniętej zależności wypisać jawne założenie i zachować wniosek warunkowy albo zawęzić twierdzenie. Kontrprzykład wymaga korekty wszystkich użyć.

Dla każdego identyfikatora recenzent zapisuje poniższy protokół w komentarzu do PR lub w pliku z wynikami. Zaznaczenie pola oznacza akceptację w ściśle zapisanym zakresie po sprawdzeniu zależności. Wynik warunkowy pozostawia pole otwarte dla wersji bezwarunkowej.

~~~text
ID i wersja tezy | recenzent | data | SHA źródła
Założenia i kwantyfikatory | zależności i ich status
Niezależne wyprowadzenie lub ścieżka do logu, polecenie i wersje narzędzi
Najtrudniejszy przypadek brzegowy | wynik próby obalenia
Werdykt (przyjęte / warunkowe / luka / obalone) | zakres | link do dowodu
W razie luki – pierwszy brakujący krok, dotknięte tezy i warunek ponownej kontroli
~~~

## 2. Źródła i fundamenty · rozdziały 1–3

- [ ] **D01 · Rewizje.** Zastąpić w wykazie źródeł sześć odsyłaczy do ruchomej gałęzi main wersjami przypiętymi po sprawdzeniu treści. Punktem odniesienia dla [ograniczeń liniowych](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/linear-bounds/PL/main.tex) jest cc90e11. Wynik kontroli ma przypisać każdemu twierdzeniu konkretny plik, numer i SHA.
- [ ] **D02 · Brakujące źródła.** Ustalić wersje Regularizacja_G00-G08.pdf, Alfa III, IV, VI–X i noty o przekątnej. Dla każdej pozycji podać publiczne źródło lub samodzielny dowód w dodatku, z numerami stron i sumą kontrolną. Bez tego oznaczyć odpowiednie G01–G03, S01–S03 lub N05–N06 jako zależne od materiału roboczego.
- [ ] **D03 · Porównanie treści.** Dla W5, ograniczenia liniowego, LimitTwo i obu części deficytu porównać opublikowane deklaracje z tezami artykułu. Zapisać wersję źródła, nazwę, hipotezy, zakres i ewentualne różnice. Korzystać wyłącznie z istniejących plików i raportów. Gdy brak deklaracji, odnotować to i ocenić argument matematyczny w odpowiednim zadaniu. Nie uruchamiać Lean, kompilacji, importów ani CI.
- [ ] **F01 · Definicja minimum.** Z G00, LXVII i tożsamości CXLI, CXCVI wyprowadzić zgodność konwencji znaków na węzłach i dla wrońskianów. Sprawdzić ciągłość przy zerze, wykluczenie identycznie zerowych wyznaczników, dopuszczalne zera najwyższego rzędu, zachowanie znaku po całkowaniu i kierunek nierówności dla minimum. Oddzielić słaby znak od ścisłego w zerze.
- [ ] **F02 · Normalizacja.** Z G02 odtworzyć przekątną $h^i/i!$, potęgę $h^{r(r-1)}$ i znak wyznacznika. Rozwinąć skończony zestaw pochodnych do $2r-2$ i wykazać zbieżność do współczynników $e^{-uv}$. Podać osłonę normy gwarantującą znak dla ustalonego $r$. Nie przenosić jej na rosnący rząd bez osobnej kontroli.
- [ ] **F03 · Momenty i Toda.** Wyprowadzić gęstość, iloczyny opadające i oba warianty nierówności wariancyjnej dla $m\ge3$. Sprawdzić $m=2r-1$ oraz pierwszy brakujący moment przy $2r-2$. Tożsamość Tody wyprowadzić bez dzielenia przez wyznacznik, który może zniknąć. Porównać dla $p=1,2,3$.
- [ ] **R01 · Dokładnie jedno całkowanie.** Z F01 i uzasadnienia matematycznego znaków opisanych w MainClaim przejść do $m_\Phi(5)\le1$. Osobno odtworzyć $W_5(\Phi;0)<0$ z kontrolą ogona i ciągłością na prawo od zera. Potwierdzić pokrycie 51 przedziałów wraz ze stykami. Zamknąć po otrzymaniu obu nierówności dla tej samej definicji.

## 3. Nuttall i mapa · rozdziały 9, 10, 12

- [ ] **N01 · Poziom $2r$.** Z twierdzenia 4.1 o ograniczeniach liniowych uzyskać $T_{p,2r}(t)>0$ dla wszystkich $1\le p\le r$, $t\ge0$. Sprawdzić przesunięcia, Andréiefa, dopełnienie Schura przy $p=r$, zakres certyfikatów i brak luki między małymi a dużymi rzędami. D03 służy wyłącznie do porównania zakresów. W połączeniu z F01 wynika stąd $m_\Phi(r)\le2r$.
- [ ] **N02 · Granica 2.** Zweryfikować w LimitTwo dolną osłonę $2-\frac{3}{\sqrt{\log\log r}}$ dla wszystkich dostatecznie dużych rzędów. Sprawdzić konwencję minimum i stałe, a dostępną deklarację porównać w D03. Dołączyć N01. Ta ścieżka nie wymaga N04.
- [ ] **N03 · Deficyt I.** Dla $L_r=\log r-\log\log r-\log\pi$ wykazać $\Delta_r\ge2r/(L_r+1+\eta)$ dla każdego ustalonego $\eta>0$ od pewnego rzędu. Sprawdzić §10 części I, zaokrąglenia i mocniejszy wniosek o ścisłych znakach potrzebny w N06. Samo oszacowanie deficytu nie wystarcza do N06.
- [ ] **N04 · Deficyt II.** Sprawdzić warunki na rzeczywistym konturze, niezerowość mianownika, pełną resztę rozwinięcia wyznacznika oraz przeciwne znaki dla tego samego rzędu w (22) z Tempo.tex. Kryterium końcowe to $\Delta_r\le2r/(L_r+1-\eta)$ przy dodatnim mianowniku. Oceniać dowód analityczny. Porównanie z wcześniejszymi deklaracjami należy do D03.
- [ ] **N05 · Dolny trójkąt.** Z D02 i N01 wyprowadzić tożsamość bloku z $T_{p,m}(0)$ po odwróceniu kolumn. Zweryfikować parzystość indeksów ujemnych, obydwa użycia lematu o minorach i dziedziczenie ścisłych znaków. Odzyskać zakres $2n+1-r+p\le m\le2n+2r-1$. Dla $n\ge r$ dolny koniec wynosi co najmniej $2p+1$. Sprawdzić ręcznie $r=1$, $n=r=5$ i brakujący znak przy $n=r-1$. Wynik docelowy obejmuje całą przekątną.
- [ ] **N06 · Pas asymptotyczny.** Po N03 i kontroli mechanizmu N05 dla $q=n-\lfloor(r-p)/2\rfloor$ wykazać jednocześnie $2q\le2n+1-r+p$ oraz wystarczający rozmiar dla każdego $p\le r$ w pasie z §12.2. Sprawdzić obie parzystości, jednolity próg w $p$ i zależność od $\delta$. Na rysunku zachować oznaczenie asymptotyczne. N04 nie jest potrzebny.

## 4. Wspólne lematy analityczne · rozdziały 3, 5–8

Każdy z poniższych pakietów ma zakończyć się tabelą zakresów parametrów, stałych i błędów. W [pełnym rejestrze G07](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/STATUS.md#audyt) odnotować, które spośród wymienionych tam zależności są użyte w danym dowodzie. Identyfikatory H01–H05 są numerami zadań, symbole H1–H3 oznaczają hipotezy matematyczne z notatek.

- [ ] **H01 · Transformata i kontur.** XVIII–XIX, (19.3)–(19.7). Odtworzyć deformację dla obu znaków parametru, pion w zerze, przesunięcie $\varepsilon^5$, odcinki poziome i końce obcięcia. Uzasadnić każdą zamianę sumy z całką oraz spadek fazy z osłoną reszty na całej użytej drodze.
- [ ] **H02 · Problem macierzowy.** XX, XXIII–XXIV. Po H01 sprawdzić skoki w obu kartach, granice w węzłach i normę operatora Cauchy’ego dla malejącej soczewki, zwłaszcza gdy $\chi\asymp a\to0$. Odzyskać pierwszą kolumnę w końcu obcięcia. Wykluczyć użycie odwracalności bloku, której ma dopiero dowodzić argument.
- [ ] **H03 · Znak i progi.** Po H02 odtworzyć podział zakresów z XXI §§2–4 i XXIV §5, także dla $\theta\to1$. Dla H1 i H2 sprawdzić pochodne progu, małe rozmiary, zewnętrzny znak i kolejność wyboru stałych w XXI §6. Osobno H3 w XXII (22.5)–(22.7), w tym cztery węzły i jeden wspólny czas. Oznaczyć dokładnie, które wnioski wymagają H3.
- [ ] **H04 · Twierdzenie 1.** Z XXXIV.2 i XXXV §1 odtworzyć (34.2) z jawnym wykazem użytych części H01–H03. Oddzielić sumy skończone od szeregów i sprawdzić kontrolę stopni, liczności, współczynników i ogona. Dla każdego ustalonego $\alpha>0$ i $r$ wykazać po F01, że wybór $q\ge\max(q_0,2r,e^{2C_f})$ wystarcza jednocześnie dla $p\le r$ na całej półosi. Nie zakładać (35.2) ani jednego progu dla wszystkich $\alpha$.
- [ ] **H05 · Niezależna droga.** CLXXX, CC, CCI. Dla sum skończonych i $0<\alpha\le1$ sprawdzić odcięcie ogona oraz koncentrację na pozostałym odcinku dla każdego ustalonego $r$. Zapisać osobną wersję istnienia możliwą do przyjęcia nawet przy luce w H04.

## 5. Twierdzenie 5 · sześć osobnych decyzji

Dla każdego wiersza w §5.1 dołączyć **dwa** argumenty, jeden gwarantujący wystarczający poziom, drugi wykluczający zbyt niski. Przy $L=\log r$, $W=\log\log r$ oznaczyć przez $A$ dodatnią skalę, a przez $c$ współczynnik z listy. Warunek odbioru to obie nierówności $(c-\epsilon)A\le 2r-m_\alpha(r)\le(c+\epsilon)A$ dla każdego $\epsilon>0$ i dostatecznie dużego $r$. Wykazać $c\ne0$, $A/r\to0$ i poprawny znak. Jeśli brakuje jednego kierunku, opublikować tylko uzasadnioną nierówność.

- [ ] **T01 · $0<\alpha<1/2$.** $A=r/L$, $c=-2\mathcal C(\alpha)/\alpha$. XLIV i LII–LIV. Sprawdzić dodatniość i skończoność maksimum, wzrost indeksu wybranej wagi oraz błąd reszty dla pełnego szeregu.
- [ ] **T02 · $\alpha=1/2$.** $A=r/(LW)$, $c=\sqrt{2}\,\pi-4$. W [etapie 72](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0b2d7fbec7609c367e77b9ad69b953a3d91742ff/papers/sra-linear-bound/deficit-72/Sra_etap72.md) prześledzić przesłanki etapów 66–76, zmianę $n=r-1$, czynniki 2 i 4 i koszt zaokrąglenia. Wykluczyć użycie wniosku etapu 72 jako jego własnej przesłanki.
- [ ] **T03 · $1/2<\alpha<1$.** $A=r/(LW)$, $c=-2/\alpha$. XXXV–XXXVIII. Wykazać pierwszy niecałkowity wyraz z indeksem 2, sprawdzić (35.2), (36.7)–(36.8), deformację XXXVII i oba znaki w (38.6). Odwrócić znak z (38.1).
- [ ] **T04 · $\alpha=1$.** $A=r/L$, $c=2$. Złożyć N03 i N04 z tą samą definicją $r$. N02 zamyka samą granicę ilorazu, bez współczynnika deficytu.
- [ ] **T05 · $\alpha>1$, $2\alpha$ całkowite.** $A=r/L$, $c=(2+\pi(\alpha-1))/\alpha$. W XXI i XXV po H03 zweryfikować analityczność pełnej sumy przy zerze, dodatniość wiodących współczynników i odstęp wag. Oddzielnie przejść przypadki $3/2$ i $2$. Pary składników przy $3/2$ nie obejmuje ten sam argument.
- [ ] **T06 · $\alpha>1$, $2\alpha$ niecałkowite.** $A=r/(LW)$, $c=-2/\alpha$. Zastosować narzędzia T03 po ponownej kontroli zakresów XXXV–XXXVIII dla większej potęgi. Uzasadnić (35.2) i osłony w pobliżu zera. Sprawdzić przykład $5/4$ bez założenia jednostajności względem wykładnika.

## 6. Prawa wzrostu, poprawki i statystyki · rozdziały 4, 6, 7

- [ ] **G01 · G05-E1 i E4.** Po D02 zweryfikować zbieżność szeregu i rozwinięcie wyznacznika. Udowodnić dominację właściwego składnika przy $m=M_r$ i świadka złego znaku przy każdym skoku na $M_r-1$. Obsłużyć $M_r=0$ i odcinki stałości. Osobno sprawdzić skrajne ilorazy w E4 i dokładne $2r-2$.
- [ ] **G02 · G05-E2.** W §§4.4–4.5 sprawdzić jedną konstrukcję dla całej sekwencji, zbieżność na zwartych zbiorach zespolonych, dodatniość i oba rzędy $2n,2n+1$. Z $A_{\lfloor r/2\rfloor}$ wyprowadzić wszystkie przykłady, w tym oba podciągi ilorazu bez granicy. Nie przypisywać tych przykładów klasie theta.
- [ ] **G03 · Jedna waga i sumy.** CCIV, XLIX, XXVI–XXXII, LXIII–LXVI, XXXIV i XLI. Wykazać oddzielnie przypadek zera, redukcję pierwiastków dla $V=0$ i $V>0$, oba kierunki granicy 1 oraz wpływ drugiego składnika na granicę 2. Kontrolować granicę przy ustalonej dodatniej wadze. Sprawdzić świadek braku minimum dla sumy dwóch zwykłych funkcji wykładniczych.
- [ ] **G04 · Przejście krytyczne.** XLVII, L. Dla stałej sumy skończonej wyprowadzić jednostajny błąd (47.1) po obu stronach $1-2/\pi$, jednoznaczność przecięcia z (47.7) i szerokość okna. Sprawdzić remis i rozróżnić przecięcie progów od skoku minimum.
- [ ] **G05 · Przyrosty i amplitudy.** LXV, LXIX–LXXIII. W (72.1)–(72.4) skontrolować rozkład faz osobno na obu parzystościach i zbiór odrzuconych rzędów. Wyprowadzić częstości 0, 1 i 2, średnią różnic z (73.1)–(73.2) i wymagane ograniczenie błędu. Dla wielu wag osobno sprawdzić XXV (25.3)–(25.4), XLIII i XLVI wraz z zakresem H3.
- [ ] **G06 · Zbieżność i oscylacje.** CXXXIV–CXL. Przy (134.1)–(134.2) wykazać obie implikacje (134.4). Osobno przypadek $C_*=B_\alpha$. Dla $\alpha=1/4$ odtworzyć (139.1), oba końce (140.1), wszystkie wartości pośrednie i normalizację częstości z wagą $1/(r\log r)$.
- [ ] **A01 · Pierwsza poprawka.** CLXXVI–CLXXVIII, CCVI–CCVIII, CCXIV–CCXVIII. Sprawdzić koszt interpolacji, łączne momenty grup, znoszenie wag i trwały styk. Przy (176.1) odzyskać obie strony oszacowania dla $E_r$. W CCXXIV–CCXXVII zweryfikować każdą granicę z deklarowanego przedziału przy niezmienionym początku szeregu i dowolnie małej sumie zmian.
- [ ] **B01 · Druga poprawka.** CXC–CXCIII i CCXLVII–CCL. Priorytet mają kontur CCXLVIII §2 i wybór progu CCXLIX §2 przy remisie. Sprawdzić pełną fazę, koszt grupy, hipotezy (91.5), (190.1) i ich różne zakresy. Do każdego wiersza CCL §2 przypisać własny błąd, w tym warunki dla $o(W^{-2})$. Wykluczyć automatyczne utożsamienie asymptotyki z dokładną liczbą całkowitą.

## 7. Minima i algorytmy · rozdziały 3 i 8

- [ ] **C01 · Twierdzenia 2 i 3.** CXCVII, CCXXX. Sprawdzić dowolne $M$ dla ustalonego $r$, zerowe minima niższych rzędów, wybór wymiernego $a$, końce $[s_M,s_{M-1})$, $M=0$ i granicę ilorazu progów $e^{-2/3}$. Powiązać testy z lematami na całej półosi. Dla CCXXXII rozliczyć 67 par i 4 pojedyncze znaki, wykluczenie ułamków pomiędzy progami i skok przy 979026. W CLXXXIII sprawdzić oba końce przedziału dla $c_*$.
- [ ] **C02 · Twierdzenie 4.** Po H05 z CCII i CCIX odtworzyć algorytm i jego zakończenie dla skończonych sum dodatnich o danych wymiernych, $0<\alpha\le1$. Udowodnić zawieranie minimum, $U-L\le r-1$ oraz liczbę kandydatów $U-L+1$. Nie przenosić tej gwarancji na szeregi.
- [ ] **C03 · Redukcja C6.** Po G04 sprawdzić [CCXXXVII §4](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXXXVII.md) od danych CCXXXIII do (237.4). Rozpisać obliczenie wszystkich stałych bez zależności kołowej. Użyć znanego sukcesu na $m+1$ i obu pasów błędu. Sprawdzić automatyczne małe rozmiary, rząd graniczny $r-L_0$, pochodne 0–5, dwa punkty i najwyżej cztery końcowe porównania po kontroli modelu. Dla $K=A_0=1$ sprawdzić $L_0=30$, $D=60$. To nie wyznacza liczbowo $r_0$.
- [ ] **Z01 · Zaokrąglanie z CCL.** Dla znanego błędu $e$ zweryfikować sufit i podłogę obu końców. Sprawdzić, że próg jednoznaczności $e<\alpha\log r/(4r)$ ma nierówność ostrą. Dla każdej aplikacji podać liczbowy błąd lub pozostawić jedynie wynik asymptotyczny. Tę kontrolę można zamknąć niezależnie od B01 dla danych wejściowych z udowodnioną osłoną.

**Poza zakresem.** Problemy badawcze C4 i C5 z PR #241 dotyczą dokładnej równości i styku. Zachować je w dyskusji. Jeżeli dana aplikacja wymaga takiego rozstrzygnięcia, podać przedział lub wynik warunkowy.

## 8. Para i pełna theta · rozdział 11

- [ ] **S01 · Certyfikaty.** Po D02 odtworzyć obie kolumny minimów dla $1\le r\le81$ na całej półosi. Dla $d=m_\Phi-m_{12}$ uzyskać 73 zera, trzy wartości $+1$ przy 48–50 i pięć wartości $-1$ przy 75–79. Niezależnie potwierdzić trzeci składnik w ośmiu wyjątkach. W każdym dodatnim minimum potrzebne jest wykluczenie poziomu niższego.
- [ ] **S02 · Duże rzędy.** Alfa III, IV i VI. Oddzielić wspólną asymptotykę od dowodu różnicy najwyżej dwa. Sprawdzić pary sąsiednich rzędów i cztery warunki w zerze, a następnie oszacowania dla $d\ne0$ i $|d|=2$ z §11.2. Po podzieleniu przez $R$ uzyskać gęstość zero, bez wniosku o skończoności wyjątków. Silna hipoteza pozostaje otwarta.
- [ ] **S03 · Inne wykładniki.** Alfa VII–X. Zweryfikować w kolejności z §11.2 pary minimów $(4,0),(201,120),(6,2),(3,0)$ i konwencję znaku. Osobno po T03 i T06 sprawdzić (38.9), a przy całkowitym $\alpha\ge2$ założenia (25.4). Rozdzielić wyniki dla wszystkich rzędów i od pewnego rzędu.

## 9. Odbiór publikacji

- [ ] **E01 · Zgodność redakcyjna.** W §10.1 planu w obu formatach odsyłacz do punktu 6.2 powinien prowadzić do §10.2. Sprawdzić też numerację wierszy twierdzenia 5, wykładniki, indeksy i podpisy wykresów. Powiązać nazwę G05-E1a z konstrukcją G05-E1 i wariantem E4.
- [ ] **E02 · Odtwarzalność.** Dla każdego certyfikatu zapisać źródło, SHA, środowisko, polecenie, oczekiwany rezultat i log. Jeżeli sprawdzenie wymaga uruchomienia obliczeń, oznaczyć je ★ (nieodtworzone w audycie) i odnotować zależne od niego wnioski. Korzystać z istniejących logów jedynie jako zapisu wcześniejszego przebiegu. Udostępnić kod lub polecenie do osobnego, opcjonalnego odtworzenia; nie uruchamiać go w audycie. Dla Lean obowiązuje wyłącznie D03. Oddzielić arytmetykę przedziałową od obliczeń poglądowych. Porównać obie wersje planu po korektach.
- [ ] **E03 · Ostateczna decyzja.** Przy każdym twierdzeniu dołączyć identyfikatory przyjętych kontroli. Twierdzenia 1–4 wymagają odpowiednio F01 i H04, C01 dla obu twierdzeń o skokach i progach oraz C02 dla przedziału. Pełne twierdzenie 5 wymaga T01–T06. Dla mapy oddzielnie podać N05 i N06. Usunąć z abstraktu każdy bezwarunkowy wniosek oparty wyłącznie na otwartym zadaniu.

### Przypięte źródła do D01

Sprawdzono dostępność czterech plików wskazanych przez sześć linków do main w planie. Poniższe identyfikatory dotyczą treści plików na bazie PR #243. Weryfikacja ich twierdzeń należy do odpowiednich zadań powyżej.

| Plik | SHA obiektu Git |
|---|---|
| [papers/linear-bounds/PL/main.tex](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/linear-bounds/PL/main.tex) | c0415b6553e25a55049cbba1a1dfc08deca22a0b |
| [papers/limit-two/README.md](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/limit-two/README.md) | 4ecb8915f4317d99131fb2780893cad81fd87414 |
| [papers/deficit-asymptotics/Dowod_deficytu.tex](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/deficit-asymptotics/Dowod_deficytu.tex) | 0d481f13b4b1986a67c89aa8430321993928d4aa |
| [papers/deficit-asymptotics/Tempo.tex](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/deficit-asymptotics/Tempo.tex) | 752ffa34480be4ba03a9492e15384b012b9b1bff |

### Bieżący rejestr niezależnego audytu

[Stan 42 zadań](audit/STATUS.md) · [Rewizje i zależności](audit/DEPENDENCIES.md) · [Recenzje](audit/CROSS_REVIEW.md) · [Luki i uwagi](audit/GAPS.md). Żadne pola akceptacji nie zostały zaznaczone na etapie organizacyjnym.
