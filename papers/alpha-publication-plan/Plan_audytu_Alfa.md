# Plan niezależnego audytu teorii alfa

[Instrukcja dla dota](INSTRUKCJA_DLA_DOT.md) · [Mapa dowodów](audit/MAPA_DOWODOW.md) · [Rejestr decyzji](audit/STATUS.md) · [Kod dla czytelnika](audit/REPRODUCIBILITY.md)

> **Zasada od 21 grudnia 2026 r. dla wszystkich torów i recenzji**
> Odtwarzamy krok po kroku dowód wskazany w źródle. Każdą pominiętą przesłankę obliczeniową oznaczamy ★. Przygotowujemy kompletny kod i jedną komendę dla czytelnika. Nikt w audycie nie kompiluje kodu, nie uruchamia certyfikacji, nie ponawia prób ani nie czeka na wynik. Po zapisaniu przesłanki przechodzimy do dalszej części dowodu warunkowo lub do kolejnego niezależnego kroku. Zasada obejmuje także krótkie testy, stare pakiety, CI i pracę w tle. D03 pozostaje wyłącznie lekturą. Bez formalizacji w Lean.

Plan z 18 grudnia 2026 r. · aktualizacja 21 grudnia 2026 r. · [Plan publikacji](Plan_publikacji_Alfa.md) · [PDF](Plan_publikacji_Alfa.pdf) · 12 rozdziałów

**Pierwszy cel** to ustalenie, czy można bez dodatkowych założeń przejść od znaków po całkowaniu do $D(n,r)>0$ dla $n\ge r\ge1$. Równolegle trzeba sprawdzić wspólne oszacowanie (34.2) oraz dowody obu stron deficytu. Te trzy zadania mają różne przesłanki. Luka w jednym nie unieważnia automatycznie pozostałych.

## 1. Odtwarzanie dowodów i zasady odbioru

Punktem odniesienia jest [wersja 6 z PR #243](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca471ca3c16e06b274e0c71e2c909273931eda22/papers/alpha-publication-plan/Plan_publikacji_Alfa.md). Porównano zakres twierdzeń z [rejestrem G00–G11](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/README.md), [listą kontroli G07](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/STATUS.md#audyt), [audytem wewnętrznym 1–8](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/AUDYT_1_8.md) i [planem A–C](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/PLAN_ABC_PO_CXCVIII.md) z PR #241 na rewizji b14e321. Numery rzymskie oznaczają notatki Alfa z tej rewizji.

**Zakres.** Poniższe 42 pozycje są pakietami. [Mapa dowodów](audit/MAPA_DOWODOW.md) rozdziela twierdzenia, lematy, przypadki i kontrole redakcyjne. Przy każdym pakiecie odsyłacz „Kroki” prowadzi do listy kontroli, odpowiedniego miejsca w planie publikacji i wcześniejszych ustaleń. Jeżeli źródło zawiera dodatkowe twierdzenie, lemat lub istotne przejście, dodaj je w mapie pod właściwym ID. Przy każdym użyciu wspólnego lematu sprawdzamy zgodność założeń, w tym zakres parametrów i kolejność wyboru stałych.

**Stan zadania.** Zaznaczenie odpowiada decyzji VERIFIED w [rejestrze](audit/STATUS.md) i tylko zakresowi tam przyjętemu. Podział na kroki nie zmienia wcześniejszych werdyktów. Przy przypisywaniu dawnych wyników do kroków oddzielamy dowód źródłowy, poprawiony i niezależny. Jeśli dokumentacja nie wystarcza do utrzymania oceny przypisanej oryginałowi, ponownie otwieramy odpowiednią ścieżkę i sprawdzamy rozumowania od niej zależne. Przy zmianie decyzji aktualizujemy równocześnie rejestr, tę listę i mapę.

### Co sprawdzić przy każdym kroku

1. Zapisz pełną tezę, założenia, kwantyfikatory, oczekiwany wynik, dokładne źródło i jego SHA. Wypisz kolejno lematy, równania i przypadki prowadzące do tego wyniku. Uwzględnij obie strony równoważności i obie nierówności potrzebne do minimum.
2. Wyprowadź wynik samodzielnie, stosując wskazane w oryginale przekształcenia. Porównaj każde przejście i wynik końcowy, w tym znak, stałą, dziedzinę, brzeg, błąd i jednostajność. Nie zakładaj tezy pośredniej, którą właśnie sprawdzasz. Niezależny recenzent otrzymuje źródło i tezę bez wcześniejszego werdyktu.
3. Jeżeli rozumowania się rozchodzą, zapisz pierwszą nieuzasadnioną implikację, jej skutki i najmniejszą brakującą przesłankę. Dalsze kroki sprawdź przy jawnym założeniu tej przesłanki. Oddziel ocenę oryginału od prób naprawy. Nowe badania zapisz oddzielnie, żeby inne części audytu mogły iść dalej.
4. Przenieś do dziennika pełne wyprowadzenie lub przypięty odsyłacz do niego, z datą i recenzentem. W mapie odnotuj rozstrzygnięcie każdego kroku. Nie powtarzaj wykonanej kontroli przy niezmienionym źródle i identycznych hipotezach.

| Wynik porównania | Decyzja o dowodzie |
|---|---|
| Odtworzony | Po niezależnej recenzji można zatwierdzić drogę źródłową w sprawdzonym zakresie. |
| Poprawiony | Zachowaj pierwotną lukę i treść poprawki. Po ponownej recenzji można zatwierdzić wyłącznie poprawioną wersję. |
| Alternatywny | Zapisz osobny dowód i jego zakres. Pierwotna ścieżka zachowuje swój werdykt. H05 ani inna droga do istnienia nie zaliczają (34.2) w H04. |
| Brakująca przesłanka | Nadaj CONDITIONAL lub GAP i wskaż pierwszy brak. Przy kontrprzykładzie wskaż precyzyjnie, czy obala tezę, czy tylko użyty lemat. |

### ★ Certyfikaty pozostają do samodzielnego uruchomienia

Polecenia „sprawdzić”, „potwierdzić” i „odtworzyć” w §§2–9 dotyczą rozumowania matematycznego. Przy części obliczeniowej należy wyjaśnić, dlaczego wynik programu wystarczyłby do wniosku, zbadać z lektury kodu zakres, błędy, zaokrąglenia, styki i ogony oraz przekazać [pakiet E02](audit/REPRODUCIBILITY.md). Bez próbnych przebiegów, ręcznego zastępowania programu przeliczaniem komórek, podziału na coraz mniejsze przedziały ani strojenia parametrów aż do uzyskania wyniku.

Oznacz ★ przy dokładnej nierówności lub danych, które pozostają do sprawdzenia. Podaj, co z nich wynika i które tezy ich wymagają. Zależny wniosek pozostaje warunkowy, dopóki ten zakres nie ma niezależnego uzasadnienia. Przygotowanie programu wystarcza do przekazania kodu w E02. Sam kod ani przewidywany wynik nie dowodzą twierdzenia. Wcześniejsze logi zachowują udokumentowany zakres. Bez ich ponownego generowania.

| Istniejący materiał | Co zachować | Co jeszcze trzeba sprawdzić |
|---|---|---|
| [W5.nuttall_r5](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/NuttallR5.lean) | Znaki dla $I\Phi$ do rzędu 5 | Osobny świadek na poziomie 0 i przeniesienie znaków do definicji minimum |
| CXCVIII, CCXXXII, CLXXXIII | W planie odnotowano odtworzenie 11 minimów, 71 wpisów, 138 znaków i testu dwóch wag | Kompletność pokrycia, brzeg i zależności analityczne |
| G07, A, B i C6 | Obliczenia pomocnicze, audyty wewnętrzne, spis zależności | Niezależny dowód oszacowań jednostajnych i zakresu reguł |
| [Deficyt I](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/968c92cada4f54321ea7af586581c687d378d01f) i [Deficyt II](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/c96d397ef026bc83e88001399d850544dbe74c41) | Użyć zamkniętych deklaracji i ich logów na wskazanych rewizjach | Dopasować dokładny typ końcowy do artykułu. [PR #239](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/239) nadal wymienia otwarte przesłanki |
| [Sra, PR #240](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/tree/0b2d7fbec7609c367e77b9ad69b953a3d91742ff) | Osobny argument przy $\alpha=1/2$ | Zweryfikować łańcuch użyty w etapie 72 bez przenoszenia wyniku z sąsiednich wykładników |

### Kolejność i decyzje

1. Przy wznowieniu odczytać aktualne [statusy](audit/STATUS.md). Zachować rozstrzygnięte kroki i przypisać odsyłacze do ich dowodów. W każdym torze zacząć od pierwszej jeszcze nieuzasadnionej implikacji.
2. Osobno rozliczyć części H1, H2 i H3 w H03 i oznaczyć ich użycia w H04, T05 i G05. Dla C03 wskazać dokładnie potrzebny zakres G04. Pozostałe kroki sprawdzać niezależnie od tych braków.
3. Przed ogłoszeniem pełnej klasyfikacji przyjąć wszystkie wiersze T01–T06. Twierdzenie 1 w drodze ogólnej wymaga H04 i F01. Ścieżki H05 i H04 mają osobne decyzje.
4. E01–E02 uzupełniać na bieżąco. W E03 wydać decyzję dla każdego rozdziału wraz z zakresem, wykazem ★, brakami i wersją dowodu nadającą się do publikacji.

W dzienniku toru dla każdej tezy i każdego spornego kroku zapisać poniższe dane. Wspólny wpis może obejmować kilka kroków, jeśli każdy z nich da się w nim odnaleźć.

~~~text
ID pakietu i kroku | twierdzenie i wersja | autor | recenzent | data
Źródło, SHA, sekcja i wzór | założenia | użyte lematy i ich status
Oczekiwany wynik | samodzielne wyprowadzenie tą samą drogą | otrzymany wynik
Porównanie | przypadek brzegowy | pierwsza rozbieżność i jej skutki
Ocena oryginału | poprawka lub inna droga i jej recenzja | ocena tezy
★ dokładna przesłanka, pakiet E02 i ograniczenia | link do dowodu | następny krok
~~~

## 2. Źródła i fundamenty · rozdziały 1–3

- [x] **D01 · Rewizje.** Zastąpić w wykazie źródeł sześć odsyłaczy do ruchomej gałęzi main wersjami przypiętymi po sprawdzeniu treści. Punktem odniesienia dla [ograniczeń liniowych](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/linear-bounds/PL/main.tex) jest cc90e11. Wynik kontroli ma przypisać każdemu twierdzeniu konkretny plik, numer i SHA. [Kroki D01](audit/MAPA_DOWODOW.md#d01)
- [ ] **D02 · Brakujące źródła.** Ustalić wersje Regularizacja_G00-G08.pdf, Alfa III, IV, VI–X i noty o przekątnej. Dla każdej pozycji podać publiczne źródło lub samodzielny dowód w dodatku, z numerami stron i sumą kontrolną. Bez tego oznaczyć odpowiednie G01–G03, S01–S03 lub N05–N06 jako zależne od materiału roboczego. [Kroki D02](audit/MAPA_DOWODOW.md#d02)
- [x] **D03 · Porównanie treści.** Dla W5, ograniczenia liniowego, LimitTwo i obu części deficytu porównać opublikowane deklaracje z tezami artykułu. Zapisać wersję źródła, nazwę, hipotezy, zakres i ewentualne różnice. Korzystać wyłącznie z istniejących plików i raportów. Gdy brak deklaracji, odnotować to i ocenić argument matematyczny w odpowiednim zadaniu. Nie uruchamiać Lean, kompilacji, importów ani CI. [Kroki D03](audit/MAPA_DOWODOW.md#d03)
- [x] **F01 · Definicja minimum.** Z G00, LXVII i tożsamości CXLI, CXCVI wyprowadzić zgodność konwencji znaków na węzłach i dla wrońskianów. Sprawdzić ciągłość przy zerze, wykluczenie identycznie zerowych wyznaczników, dopuszczalne zera najwyższego rzędu, zachowanie znaku po całkowaniu i kierunek nierówności dla minimum. Oddzielić słaby znak od ścisłego w zerze. [Kroki F01](audit/MAPA_DOWODOW.md#f01)
- [x] **F02 · Normalizacja.** Z G02 odtworzyć przekątną $h^i/i!$, potęgę $h^{r(r-1)}$ i znak wyznacznika. Rozwinąć skończony zestaw pochodnych do $2r-2$ i wykazać zbieżność do współczynników $e^{-uv}$. Podać osłonę normy gwarantującą znak dla ustalonego $r$. Nie przenosić jej na rosnący rząd bez osobnej kontroli. [Kroki F02](audit/MAPA_DOWODOW.md#f02)
- [x] **F03 · Momenty i Toda.** Wyprowadzić gęstość, iloczyny opadające i oba warianty nierówności wariancyjnej dla $m\ge3$. Sprawdzić $m=2r-1$ oraz pierwszy brakujący moment przy $2r-2$. Tożsamość Tody wyprowadzić bez dzielenia przez wyznacznik, który może zniknąć. Porównać dla $p=1,2,3$. [Kroki F03](audit/MAPA_DOWODOW.md#f03)
- [x] **R01 · Dokładnie jedno całkowanie.** Z F01 i uzasadnienia matematycznego znaków opisanych w MainClaim przejść do $m_\Phi(5)\le1$. Osobno odtworzyć $W_5(\Phi;0)<0$ z kontrolą ogona i ciągłością na prawo od zera. Potwierdzić pokrycie 51 przedziałów wraz ze stykami. Zamknąć po otrzymaniu obu nierówności dla tej samej definicji. [Kroki R01](audit/MAPA_DOWODOW.md#r01)

## 3. Nuttall i mapa · rozdziały 9, 10, 12

- [x] **N01 · Poziom $2r$.** Z twierdzenia 4.1 o ograniczeniach liniowych uzyskać $T_{p,2r}(t)>0$ dla wszystkich $1\le p\le r$, $t\ge0$. Sprawdzić przesunięcia, Andréiefa, dopełnienie Schura przy $p=r$, zakres certyfikatów i brak luki między małymi a dużymi rzędami. D03 służy wyłącznie do porównania zakresów. W połączeniu z F01 wynika stąd $m_\Phi(r)\le2r$. [Kroki N01](audit/MAPA_DOWODOW.md#n01)
- [x] **N02 · Granica 2.** Zweryfikować w LimitTwo dolną osłonę $2-\frac{3}{\sqrt{\log\log r}}$ dla wszystkich dostatecznie dużych rzędów. Sprawdzić konwencję minimum i stałe, a dostępną deklarację porównać w D03. Dołączyć N01. Ta ścieżka nie wymaga N04. [Kroki N02](audit/MAPA_DOWODOW.md#n02)
- [x] **N03 · Deficyt I.** Dla $L_r=\log r-\log\log r-\log\pi$ wykazać $\Delta_r\ge2r/(L_r+1+\eta)$ dla każdego ustalonego $\eta>0$ od pewnego rzędu. Sprawdzić §10 części I, zaokrąglenia i mocniejszy wniosek o ścisłych znakach potrzebny w N06. Samo oszacowanie deficytu nie wystarcza do N06. [Kroki N03](audit/MAPA_DOWODOW.md#n03)
- [x] **N04 · Deficyt II.** Sprawdzić warunki na rzeczywistym konturze, niezerowość mianownika, pełną resztę rozwinięcia wyznacznika oraz przeciwne znaki dla tego samego rzędu w (22) z Tempo.tex. Kryterium końcowe to $\Delta_r\le2r/(L_r+1-\eta)$ przy dodatnim mianowniku. Oceniać dowód analityczny. Porównanie z wcześniejszymi deklaracjami należy do D03. [Kroki N04](audit/MAPA_DOWODOW.md#n04)
- [x] **N05 · Dolny trójkąt.** Z D02 i N01 wyprowadzić tożsamość bloku z $T_{p,m}(0)$ po odwróceniu kolumn. Zweryfikować parzystość indeksów ujemnych, obydwa użycia lematu o minorach i dziedziczenie ścisłych znaków. Odzyskać zakres $2n+1-r+p\le m\le2n+2r-1$. Dla $n\ge r$ dolny koniec wynosi co najmniej $2p+1$. Sprawdzić ręcznie $r=1$, $n=r=5$ i brakujący znak przy $n=r-1$. Wynik docelowy obejmuje całą przekątną. [Kroki N05](audit/MAPA_DOWODOW.md#n05)
- [x] **N06 · Pas asymptotyczny.** Po N03 i kontroli mechanizmu N05 dla $q=n-\lfloor(r-p)/2\rfloor$ wykazać jednocześnie $2q\le2n+1-r+p$ oraz wystarczający rozmiar dla każdego $p\le r$ w pasie z §12.2. Sprawdzić obie parzystości, jednolity próg w $p$ i zależność od $\delta$. Na rysunku zachować oznaczenie asymptotyczne. N04 nie jest potrzebny. [Kroki N06](audit/MAPA_DOWODOW.md#n06)

## 4. Wspólne lematy analityczne · rozdziały 3, 5–8

Każdy z poniższych pakietów ma zakończyć się tabelą zakresów parametrów, stałych i błędów. W [pełnym rejestrze G07](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/STATUS.md#audyt) odnotować, które spośród wymienionych tam zależności są użyte w danym dowodzie. Identyfikatory H01–H05 są numerami zadań, symbole H1–H3 oznaczają hipotezy matematyczne z notatek.

- [x] **H01 · Transformata i kontur.** XVIII–XIX, (19.3)–(19.7). Odtworzyć deformację dla obu znaków parametru, pion w zerze, przesunięcie $\varepsilon^5$, odcinki poziome i końce obcięcia. Uzasadnić każdą zamianę sumy z całką oraz spadek fazy z osłoną reszty na całej użytej drodze. [Kroki H01](audit/MAPA_DOWODOW.md#h01)
- [x] **H02 · Problem macierzowy.** XX, XXIII–XXIV. Po H01 sprawdzić skoki w obu kartach, granice w węzłach i normę operatora Cauchy’ego dla malejącej soczewki, zwłaszcza gdy $\chi\asymp a\to0$. Odzyskać pierwszą kolumnę w końcu obcięcia. Wykluczyć użycie odwracalności bloku, której ma dopiero dowodzić argument. [Kroki H02](audit/MAPA_DOWODOW.md#h02)
- [ ] **H03 · Znak i progi.** Po H02 odtworzyć podział zakresów z XXI §§2–4 i XXIV §5, także dla $\theta\to1$. Dla H1 i H2 sprawdzić pochodne progu, małe rozmiary, zewnętrzny znak i kolejność wyboru stałych w XXI §6. Osobno H3 w XXII (22.5)–(22.7), w tym cztery węzły i jeden wspólny czas. Oznaczyć dokładnie, które wnioski wymagają H3. [Kroki H03](audit/MAPA_DOWODOW.md#h03)
- [ ] **H04 · Twierdzenie 1.** Z XXXIV.2 i XXXV §1 odtworzyć (34.2) z jawnym wykazem użytych części H01–H03. Oddzielić sumy skończone od szeregów i sprawdzić kontrolę stopni, liczności, współczynników i ogona. Dla każdego ustalonego $\alpha>0$ i $r$ wykazać po F01, że wybór $q\ge\max(q_0,2r,e^{2C_f})$ wystarcza jednocześnie dla $p\le r$ na całej półosi. Nie zakładać (35.2) ani jednego progu dla wszystkich $\alpha$. [Kroki H04](audit/MAPA_DOWODOW.md#h04)
- [x] **H05 · Osobna droga źródłowa do istnienia.** CLXXX, CC, CCI. Dla sum skończonych i $0<\alpha\le1$ sprawdzić odcięcie ogona oraz koncentrację na pozostałym odcinku dla każdego ustalonego $r$. Zapisać osobną wersję istnienia możliwą do przyjęcia nawet przy luce w H04. [Kroki H05](audit/MAPA_DOWODOW.md#h05)

## 5. Twierdzenie 5 · sześć osobnych decyzji

Dla każdego wiersza w §5.1 dołączyć **dwa** argumenty, jeden gwarantujący wystarczający poziom, drugi wykluczający zbyt niski. Przy $L=\log r$, $W=\log\log r$ oznaczyć przez $A$ dodatnią skalę, a przez $c$ współczynnik z listy. Warunek odbioru to obie nierówności $(c-\epsilon)A\le 2r-m_\alpha(r)\le(c+\epsilon)A$ dla każdego $\epsilon>0$ i dostatecznie dużego $r$. Wykazać $c\ne0$, $A/r\to0$ i poprawny znak. Jeśli brakuje jednego kierunku, opublikować tylko uzasadnioną nierówność.

- [ ] **T01 · $0<\alpha<1/2$.** $A=r/L$, $c=-2\mathcal C(\alpha)/\alpha$. XLIV i LII–LIV. Sprawdzić dodatniość i skończoność maksimum, wzrost indeksu wybranej wagi oraz błąd reszty dla pełnego szeregu. Istnienie maksimum XLI i wybór niedegenerowanego maksimum LII.1 rozliczone osobno (T01.01 i T01.01a). Górna strona (44.1) została rozliczona bez certyfikatu; dolna pozostaje w audycie. [Kroki T01](audit/MAPA_DOWODOW.md#t01)
- [ ] **T02 · $\alpha=1/2$.** $A=r/(LW)$, $c=\sqrt{2}\,\pi-4$. W [etapie 72](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0b2d7fbec7609c367e77b9ad69b953a3d91742ff/papers/sra-linear-bound/deficit-72/Sra_etap72.md) prześledzić przesłanki etapów 66–76, zmianę $n=r-1$, czynniki 2 i 4 i koszt zaokrąglenia. Wykluczyć użycie wniosku etapu 72 jako jego własnej przesłanki. [Kroki T02](audit/MAPA_DOWODOW.md#t02)
- [x] **T03 · $1/2<\alpha<1$.** $A=r/(LW)$, $c=-2/\alpha$. XXXV–XXXVIII. Wykazać pierwszy niecałkowity wyraz z indeksem 2, sprawdzić (35.2), (36.7)–(36.8), deformację XXXVII i oba znaki w (38.6). Odwrócić znak z (38.1). Zaliczone dla pełnej thety; (38.8)–(38.9) poza tym pakietem. [Kroki T03](audit/MAPA_DOWODOW.md#t03)
- [x] **T04 · $\alpha=1$.** $A=r/L$, $c=2$. Złożyć N03 i N04 z tą samą definicją $r$. N02 zamyka samą granicę ilorazu, bez współczynnika deficytu. [Kroki T04](audit/MAPA_DOWODOW.md#t04)
- [ ] **T05 · $\alpha>1$, $2\alpha$ całkowite.** $A=r/L$, $c=(2+\pi(\alpha-1))/\alpha$. W XXI i XXV po H03 zweryfikować analityczność pełnej sumy przy zerze, dodatniość wiodących współczynników i odstęp wag. Oddzielnie przejść przypadki $3/2$ i $2$. Pary składników przy $3/2$ nie obejmuje ten sam argument. [Kroki T05](audit/MAPA_DOWODOW.md#t05)
- [x] **T06 · $\alpha>1$, $2\alpha$ niecałkowite.** $A=r/(LW)$, $c=-2/\alpha$. Zastosować narzędzia T03 po ponownej kontroli zakresów XXXV–XXXVIII dla większej potęgi. Uzasadnić (35.2) i osłony w pobliżu zera. Sprawdzić przykład $5/4$ bez założenia jednostajności względem wykładnika. [Kroki T06](audit/MAPA_DOWODOW.md#t06)

## 6. Prawa wzrostu, poprawki i statystyki · rozdziały 4, 6, 7

- [x] **G01 · G05-E1 i E4.** Po D02 zweryfikować zbieżność szeregu i rozwinięcie wyznacznika. Udowodnić dominację właściwego składnika przy $m=M_r$ i świadka złego znaku przy każdym skoku na $M_r-1$. Obsłużyć $M_r=0$ i odcinki stałości. Osobno sprawdzić skrajne ilorazy w E4 i dokładne $2r-2$. [Kroki G01](audit/MAPA_DOWODOW.md#g01)
- [x] **G02 · G05-E2.** W §§4.4–4.5 sprawdzić jedną konstrukcję dla całej sekwencji, zbieżność na zwartych zbiorach zespolonych, dodatniość i oba rzędy $2n,2n+1$. Z $A_{\lfloor r/2\rfloor}$ wyprowadzić wszystkie przykłady, w tym oba podciągi ilorazu bez granicy. Nie przypisywać tych przykładów klasie theta. [Kroki G02](audit/MAPA_DOWODOW.md#g02)
- [ ] **G03 · Jedna waga i sumy.** CCIV, XLIX, XXVI–XXXII, LXIII–LXVI, XXXIV i XLI. Wykazać oddzielnie przypadek zera, redukcję pierwiastków dla $V=0$ i $V>0$, oba kierunki granicy 1 oraz wpływ drugiego składnika na granicę 2. Kontrolować granicę przy ustalonej dodatniej wadze. Sprawdzić świadek braku minimum dla sumy dwóch zwykłych funkcji wykładniczych. [Kroki G03](audit/MAPA_DOWODOW.md#g03)
- [ ] **G04 · Przejście krytyczne.** XLVII, L. Dla stałej sumy skończonej wyprowadzić jednostajny błąd (47.1) po obu stronach $1-2/\pi$, jednoznaczność przecięcia z (47.7) i szerokość okna. Sprawdzić remis i rozróżnić przecięcie progów od skoku minimum. [Kroki G04](audit/MAPA_DOWODOW.md#g04)
- [ ] **G05 · Przyrosty i amplitudy.** LXV, LXIX–LXXIII. W (72.1)–(72.4) skontrolować rozkład faz osobno na obu parzystościach i zbiór odrzuconych rzędów. Wyprowadzić częstości 0, 1 i 2, średnią różnic z (73.1)–(73.2) i wymagane ograniczenie błędu. Dla wielu wag osobno sprawdzić XXV (25.3)–(25.4), XLIII i XLVI wraz z zakresem H3. [Kroki G05](audit/MAPA_DOWODOW.md#g05)
- [ ] **G06 · Zbieżność i oscylacje.** CXXXIV–CXL. Przy (134.1)–(134.2) wykazać obie implikacje (134.4). Osobno przypadek $C_*=B_\alpha$. Dla $\alpha=1/4$ odtworzyć (139.1), oba końce (140.1), wszystkie wartości pośrednie i normalizację częstości z wagą $1/(r\log r)$. [Kroki G06](audit/MAPA_DOWODOW.md#g06)
- [ ] **A01 · Pierwsza poprawka.** CLXXVI–CLXXVIII, CCVI–CCVIII, CCXIV–CCXVIII. Sprawdzić koszt interpolacji, łączne momenty grup, znoszenie wag i trwały styk. Przy (176.1) odzyskać obie strony oszacowania dla $E_r$. W CCXXIV–CCXXVII zweryfikować każdą granicę z deklarowanego przedziału przy niezmienionym początku szeregu i dowolnie małej sumie zmian. [Kroki A01](audit/MAPA_DOWODOW.md#a01)
- [ ] **B01 · Druga poprawka.** CXC–CXCIII i CCXLVII–CCL. Priorytet mają kontur CCXLVIII §2 i wybór progu CCXLIX §2 przy remisie. Sprawdzić pełną fazę, koszt grupy, hipotezy (91.5), (190.1) i ich różne zakresy. Do każdego wiersza CCL §2 przypisać własny błąd, w tym warunki dla $o(W^{-2})$. Wykluczyć automatyczne utożsamienie asymptotyki z dokładną liczbą całkowitą. [Kroki B01](audit/MAPA_DOWODOW.md#b01)

## 7. Minima i algorytmy · rozdziały 3 i 8

- [x] **C01 · Twierdzenia 2 i 3.** CXCVII, CCXXX. Sprawdzić dowolne $M$ dla ustalonego $r$, zerowe minima niższych rzędów, wybór wymiernego $a$, końce $[s_M,s_{M-1})$, $M=0$ i granicę ilorazu progów $e^{-2/3}$. Powiązać testy z lematami na całej półosi. Dla CCXXXII rozliczyć 67 par i 4 pojedyncze znaki, wykluczenie ułamków pomiędzy progami i skok przy 979026. W CLXXXIII sprawdzić oba końce przedziału dla $c_*$. [Kroki C01](audit/MAPA_DOWODOW.md#c01)
- [x] **C02 · Twierdzenie 4.** Po H05 z CCII i CCIX odtworzyć algorytm i jego zakończenie dla skończonych sum dodatnich o danych wymiernych, $0<\alpha\le1$. Udowodnić zawieranie minimum, $U-L\le r-1$ oraz liczbę kandydatów $U-L+1$. Nie przenosić tej gwarancji na szeregi. [Kroki C02](audit/MAPA_DOWODOW.md#c02)
- [ ] **C03 · Redukcja C6.** Po G04 sprawdzić [CCXXXVII §4](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b14e321b874c944c2235fdbcf717af505e1e47cd/papers/general-integration-regularization/ALFA_CCXXXVII.md) od danych CCXXXIII do (237.4). Rozpisać obliczenie wszystkich stałych bez zależności kołowej. Użyć znanego sukcesu na $m+1$ i obu pasów błędu. Sprawdzić automatyczne małe rozmiary, rząd graniczny $r-L_0$, pochodne 0–5, dwa punkty i najwyżej cztery końcowe porównania po kontroli modelu. Dla $K=A_0=1$ sprawdzić $L_0=30$, $D=60$. To nie wyznacza liczbowo $r_0$. [Kroki C03](audit/MAPA_DOWODOW.md#c03)
- [x] **Z01 · Zaokrąglanie z CCL.** Dla znanego błędu $e$ zweryfikować sufit i podłogę obu końców. Sprawdzić, że próg jednoznaczności $e<\alpha\log r/(4r)$ ma nierówność ostrą. Dla każdej aplikacji podać liczbowy błąd lub pozostawić jedynie wynik asymptotyczny. Tę kontrolę można zamknąć niezależnie od B01 dla danych wejściowych z udowodnioną osłoną. [Kroki Z01](audit/MAPA_DOWODOW.md#z01)

**Poza zakresem.** Problemy badawcze C4 i C5 z PR #241 dotyczą dokładnej równości i styku. Zachować je w dyskusji. Jeżeli dana aplikacja wymaga takiego rozstrzygnięcia, podać przedział lub wynik warunkowy.

## 8. Para i pełna theta · rozdział 11

- [x] **S01 · Certyfikaty.** Uzgodnić z D02 źródła i zakres obu kolumn minimów dla $1\le r\le81$. Wyjaśnić rolę pokrycia całej półosi i wykluczenia poziomu niższego. Porównać z archiwalnym wynikiem dla $d=m_\Phi-m_{12}$ obejmującym 73 zera, trzy wartości $+1$ przy 48–50 i pięć $-1$ przy 75–79. Wskazać argument dla trzeciego składnika w ośmiu wyjątkach. Bez ponownych obliczeń. [Kroki S01](audit/MAPA_DOWODOW.md#s01)
- [ ] **S02 · Duże rzędy.** Alfa III, IV i VI. Oddzielić wspólną asymptotykę od dowodu różnicy najwyżej dwa. Sprawdzić pary sąsiednich rzędów i cztery warunki w zerze, a następnie oszacowania dla $d\ne0$ i $|d|=2$ z §11.2. Po podzieleniu przez $R$ uzyskać gęstość zero, bez wniosku o skończoności wyjątków. Silna hipoteza pozostaje otwarta. [Kroki S02](audit/MAPA_DOWODOW.md#s02)
- [ ] **S03 · Inne wykładniki.** Alfa VII–X. Dla par minimów $(4,0),(201,120),(6,2),(3,0)$ z §11.2 odtworzyć rozumowanie z podanych przesłanek i konwencję znaku. Dla pełnej thety przy $\alpha=3/2,r=100$ wystarczalność $m=120$ pozostaje ★. Nie rozszerzać pokrycia obliczeniowego. Przekazać kod do samodzielnego sprawdzenia i jawne braki. Osobno po T03 i T06 sprawdzić (38.9), a przy całkowitym $\alpha\ge2$ założenia (25.4). Rozdzielić wyniki dla wszystkich rzędów i od pewnego rzędu. [Kroki S03](audit/MAPA_DOWODOW.md#s03)

## 9. Odbiór publikacji

- [ ] **E01 · Zgodność redakcyjna.** W §10.1 planu w obu formatach odsyłacz do punktu 6.2 powinien prowadzić do §10.2. Sprawdzić też numerację wierszy twierdzenia 5, wykładniki, indeksy i podpisy wykresów. Powiązać nazwę G05-E1a z konstrukcją G05-E1 i wariantem E4. [Kroki E01](audit/MAPA_DOWODOW.md#e01)
- [ ] **E02 · Kod do samodzielnego sprawdzenia.** Dla każdej przesłanki obliczeniowej udostępnić kod źródłowy, dane lub generator, wersje zależności, jedną komendę budowania i uruchomienia przez czytelnika oraz opis kryteriów wyniku zgodnie z [instrukcją E02](audit/REPRODUCIBILITY.md). Przy istniejącym kompletnym pakiecie wystarczy odsyłacz i instrukcja. Oznaczyć ★, zapisać zależne wnioski, SHA, środowisko, oczekiwany rezultat i zakres istniejących logów. Każdy log przypisać tylko do wersji, w której powstał. Rozróżnić arytmetykę przedziałową i obliczenia poglądowe. Niczego nie kompilować ani nie wykonywać. Dla Lean obowiązuje D03. Porównać obie wersje planu po korektach. [Kroki E02](audit/MAPA_DOWODOW.md#e02)
- [ ] **E03 · Ostateczna decyzja.** Przy każdym twierdzeniu dołączyć identyfikatory przyjętych kontroli. Twierdzenia 1–4 wymagają odpowiednio F01 i H04, C01 dla obu twierdzeń o skokach i progach oraz C02 dla przedziału. Pełne twierdzenie 5 wymaga T01–T06. Dla mapy oddzielnie podać N05 i N06. Usunąć z abstraktu każdy bezwarunkowy wniosek oparty wyłącznie na otwartym zadaniu. [Kroki E03](audit/MAPA_DOWODOW.md#e03)

### Przypięte źródła do D01

Sprawdzono dostępność czterech plików wskazanych przez sześć linków do main w planie. Poniższe identyfikatory dotyczą treści plików na bazie PR #243. Weryfikacja ich twierdzeń należy do odpowiednich zadań powyżej.

| Plik | SHA obiektu Git |
|---|---|
| [papers/linear-bounds/PL/main.tex](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/linear-bounds/PL/main.tex) | c0415b6553e25a55049cbba1a1dfc08deca22a0b |
| [papers/limit-two/README.md](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/limit-two/README.md) | 4ecb8915f4317d99131fb2780893cad81fd87414 |
| [papers/deficit-asymptotics/Dowod_deficytu.tex](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/deficit-asymptotics/Dowod_deficytu.tex) | 0d481f13b4b1986a67c89aa8430321993928d4aa |
| [papers/deficit-asymptotics/Tempo.tex](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/cc90e11642c088c7df70389228095200184a0dc6/papers/deficit-asymptotics/Tempo.tex) | 752ffa34480be4ba03a9492e15384b012b9b1bff |

### Bieżący rejestr niezależnego audytu

[Stan 42 zadań](audit/STATUS.md) · [Mapa dowodów](audit/MAPA_DOWODOW.md) · [Rewizje i zależności](audit/DEPENDENCIES.md) · [Recenzje](audit/CROSS_REVIEW.md) · [Luki i uwagi](audit/GAPS.md) · [Kod i archiwum](audit/REPRODUCIBILITY.md)

Aktualizacja przebiegu 21 XII, 15:10 CET: 24/42 pakiety zweryfikowane, 76/163 kroków powiązano z materiałem (w tym 51 zweryfikowanych); 0/12 rozdziałów gotowych. D03/C02 rozpisano bez ponawiania dowodów. T01.03 w niezależnej recenzji; B01 i A01 nadal częściowo warunkowe, w T05 rozdzielono pełną theta i parę. Zob. [mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0d8904f1e96ba5f84055b100fcf2d406bb80c581/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md).

Aktualizacja 21 XII, 15:30 CET: 24/42 pakiety, 60/163 kroków zweryfikowanych, 84/163 z zapisem, 0/12 rozdziałów. Zmapowano H01, H02 i H05 ze ścisłymi ograniczeniami zakresu. Zob. [mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/4eb35b9297be831cfa1a18b9682ac0625a8f958c/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md).

Aktualizacja 21 XII, 15:50 CET: 24/42 pakiety; 64/163 kroków zweryfikowanych w zadeklarowanym zakresie, 87/163 z zapisem; 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/980ee15d0ed1de03398ee7421b9f594a3bcd7c1f/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) przypina cztery kroki C01, osobno warstwę analityczną i ★, oraz aktualizuje B01.04 i C03.04.

Aktualizacja 21 XII, 16:10 CET: 24/42 pakiety; 68/163 kroków zweryfikowanych w zadeklarowanym zakresie, 94/163 z zapisem; 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/27c2e993be82dd48ddb3f32d4e14ccedf6088360/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) rozdziela R01 na oba archiwalne świadectwa oraz transfer do minimum, przypina D01 i zakres B01.01. C03 nie uzyskało bezwarunkowego progu.

Aktualizacja 21 XII, 16:30 CET: 24/42 pakiety; 71/163 kroków zweryfikowanych w swoim zakresie i 102/163 z zapisem; 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a62e4971b8e7d036db51f4a58609c1e73598107d/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) rozróżnia bibliograficzne przypięcie G03 od matematycznej weryfikacji i dodaje odrębne werdykty dla C03.05 oraz D02.03.

Aktualizacja 21 XII, 16:50 CET: 24/42 pakiety; 74/163 kroków zweryfikowanych w swoim zakresie, 108/163 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/be56c09132b001354ccf6fe51a5ea1ef9af0ef5c/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) rozdziela model skalarny G04 od pełnego wyznacznika, H2/H3 od czterowęzłowego świadka oraz osobno górne braki ★ w S03.02.

Aktualizacja 21 XII, 17:10 CET: 24/42 pakiety; 79/165 kroków zweryfikowanych w swoim zakresie, 115/165 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8733a9764d50745ff3dd07342a3eeba70b0b9e9/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) zawiera dwa wyodrębnione, niezależne przypadki G03.01a–b; pierwotna teza z V>0 nadal warunkowa. H04 ma rozliczoną arytmetyczną implikację do istnienia, nie osłonę (34.2).

Aktualizacja 21 XII, 17:30 CET: 24/42 pakiety; 83/168 kroków zweryfikowanych w swoim zakresie, 120/168 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f1ba890a26e76efdd31e81b172888a47a8dcb87f/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f256be1644624188f9427a9c2c3702b42e83ae13/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L556-L562). Nowo zweryfikowano osłonę (31.2) na skończonej karcie H04.02a z geometrią XXI. Nie zalicza ona wysokich pionów ani znaku (34.2). Trzy wpisy N02 to przypisanie już zweryfikowanego archiwum. Brakujące tożsamości rozdziału 2 dodano jako F03.05–06. Dwa odcięcia G04.02 zachowują pełne momenty, ale ich odniesienia M° nie są automatycznie wspólne. Pięć zadań przekazano: A CXLI, B lewy początek i wysokie piony H04, C warunek wspólnego łącznika G04, D CXCVI, E zgodność rozdziałów 4–6. Bez uruchamiania certyfikacji.

Aktualizacja 21 XII, 17:50 CET: 24/42 pakiety; 86/169 kroków zweryfikowanych w swoim zakresie, 123/169 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/87f72b0680a140124069ca23b38ba3189ad9a97e/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/7ba53d3efda9c4cd47032510afaf2a8f5c26ffaa/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L564-L570). Sprawdzono oryginalne tożsamości (141.1), (196.1) także przy zerowych wyznacznikach, nie zaś bezwarunkowe dzielenie lub całkowanie ilorazów. G04.02a zamyka wspólny skończony zapas odcięć; nie obejmuje różnicy wysokości. H04.02a potwierdzona również przy ujemnym pomocniczym początku i dodatnim fizycznym argumencie. Bez nowych obliczeń ★. Pięć nowych zadań: A zakres (41.1), B normalizacja (34.4), C różnica wysokości G04, D przypisanie N03, E zgodność rozdziałów 7–9.

Aktualizacja 21 XII, 18:10 CET: 24/42 pakiety; 90/171 kroków zweryfikowanych w swoim zakresie, 127/171 z zapisem, 0/12 rozdziałów. [Mapa](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/87aab0b00805dce987a4a5af07c4ab52585e2edc/papers/alpha-publication-plan/audit/MAPA_DOWODOW.md) · [recenzje](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ceca8590c3796a9f635ceae21f94a5c469bcee88/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L572-L578). H04.02b: zweryfikowana normalizacja (34.4) przy geometrii XXI, ale nie pełna transformata. G04.02b: różnica wysokości ma małą normę względną przy (23.3) dla dokładnej macierzy. N03.01–03 przypisano z archiwum, nie liczono pakietu drugi raz. G03.04 pozostaje warunkowe. Pięć zadań: A faza dla G05, B wysoka droga od z_b, C przesłanki (23.3), D przypisanie N01, E rozdziały 10–12. Bez certyfikacji i kompilacji.
