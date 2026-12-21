# Mapa dowodów i kontroli

[Plan audytu](../Plan_audytu_Alfa.md) · [Stan zadań](STATUS.md) · [Źródła i zależności](DEPENDENCIES.md) · [Recenzje](CROSS_REVIEW.md) · [Kod do samodzielnego sprawdzenia](REPRODUCIBILITY.md)

**Jak korzystać z mapy.** Wybierz ID z planu. Przeczytaj pełną tezę, założenia i kryterium odbioru w odpowiednim punkcie planu oraz wskazany fragment publikacji. Odszukaj dowód w przypiętych źródłach. Idź jego śladem, odnotowując każde użycie wcześniejszego lematu. Przy nowej implikacji dodaj podpunkt, np. `H04.02a`, bez zmiany numerów pozostałych kroków. Dla kilku tez w jednym pakiecie zachowaj osobne werdykty.

**Jak czytać zapisy.** Odsyłacze do planu publikacji i dzienników pokazują stan z rewizji `dc68d67` PR #243 oraz oznaczone uzupełnienia. A–E oznaczają tory. Numery w linkach wskazują wiersze dokumentu. Dziennik może zawierać próbę, błąd lub starszy wynik. Znak „—” oznacza brak osobnego przypisania na poziomie kroku. Dotychczasowe decyzje pakietów pozostają w rejestrze. W pierwszej kolejności przypisz istniejące wyprowadzenia i recenzje, sprawdzając zgodność ich zakresu z tym krokiem.

**Po kontroli** dopisz w ostatniej kolumnie werdykt i link do dokładnego wyprowadzenia w dzienniku. Tam zapisz źródło z SHA, przesłanki, otrzymany wynik, porównanie z oryginałem i niezależną recenzję. Gdy wniosek jest warunkowy, wskaż konkretną zależność. Przy poprawce zachowaj także miejsce pierwotnej luki. Gdy udaje się tylko inna droga, oceń ją osobno.

**★ Obliczenia zostawiamy czytelnikowi.** Przy każdym takim kroku oceń logiczną redukcję do skończonego testu, dołącz kod i jedną komendę zgodnie z E02. Bez kompilacji, uruchamiania, szukania lepszych parametrów ani oczekiwania na wynik. Zachowaj dokładny zakres wcześniejszych wyników. Wiersze opisują cele kontroli. Sam wpis w mapie nie potwierdza tezy.

W T01–T06 przyjmujemy $L=\log r$, $W=\log\log r$ i deficyt $2r-m_\alpha(r)$. W N03 i N04 symbol $L_r$ ma odrębną definicję z planu. W S03 para liczb oznacza kolejno minimum dla dwóch składników i minimum pełnej thety.

## Źródła i podstawy

### D01

**Wersje odniesienia** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L1-L34) · [A 69–72](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L69-L72) · [Recenzja 54](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L54)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| D01.01 | Dla sześciu odesłań ustalić dokument, wersję i obiekt Git. | VERIFIED · odtworzony [wykaz wersji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/c610edc841f99e360ab09821ffb99985ef63e664/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L69-L72); [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ef5d440c644d815e6f3fa34c3a417b47452a87a7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L484-L486) |
| D01.02 | Zestawić brzmienie tezy z przypiętą wersją, odnotować różnice. | VERIFIED · odtworzone [porównanie brzmienia i numerów](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/c610edc841f99e360ab09821ffb99985ef63e664/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L69-L72); [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ef5d440c644d815e6f3fa34c3a417b47452a87a7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L484-L486) |

### D02

**Dostępność źródeł** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L699-L722) · [A 121–124](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L121-L124) · [Archiwum 75–80](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/REPRODUCIBILITY.md#L75-L80)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| D02.01 | Zlokalizować G00–G08, Alfa III, IV, VI–X i notę o przekątnej. | [Źródła i braki](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L408-L410); publiczne przypięcie nadal otwarte; PARTIAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L512-L514); także Alfa V w S01, brak publicznych oryginałów |
| D02.02 | Przypisać stronę i wersję do każdej tezy G, S i N zależnej od materiału. | [Źródła i braki](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L408-L410); publiczne przypięcie nadal otwarte; PARTIAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L512-L514); odsyłacze G03 i zakres przypięcia pozostałych |
| D02.03 | Wskazać brak źródła albo osobno oznaczony dowód zastępczy. Zachować brak w ocenie oryginału. | [Źródła i braki](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L408-L410); publiczne przypięcie nadal otwarte; **VERIFIED jako klasyfikacja dokumentacyjna** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L512-L514); nie oznacza dostępności oryginałów |

### D03

**Porównanie deklaracji** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L626-L631) · [A 125–136](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L125-L136) · [Recenzja 98](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L98)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| D03.01 | Porównać W5 i ograniczenie liniowe z R01 i N01. | **VERIFIED, porównanie zakresów** · [zapis](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L125-L130), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L98); W5: górna strona, a ograniczenie Lean 2r dla dużych rzędów. |
| D03.02 | Porównać LimitTwo oraz obie części deficytu z N02–N04. | **VERIFIED, porównanie zakresów** · [zapis](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L131-L135), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L98); Deficyt II w odczytanej rewizji Lean zawiera hWitness. |
| D03.03 | Wypisać różnice kwantyfikatorów, zakresu i siły znaku, wyłącznie z lektury. | **VERIFIED, porównanie zakresów** · [kwantyfikatory i znak](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L129-L135), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L98); bez uruchamiania Lean. |

### F01

**Kryterium minimum** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L101-L145) · [A 46–56](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L46-L56) · [Recenzja 29](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L29)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| F01.01 | Z definicji przejść od węzłów do pochodnych przez zlewanie węzłów. | **VERIFIED** · [dziennik](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L43-L48) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L19-L29) |
| F01.02 | Sprawdzić warunki powrotu do węzłów, szczególnie zera niższych wrońskianów. | **VERIFIED**; z analitycznością i niedegeneracją · [dziennik](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L48-L52) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L19-L29) |
| F01.03 | Uzasadnić przejście do brzegu i zachowanie znaków po całkowaniu. | **VERIFIED**; słabe SR; skończone całki · [dziennik](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L50-L52) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L19-L29) |
| F01.04 | Oddzielić dowód wystarczalności poziomu od świadka wykluczającego poziom niższy. | **VERIFIED**; górna osłona i osobny dolny świadek · [dziennik](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L48-L52) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L29-L79) · [zastosowanie](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L101-L105) |

### F02

**Kongruencja i znak w ogonie** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L46-L99) · [A 57–62](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L57-L62) · [Recenzja 45](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L45)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| F02.01 | Odtworzyć zmianę zmiennej i dodatnie czynniki w kongruencji. | **VERIFIED** · [dziennik](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L59-L60) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L45) |
| F02.02 | Rozwinąć jety do stopnia $2r-2$ i granicę $e^{-uv}$. | **VERIFIED**; ustalony r · [dziennik](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L57-L60) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L37-L45) |
| F02.03 | Sprawdzić przekątną $h^i/i!$, normę błędu i znak przy ustalonym $r$. | **VERIFIED**; ustalony r · [dziennik](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L57-L60) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L45) |

### F03

**Momenty, wariancja i Toda** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L101-L133) · [A 63–68](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L63-L68) · [Recenzja 53](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L53)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| F03.01 | Wyprowadzić reprezentację momentową i czynniki silniowe. | **VERIFIED** · [dziennik](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L65) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L53) |
| F03.02 | Dla $m\ge3$ odzyskać oba warianty testu wariancji rzędu 2. | **VERIFIED** · [dziennik](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L65) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L53) |
| F03.03 | Sprawdzić ostatni moment przy $m=2r-1$ i pierwszy brak przy $2r-2$. | **VERIFIED**; dywergencja przy f(t)>0 · [dziennik](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L65) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L48-L53) |
| F03.04 | Wyprowadzić tożsamość Tody bez dzielenia przez możliwe zero i porównać rzędy 1–3. | **VERIFIED**; również przy zerach · [dziennik](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L67) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/242e95864750a20501a53fb382e2e41329141feb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L48-L53) |
| F03.05 | Odtworzyć oryginalną tożsamość CXLI (141.1) w rozdziale 2, znaki i zakres przy zerach. | **VERIFIED, oryginał** · [kontrola 17:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/7ba53d3efda9c4cd47032510afaf2a8f5c26ffaa/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L564-L570); bez dzielenia, także przy zerach. |
| F03.06 | Odtworzyć oryginalną tożsamość CXCVI (196.1) w rozdziale 2 i oddzielić od całkowania ilorazu. | **VERIFIED, oryginał** · [kontrola 17:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/7ba53d3efda9c4cd47032510afaf2a8f5c26ffaa/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L564-L570); wyłącznie (196.1), (196.2) dodatkowo wymaga zaniku ilorazu. |

### R01

**Dokładnie $m_\Phi(5)=1$** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L34-L67) · [A 81–84](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L81-L84) · [Recenzja 78](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L78)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| R01.01 | Znak $W_5(\Phi;0)<0$, kontrola ogona i przejście do wnętrza dają dolne ograniczenie. | **VERIFIED w warstwie analitycznej; ★ archiwalny znak** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ef5d440c644d815e6f3fa34c3a417b47452a87a7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L488-L490); niepełny samodzielny publiczny pakiet dolnego rachunku. |
| R01.02 | Podstawienie $x$, kongruencja i zakres 51 przedziałów wraz ze stykami dają przesłankę górną. | **VERIFIED w warstwie analitycznej; ★ archiwalne znaki** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ef5d440c644d815e6f3fa34c3a417b47452a87a7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L488-L490); podstawienie i kongruencja, 51 domkniętych przedziałów ze stykami. |
| R01.03 | F01 i zgodność definicji po obu stronach dają dokładne minimum. | **VERIFIED, wniosek z obu świadków** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ef5d440c644d815e6f3fa34c3a417b47452a87a7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L488-L490); odrębna zależność od obu archiwalnych świadectw. |

## Nuttall i mapa

### N01

**Poziom $2r$** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L561-L594) · [E 55–62](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/E_NUTTALL.md#L55-L62) · [Recenzja 55](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L55)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| N01.01 | Sprawdzić klasę wag, wzrost i całkowalność dla pełnej thety. | **VERIFIED, archiwum analityczne**; dane i całkowalność pełnej thety. [kontrola 18:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/13dcd9ad1fd3c829d00323c398e67c39ac683da4/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L580-L586) |
| N01.02 | Odtworzyć przesunięcia, wzór Andréiefa i przypadek Schura dla $p=r$. | **VERIFIED, archiwum**; redukcja analityczna, skończone wejścia Schura ★. [kontrola 18:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/13dcd9ad1fd3c829d00323c398e67c39ac683da4/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L580-L586) |
| N01.03 | Porównać zakres małych rzędów z początkiem argumentu analitycznego dla dużych rzędów. | **VERIFIED, archiwum ★** dla dawniej odtworzonych zakresów; zszycie z częścią analityczną. Bez ponownego uruchamiania. [kontrola 18:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/13dcd9ad1fd3c829d00323c398e67c39ac683da4/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L580-L586) |
| N01.04 | Zachować $T_{p,2r}(t)>0$ dla $p\le r$, $t\ge0$, następnie użyć F01. | **VERIFIED, archiwum**; ścisły znak z N01.01–03 i transfer przez F01. Dziedziczy skończone wejścia ★. [kontrola 18:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/13dcd9ad1fd3c829d00323c398e67c39ac683da4/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L580-L586) |

### N02

**Granica ilorazu równa 2** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L600-L609) · [E 71–74](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/E_NUTTALL.md#L71-L74) · [Recenzja 69](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L69)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| N02.01 | Z LimitTwo odzyskać dolną osłonę $2-3/\sqrt{\log\log r}$ dla ilorazu. | **VERIFIED, archiwum** · [kontrola 17:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f256be1644624188f9427a9c2c3702b42e83ae13/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L556-L562); ścisła osłona od pewnego rzędu, bez jawnego progu. |
| N02.02 | Sprawdzić zgodność minimum i dołączyć górną osłonę z N01. | **VERIFIED, archiwum** · [kontrola 17:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f256be1644624188f9427a9c2c3702b42e83ae13/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L556-L562); to samo słabe minimum, górna osłona z N01. |
| N02.03 | Przejść do granicy bez użycia N04. | **VERIFIED, archiwum** · [kontrola 17:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f256be1644624188f9427a9c2c3702b42e83ae13/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L556-L562); twierdzenie o trzech ciągach, niezależnie od N03/N04. |

### N03

**Dolne ograniczenie deficytu** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L610-L631) · [E 83–88](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/E_NUTTALL.md#L83-L88) · [Recenzja 73](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L73)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| N03.01 | Z części I §10 wypisać próg ścisłych znaków, łącznie z $t=0$. | **VERIFIED, wcześniejszy dowód po poprawce §7**; ścisły znak także w t=0. [kontrola 18:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ceca8590c3796a9f635ceae21f94a5c469bcee88/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L572-L578) |
| N03.02 | Sprawdzić zaokrąglenie i otrzymać $\Delta_r\ge 2r/(L_r+1+\eta)$. | **VERIFIED, archiwum**; zaokrąglenie w §10, jawne η i osobny wniosek dla c=2. [kontrola 18:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ceca8590c3796a9f635ceae21f94a5c469bcee88/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L572-L578) |
| N03.03 | Do N06 przekazać osobno pełne twierdzenie o znakach i jego zakres. | **VERIFIED, archiwum**; przekazano N06 pełną tezę znakową, nie tylko osłonę minimum. [kontrola 18:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ceca8590c3796a9f635ceae21f94a5c469bcee88/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L572-L578) |

### N04

**Górne ograniczenie deficytu** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L610-L631) · [E 105–116](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/E_NUTTALL.md#L105-L116) · [Recenzja 87](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L87)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| N04.01 | Ustalić rzeczywisty kontur i niezerowość mianownika w Tempo.tex. | — |
| N04.02 | Rozliczyć pełną resztę wyznacznika i uzyskać oba znaki dla tego samego rzędu w (22). | — |
| N04.03 | Odtworzyć przejście do $\Delta_r\le 2r/(L_r+1-\eta)$ przy dodatnim mianowniku. | — |

### N05

**Ścisłość $D(n,r)>0$ przy $n\ge r$** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L724-L753) · [E 75–78](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/E_NUTTALL.md#L75-L78) · [Recenzja 70](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L70)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| N05.01 | Przypisać notę z D02 i odtworzyć blok po odwróceniu kolumn wraz z parzystością. | — |
| N05.02 | Ustalić oba końce zakresu $m$ i potrzebne ścisłe znaki z N01, także w zerze. | — |
| N05.03 | Prześledzić oba zastosowania lematu o minorach. | — |
| N05.04 | Sprawdzić przekątną, $r=1$, $n=r=5$ i brakujący znak przy $n=r-1$. | — |

### N06

**Dodatkowy pas nad przekątną** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L754-L768) · [E 89–92](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/E_NUTTALL.md#L89-L92) · [Recenzja 74](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L74)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| N06.01 | Wziąć ścisłą wersję N03 i mechanizm N05. | — |
| N06.02 | Dla $q=n-\lfloor(r-p)/2\rfloor$ rozliczyć obie parzystości oraz $2q\le 2n+1-r+p$. | — |
| N06.03 | Uzasadnić próg wspólny dla $p\le r$ przy ustalonym $\delta>0$ i odtworzyć granicę pasa z §12.2. | — |

## Wspólne lematy i istnienie

### H01

**Transformata i deformacja** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L160-L166) · [B 40–45](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L40-L45) · [Recenzja 31–47](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L31-L47)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| H01.01 | W XVIII–XIX odtworzyć obie orientacje i sprawdzić definicję prefaktora wewnątrz i na zewnątrz konturu. | [Luka 15–27](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/GAPS.md#L15-L27); **VERIFIED po poprawce H01-a**: Cauchy po właściwej stronie drogi, przy ustalonym θc<1. [zapis](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L40-L44), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L22-L31) |
| H01.02 | Prześledzić pion w zerze, przesunięcie $\varepsilon^5$, łączniki i końce obcięcia. | **VERIFIED** tylko na źródłowej karcie z θ≤θc<1. [zapis](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L33-L44), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L47) |
| H01.03 | Uzasadnić zamiany sum i całek oraz spadek fazy w (19.3)–(19.7). Wskazać ograniczenie $\theta_c<1$. | **VERIFIED** w zakresie XIX.1, przy θc<1; bez przejścia θ→1. [zapis](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L40-L44), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L47) |

### H02

**Problem macierzowy** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L160-L166) · [B 50–55](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L50-L55) · [Recenzja 68](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L68)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| H02.01 | Z danych H01 odtworzyć skoki XX w obu kartach i granice w węzłach. | **VERIFIED** przy danych skalarnych i geometrycznych XX–XXIII. [zapis](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L46-L52), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L57-L68) |
| H02.02 | Zbadać normę operatora Cauchy’ego dla $\chi\asymp a\to0$ i przesłanki XXIII. | **VERIFIED** w potrzebnej normie O(ρ⁻²), nie przy mocniejszej nieudokumentowanej osłonie. [zapis](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L50-L54), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L68) |
| H02.03 | Odzyskać pierwszą kolumnę, uzasadnić odwracalność bez błędnego koła i zapisać zakres XXIV. | **VERIFIED** w zakresie kart XX–XXIV; nie transportuje automatycznie fizycznego znaku. [zapis](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L48-L54), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L68) |

### H03

**Znak i progi** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L322-L350) · [B 56–63](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L56-L63) · [Recenzja 81](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L81)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| H03.01 | Po H02 rozdzielić zakresy XXI §§2–4 i XXIV §5, w tym małe rozmiary oraz $\theta\to1$. | [B 56–63](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L56-L63); CONDITIONAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L504-L506); rozdzielono zakresy i skalę θ→1 |
| H03.02 | H1. Odtworzyć pochodne progu i kolejność doboru stałych w XXI §6. | CONDITIONAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L504-L506); pochodne i kolejność stałych przy jawnych wejściach modelowych. |
| H03.03 | H2. Przenieść znak odniesienia, zachowując właściwe parametry testu. | CONDITIONAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L504-L506); osobno niezerowość i ciągły transport od kotwicy przy zgodnych parametrach. |
| H03.04 | H3. W XXII (22.5)–(22.7) sprawdzić cztery węzły dla wspólnego czasu. Odnotować osobno każde użycie H3. | CONDITIONAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca31d4fbddc9a7f8628bb4280986edc288b88cd5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L520-L522); (22.3) nie wymaga H3, lecz wykluczenie niższych poziomów przed (22.7) wymaga; niezależna recenzja w toku.; [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L548-L550): niezależnie rozliczono zakres H3, nie same osłony H2/H3 |

### H04

**Twierdzenie 1 w całej podanej klasie** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L146-L176) · [B 64–69](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L64-L69) · [B 82–85](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L82-L85) · [Recenzja 90](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L90)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| H04.01 | Ustalić $F>0$, $\alpha>0$, klasę wag i potrzebne części H01–H03. | **VERIFIED, ustalenie zakresu** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L540-L542); nie stanowi dowodu (34.2). |
| H04.02 | Dla sum skończonych odtworzyć XXXIV.2 wraz z całym zakresem (34.2). | PARTIAL · [kontrola 17:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f256be1644624188f9427a9c2c3702b42e83ae13/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L556-L562); skończona osłona (31.2) wyodrębniona w H04.02a. Pozostają wysokie piony i pełny transfer znaku (34.2). |
| H04.02a | Zweryfikować (31.2) na skończonym łuku z wyjściami, w rurze c_V a przy aL→∞. | **VERIFIED na tej karcie przy geometrii XXI** · [kontrola 17:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f256be1644624188f9427a9c2c3702b42e83ae13/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L556-L562); błąd O(q^(−1/5)L^(1/2))=o(a).; [kontrola 17:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/7ba53d3efda9c4cd47032510afaf2a8f5c26ffaa/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L564-L570): niezależnie rozróżniono ujemne x₀ od fizycznego zera. |
| H04.02b | Sprawdzić (34.4) wraz z normalizacją ℓ, przy stałej wybranej przed V i M₀. | **VERIFIED przy geometrii XXI** · [kontrola 18:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ceca8590c3796a9f635ceae21f94a5c469bcee88/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L572-L578); pełna transformata na wysokich pionach nadal otwarta. |
| H04.02c | Sprawdzić wysoką drogę od z_b w gałęzi x₀=−M₀, z całkowalną majorantą. | **VERIFIED w tej gałęzi** · [kontrola 18:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/13dcd9ad1fd3c829d00323c398e67c39ac683da4/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L580-L586); druga gałąź i transfer macierzowy otwarte. |
| H04.03 | W XXXV §1 przenieść (34.2) na szeregi z kontrolą liczności, stopni, współczynników i ogona. | CONDITIONAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L540-L542); osłona sumacyjna nie daje pełnej deformacji. |
| H04.04 | Dla $q\ge\max(q_0,2r,e^{2C_f},2)$ wykazać $q-C_f q/\log q\ge q/2\ge r$. | **VERIFIED, implikacja arytmetyczna** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L540-L542); q−C_f q/log q≥q/2≥r w zadanym zakresie. |
| H04.05 | Z F01 uzyskać $m_{f_\alpha}(r)\le2q$ na podstawie znaków na całej półosi. Wykazać niezależność od (35.2). | **VERIFIED, implikacja z (34.2) i F01** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L540-L542); niezależna od (35.2), nie zwalnia z rozliczenia (34.2). |

### H05

**Druga droga zapisana dla sum skończonych** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L170-L176) · [B 72–77](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L72-L77) · [Recenzja 95](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L95)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| H05.01 | Sprawdzić hipotezy CLXXX, CC i CCI dla $0<\alpha\le1$ i ustalonego $r$. | **VERIFIED** dla skończonej dodatniej klasy, 0<α≤1. [zapis](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L72-L76), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L95) |
| H05.02 | Połączyć ogon z koncentracją na odcinku zwartym i kontrolą wszystkich $p\le r$. | **VERIFIED** dla ustalonego r, ze wspólnym ogonem i zwartą półosią do jego progu. [zapis](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L74-L76), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L95) |
| H05.03 | Wprowadzić wynik do C02. Nie przenosić werdyktu na H04. | **VERIFIED**; C02 korzysta z H05 niezależnie od otwartego H04. [zapis](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L72-L76), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/89384160e92ade138488f50ea9908370b98aa378/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L95-L96) |

## Sześć zakresów twierdzenia 5

### T01

**Wiersz 1, $0<\alpha<1/2$** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L284-L350) · [C 37–44](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/C_ALPHA.md#L37-L44)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| T01.01 | W XLIV i LII–LIV sprawdzić istnienie dodatniego skończonego maksimum $\mathcal C(\alpha)$. | **VERIFIED, oryginał XLI §6** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/e486e835d8c907bcc8a1524aad1db862f8206786/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L412-L414); tylko istnienie |
| T01.01a | Z LII.1 wykazać istnienie dowolnie małego ustalonego dodatniego czasu z jedynym, niedegenerowanym maksimum. | **VERIFIED, oryginał** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a6070557f63ae3d2bc035459fea7a30d76056222/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L420-L422) |
| T01.02 | Dla górnej osłony nadwyżki skontrolować wszystkie wagi i resztę pełnego wyznacznika. | **VERIFIED, oryginał** · [górna strona (44.1)](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/432867a223843531e34eb303fa86c3225baf83a2/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L428-L430), bez certyfikatu XLIV §6. |
| T01.03 | Dla dolnej osłony wyprowadzić rosnący indeks, zaokrąglenie i znaki przy zgodnych parametrach. | REVIEW · [kontrola 15:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f632c23321beef84967a5b16b1c7dd87673ae17c/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L444-L446), oba zaokrąglenia i zgodne testy odtworzone; audyt zależności (53.1) oraz niezależna recenzja w toku. [kontrola 15:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/bc82f2c4d1addabb7b2dbab52f5b68ead5819a91/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L468-L470): niezależnie rozliczono LIV warunkowo względem (53.1); globalna deformacja LIII §3 pozostaje do zatwierdzenia. |
| T01.04 | Z obu osłon odzyskać współczynnik $-2\mathcal C(\alpha)/\alpha$ w skali $r/L$. | — |

### T02

**Wiersz 2, $\alpha=1/2$** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L284-L350) · [C 46–71](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/C_ALPHA.md#L46-L71) · [C 96–100](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/C_ALPHA.md#L96-L100) · [Recenzja 104](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L104)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| T02.01 | Rozpisać zależności etapu 72 od etapów 66–76 oraz wcześniejszych osłon i wykluczyć koło. | — |
| T02.02 | Odtworzyć konieczność ze świadka w zerze. | — |
| T02.03 | Odtworzyć wystarczalność z osłon 65 I–II, sprawdzić osobno globalny kontur i etap (U). | — |
| T02.04 | W przejściu do rzędu rozliczyć $n=r-1$, czynniki 2 i 4 oraz zaokrąglenie. | — |
| T02.05 | Uzyskać współczynnik $\sqrt2\,\pi-4$ w skali $r/(LW)$. | — |

### T03

**Wiersz 3, $1/2<\alpha<1$** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L284-L350) · [Recenzja 330–372](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L330-L372)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| T03.01 | Zweryfikować (35.2) z indeksem 2 i niezerowość pierwszego skoku. | **VERIFIED, oryginał** · [niezależna kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L388-L402) · [Recenzja 338–342](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L338-L342) · [Recenzja 364](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L364) |
| T03.02 | Odtworzyć (34.2) dla tej klasy, kontrolując zmianę krzywizny i małe rozmiary. | **VERIFIED, oryginał** · [niezależna kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L388-L402) · [Recenzja 338–350](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L338-L350) |
| T03.03 | Sprawdzić oba zakresy $\theta$ oraz (36.7)–(36.9) z pełną transformatą. | **VERIFIED, oryginał** · [niezależna kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L388-L402) · [Recenzja 344–362](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L344-L362) |
| T03.04 | Wyprowadzić dokładne (37.1) po deformacji XXXVII. | **VERIFIED, oryginał** · [niezależna kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L388-L402) · [Recenzja 338–342](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L338-L342) · [Recenzja 364](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L364) |
| T03.05 | Porównać amplitudy, rozliczyć resztę wszystkich rzędów i oba znaki w (38.6). | **VERIFIED, oryginał** · [niezależna kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L388-L402) · [Recenzja 366–370](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L366-L370) |
| T03.06 | Wyprowadzić oddzielnie świadka poniżej progu i znak dla wszystkich $p\le r$ powyżej progu. | **VERIFIED, oryginał** · [niezależna kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L388-L402) · [Recenzja 372](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L372) |
| T03.07 | Sprawdzić zaokrąglenie, odwrócić znak (38.1) i odzyskać $-2/\alpha$ w skali $r/(LW)$. | **VERIFIED, oryginał** · [niezależna kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L388-L402) · [Recenzja 372](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L372) |

### T04

**Wiersz 4, $\alpha=1$** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L596-L631) · [C 104–109](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/C_ALPHA.md#L104-L109)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| T04.01 | Uzgodnić jądro, minimum i indeksy w N03 i N04. | — |
| T04.02 | Złożyć obie nierówności przy tym samym $r$ i dodatnich mianownikach. | — |
| T04.03 | Otrzymać $\Delta_r\sim 2r/L$. Sama N02 daje słabszy wynik. | — |

### T05

**Wiersz 5, $\alpha>1$, $2\alpha$ całkowite** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L284-L350) · [C 110–113](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/C_ALPHA.md#L110-L113) · [C 118–123](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/C_ALPHA.md#L118-L123)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| T05.01 | Sprawdzić analityczność pełnej thety w zerze i dodatniość współczynników wiodących. | [Uzupełnienie z 21 XII](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/c18200eb0e5ea8ce192c1e69d04d6b44ecf724a8/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L374-L380) |
| T05.02 | Zweryfikować odstępy wag w XXV oraz potrzebne części H03 w XXI. | IN PROGRESS · [odstęp wag i tożsamość momentów](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/c610edc841f99e360ab09821ffb99985ef63e664/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L382-L386); pełna osłona (19.1) i H03 otwarte; [niezależna kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L404-L406); [osłona skalarna skończonej rury](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/432867a223843531e34eb303fa86c3225baf83a2/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L432-L434); [kontrola 15:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f632c23321beef84967a5b16b1c7dd87673ae17c/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L448-L450): wysokie piony i łączniki na odpowiednich kartach pełnej theta; nie rozstrzyga całego H03 |
| T05.03 | Rozliczyć $\alpha=3/2$ i $\alpha=2$, rozdzielając pełną thetę i parę. | REVIEW · [rozdzielono przypadki 3/2 i 2](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/c610edc841f99e360ab09821ffb99985ef63e664/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L374-L380); obie ścieżki znaku pozostają otwarte; [niezależna kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L404-L406); [osłona skalarna skończonej rury](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/432867a223843531e34eb303fa86c3225baf83a2/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L432-L434); [kontrola 15:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f632c23321beef84967a5b16b1c7dd87673ae17c/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L448-L450): rozszerzenie na parę przy 3/2 nie ma wymaganego analitycznego początku; k=2 należy rozpatrywać osobno |
| T05.04 | Odtworzyć oba ograniczenia progu i współczynnik $(2+\pi(\alpha-1))/\alpha$ w skali $r/L$. | CONDITIONAL · [obie strony testu H2](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/0080571f813c4a554003e5388bfc67ecd71bff1b/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L404-L406), otwarte wejścia XX.2; [kontrola 15:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f632c23321beef84967a5b16b1c7dd87673ae17c/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L448-L450): rozliczone budżety części konturów nie zamykają obu stron progu |

### T06

**Wiersz 6, ustalone $\alpha>1$, $2\alpha$ niecałkowite** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L284-L350) · [Recenzja 284–328](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L284-L328)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| T06.01 | Zweryfikować hipotezy XXXIV dla pełnej thety, w tym ogon i małe rozmiary. | VERIFIED · [Recenzja 292–298](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L292-L298) |
| T06.02 | Odtworzyć (34.2), wykazać pokrycie przy przejściu do (36.1). | VERIFIED · [Recenzja 300–318](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L300-L318) |
| T06.03 | Sprawdzić (35.2) z indeksem 2, potęgę $2\alpha$ i niezerowy czynnik skoku. | VERIFIED · [Recenzja 198–208](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L198-L208) · [Recenzja 318](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L318) |
| T06.04 | Prześledzić pełną deformację XXXVI i przypadek $\theta\to1$. | VERIFIED · [Recenzja 236–242](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L236-L242) · [Recenzja 316–324](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L316-L324) |
| T06.05 | Sprawdzić (36.7)–(36.9) oraz hipotezy XX i XXIII dla tych samych parametrów. | VERIFIED · [Recenzja 228–234](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L228-L234) · [Recenzja 244–248](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L244-L248) · [Recenzja 316](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L316) |
| T06.06 | Odtworzyć dokładne momenty (37.1) po deformacji XXXVII. | VERIFIED · [Recenzja 210–226](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L210-L226) · [Recenzja 324](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L324) |
| T06.07 | Wyznaczyć znak skoku i właściwą parzystość dla danego $\alpha$. | VERIFIED · [Recenzja 250–258](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L250-L258) · [Recenzja 318–320](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L318-L320) |
| T06.08 | Odtworzyć (38.3), porównać amplitudy oraz skontrolować ogony. | VERIFIED · [Recenzja 260–266](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L260-L266) · [Recenzja 318](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L318) |
| T06.09 | Uzasadnić resztę pełnego wyznacznika w (38.6). | VERIFIED · [Recenzja 260–266](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L260-L266) · [Recenzja 318](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L318) |
| T06.10 | Wyprowadzić obie nierówności (38.7) i przenieść znak bez zmiany $p,m$. | VERIFIED · [Recenzja 268–282](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L268-L282) · [Recenzja 324–326](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L324-L326) |
| T06.11 | Sprawdzić zaokrąglenie, skrajny rząd i pokrycie wszystkich $p\le r$. | VERIFIED · [Recenzja 326](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L326) |
| T06.12 | Z (38.1) wyprowadzić $-2/\alpha$ w skali $r/(LW)$ i $-8/5$ dla $5/4$. Stałe mogą zależeć od $\alpha$. | VERIFIED · [Recenzja 274–282](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L274-L282) · [Recenzja 326–328](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L326-L328) |

## Wzrost, poprawki i statystyki

### G01

**G05-E1 i E4** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L228-L282) · [A 85–106](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L85-L106) · [Recenzja 79](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L79)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| G01.01 | Ustalić źródło z D02 lub wskazać osobny dowód. Wyprowadzić zbieżność i rozwinięcie wyznacznika. | **VERIFIED** · odtworzenie publiczne · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L85-L99) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L79); werdykt oryginalnego PDF niezależny |
| G01.02 | Przy $m=M_r$ porównać składnik główny z resztą dla wszystkich wymaganych rzędów. | **VERIFIED** · odtworzenie publiczne · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L99-L105) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L79); werdykt oryginalnego PDF niezależny |
| G01.03 | Przy skoku wykazać zły znak na poziomie $M_r-1$. Uwzględnić zera i odcinki stałości. | **VERIFIED** · odtworzenie publiczne · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L101-L105) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L79); werdykt oryginalnego PDF niezależny |
| G01.04 | W E4 sprawdzić skrajne ilorazy i wynik $m_f(r)=2r-2$. | **VERIFIED** · odtworzenie publiczne · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L89-L105) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L79); werdykt oryginalnego PDF niezależny |

### G02

**G05-E2** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L228-L282) · [A 107–120](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L107-L120) · [Recenzja 84](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L84)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| G02.01 | Dla jednego ciągu $A_n$ odtworzyć konstrukcję §§4.4–4.5 i zbieżność na zwartych zbiorach zespolonych. | **VERIFIED** · odtworzenie publiczne · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L109-L113) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L84); werdykt oryginalnego PDF niezależny |
| G02.02 | Wykazać dodatniość, zachowanie ogona i oba kierunki dla $2n$ oraz $2n+1$. | **VERIFIED** · odtworzenie publiczne · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L111-L117) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L84); werdykt oryginalnego PDF niezależny |
| G02.03 | Z $m_f(r)=A_{\lfloor r/2\rfloor}$ wyprowadzić przykłady wzrostu oraz dwa podciągi bez wspólnej granicy. | **VERIFIED** · bezpośrednie podstawienia do E2 · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L109-L111) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L84); werdykt oryginalnego PDF niezależny |

### G03

**Granice dla jednej wagi i sum** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L352-L416) · [C 114–117](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/C_ALPHA.md#L114-L117) · [A 137–140](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/A_FOUNDATIONS.md#L137-L140)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| G03.01 | Z CCIV uzyskać dokładne zero przy $\alpha=1$. W XLIX rozdzielić $V=0$ i $V>0$, w tym granicę $1/2$. | REVIEW · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L500-L502); zwarty zakres, bez przenoszenia na granice oraz bez zatwierdzenia obu tez w tym wierszu.; [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L536-L538): część V>0 nadal warunkowa (globalny mały pas) |
| G03.01a | CCIV: ustalić bezwarunkowo dokładne minimum dla pojedynczego exp(−a exp t) przy α=1. | **VERIFIED, oryginał** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L536-L538); minimum 0 dla każdego r. |
| G03.01b | XLIX: rozliczyć dokładnie V=0, rozdzielając liczbę nieusuniętych kopii h=0 i h>0. | **VERIFIED, oryginał** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L536-L538); 0 dla wszystkich r lub h dla dostatecznie dużych r. |
| G03.02 | Z XXVI–XXXII i LXIII–LXVI odzyskać obie strony granicy 1 dla jednej wagi w podanej klasie. | CONDITIONAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L500-L502); lokalna deformacja na zwartej karcie, otwarta globalna osłona przy granicach i zgodność macierzowa.; [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca31d4fbddc9a7f8628bb4280986edc288b88cd5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L516-L518): ścisły zwarty szew λ→1 rozliczony dla jednej wagi i całkowitego k; pozostają amplituda i macierz |
| G03.03 | Sprawdzić XXV dla wielu wag oraz porównanie przy stałej dodatniej drugiej wadze. | CONDITIONAL · [kontrola 17:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f256be1644624188f9427a9c2c3702b42e83ae13/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L556-L562); oryginalna klasa, skalarna osłona sumy i próg rozliczone; (21.3), (21.5) i podpisane odniesienie nadal założeniami transferu. |
| G03.04 | Dla potęgi niecałkowitej odtworzyć XXXIV i oba zakresy (41.1), łącznie z równością na progu. | CONDITIONAL; obie skale i ograniczenia metod odcięcia przypisane, nadal potrzeba pełnej deformacji i transferu do rzeczywistego minimum. [kontrola 18:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ceca8590c3796a9f635ceae21f94a5c469bcee88/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L572-L578) |
| G03.05 | Wykazać zły znak rzędu 2 po każdym całkowaniu sumy dwóch zwykłych funkcji wykładniczych. | **VERIFIED, oryginał** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L500-L502); kontrprzykład dla zwykłej sumy e⁻ᵗ+e⁻²ᵗ na każdym poziomie m. |

### G04

**Zmienne $\alpha$ blisko $1-2/\pi$** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L448-L470) · [B 78–81](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L78-L81) · [D 80–83](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/D_MINIMA.md#L80-L83) · [Recenzja 93](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L93)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| G04.01 | Odtworzyć definicje $X_b,X_J$ i wspólny zakres dla ustalonej sumy. | **VERIFIED, model skalarny** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca31d4fbddc9a7f8628bb4280986edc288b88cd5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L524-L526); odrębne definicje i ich wspólna dziedzina dla ustalonej sumy. |
| G04.02 | W XLVII uzasadnić oba ograniczenia $m=\max(X_b,X_J)+O_F(1)$, także przy remisie. | [B 78–81](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L78-L81) · [D 88–93](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/D_MINIMA.md#L88-L93); [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca31d4fbddc9a7f8628bb4280986edc288b88cd5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L524-L526): (47.5) nadal wymaga wspólnej odwracalnej macierzy i pełnej reszty wyznacznika; [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L544-L546): warunkowy krok macierzowy rozliczony; kompletne dane muszą używać jednej normalizacji; [kontrola 17:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f256be1644624188f9427a9c2c3702b42e83ae13/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L556-L562): pełne momenty niezmienione, ale M° nie jest wspólna automatycznie; osłona różnicy odcięć na wspólnej drodze nadal warunkowa.; [kontrola 17:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/7ba53d3efda9c4cd47032510afaf2a8f5c26ffaa/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L564-L570): wspólna skończona osłona wydzielona w G04.02a, nadal brak porównania różnych wysokości i pełnego jądra. |
| G04.02a | Sprawdzić wspólny zapas końców przy odcięciach XLI i CCXXXV na tej samej skończonej drodze i krótkich łącznikach. | **VERIFIED na wspólnej karcie** · [kontrola 17:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/7ba53d3efda9c4cd47032510afaf2a8f5c26ffaa/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L564-L570); dokładna względna norma pozostaje osobnym warunkiem. |
| G04.02b | Skontrolować odcinek między wysokościami odcięcia w normie z dokładnym odniesieniem XLI. | CONDITIONAL · [kontrola 18:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ceca8590c3796a9f635ceae21f94a5c469bcee88/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L572-L578); zanik względny wynika przy (23.3) dla tej macierzy. |
| G04.02c | Sprawdzić (23.3) dla dokładnego odniesienia XLI na wspólnej karcie. | **VERIFIED lokalnie** · [kontrola 18:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/13dcd9ad1fd3c829d00323c398e67c39ac683da4/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L580-L586); razem z G04.02b rozlicza różnicę wysokości na tej karcie, nie wszystkie miary w (47.5). |
| G04.03 | Z (47.7) uzyskać jedno przecięcie oraz przesunięcie $2/(\pi W)$ w pierwszym rzędzie. | **VERIFIED, model skalarny** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca31d4fbddc9a7f8628bb4280986edc288b88cd5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L524-L526); przecięcie i przesunięcie pierwszego rzędu tylko we wskazanym reżimie. |
| G04.04 | Sprawdzić szerokość $O_F(\log r/r)$ i warunki przekazywane do C03 bez tezy o dokładnym skoku. | **VERIFIED, osłona skalarna** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca31d4fbddc9a7f8628bb4280986edc288b88cd5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L524-L526); transfer rzeczywistego znaku do C03 nadal warunkowy. |

### G05

**Przyrosty i wpływ amplitud** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L475-L500) · [D 49–56](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/D_MINIMA.md#L49-L56)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| G05.01 | Odtworzyć (72.1)–(72.4) na obu parzystościach, kontrolę rezonansu i wyjątków. | CONDITIONAL; rezonans i rozkład przy danych skalarnych rozliczone, (65.3), dokładny transfer (70.5) i globalna lokalizacja pozostają przesłankami. [kontrola 18:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/13dcd9ad1fd3c829d00323c398e67c39ac683da4/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L580-L586) |
| G05.02 | Wyprowadzić częstości przyrostów 0, 1 i 2 oraz średnią różnic z (73.1)–(73.2). | — |
| G05.03 | Dla wielu wag sprawdzić (25.3)–(25.4), XLIII i XLVI. Osobno wskazać zastosowania H2 i H3. | — |

### G06

**Kryterium granicy i przykład oscylacji** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L502-L529) · [D 94–109](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/D_MINIMA.md#L94-L109) · [Recenzja 106](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L106)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| G06.01 | Przy (134.1)–(134.2) wykazać każdą implikację (134.4) i zbadać osobno równość $C_*=B_\alpha$. | — |
| G06.02 | Sprawdzić transfer z profilu do rzeczywistego minimum z pełną resztą (139.1). | — |
| G06.03 | Dla $\alpha=1/4$ wyprowadzić oba końce (140.1), wszystkie wartości pośrednie i normalizację $1/(r\log r)$. | — |

### A01

**Pierwsza poprawka** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L418-L446) · [B 86–89](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L86-L89) · [B 94–97](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L94-L97)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| A01.01 | Przy (176.1) odtworzyć interpolację oraz kontrolę łącznych momentów i znoszenia wag. | CONDITIONAL · [interpolacja rozliczona, dokładna osłona (146.2) otwarta](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/a6070557f63ae3d2bc035459fea7a30d76056222/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L424-L426) |
| A01.02 | Sprawdzić trwały styk i obie nierówności dla $E_r=M_{\rm bl}(r)+o(1)$ w podanej klasie. | CONDITIONAL · [lokalna norma i Fredholm](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/432867a223843531e34eb303fa86c3225baf83a2/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L436-L438); brak wspólnego zewnętrznego rozkładu i (125.4).; [kontrola 15:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f632c23321beef84967a5b16b1c7dd87673ae17c/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L452-L454): warunkowe zszycie przy ścisłym zapasie; trwały styk pozostaje otwarty |
| A01.03 | W CCXXIV–CCXXVII rozliczyć oscylację, oba końce i dowolny punkt przedziału przy stałym początku oraz dowolnie małej sumie zmian. | CONDITIONAL · [kontrola 15:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f632c23321beef84967a5b16b1c7dd87673ae17c/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L452-L454); poprawna konstrukcja skalarna i mała suma zmian; twierdzenia o minimach wymagają wejść analitycznych. [kontrola 15:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/bc82f2c4d1addabb7b2dbab52f5b68ead5819a91/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L464-L466): osobne drogi dla lewego krańca c_s>0 i c_s=0, nadal warunkowe przejście na minima. |

### B01

**Druga poprawka** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L418-L446) · [B 90–93](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L90-L93) · [B 98–101](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/B_ASYMPTOTICS.md#L98-L101)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| B01.01 | Rozdzielić (91.5), (190.1) i (249.1), ustalić zanik pierwszej poprawki. | **VERIFIED, zakres i implikacje** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ef5d440c644d815e6f3fa34c3a417b47452a87a7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L492-L494); zanik c nie wynika z samego (91.5); (249.1) nadal warunkowe. |
| B01.02 | Uzasadnić pełną deformację CCXLVIII §2 z kosztami grup i ogonów. | CONDITIONAL · [recenzja oryginału](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/432867a223843531e34eb303fa86c3225baf83a2/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L440-L442); pełna TV i przypadek remisu nadal zależnościami.; [kontrola 15:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f632c23321beef84967a5b16b1c7dd87673ae17c/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L456-L458): uzupełnienie B-TV dla rosnącej rodziny przy wymienionych wejściach, bez podpisanego remisu |
| B01.03 | Przy remisie sprawdzić wybór progu CCXLIX §2. | CONDITIONAL · [recenzja oryginału](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/432867a223843531e34eb303fa86c3225baf83a2/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L440-L442); pełna TV i przypadek remisu nadal zależnościami. [kontrola 15:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/bc82f2c4d1addabb7b2dbab52f5b68ead5819a91/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L460-L462): rozdzielenie dokładnych progów i TV podpisanego skoku warunkowo rozliczone na niezdegenerowanej karcie. |
| B01.04 | Przypisać każdemu wierszowi CCL §2 błąd i przesłanki dokładności $o(W^{-2})$. Sprawdzić ograniczenie wniosku po zaokrągleniu. | CONDITIONAL · [recenzja oryginału](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/432867a223843531e34eb303fa86c3225baf83a2/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L440-L442); pełna TV i przypadek remisu nadal zależnościami.; [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ffe061a42c1640aef13ab60621541484038e6ebb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L476-L478): CCL w zakresie właściwym każdemu wierszowi, z warunkami drugiego testu; brak gwarancji dokładnego minimum dla konkretnego r. |

## Minima i algorytmy

### C01

**Twierdzenia 2 i 3 oraz przykłady** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L178-L224) · [D 29–33](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/D_MINIMA.md#L29-L33) · [D 43–48](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/D_MINIMA.md#L43-L48) · [Recenzja 67](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L67)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| C01.01 | Tw. 2. Dla danego $r,M$ uzyskać wymierne $a>0$, poziom 0 dla $p<r$ i oba ograniczenia dające $m(r)=M$. | **VERIFIED, oryginał** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ffe061a42c1640aef13ab60621541484038e6ebb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L472-L474); oba świadki i kontrola niższych rzędów od poziomu zero. |
| C01.02 | Tw. 3. Dowieść równoważności z $s_M\le a<s_{M-1}$, objąć $M=0$ i uzyskać $s_{M+1}/s_M\to e^{-2/3}$. | **VERIFIED, oryginał** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ffe061a42c1640aef13ab60621541484038e6ebb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L472-L474); granice przy ustalonym r i indeks M=0. |
| C01.03 | CCXXXII. Powiązać testy z całą półosią, wykluczeniem pośrednich ułamków i skokiem przy 979026. Oddzielić dane o 67 parach i 4 znakach. | [Archiwum 5–32](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/REPRODUCIBILITY.md#L5-L32); **VERIFIED w warstwie analitycznej; ★ archiwalne dane** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ffe061a42c1640aef13ab60621541484038e6ebb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L472-L474); testy mają znaczenie globalne przez CXCVII, nie przez sam test w zerze. |
| C01.04 | CLXXXIII. Sprawdzić oba krańce dla $c_*$, dwa poziomy i ścisłość niezbędnych znaków. | [D 47](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/D_MINIMA.md#L47); **VERIFIED w warstwie analitycznej; ★ archiwalne dane** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ffe061a42c1640aef13ab60621541484038e6ebb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L472-L474); nie powtarzano wyznaczania c_* i certyfikatów znaków. |

### C02

**Twierdzenie 4 w klasie wymiernej** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L191-L195) · [D 84–87](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/D_MINIMA.md#L84-L87) · [Recenzja 96](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L96)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| C02.01 | Wypisać hipotezy o sumie skończonej i zakresie $\alpha$ z H05. | **VERIFIED, oryginał** · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/D_MINIMA.md#L74-L86), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L95-L96); wyłącznie dodatnia skończona klasa o danych wymiernych z 0<α≤1. |
| C02.02 | Prześledzić CCII i CCIX, wykazać zakończenie i zawieranie minimum. | **VERIFIED, oryginał CCII–CCIX** · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/D_MINIMA.md#L74-L86), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L95-L96); rozliczono osobno efektywny próg ogona CLXXX §3 i osobliwy brzeg; nie uruchamiano procedury. |
| C02.03 | Z $U-L\le r-1$ uzyskać najwyżej $r$ kandydatów. Odróżnić to od jednoznaczności. | **VERIFIED, oryginał** · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/D_MINIMA.md#L78-L86), [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/3270f37f2984b22069a82ab7cab2622b7c79b80d/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L96); maksymalnie r kandydatów, nie dokładne minimum. |

### C03

**Redukcja C6** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L545-L557) · [D 57–65](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/D_MINIMA.md#L57-L65) · [Recenzja 91](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L91)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| C03.01 | Uzgodnić dane CCXXXIII, zakres z G04 i znany sukces przy $m+1$. | REVIEW · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ef5d440c644d815e6f3fa34c3a417b47452a87a7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L496-L498); zakres G04 i sukces m+1 jawnie ujęte. |
| C03.02 | Wyprowadzić oba błędy i próg (237.4) bez użycia wniosku C6. | CONDITIONAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ef5d440c644d815e6f3fa34c3a417b47452a87a7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L496-L498); oba błędy i (237.4) po (236.1); dokładna globalna droga wciąż otwarta.; [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca31d4fbddc9a7f8628bb4280986edc288b88cd5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L528-L530): rozliczono centralną skalarną drogę CCXXXV; pełne (236.1) i zewnętrzne CCXXXIV niezamknięte |
| C03.03 | Sprawdzić zakres $p<r-L_0$ i oddzielnie lewy koniec ostatniego pasa. | CONDITIONAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ef5d440c644d815e6f3fa34c3a417b47452a87a7/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L496-L498); literalna osłona obejmuje także p=r−L₀. |
| C03.04 | Dla $p<r$ w pasie zbadać pochodne 0–5. Dla $p=r$ sprawdzić model, dwa punkty i limit czterech porównań. | CONDITIONAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ffe061a42c1640aef13ab60621541484038e6ebb/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L480-L482); po (231.1)–(231.2) i warunku rozdzielenia: do czterech porównań, nie algorytm rozpoznania zera. |
| C03.05 | Dla $K=A_0=1$ odzyskać $L_0=30$, $D=60$. Pozostawić otwarte dokładne styki C4–C5. | **VERIFIED w zakresie interpretacji** · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ea9b936faea842efbc9c6f2db091b5b90d1453df/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L508-L510); L₀=30, D=60 nie dostarczają Q_out, Q_in ani decyzji C4–C5. |

### Z01

**Przedział z jawnego błędu** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L531-L543) · [D 39–42](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/D_MINIMA.md#L39-L42) · [Recenzja 46](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L46)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| Z01.01 | Ze znanego $e$ wyprowadzić $x,d_e$ z CCL, zachowując znak poprawki. | **VERIFIED** · przy jawnym e · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/D_MINIMA.md#L39-L41) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L37-L46) |
| Z01.02 | Zaokrąglić dolny koniec w górę, a górny w dół. | **VERIFIED** · z przecięciem z ℕ₀ · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/D_MINIMA.md#L41) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L46) |
| Z01.03 | Sprawdzić próg ścisły $e<\alpha\log r/(4r)$ i przypadek równości. Oddzielić dowód reguły od dostępności błędu. | **VERIFIED** · próg ścisły oraz równość · [dowód](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/D_MINIMA.md#L34-L41) · [recenzja](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/45a242889857e97aeabd13ee7057559d0f6200c1/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L37-L46) |

## Obcięcie thety

### S01

**Obie kolumny dla rzędów 1–81** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L632-L663) · [E 117–122](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/E_NUTTALL.md#L117-L122) · [Recenzja 102](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L102)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| S01.01 | Uzgodnić źródła, kolejność kolumn i definicję różnicy. | — |
| S01.02 | Sprawdzić, jak pokrycie i świadek poziom niżej rozstrzygają każde minimum dodatnie. | — |
| S01.03 | Zestawić zakres archiwalnego wyniku z 73 zerami, trzema $+1$, pięcioma $-1$ i rolą trzeciej wagi. | — |

### S02

**Częstości wyjątków przy $\alpha=1$** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L665-L680) · [E 123–138](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/E_NUTTALL.md#L123-L138) · [Recenzja 108](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L108)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| S02.01 | Sprawdzić przesłanki III i IV, oddzielić wspólną asymptotykę od ograniczenia różnicy przez 2. | — |
| S02.02 | Odtworzyć przejście do sąsiednich rzędów i czterech warunków w zerze. | — |
| S02.03 | Z VI wyprowadzić osobno osłony $N_1(R)$ i $N_2(R)$ z §11.2. | — |
| S02.04 | Po podzieleniu przez $R$ uzyskać gęstość zero. Zachować warunki analityczne i otwartość silnej hipotezy. | — |

### S03

**Cztery przykłady oraz dwa niezależne zakresy asymptotyczne** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L682-L695) · [E 139–181](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/E_NUTTALL.md#L139-L181) · [Rejestr 395–397](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/STATUS.md#L395-L397)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| S03.01 | Alfa VII. Dla $(1/2,3)$ rozliczyć parę minimów $(4,0)$ i znak różnicy. | — |
| S03.02 | Alfa X, §9, s. 29–34. Dla $(3/2,100)$ rozdzielić $201$, wykluczenie $119$ oraz wystarczalność $120$. Obie przesłanki górne pozostają ★: para na poziomie 201, pełna theta na 120. Archiwalne ujemne świadectwa 200 i 119 dają tylko dolne ograniczenia. | ★ [Rejestr 395–397](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/STATUS.md#L395-L397); [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca31d4fbddc9a7f8628bb4280986edc288b88cd5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L532-L534) |
| S03.03 | Alfa IX. Dla $(5/2,5)$ rozliczyć $(6,2)$ i znak różnicy. | [E 157–169](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/E_NUTTALL.md#L157-L169) |
| S03.04 | Alfa VIII, §3, s. 10–14. Dla $(4,4)$ rozliczyć $(3,0)$ i znak różnicy. | [E 145–155](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/E_NUTTALL.md#L145-L155) |
| S03.05 | Po T03 i T06 sprawdzić oba rozwinięcia dla pary i pełnej thety oraz skalę różnicy w (38.9). Same główne wyrazy mogą się skasować. | — |
| S03.06 | Dla całkowitych $\alpha\ge2$ sprawdzić założenia (25.4) i od którego zakresu obowiązuje wniosek. | — |

## Odbiór publikacji

### E01

**Spójność publikacji** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L699-L722) · [Luka 3](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/GAPS.md#L3)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| E01.01 | Porównać odsyłacz §10.1 do §10.2 w tekście i PDF. | — |
| E01.02 | Porównać sześć wierszy, wykładniki, indeksy, G05-E1a i podpisy wykresów. | — |
| E01.03 | Odnotować osobno uchybienia redakcyjne oraz zmiany zakresu twierdzeń. | — |

### E02

**Kod dla czytelnika** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L710-L722) · [Archiwum 5–32](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/REPRODUCIBILITY.md#L5-L32)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| E02.01 | Powiązać każdą przesłankę liczbową z ID kroku, wersją i zakresem wejść. | PARTIAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca31d4fbddc9a7f8628bb4280986edc288b88cd5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L532-L534); połączono wybrane przesłanki R01, C01 i S03.02, nie wszystkie.; [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L552-L554): częściowy indeks pakietów |
| E02.02 | Dołączyć źródła, dane lub generator, zależności i jedną komendę dla czytelnika. | PARTIAL · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/9176da84ee3ef3c17b876b505a079fc7aeefb470/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L552-L554); tylko wybrane wpisy mają sprawdzoną kompletność metadanych. |
| E02.03 | Z lektury sprawdzić kryteria powodzenia, niepowodzenia i braku rozstrzygnięcia. Zachować ★ przy niewykonanych obliczeniach. | — |
| E02.04 | Porównać wersje planu po korektach, opisać braki bez uruchamiania kodu. | REVIEW · [kontrola](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ca31d4fbddc9a7f8628bb4280986edc288b88cd5/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L532-L534); sprawdzono trzy niespójności opisowe bez ponawiania obliczeń. |

### E03

**Decyzja dla każdego z 12 rozdziałów** · [Plan publikacji](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/Plan_publikacji_Alfa.md#L699-L722) · [Rejestr 60–75](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dc68d67a93735b4fc2216177219c931618ff759a/papers/alpha-publication-plan/audit/STATUS.md#L60-L75)

| ID | Krok do odtworzenia lub sprawdzenia | Zapis kontroli |
|---|---|---|
| E03.01 | Porównać treść każdej tezy z jej przesłankami, ścieżką i werdyktem recenzenta. | PARTIAL · [kontrola 17:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/f256be1644624188f9427a9c2c3702b42e83ae13/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L556-L562); pierwsza kontrola rozdziałów 1–3, bez pełnego werdyktu ani podnoszenia gotowości.; [kontrola 17:50](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/7ba53d3efda9c4cd47032510afaf2a8f5c26ffaa/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L564-L570): rozdziały 4–6, oddzielnie dowody zastępcze, oryginały i ★.; [kontrola 18:10](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/ceca8590c3796a9f635ceae21f94a5c469bcee88/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L572-L578): także rozdziały 7–9.; [kontrola 18:30](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/13dcd9ad1fd3c829d00323c398e67c39ac683da4/papers/alpha-publication-plan/audit/CROSS_REVIEW.md#L580-L586): rozdziały 10–12, pierwszy przekrój wszystkich dwunastu, bez końcowego werdyktu. |
| E03.02 | Wskazać osobno zakres odtworzony, poprawiony, zależny od ★ lub innej hipotezy oraz wyłączony. | — |
| E03.03 | Przenieść do raportu tylko udokumentowane wnioski i podać brakujący krok dla pozostałych. | — |
