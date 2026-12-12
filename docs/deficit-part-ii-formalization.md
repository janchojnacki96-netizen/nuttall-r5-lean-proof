# Deficyt II — formalizacja Tempo.tex

Plan do wykonania. Początkowy stan wszystkich etapów to OPEN. Numeracja odnosi się do [Tempo.tex](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/4f68b1455c1f2d4760cdc8c66b77a19b42a832c0/papers/deficit-asymptotics/Tempo.tex) (blob `752ffa34480be4ba03a9492e15384b012b9b1bff`). Źródło znajduje się na gałęzi publikacji. [Plan I](deficit-part-i-formalization.md) podaje źródło I w wersji 2.

## Cel

Dla naturalnych r używaj rzeczywistych różnic Δ(r) = 2r − m(r) oraz L(r) = log r − log(log r) − log π. Rzutuj przed odejmowaniem. Zachowaj definicję minimum dla pełnego jądra i wszystkie warunki RR z części I.

1. II.(1) Dla każdego rzeczywistego η > 0, dla wszystkich dostatecznie dużych r, Δ(r) ≤ 2r / (L(r) + 1 − η).
2. II.(2) Z I.§10 i II.(1) wyprowadź zbieżność 2r / Δ(r) − (L(r) + 1) do zera. Przed odwracaniem udowodnij docelową dodatniość obu mianowników i Δ.
3. Wyprowadź z (2) granice (2 − m(r)/r) log r → 2 oraz m(r)/r → 2. Istniejący dowód LimitTwo może służyć do porównania. Nie zakładaj tych granic ani RH.

## II.0 — koordynacja

Punktem wyjścia dokumentacji jest PR #238, commit `968c92c`. Sam ten commit nie integruje wyników A–D. Sprawdź aktualne PR-y i gałęzie `work/deficit-part-i-*` oraz źródła wskazane przez manifesty `work/deficit-i-targeted-ci`. Ustal wspólny SHA kodu, potwierdź importy i zapisz nazwy oraz typy twierdzeń. Sprawdź osobno I.§10 (dolne ograniczenie z poprawką +η) i lematy analityczne potrzebne w II.§3. Sam wynik pierwszego rzędu nie wystarcza do (2). Jeśli brakuje zależności, wpisz ją jawnie i kontynuuj niezależne kroki.

Przed podziałem pracy sprawdź istniejące sesje, moduły, PR-y i Mathlib. Uzgodnij wspólne definicje q, p, t₀, t, λ₀, ε, ε₀, podpisanego wyznacznika i ilorazu. Zapisz interfejsy jako typy lub jawne przesłanki lematów. Koordynator prowadzi wspólne definicje, importy w `Nuttall.lean`, dziennik i integrację. Tory pracują na oddzielnych gałęziach i plikach `Nuttall/DeficitII*.lean`. Przekazuj wyniki przez SHA i sprawdzone deklaracje.

## Podział pracy i zależności

| Etap | Zakres i wynik do przekazania | Pierwsza niezależna praca |
|---|---|---|
| II.A | §§1–2, 10. Ustal z C normalizację znaku. Z zachowania RR przez całkowanie ogonowe i (22) wyprowadź m(r) > 2q przy p ≤ r. Z (23) i zaokrągleń uzyskaj (1). | Sprawdź istniejące Shift i Andréief. Udowodnij przejście od braku RR na poziomie 2q do nierówności dla minimum. |
| II.B | §§2–3, 5–6. Przekaż C kontur, lokalizację siodeł, globalne oszacowania i kontrolę ogona n ≥ 3. Przekaż D ciągłość, rzeczywistość i niezerowość mianownika na całym przedziale strojenia oraz potrzebne oszacowania fazy. | Sprawdź zakresy I przy zmianie znaku a. Tylko pierwszy składnik wolno przenieść na lewo od osi. Zachowaj przesunięcie rzędu ε³. |
| II.C | §§4, 7–8. Z B uzyskaj (17) dla pełnego ilorazu Q = abs(1+Z*)² − β² abs(Z*)² + reszta oraz (18), β/ε → B = 2 log 2. Przekaż D jednostajną resztę o(ε₀²). | Zacznij od dokładnej tożsamości perturbacji i odejmowania powtarzających się wierszy. Uzasadnij sumowanie po wszystkich rzędach. |
| II.D | §§8–9. Z B i C udowodnij (19)–(22). Dla ustalonego t₀ > 0 w zakresie tekstu i każdego dostatecznie dużego q znajdź p = ⌊qλ₀⌋ + j, j ∈ {0,…,4}, dla którego ψ na poziomie 2q nie spełnia RR rzędu p. Przekaż A również zależność λ₀ od q i t₀. | Udowodnij oszacowanie największej luki dla pięciu faz i 0 < 3B − π < B. Utrzymaj ten sam całkowity p dla obu znaków Q przy dwóch dodatnich t. |
| II.E | Koordynator łączy B → C, B+C → D, D → A, następnie A + I.§10 → (2) i obie granice. | Przygotuj lemat o odwróceniu nierówności z dowolnym η > 0. |

W A wybierz 0 < 4t₀ < η/2 i q = ⌊r − r/(L(r)+1−η/2)⌋. Wykaż p ≤ r i wchłonięcie błędu zaokrąglenia dla każdego dostatecznie dużego r. W D uzasadnij przejście od przeciwnych znaków Q do ujemnego podpisanego wyznacznika i dalej do naruszenia RR. Nie zakładaj znaku mianownika. Testy z §12 nie certyfikują znaku pełnej macierzy.

## Weryfikacja i dziennik

- Buduj celowo `lake build Nuttall.NazwaModulu`, zachowując cache. W osobnym pliku importuj moduł i wykonaj `#check`, `#print` oraz `#print axioms` dla przekazywanych twierdzeń. Sprawdź także pola struktur wejściowych. Pracuj nad niezależnym zadaniem podczas CI.
- Nie dodawaj aksjomatów, `sorry` ani `admit`. Wypisz odziedziczone zależności, w tym ewentualny Andréief. Każda niedowiedziona przesłanka ma właściciela i status warunkowy. Zamknij ją w integracji.
- Przed zakończeniem sprawdź pełny `lake build Nuttall`, niezależny import wyników końcowych i log CI obejmujący te deklaracje na właściwym SHA. Rozróżniaj wynik lokalny, CI i audyt matematycznej treści.
- Dołączaj wpis do dziennika przy integracji każdego wyniku. Przy luce zapisz dokładną brakującą implikację i dalsze niezależne zadanie.

| Etap | Stan | Deklaracja i SHA | Przesłanki i aksjomaty | Build i log CI | Następny krok |
|---|---|---|---|---|---|
| II.0 | VERIFIED | `0cb0825`: `eventually_deficit_lower_of_actual_stopped_geometry`, `eventually_deficit_second_order_of_actual_stopped_geometry` | Rzeczywiste kwantyfikatory I; standardowe + istniejący Andréief dla granic | [CI i świeży import](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49018617182) | Bazę I przeniesiono bez nadpisywania wcześniej istniejących źródeł. |
| II.A1 | CI GREEN | `af2b6c5`: `Nuttall.deficitII_reverseSignRegular_psi_succ`, `Nuttall.deficitII_two_mul_lt_m_of_not_rr` | Faktyczne pełne `psi`; p ≤ r, świadectwo braku RR; standardowe + istniejący Andréief | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49020411491/job/150780437639) | Wpiąć istniejącą przeszkodę Wrońskianu. |
| II.B1 | CI GREEN | `5c97877`: `fullWeight_eq_firstMode_mul`, `dirichlet_domain_of_saddle_lower` | Jawny zapas dla szeregu; standardowe aksjomaty | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49019781682/job/150778371473) | Przedłużyć pierwszą wagę osobno; zbudować rzeczywisty kontur poprawki. |
| II.C1 | CI GREEN | `187bb72`: `det_add_div_det_eq_sum_principalMinors` | Mianownik niezerowy; standardowe aksjomaty | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49020165699/job/150779623507) | Prostokątny Cauchy–Binet i zespolony most całkowy. |
| II.D1 | CI GREEN | `af2b6c5`: `fivePhase_stable_cover` | Jawny błąd reprezentantów; standardowe aksjomaty | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49020411491/job/150780437924) | Wyprowadzić ten błąd z pochodnej rzeczywistej fazy. |
| II.E1 | CI GREEN | `5c97877`: `reciprocal_deficit_error_le` | Dwie jawne nierówności i dodatnie mianowniki; standardowe aksjomaty | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49019781682/job/150778371402) | Użyć po udowodnieniu II.(1); to nie jest dowód (2). |
| II.A2 | CI GREEN | `ea0d90c`: `deficitII_not_reverseSignRegular_of_negative_wronskian` | (t>0), ujemny podpisany Wrońskian rzeczywistego `psi`; standardowe aksjomaty | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49021639417/job/150784415420) | Zastosować do świadka znakowego po wyprowadzeniu (22). |
| II.C2 | CI GREEN | `6bcb311`: `cb_det_mul_eq_sum_rectangular_minors` | Dowolny pierścień przemienny; standardowe aksjomaty | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49023202607/job/150789493169) | Połączyć z zespolonym wzorem całkowym. |
| II.C3 | CI GREEN | `6bcb311`: `c3_andreief_weighted` | Całkowalność par w skończonym rozwinięciu; wyłącznie standardowe aksjomaty (nie używa istniejącego aksjomatu Andréiefa) | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49023202607/job/150789492872) | Sprawdzić dokładny skończony szereg Fredholma na tych deklaracjach. |
| II.A3 | CI GREEN | `4249691`: `eventually_tempo_rank_bridge` | Jawna asymptotyka (23) z błędem dążącym do zera; standardowe aksjomaty. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49024725150/job/150794450962) | Złożyć z rzeczywistym świadkiem (22). |
| II.A4 | CI GREEN | `4249691`: `tempo_rounded_rank_asymptotic` | Równanie Lamberta i u → 1; standardowe aksjomaty. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49024725150/job/150794450951) | Ustalić rzeczywiste parametry dla świadka. |
| II.B2–B3 | CI GREEN | `4249691`: `firstModeWeight_analyticOnNhd_slitPlane; firstModeLogDomain_on_cubic_tube` | Pierwsza waga i jawne warunki domeny/sektora; standardowe aksjomaty. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49024725150/job/150794450965) | Skonstruować rzeczywisty otwarty sektor konturu, piony i oba sąsiednie niezerowe wyznaczniki. |
| II.C4 | CI GREEN | `4249691`: `c4_ratio_weighted` | Wymiary skończone, całkowalne pary i niezerowy mianownik; standardowe aksjomaty. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49024725150/job/150794451068) | Oszacować ogon wszystkich rzędów (7) na rzeczywistym jądrze. |
| II.D2 | CI GREEN | `4249691`: `fivePhase_derivative_to_representatives` | Jawne oszacowanie pochodnej rzeczywistej fazy; standardowe aksjomaty. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49024725150/job/150794450953) | Połączyć z rzeczywistymi parametrami i strojeniem. |
| II.D4 | CI GREEN | `4249691`: `not_rr_of_opposite_wronskian_quotients` | Dwa przeciwne znaki przy tym samym p, ciągły niezerowy mianownik; standardowe aksjomaty. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49024725150/job/150794450644) | Wykazać znaki rzeczywistych ilorazów. |
| II.D3 | CI GREEN | `4e25447`: `phaseTuning_hit_of_deriv; phaseTuning_hit_window` | Jawna ciągłość i dolne oszacowanie pochodnej; standardowe aksjomaty. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49026412453/job/150799859281) | Użyć rzeczywistych oszacowań fazy (20). |
| II.D5 | CI GREEN | `4e25447`: `fivePhase_tune_odd_even` | Jawne oszacowania pochodnej i stabilnego liftu; ten sam indeks dla obu trafień; standardowe aksjomaty. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49026412453/job/150799859197) | Połączyć fizyczne oszacowania (17) i (20). |
| II.B4 | CI GREEN | `4e25447`: `verticalKernel_global_lower; vertical_phase_budget_absorb` | Skalarny budżet dla obu znaków a z jawnymi osłonami; standardowe aksjomaty. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49026412453/job/150799859096) | Powiązać osłony z rzeczywistymi parametrami konturu. |
| II.B5 | CI GREEN | `4e25447`: `phaseM_re_vertical_exact; exteriorPhysicalPhase_decay_signed` | Rzeczywista faza pionu w obu znakach a; jawne parametry i osłony; standardowe aksjomaty. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49026412453/job/150799859236) | Uzyskać osłony pierwszej wagi i skoków na faktycznej drodze. |
| II.C5 | CI GREEN | `d6d566d`: `c5_det_reduce; c5_norm_det_reduced_bound` | Zachowani reprezentanci, jawne osłony wierszy; standardowe aksjomaty. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49026617977/job/150800543464) | Powiązać liczbę zmniejszonych wierszy z daleką masą i zsumować wszystkie rzędy. |
| II.A5 | CI GREEN | `4e25447`: `eventually_tempo_deficit_upper_of_negative_witness` | Warunkowe (1): jawny TempoNegativeHankelWitness; standardowe aksjomaty i istniejący Andréief. | [Kompilacja i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/49026412453/job/150799859193) | Wyprowadzić (22) z faktycznego ilorazu i podpiąć granice. |

Powyższe moduły przeniesiono bez modyfikacji z dokładnych sprawdzonych rewizji. Pełne świadectwo (22), II.(1) i dowód końcowy są nadal otwarte.
