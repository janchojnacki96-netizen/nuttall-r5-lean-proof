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
| II.0 | OPEN | — | — | — | Ustalić wspólny SHA oraz typ I.§10 |
