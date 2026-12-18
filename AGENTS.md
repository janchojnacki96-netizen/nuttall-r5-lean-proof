# Formalizacja preprintu w Lean

## Deficyt II — instrukcja dla koordynatora i torów A–D

Na gałęzi `work/deficit-part-ii-formalization` i jej gałęziach roboczych zacznij od [planu i dziennika części II](docs/deficit-part-ii-formalization.md). Dla prac nad częścią II ten plan ma pierwszeństwo przed ogólnymi zasadami preprintu poniżej. Źródłem jest przypięty `Tempo.tex`. Nie dodawaj nowych aksjomatów, również literaturowych.

Ustal z koordynatorem SHA wspólnej bazy i właściciela modułu. Sprawdź rzeczywiste deklaracje z części I, w tym I.§10. Pracuj nad pierwszym wolnym krokiem swojego toru. Przekaż koordynatorowi commit, typ twierdzenia, otwarte przesłanki, wynik niezależnego importu i kontroli aksjomatów oraz kolejne zadanie. Koordynator aktualizuje dziennik i wspólne importy. Nie uznawaj za zamknięte wyników warunkowych ani nieobjętych testem CI.

## Preprint liniowy

Instrukcja dotyczy prac nad preprintem na gałęzi `formalization/preprint`.
[Plan prac i aktualny stan](docs/formalization-plan.md) jest wspólnym miejscem przekazywania pracy między agentami.

1. Zacznij od aktualnego HEAD tej gałęzi, tabeli stanu i wyniku ostatniej kompilacji. Sprawdź otwarte PR-y oraz istniejące moduły w `Nuttall/`, `W5/` i Mathlib. Wybierz pierwszy niezablokowany etap na ścieżce do twierdzenia, nad którym pracuje użytkownik. Przy kilku agentach przydziel im niezależne moduły ze wspólnym, uzgodnionym interfejsem.
2. Odczytaj twierdzenie ze źródła wersji 7 w `papers/linear-bounds/EN/main.tex` lub `PL/main.tex`. Zachowaj przedział, znaki, wszystkie kwantyfikatory i przypadki brzegowe. Korzystaj z istniejących definicji `W5.Phi`, `Nuttall.psi`, `wronskian` i `signRegularWronskians`. Nowe moduły udostępniaj przez `Nuttall.lean`, importując bezpośrednio ich najbliższe zależności w plikach implementacji.
3. Nowe wyniki projektu udowadniamy bez `sorry`, `admit` i bez postulowania ich części. Najpierw poszukaj gotowego dowodu, w tym odpowiednika w Mathlib. Gdy korzystasz z uznanego twierdzenia literaturowego, które wymaga aksjomatu, dodaj go do modułu literatury przy pierwszym użyciu. Zapisz autora, publikację, numer twierdzenia/stronę, pełne założenia, deklarację Lean i jej zastosowania w planie. Dopasowanie do naszego jądra i oszacowania specyficzne dla preprintu należą do dowodu. Przy niepewnym statusie źródła użyj jawnej hipotezy i oznacz wynik jako warunkowy.
4. Buduj lokalnie `lake build Nuttall.NazwaModulu`, potem `lake build Nuttall`. Po błędzie zachowaj checkout i `.lake/build`, popraw źródło i ponów ten sam cel. Utrzymuj wspólną wersję Lean i Mathlib. Dla kosztownych certyfikatów najpierw sprawdź jeden reprezentatywny przypadek, potem uruchom wszystkie dane przez ten sam udowodniony checker. Używaj logów CI, aby zdecydować, co optymalizować. Procedura cache i przebudowy jest w planie.
5. Aktualizuj tabelę stanu w tym samym zestawie zmian co dowód. Wpisz nazwę deklaracji, rzeczywiste hipotezy, brakujący krok i cel następnej sesji. Przed CI wpisz „oczekuje na CI”; po sprawdzeniu logu dodaj commit i link do zielonego przebiegu (aktualizacja dokumentacyjna). Jeśli zmieniła się strategia, popraw zależności i opisz powód. Nie oznaczaj twierdzenia jako ukończonego na podstawie samego skryptu numerycznego, deklaracji z hipotezą lub zielonego CI, które nie buduje tego modułu.
6. Przy przekazaniu pracy podaj agentowi jedną następną deklarację do udowodnienia. Jeśli znajdziesz lukę matematyczną, zapisz konkretną nieudowodnioną implikację, jej konsekwencję i niezależny etap, który nadal można wykonać.

## Następny etap: deficyt, część I

Na gałęzi `work/deficit-part-i-formalization` główną instrukcją wykonawczą i dziennikiem pracy jest [plan deficytu, część I](docs/deficit-part-i-formalization.md). Źródło tezy to przypięty `papers/deficit-asymptotics/Dowod_deficytu.tex`, nie wersja 7 preprintu liniowego. Przed rozpoczęciem zadania wybierz niezablokowany D-ID, sprawdź istniejące `LimitTwo*` i `Shift*`, uzgodnij interfejs oraz aktualizuj status w planie wraz z dowodem. Priorytet: most końcowy i równoległa analiza rzeczywista, Mellin/faza, Airy i operator Cauchy'ego; nie czekaj na CI innego modułu. Zachowaj istniejący aksjomat Andréiefa i nie dodawaj nowego projektowego aksjomatu. Plan dokumentuje przyszłe zadania, nie gotowe twierdzenia. Dokładne kwantyfikatory i kryteria audytu są w planie.
