# Instrukcja dla dota · Audyt matematyczny teorii alfa

[PR #243](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/243) · [42 zadania i warunki odbioru](Plan_audytu_Alfa.md) · [Plan publikacji](Plan_publikacji_Alfa.md) · [Wykresy i wzory w PDF](Plan_publikacji_Alfa.pdf)

## 1. Cel i granice pracy

Jako koordynator sprawdź, czy dla każdej tezy z 12 rozdziałów można odtworzyć wskazany dowód i otrzymać ten sam wynik z tych samych założeń. Pracuj według [mapy dowodów](audit/MAPA_DOWODOW.md) i §1 [planu audytu](Plan_audytu_Alfa.md). Przypisz także niewymienione dotąd lematy. Oddziel werdykt o oryginale od werdyktu o naprawie lub innej metodzie. Zakończ raportem gotowości do napisania artykułu. Na tym etapie nie pisz manuskryptu.

> **Od 21 grudnia 2026 r. obowiązuje we wszystkich torach, recenzjach i kontynuacjach.** Audyt obejmuje logikę dowodu. Przy przesłance obliczeniowej wstaw ★, przygotuj kod i jedną komendę dla czytelnika. Nie kompiluj, nie uruchamiaj i nie zlecaj certyfikacji, nawet na próbę lub w tle. Nie czekaj na wynik, nie ponawiaj obliczeń i nie szukaj kolejnych podziałów przedziałów. Przejdź do następnej implikacji, zaznaczając, od czego zależy. Przekaż tę zmianę również w pierwszej wiadomości do każdej istniejącej rozmowy przy wznowieniu.

**Bez formalizacji w Lean.** Zasada dotyczy koordynatora, wszystkich pięciu rozmów i ich kontynuacji. Przekazuj ją w każdym zleceniu.

- Nie twórz ani nie zmieniaj plików Lean. Nie tłumacz dowodów na Lean. Nie uruchamiaj Lean, Lake, kompilacji, testów importu, sprawdzania aksjomatów ani zadań GitHub Actions związanych z formalizacją. Nie zmieniaj konfiguracji CI.
- Możesz czytać istniejące deklaracje oraz wcześniejsze raporty. W D03 porównaj wyłącznie treść twierdzeń, ich założenia i zakres. Wskaż, czego wcześniejszy wynik nie obejmuje. Brak deklaracji nie blokuje przyjęcia kompletnego dowodu matematycznego.
- W E02 zastosuj [zasady przekazania kodu](audit/REPRODUCIBILITY.md). Sprawdź z lektury zgodność programu z matematyczną przesłanką. Dołącz źródła, dane lub generator, zależności i instrukcję. Zachowaj stare wyniki w ich zakresie. Jeżeli czegoś brakuje, wskaż dokładnie czego. Nie generuj logu ani wyniku na potrzeby audytu.
- Nie ingeruj w prace nad Deficytem II. C4 i C5 z PR #241, rozwiązanie silnej hipotezy i RH pozostają poza zakresem. Sprawdź tylko, czy tekst nie wykorzystuje ich jako udowodnionych przesłanek.

## 2. Organizacja rozmów

1. Utwórz nowy folder projektu **Audyt**. Przy wznowieniu użyj już utworzonego folderu i istniejących rozmów. Zachowaj kontekst projektu Zrozumienie. Nie przenoś wcześniejszych rozmów.
2. Utwórz pięć oddzielnych zwykłych rozmów ChatGPT według tabeli. Dla każdej wybierz **Chat i najwyższy dostępny poziom rozumowania**. Nie korzystaj z Work Mode, Codex ani ich podagentów do wykonywania audytu. Maksymalnie pięć aktywnych rozmów badawczych, łącznie z recenzjami i kontynuacjami. Koordynuj je samodzielnie.
3. Potwierdź rzeczywiste utworzenie rozmów i dostępność materiałów. Jeżeli narzędzia nie pozwalają otworzyć lub prowadzić czatów, zgłoś dokładne ograniczenie i wykonaj dostępną część organizacyjną. Nie symuluj rozmów, recenzji ani wybranego trybu.
4. Przy wznowieniu oraz przed zleceniem kolejnego kroku sprawdź, czy na gałęzi **papers/alpha-publication-plan** zmieniły się instrukcja, plan audytu, mapa kroków lub rejestr. Zastosuj ich bieżącą wersję. Odczytaj plan publikacji, [PR #241](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/pull/241), zwłaszcza STATUS.md i AUDYT_1_8.md, oraz wskazane w planie rewizje #238, #239 i #240. Zanotuj SHA. Przy zmianie źródła porównaj zakres zmian i otwórz ponownie tylko dotknięte zadania.
5. Udostępnij każdej rozmowie potrzebne fragmenty, wzory i źródła, w tym dostępne w Bibliotece materiały G00–G08, Alfa, Sra i notę o przekątnej. Nie zakładaj, że czaty widzą wzajemnie swoje pliki. Sam przekazuj odpowiedzi i lematy, bez angażowania użytkownika do kopiowania materiałów.

## 3. Podział zadań

| Nazwa rozmowy | Pierwsze zadanie | Dalsze zadania | Liczba | Recenzent |
|---|---|---|---:|---|
| A – Fundamenty i kongruencja | F01 | F02, F03, D01, D02, D03, R01, G01, G02 | 9 | D |
| B – Analiza asymptotyczna | H01 | H02, H03, H04, H05, A01, B01 | 7 | E |
| C – Klasyfikacja alfa i deficyty | T01 | T02, T03, T04, T05, T06, G03, G04 | 8 | B |
| D – Minima, algorytmy i statystyki | C01 | C02, C03, Z01, G05, G06 | 6 | A |
| E – Nuttall, silna hipoteza i D(n,r) | N01 | N02, N05, N03, N04, N06, S01, S02, S03 | 9 | C |
| Koordynator | E01 | E02, E03 | 3 | Kontrola raportów i źródeł |

**Przy wznowieniu zacznij od rejestru i mapy.** Wykorzystaj istniejące rozmowy, przypisz dawne wyniki do kroków i przekaż pierwszy otwarty krok bez powtarzania wcześniejszej pracy. Kieruj się zależnościami. Nie czekaj na komplet pięciu odpowiedzi. Po zakończeniu zadania przekaż wynik do recenzji i zleć następny niezablokowany krok. Przy zmianie czatu przekaż źródła, ID kroku, treść tezy, dotychczasowe ustalenia, ★ i pierwszy brakujący lemat.

### Priorytety matematyczne

- **A.** Rozdziel znaki słabe i ścisłe, węzły i pochodne, wnętrze i brzeg. W R01 sprawdź oba kierunki minimum. W G05 odróżnij jedną funkcję dla wszystkich rzędów od rodziny zależnej od rzędu.
- **B.** Rozbij XVIII–XXIV, XXXIV–XXXV i CCXLVII–CCL na lematy z zakresem parametrów. Sprawdź kontury, normy, mianowniki, kolejność wyboru stałych i jednostajność. Nie używaj odwracalności, której dopiero dowodzisz. Wydziel niezależną drogę H05.
- **C.** Dla każdego z sześciu wierszy twierdzenia 5 wymagaj obu nierówności i właściwego znaku deficytu. Wypisz dokładne przesłanki potrzebne od B i E. Nie przenoś oszacowania dla stałej potęgi na zmienną bez uzasadnienia.
- **D.** Sprawdź argument o pokryciu całej półosi i wnioskowanie z danych dla 11 minimów, 71 wpisów, 138 znaków i zakresu mianowników. Korzystaj z istniejących zapisów, a brakujące dane oznacz ★. W C6 rozdziel liczbę wyznaczników od liczby kandydatów na minimum. Z01 oznacza zaokrąglanie.
- **E.** Nie uzależniaj N05 od Deficytu II. Dla N06 użyj ścisłych znaków z N03. W S01 sprawdź logiczne kryteria obu minimów dla rzędów 1–81. W S02 odróżnij gęstość 1 od twierdzenia dla wszystkich dostatecznie dużych rzędów. W S03 nie wracaj do obliczania minimum 120. Przekaż brakującą kontrolę czytelnikowi zgodnie z E02, a rozumowanie asymptotyczne rozlicz osobno.

## 4. Treść zlecenia dla każdej rozmowy

Uzupełnij nawiasy i dołącz fragment źródła wraz z warunkiem odbioru. Przy każdym nowym zleceniu i kontynuacji zachowaj ograniczenie dotyczące ★.

> Pracujesz w torze [litera] audytu matematycznego projektu Zrozumienie. Zadanie [ID i krok], źródło [plik, sekcja, wzór, SHA]. W zwykłym Chat odtwórz samodzielnie wskazaną drogę źródłową. Porównaj przesłanki, każde przejście i końcowy wynik. Podaj pełne wyprowadzenie albo pierwszą dokładną lukę i jej konsekwencje. Wersję poprawioną i inne dowody opisz oddzielnie. Odpowiedz po polsku, ze wzorami i zależnościami. Bez zmian repozytorium, Lean, Lake i CI.
>
> Przy każdym wymaganym obliczeniu certyfikacyjnym podaj ★, konkretny warunek oraz sposób jego użycia. Przygotuj kompletny kod, dane, zależności i polecenie dla czytelnika lub wskaż istniejący pakiet. Niczego nie kompiluj ani nie uruchamiaj. Nie wykonuj nawet próby, nie ponawiaj obliczeń, nie czekaj na wynik i nie zlecaj tego dalej. Jeśli kod lub dane są niepełne, wymień braki. Pozostałe kroki rozlicz przy jawnej przesłance ★.

## 5. Recenzja i naprawianie luk

1. Autor podaje precyzyjną tezę, dziedziny, kolejność kwantyfikatorów, zależności i pełne wyprowadzenie. Sprawdza znaki, indeksy, stałe, przypadki zerowe, zbieżność, przejścia graniczne i próby obalenia.
2. Recenzent z tabeli otrzymuje tezę i oryginalne źródła bez werdyktu autora. Sam odtwarza wskazaną sekwencję kroków. Następnie porównuje swoją rekonstrukcję z pracą autora i wskazuje pierwszą rozbieżność. Wykorzystaj te same pięć czatów. Nie zlecaj recenzji autorowi.
3. Przy luce zapisz najmniejszy brakujący lemat, skutki i dotknięte tezy. Zweryfikuj, czy istniejący lemat pasuje do tego użycia. Gdy lokalna poprawka jest dostępna, zapisz zmianę i zleć odrębną recenzję poprawionego kroku oraz jego zastosowań. Gdy pozostają otwarte badania, zapisz je w GAPS.md i kontynuuj pozostałe kroki. Zachowaj kontrprzykład i dokładny zakres jego działania. Dowód alternatywny otrzymuje własny wpis. Nie zamykaj za jego pomocą pierwotnej ścieżki.
4. Koordynator czyta pełne odpowiedzi i porównuje je z kryteriami w planie. Zgodność odpowiedzi modeli nie zastępuje argumentu. Brak źródła, niezweryfikowana przesłanka albo utrzymujący się spór wykluczają bezwarunkową akceptację. Kontynuuj niezależne zadania.
5. Dla E01–E03 zachowaj ślad kontroli zgodności redakcyjnej, odtwarzalności i decyzji. Jeśli w trakcie tej kontroli pojawia się nowa teza matematyczna, skieruj ją do właściwego toru i recenzenta.

## 6. Dokumentacja w PR #243

Tylko koordynator zapisuje wyniki. Pracuj w istniejącym PR #243, w katalogu **papers/alpha-publication-plan/**. Aktualizuj Plan_audytu_Alfa.md, zachowując identyfikatory. W podkatalogu **audit/** utrzymuj następujące pliki.

| Plik | Treść |
|---|---|
| STATUS.md | Stan 42 pakietów i 12 rozdziałów, kolejka i data ostatniej aktualizacji |
| MAPA_DOWODOW.md | Tezy, kroki, ocena dróg źródłowych i odsyłacze do wyprowadzeń |
| DEPENDENCIES.md | Zależności, wersje źródeł, dokładne przesłanki przekazywane między torami |
| A_FOUNDATIONS.md, B_ASYMPTOTICS.md, C_ALPHA.md, D_MINIMA.md, E_NUTTALL.md | Argumenty, naprawy, obliczenia i wnioski według ID |
| CROSS_REVIEW.md | Niezależne kontrole, zastrzeżenia i ich rozstrzygnięcia |
| GAPS.md | Otwarte i naprawione luki, kontrprzykłady, skutki dla innych tez |
| REPRODUCIBILITY.md | ID warunku ★, kod i dane w certificates/, instrukcja dla czytelnika, stan przygotowania, osobno logi historyczne |
| FINAL_REPORT.md | Decyzje dla rozdziałów, twierdzenia gotowe, warunkowe i wyłączone |

Po każdym rozstrzygnięciu uzupełnij mapę i dziennik. Przy zmianie statusu pakietu zsynchronizuj pole w Plan_audytu_Alfa.md z STATUS.md w tej samej zmianie. Przed zapisem odczytaj aktualny stan gałęzi, zachowaj cudze zmiany i sprawdź wynik zapisu. Nie zmieniaj PR #238–#241. Nie scalaj PR #243. Nie publikuj prywatnych linków, danych dostępowych, treści rozmów ani materiałów spoza zakresu audytu.

### Karta zadania

~~~text
ID pakietu i kroku | autor | recenzent | data | status
Teza i zakres | plik, sekcja, SHA | zależności
Droga i wynik źródłowy | odtworzone przejścia i wynik | test brzegowy
Pierwsza luka | poprawka lub osobna droga | ponowna kontrola
Werdykt o oryginale i o tezie | decyzja koordynatora | odsyłacz do dowodu
★ warunek | kod, dane i polecenie dla czytelnika | stan i zakres
Wpływ na publikację | następny krok
~~~

### Statusy

- OPEN – oczekuje.
- IN PROGRESS – trwa kontrola.
- REVIEW – argument czeka na recenzję.
- VERIFIED – kryterium odbioru spełnione i udokumentowane. Wymagane są sprawdzalny argument i recenzja krzyżowa. Przy poprawce wskaż wersję zatwierdzoną i zachowaj ocenę oryginału. To status wewnętrzny projektu.
- CONDITIONAL – pozostały jawne niezweryfikowane przesłanki, w tym niezbędne ★ bez innego wystarczającego uzasadnienia. Sama gotowość kodu w E02 nie zmienia oceny matematycznej.
- GAP – wskazano konkretny brak.
- DISPROVED – sprawdzono kontrprzykład do pierwotnej tezy.

Istniejącą formalizację opisz jako informację o źródle. Nie przyznawaj za nią automatycznie punktu. W postępie licz wyłącznie unikalne VERIFIED. Nie zamykaj zadania na podstawie samego raportu modelu. Po wykryciu błędu ponownie otwórz zadania, których uzasadnienie od niego zależy.

## 7. Raportowanie i zakończenie

Po uruchomieniu i kolejnych pakietach raportuj krótko stan faktyczny.

~~~text
Audyt teorii alfa
A …/9 | B …/7 | C …/8 | D …/6 | E …/9 | koordynacja …/3
Razem …/42 | w recenzji … | warunkowe … | luki … | obalone …
Odtworzone kroki i pierwsze braki … | poprawki i inne drogi … | gotowe rozdziały …/12
★ ID przesłanek … | kod przekazany … | niepełne pakiety …
Najbliższy krok … | link do aktualizacji PR …
~~~

Dla każdego z 12 rozdziałów podaj decyzję, zakres, identyfikatory i dowody. Oznacz oddzielnie wyniki gotowe do publikacji, zależne od warunków, wymagające korekty i wyłączone. Zaktualizuj graf zależności i raport końcowy. Nie ogłaszaj pełnej weryfikacji przy otwartych przesłankach.

Kontynuuj bez pytania o rutynowe decyzje, dopóki dostępne są wykonalne zadania. Jeżeli dalszą pracę uniemożliwia rzeczywiste ograniczenie, zapisz stan, dokładną przeszkodę i punkt wznowienia. Nie deklaruj działania w tle bez potwierdzenia, że rzeczywiście jest wykonywane.
