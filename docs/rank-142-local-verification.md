# §5: lokalna weryfikacja świadectwa dla rzędu 142

5 grudnia 2026 r. o 08:20:37 UTC Lean sprawdził deklarację lokalną
`Nuttall.pointWitness142_actual_local`. Jej wniosek obejmuje jednocześnie:

- ścisły dodatni znak podpisanych wrońskianów do rzędu 141 dla `psi 196` w zerze;
- ścisły ujemny znak podpisanego wrońskianu rzędu 142 dla `psi 196` w zerze;
- dolną granicę `197 ≤ kernelIntegrationOrder 142`.

To już wniosek o rzeczywistym jądrze, nie porównanie środków przedziałów.
Obliczenie przedziałowe sprawdza pierwsze 11 776 wpisów siatki, a dla
pozostałych wpisów łączy dokładne sprawdzenie zer tabeli z analitycznym
oszacowaniem jądra. Tak uzyskane ograniczenia próbek przekazano przez
oszacowanie kwadratury i przedziały 196 momentów do dowodu znaku.

Kontrola tożsamości odtworzenia (SHA-256):

| Obiekt | Skrót |
|---|---|
| Źródło lokalnej deklaracji | `36b91c51223057508edd7ac58f02d12c1066835014b3e9c2d409d743d714e984` |
| Sprawdzony moduł Lean | `ca47d2898db35db79386881513c8a904c26a5c49231750ddab34c7a0b16dcc58` |
| Dane siatki użyte w obliczeniu | `46e156f8db755aae6e96d005162b592ebc39eed6fdcb55c674a868d8a674d9da` |

Audyt deklaracji podaje standardowe `propext`, `Classical.choice` i
`Quot.sound` oraz jawne aksjomaty obliczeń `native_decide` użyte
przez sprawdzone certyfikaty. Nie podaje `sorryAx` ani dodatkowej
hipotezy o znakach.

Lokalna wersja używała lokalnej ścieżki do danych; nie jest to wynik
`lake build Nuttall` na publicznej rewizji. Przenośna wersja ma
niezależnie odtworzyć te same bajty danych, przejść weryfikację pod
publicznymi nazwami modułów i zostać sprawdzona wraz z pełną biblioteką.

W przenośnym odtworzeniu Lean sprawdził 11 776 kolejnych wpisy siatki od
indeksu 0; ostatni ukończony fragment miał indeksy 11264–11775
(5 grudnia, 19:10:41 UTC). To postęp ponownego odtworzenia danych,
nie dodatkowe założenie o jądrze ani wynik pełnego przenośnego dowodu.
