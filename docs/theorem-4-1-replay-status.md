# Twierdzenie 4.1: status certyfikatów

- `MiddleParityReplayAll` sprawdza 87 wierszy obliczeń parzystości dla rzędów 33–1311. Dla 33–649 sam test parzystości obejmuje tylko dodatni deficyt.
- `MiddleParityRow.margin_of_check` jest sprawdzonym lematem, który przekształca test w ścisły margines macierzy, przy założeniu zgodności rzędu, odcięcia i deficytu.
- `MiddleSchurCoarseReplayHigh` sprawdza cztery bloki arytmetyczne testu Schura: 568–589, 590–611, 612–635 i 636–649. Wynik obliczeniowy nie jest jeszcze twierdzeniem o znakach wrońskianów. Każdy blok używa własnego sprawdzenia `native_decide`.
- Te deklaracje przeszły sprawdzenie lokalne. Pełny przebieg GitHub Actions dla tego zestawu nie został jeszcze potwierdzony.

## Weryfikacja znaku w środkowym przedziale

Lemat `shiftedMomentWronskian_pos_highMiddleSchur` w Lean dowodzi ścisłej dodatniości wrońskianu dla przypadku zerowego deficytu (p=k=r) i rzędów 568–649 w środkowym przedziale wybranym przez certyfikowane odcięcie, dla (u>0) poza węzłami theta. Składa testy Schura, weryfikację odcięć i analityczny lemat porównawczy. Nie jest to jeszcze globalne twierdzenie o wszystkich znakach w tych rzędach. Zależności poza standardowymi aksjomatami Lean pochodzą z dokładnych sprawdzeń `native_decide` tabel liczbowych i warunków odcięcia.

Lemat `shiftedMomentWronskian_pos_upperMiddleParity` dowodzi analogicznej ścisłej dodatniości dla rzędów 650–1311, poza węzłami theta i do odcięcia. W tej części wystarcza weryfikacja parzystości, również dla zerowego deficytu. Wspólny lemat `middleParityMargin_of_all_rows` wiąże 87 sprawdzonych wierszy z przedziałami używanymi w dowodzie. To nie jest jeszcze globalny wynik na całej półosi.

## Znaki na całej półosi

Lean zweryfikował ścisłe znaki i granicę `m(r) ≤ 2r` na całej półosi w trzech sąsiednich pasmach: 312–567, 568–649 i 650–1311. Są to deklaracje `kernelIntegrationOrder_le_two_mul_of_rank_312_to_567`, `kernelIntegrationOrder_le_two_mul_of_rank_568_to_649` oraz `kernelIntegrationOrder_le_two_mul_of_rank_650_to_1311`. Poza standardowymi aksjomatami Lean korzystają z zadeklarowanej wcześniej tożsamości Andréiefa oraz dokładnych sprawdzeń `native_decide`.

Dla rzędu 33 osobny dowód łączy test parzystości, zgrubny test Schura i testy podpisanej przekątnej Legendre’a: `kernelIntegrationOrder_le_66_at_rank_33`.

W części jeszcze niezweryfikowanej pozostają inne małe rzędy i pasmo 34–311. Żadne z tych twierdzeń nie ustala dokładnego minimum dla rzędu 33.

Twierdzenie zbiorcze `kernelIntegrationOrder_le_two_mul_of_rank_312_to_1311` łączy trzy pasma w jeden wynik dla 1000 kolejnych rzędów.
