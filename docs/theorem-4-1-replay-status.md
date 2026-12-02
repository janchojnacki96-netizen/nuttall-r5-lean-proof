# Twierdzenie 4.1: status certyfikatów

- `MiddleParityReplayAll` sprawdza 87 wierszy obliczeń parzystości dla rzędów 33–1311. Dla 33–649 sam test parzystości obejmuje tylko dodatni deficyt.
- `MiddleParityRow.margin_of_check` jest sprawdzonym lematem, który przekształca test w ścisły margines macierzy, przy założeniu zgodności rzędu, odcięcia i deficytu.
- `MiddleSchurCoarseReplayHigh` sprawdza cztery bloki arytmetyczne testu Schura: 568–589, 590–611, 612–635 i 636–649. Wynik obliczeniowy nie jest jeszcze twierdzeniem o znakach wrońskianów. Każdy blok używa własnego sprawdzenia `native_decide`.
- Te deklaracje przeszły sprawdzenie lokalne. Pełny przebieg GitHub Actions dla tego zestawu nie został jeszcze potwierdzony.
