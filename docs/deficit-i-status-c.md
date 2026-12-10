# Tor C — D7, model Airy’ego

Gałąź `work/deficit-part-i-c-airy` wychodzi od `9c2e89c39de7f9edc22bcac0a911c28c90be1b59`.
Plan odczytano osobno z [PR #238, rewizja 968c92c](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/968c92cada4f54321ea7af586581c687d378d01f/docs/deficit-part-i-formalization.md).
Wzory pochodzą z [§8 przypiętego manuskryptu](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8a5e821aca448afb6df0efe987ed2c0c1dc8505/papers/deficit-asymptotics/Dowod_deficytu.tex#L411-L473).

## Skoki i wyznacznik

**LOCAL GREEN, zastosowanie do Ai jest warunkowe.** Przestrzeń nazw to `Nuttall.DeficitI.Airy`.
`sectorMatrix_jump` sprawdza równanie `A_plus = A_minus * J` w rozmiarze 2×2 na czterech promieniach przy jednej hipotezie punktowej `c₀+c₁+c₂=0`. Dodatnia oś jest wychodząca, a pozostałe promienie wchodzące. Numeracja sektorów odpowiada kolejności wierszy w §8.

| Promień | Strona minus → plus | Macierz skoku |
|---|---|---|
| 0 | dolny prawy → górny prawy | `!![1,1;0,1]` |
| +2π/3 | górny lewy → górny prawy | `!![1,0;1,1]` |
| π | dolny lewy → górny lewy | `!![0,1;-1,0]` |
| −2π/3 | dolny prawy → dolny lewy | `!![1,0;1,1]` |

`airy_jump` używa `rotated Ai j z = ω^j * Ai (ω^j*z)` i kolumn z wartości i pochodnych. Potrzebuje `Differentiable ℂ Ai` oraz skalarnego związku `∀ z, y₀(z)+y₁(z)+y₂(z)=0`. Związek pochodnych jest **udowodniony** w `airyColumn_connection`. Każda macierz skoku ma bezwarunkowo wyznacznik jeden (`jump_det`). Dla macierzy sektorowych `sectorMatrix_det` wymaga ponadto jednego znormalizowanego wyznacznika `(columns c₀ c₁).det=1` w danym punkcie.

Sprawdzono Mathlib `v4.35.0`, SHA `56a005855ea17e0b0958f73ec801ae140b0a1679`, pliki LimitTwo*/Shift* i historię dostępną na bazie. Wyszukiwanie nie znalazło gotowej Ai. Sprawdzono sygnatury `Stirling.tendsto_stirlingSeq_sqrt_pi` oraz `Nuttall.LimitTwo.Gamma_eq_sectorStirling`. Druga dotyczy Γ dla `0<η≤1`, `w≠0`, `(2η−1)‖w‖≤Re w`. Dla Ai pozostają skonstruowanie całkowitego rozwiązania, normalizacja, wzór połączenia i jednostajne asymptotyki Ai oraz Ai′ na `|arg z|≤2π/3`. Źródła analityczne to [DLMF §9.2](https://dlmf.nist.gov/9.2), [DLMF §9.7, wzory 5 i 6](https://dlmf.nist.gov/9.7#ii) oraz [Deaño–Huybrechs–Kuijlaars, §5](https://arxiv.org/abs/1001.2219).

Log lokalny przy Lean 4.35.0:

```text
$ lake build Nuttall.DeficitIAiryJumps
✔ [2214/2215] Built Nuttall.DeficitIAiryModel
✔ [2215/2215] Built Nuttall.DeficitIAiryJumps
Build completed successfully (2215 jobs).
```

Osobny plik z `import Nuttall.DeficitIAiryJumps`, `#check airy_jump`, `#check sectorMatrix_det` i `#print axioms` dla deklaracji obu modułów przeszedł przez `lake env lean` z kodem 0. `airyColumn_connection`, `sectorMatrix_jump`, `jump_det`, `sectorMatrix_det` i `airy_jump` zależą wyłącznie od `propext, Classical.choice, Quot.sound`. Brak dodatkowych aksjomatów. Niezależny CI dla nowych modułów pozostaje do potwierdzenia.

**Następna deklaracja:** `endpoint_matching_bound` w `Nuttall/DeficitIEndpointMatching.lean`. Z rozkładu modelowego z kontrolą reszty, dolnego oszacowania karty i norm czynników zewnętrznych należy wyprowadzić jednostajny błąd `C/(qρ²)` na obu brzegach okręgu.

## D7 — algebra dopasowania: LOCAL GREEN

`Nuttall.DeficitI.Airy.matching_identity` oraz `endpoint_matching_bound` w `DeficitIEndpointMatching.lean` są sprawdzone. Przy jawnym modelu sektorowym z resztą, dolnej granicy modułu karty i osłonach czynników zewnętrznych otrzymujemy jednostajny błąd `C'/(qρ²)`. Nie dowodzi to jeszcze fizycznych przesłanek Airy ani ukończenia D7.

`lake build Nuttall.DeficitIAiryJumps Nuttall.DeficitIEndpointMatching`: 2540 zadań, kod 0. Oddzielny import, `#check` i `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` dla obu deklaracji. CI niezweryfikowane. Następna deklaracja: `airy_vertical_integral_independent`, następnie różniczkowanie pod całką i równanie Airy’ego, a osobno weryfikacja rzeczywistych założeń dopasowania.
