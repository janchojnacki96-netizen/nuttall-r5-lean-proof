# D8 — kontrakcja i bloki Cauchy’ego

Baza kodu `9c2e89c39de7f9edc22bcac0a911c28c90be1b59`, plan PR #238 `968c92cada4f54321ea7af586581c687d378d01f`, §9 tekstu `b8a5e821aca448afb6df0efe987ed2c0c1dc8505`. Gałąź `work/deficit-part-i-d-cauchy`. Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Deklaracje

W przestrzeni nazw `Nuttall.DeficitI`:

- `cauchyTrace_eq_zero_of_smallNorm` — dla dowolnej miary μ i zespolonej przestrzeni unormowanej E, jeśli h,g ∈ L²(μ;E), C₋ jest ciągłym operatorem liniowym, h=C₋g, ‖g(x)‖≤δ‖h(x)‖ p.w. oraz ‖C₋‖δ<1, to h=g=0. W zastosowaniu g reprezentuje hΔ. To warunkowy krok homogeniczny.
- `integral_touchingSchurWeight` — dla każdego s>0 całka t⁻¹ᐟ²/(s+t) po t>0 wynosi πs⁻¹ᐟ². Podstawienia t=sx i x=y² redukują ją do całki z pochodnej arctan. Dodatnia wartość gwarantuje całkowalność.
- `oppositeRays_inv_dist_le` — dla dowolnego a, b≥0 i s,t>0 odwrotność odległości punktów (a,b+s), (a,−b−t) nie przekracza 1/(s+t). Także dla dwóch nieograniczonych półprostych stosuje się wspólną wagę Schura. Przy b>0 nie można polegać na całkowalności kwadratu jądra po iloczynie obu półprostych.

## Kontrakt z D5

Dla każdej dopuszczalnej rodziny (q,p,X) oraz 0<ρ≤1 należy wyprowadzić wspólne stałe N,L,M<∞ i c>0, niezależne od q,p,X i ρ. Kontur orientowany ma miarę długości. Wnętrza rozłącznych kawałków pokrywają kontur poza skończonym zbiorem końców.

1. Liczba kawałków ≤N/ρ (w tym dwa pionowe ogony). Krótkie kawałki mają parametry długości s∈(0,ℓ) z ℓ≤Lρ i wybraną orientację. Po przeskalowaniu przez ρ wymagane są jednostajne ograniczenie drugiej pochodnej i dolna granica cięciwy c|s−t|. Zapewniają jednostajną resztę po odjęciu jądra Hilberta na kawałku.
2. Dla **różnych** kawałków ze wspólnym końcem żądamy ‖γ₁(s)−γ₂(t)‖≥c(s+t) w parametrach długości od węzła, na całym bloku. Gdy oba końce są wspólne, trzeba pociąć kawałki lub pracować lokalnie wokół każdego końca. Jednostajny kąt i kontrola zmienności stycznych powinny dać tę nierówność; sam kąt w jednym punkcie nie wystarcza. Przy innych parametrach także |γ′|≤M i dwustronne porównanie miary z długością. W parametrach długości majoranta z normalizacją Cauchy’ego wynosi 1/(2πc(s+t)).
3. Dwa rozłączne kawałki zwarte mają dystans ≥cρ. Dla rozłącznej pary pion–kawałek zwarty wymagane jest to samo oddzielenie oraz dosłowna parametryzacja pionu, dająca całkę po nim z |z−w|⁻² ≤C/ρ jednostajnie po w na kawałku. Obie granice obowiązują również po wymianie źródła i celu.
4. Dwa nieskończone ogony leżą na pionie w przeciwnych kierunkach od rozdzielonych końców. Kąty, dziedziny i orientacje fizycznych śladów należy dopasować przy identyfikacji operatora. Przesunięcie końców na zewnątrz po wycięciu dysków tylko zwiększa odstęp.

## Kompilacja i audyt

Lokalny checkout gałęzi D. Polecenia:

```sh
lake build Nuttall.DeficitISmallNorm Nuttall.DeficitICauchyBlockBounds
lake env lean -j1 --stdin < audit-d8.lean
```

Plik kontrolny w trybie `module` zaczyna się od bezpośrednich importów obu modułów. następnie wykonuje `#check` i `#print axioms` dla każdej z powyższych deklaracji. `Build completed successfully (2855 jobs).` Niezależny import zakończył się kodem 0. LOCAL GREEN. Aksjomaty każdej deklaracji: `propext`, `Classical.choice`, `Quot.sound`. CI niepotwierdzone.

## Otwarte kroki

Najbliższa deklaracja: `touchingBlock_l2_bound` — dla mierzalnego jądra spełniającego |K(s,t)|≤C/(s+t) uzyskać oszacowanie L² przez Cπ, z długościami kawałków obsługiwanymi przez zerowe przedłużenie. Następnie pozostają bloki diagonalne (Hilbert i półidentyczność), rozłączne bloki z częścią zwartą, suma jednostajnych norm oraz wzory brzegowe Plemelja i reprezentacja Cauchy’ego. D5 ma wyprowadzić geometrię, D6–D7 identyfikację śladów i kontrolę skoku. Fizyczne domknięcie D8/D9 pozostaje otwarte.
