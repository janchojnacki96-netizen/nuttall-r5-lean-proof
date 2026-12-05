# Plan formalizacji preprintu Jana Chojnackiego o hipotezie Nuttalla (wersja 7)

Gałąź robocza: `formalization/preprint`. Źródła: [artykuł EN](../papers/linear-bounds/EN/main.tex), [artykuł PL](../papers/linear-bounds/PL/main.tex), [suplement z danymi](../papers/linear-bounds/certificates.zip). Numery twierdzeń i oznaczenia w tej notatce odnoszą się do wersji 7. Gdy zmienia się tekst pracy, porównaj tezy i zaktualizuj tylko zależne zadania.

## Stan i kolejność pracy

**Aktualizacja z 5 grudnia 2026.** Dla §4.1 Lean sprawdził znaki na całej półosi osobno dla wszystkich rzędów, w tym 32; [raport pokrycia](theorem-4-1-replay-status.md) podaje zakresy i zależności. Wspólna deklaracja i pełny build nadal wymagają odtworzenia. Dla §5 zweryfikowano dokładne odcięcia ogonów dla rzędów 142 i 500 oraz co najmniej 84 z 232 przedziałów pochodnych dla rzędu 500, w tym [złożenie pierwszych 80](../Nuttall/PointWitnessRank500NegativeJetsPrefix80.lean) i [krótszy sprawdzian pozostałych](../Nuttall/PointWitnessRank500NegativeJetShortReplay.lean). Dla rzędu 142 [kompletne świadectwo lokalne](rank-142-local-verification.md) daje m(142)≥197; przenośne odtworzenie i publikacja tej deklaracji są nadal w toku. Najnowszy checkpoint przenośnej siatki jest w osobnej notatce o rzędzie 142. Dla §6.2 sprawdzono iloczyn kanoniczny funkcji ξ nad znacznikami faktycznych zer ζ, skończoną tożsamość dla wyznacznika Toeplitza, oszacowanie nieskończonej reszty Schura, względny błąd skończonego wyznacznika, drugie momenty par liter po zsumowaniu rozłącznych włókien i jawne przejście od oszacowania funkcji zliczającej do drugiego momentu wysokości. Sprawdzono także osobne przejścia do wyznaczników momentów na ścieżkach [Cauchy’ego](../Nuttall/MomentSchurCauchyXiMoment.lean) i [sektorowej](../Nuttall/MomentSectorXiUniform.lean). Te przejścia nadal wymagają wykazania przesłanek dla faktycznych obcięć; nie zastępują końcowych wierszy twierdzenia. Szczegóły: [audyt wersji 7](formalization-audit-v7.md).

| Etap | Zależności | Stan i warunek ukończenia |
|---|---|---|
| B. Istniejące R5 | przypięta rewizja | **Zweryfikowany.** [W5.nuttall_r5](../W5/NuttallR5.lean), rewizja `dfaede6d`, [CI](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45486606898). Ścisłe znaki dla pierwszej całki na całej półosi. Audyt wykazuje 228 aksjomatów obliczeń natywnych obok trzech standardowych. |
| A. Definicje i przejście od wrońskianów do RR | W5.Statement, CentralEvaluationPositivity | **Częściowo.** [ReverseSignRegularity.lean](../Nuttall/ReverseSignRegularity.lean) definiuje słabe RR i m(r) oraz przenosi ścisły test na wyznaczniki jądra dla każdego m. [WronskianObstruction.lean](../Nuttall/WronskianObstruction.lean) wyklucza słabe RR przez zły znak wrońskianu i wyprowadza dolną granicę m(r). Słabe RR zachowuje się przy całkowaniu ogonowym. Ścisłe znaki wrońskianów na otwartej półosi zachowują się przy całkowaniu ogonowym. |
| U. Analityczny dowód dla dużych rzędów, tw. 1.2 | A; U1–U4 poniżej | **Zweryfikowany w Lean.** [AnalyticUpperBound.lean](../Nuttall/AnalyticUpperBound.lean) dowodzi istnienia skutecznego poziomu dla każdego r oraz m(r)≤2r dla dostatecznie dużych r, w słabej konwencji z preprintu. |
| F. Jawna granica 2r dla wszystkich r, tw. 4.1 | U, wspólny checker, §2.4 i dod. A | **Wszystkie zakresy zweryfikowano osobno.** Lean potwierdził ścisłe znaki na całej półosi przy 2r całkowaniach, również dla ostatniego brakującego [rzędu 32](../Nuttall/CenteredRank32OrderGridClosure.lean). Pozostała wspólna deklaracja dla dowolnego rzędu oraz pełny build na tej samej rewizji. |
| S. Dokładne minima do 8, tw. 2.1 | A, B, checker, §2.4 | **Zweryfikowane.** Ścisłe znaki na t≥0 do rzędów 4, 7 i 8 odpowiednio dla Φ, Ψ₁ i Ψ₂. Dokładne minima 0 dla 1≤r≤4, 1 dla 5≤r≤7 oraz 2 dla r=8. [CI `2916047`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46154942551/job/141009437162). |
| L. Dolna granica asymptotyczna, tw. 3.1 | A, §3; niezależne od U/F | `eventually_phiOscillationAtRate` i `eventually_kernelIntegrationOrder_lower` zebrane w [PhiOscillationRate.lean](../Nuttall/PhiOscillationRate.lean). **Zweryfikowane.** [CI `61f35e5`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46181185421/job/141090860899). |
| H. Świadkowie 142 i 500, tw. 5.1 i wn. 5.2 | A, checker i dane §5; F dla górnych granic | **Rząd 142 zweryfikowano lokalnie; rząd 500 otwarty.** Ukończyć przenośny replay i publikację rzędu 142 oraz końcowy dowód znaku rzędu 500. |
| D. Wyznaczniki momentów, tw. 6.2 i dod. C | F dla pierwszego wiersza; pozostałe ścieżki z dod. C | **Otwarte.** Sześć wierszy z właściwymi warunkami i progami. |
| K. Wnioski i pierwszy węzeł, wn. 6.1 i tw. 6.3 | L+U dla asymptotyki; osobny dowód dla węzła | **Tw. 6.3 zweryfikowane.** Lokalna zmiana znaku dla każdego nieparzystego r≥3. [CI `6428494`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46157460378/job/141017228454). **Wn. 6.1 zweryfikowany.** [CI `f9b2426`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46181536951/job/141091974331). |
| Z. Audyt końcowy | A–K | **Otwarte.** Zbudować wszystkie eksportowane twierdzenia i wykonać procedurę odbioru poniżej. |

**U1 — zweryfikowana tożsamość różniczkowa.** [`Nuttall.twice_phi_eq_neg_deriv_add`](../Nuttall/ThetaAuxiliary.lean) dowodzi 2Φ = −(g′+g) dla każdego t∈ℝ. Dowód przechodzi do całego szeregu przez lokalną sumowalną majorantę gaussowską. [CI commita `5993a9b`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45968883067) pokazuje trzy standardowe aksjomaty Lean i odtworzenie modułów z częściowego cache zapisanego po [poprzednim błędzie](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45968606192).

**U1 — zweryfikowana pierwsza całka ogonowa.** Deklaracja [`Nuttall.twice_psi_one_eq_auxiliary_sub_tail`](../Nuttall/ThetaAuxiliaryIntegral.lean) dowodzi 2Ψ₁(t) = g(t) − ∫ₜ^∞ g(s) ds dla t≥0. Moduł dowodzi 0≤g≤Φ na tej półosi, całkowalności g i ograniczenia g(t)≤g(0)exp(−t). [CI commita `3120b85`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45969867996) pokazuje trzy standardowe aksjomaty oraz odtworzenie cache z pierwszej próby budowy.

**U1 — zweryfikowane dowolne iteracje.** [`Nuttall.twice_psi_succ_eq_auxiliary_iterate_sub`](../Nuttall/TailIteration.lean) dowodzi 2Ψⱼ₊₁(t) = bⱼᵍ(t) − bⱼ₊₁ᵍ(t) dla każdego j∈ℕ i t≥0. Teorematy `tailIterate_auxiliary_integrableOn` i `psi_integrableOn` zapewniają całkowalność od każdego rzeczywistego t. [CI commita `69b616a`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45970770365) potwierdziło trzy standardowe aksjomaty Lean oraz odtworzenie częściowego cache.

**U1 — pochodne i wpisy wrońskianu zweryfikowane.** [`Nuttall.iteratedDeriv_psi` i `Nuttall.wronskian_psi_eq_det`](../Nuttall/PsiDerivatives.lean) dowodzą wzoru na k-tą pochodną Ψₘ dla k≤m na ℝ oraz zapisują cały wrońskian w całkach ogonowych dla 2(p−1)≤m. `tailIntegral_hasDerivAt` jest wspólnym lematem dla Ψ i iteracji g. [CI commita `0abde4c`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45971749592) potwierdziło trzy standardowe aksjomaty obu deklaracji i odtworzenie częściowego cache.

**U1 — podpisany wyznacznik zweryfikowany.** [`Nuttall.signed_wronskian_psi_eq_tail_det`](../Nuttall/SignedTailDeterminant.lean) daje εₚWₚ(Ψₘ;t) = det[Ψ_{m−(p−1)+i−j}(t)] dla 2(p−1)≤m i t∈ℝ. Dowód wylicza znak odwrócenia z liczby inwersji, usuwa przez parę skalowań znaki wpisów i uzasadnia indeksy w ℕ. [CI commita `667cfcd`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45972673587) potwierdza trzy standardowe aksjomaty i odtworzenie częściowego cache.

**U1 — postać momentowa zweryfikowana.** Deklaracja [`Nuttall.tailIterate_auxiliary_eq_moment`](../Nuttall/TailMoments.lean) dowodzi dla każdego j∈ℕ i t≥0, że bⱼ₊₁ᵍ(t) jest całką z (s−t)ʲ g(s) na [t,∞) podzieloną przez j!. Moduł sprawdza całkowalność funkcji na obszarze t≤u≤s i stosuje Fubiniego w kroku indukcji. [CI commita `16acdc0`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45973785279) potwierdza trzy standardowe aksjomaty i odtworzenie częściowego cache.

**U1 — wyznacznik momentowy zweryfikowany.** [`Nuttall.twice_psi_succ_succ_eq_weighted_moment`](../Nuttall/TailMoments.lean) łączy dwa momenty w jedną całkę z różnicą wag. [`Nuttall.twice_pow_signed_wronskian_eq_moment_det`](../Nuttall/WeightedMomentDeterminant.lean) zastępuje wszystkie wpisy podpisanego wyznacznika tymi całkami i rozlicza skalar 2ᵖ. Warunki to 2p≤m i t≥0, więc wynik obejmuje m=2r, p≤r z §4.1. [CI commita `4025de3`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45974858966) potwierdza trzy standardowe aksjomaty obu twierdzeń oraz odtworzenie częściowego cache.

**U1 — rachunek wag i pochodnych składników zweryfikowany.** [`Nuttall.iteratedDeriv_tailMomentWeight_zero`](../Nuttall/MomentWeightCalculus.lean) daje zerowy wyraz brzegowy przy s=t dla każdej pochodnej o rzędzie mniejszym od indeksu wagi. Ten sam moduł identyfikuje k-tą pochodną z wagą o indeksie obniżonym o k. [`Nuttall.iteratedDeriv_auxiliarySummand`](../Nuttall/AuxiliaryDerivativePolynomials.lean) dowodzi dla wszystkich j,n i t∈ℝ wzoru na pochodną gₙ z wielomianem Pⱼ, gdzie P₀=1 i Pⱼ₊₁=(4x−5)Pⱼ−4xPⱼ′. [CI commita `aca9b39`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45975913101) potwierdza trzy standardowe aksjomaty obu twierdzeń i odtworzenie częściowego cache.

### Dziesięć zweryfikowanych kroków U1

Wszystkie pozycje sprawdzono w `lake build Nuttall` dla commita `68dc9c5`. [Zielony przebieg i audyt aksjomatów](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45977797685/job/140433808089)

| Krok | Deklaracja | Formalny wynik |
|---|---|---|
| 1 | [`auxiliaryWeightedSummand_summable`](../Nuttall/AuxiliarySeries.lean) | Sumowalność szeregu gₙP(xₙ) dla każdego wielomianu P, z lokalnie jednostajną majorantą gaussowską. |
| 2 | [`iteratedDeriv_auxiliaryTheta`](../Nuttall/AuxiliarySeries.lean) | Różniczkowanie całego szeregu g wyraz po wyrazie w każdym rzędzie i dla każdego t∈ℝ. |
| 3 | [`auxiliaryWeightedSeries_decay`](../Nuttall/AuxiliarySeries.lean) | Dla każdego P istnieje stała C≥0 ograniczająca normę szeregu przez Cexp(−t) dla t≥0. |
| 4 | [`weight_mul_signedJet_integrable` i `weight_mul_signedJet_tendsto_zero`](../Nuttall/TailIntegrationByParts.lean) | Iloczyny wag i pochodnych są całkowalne na [t,∞) i zanikają w nieskończoności. |
| 5 | [`integral_weight_signedJet_succ`](../Nuttall/TailIntegrationByParts.lean) | Pojedyncze całkowanie przez części. Oba wyrazy brzegowe znikają. |
| 6 | [`integral_weight_signedJet`](../Nuttall/TailIntegrationByParts.lean) | Powtórzenie całkowania przez części j razy przy j≤k dla wagi indeksu k. |
| 7 | [`twice_pow_signed_wronskian_eq_separated_moments`](../Nuttall/TailIntegrationByParts.lean) | Wiersz wyznacza wagę, a kolumna rząd pochodnej w każdym wpisie podpisanego wyznacznika przy m≥2p. |
| 8 | [`auxiliaryDerivativePolynomial_degree_coeff`](../Nuttall/AuxiliaryVandermonde.lean) | Wielomian pochodnej ma stopień ≤j, a współczynnik przy xʲ wynosi 4ʲ. |
| 9 | [`det_auxiliary_weighted_summands`](../Nuttall/AuxiliaryVandermonde.lean) | Dla ustalonej krotki indeksów wyznacznik sprowadza się do Vandermonde’a, iloczynu składników gₙ i iloczynu współczynników 4ʲ. |
| 10 | [`signed_wronskian_eq_andreief_integral`](../Nuttall/ThetaAndreief.lean) | Pierwsza reprezentacja całką wielokrotną. Lean sprawdza całkowalność wszystkich par wag i pochodnych oraz czynnik p!2ᵖ. |

Kroki 1–9 zależą od trzech standardowych aksjomatów Lean. Krok 10 korzysta dodatkowo z klasycznej tożsamości Andréiefa, zadeklarowanej w [module literatury](../Nuttall/Literature/Andreief.lean). CI wykorzystało częściowy cache z poprzedniego przebiegu. Błędy dotyczyły sposobu zapisania iloczynów i granic funkcji w Lean.

### Przesunięcie i rozwinięcie całki — dziesięć zweryfikowanych kroków

Cały moduł `Nuttall` przeszedł kompilację commita `d56f9b4`. Równolegle z CI opracowano algebrę przesunięcia, translację miary oraz rozwinięcie wyznaczników. Weryfikacja przyrostowa korzysta z lokalnych plików Mathlib i cache projektu w CI. Nowe lematy analityczne i algebraiczne używają standardowych aksjomatów Lean, a granica całek wielokrotnych korzysta także z przyjętej wcześniej tożsamości Andréiefa. [Zielone CI i audyt](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45981321293/job/140445649368)

| Krok | Deklaracja lub moduł | Wynik |
|---|---|---|
| 1 | [`thetaKnot_lt_iff` i `auxiliaryCoordinate_shift`](../Nuttall/ShiftedThetaAlgebra.lean) | Warunek aktywności n<exp(2u) i zmiana argumentu theta na X exp(4u). |
| 2 | [`auxiliarySummand_shift`](../Nuttall/ShiftedThetaAlgebra.lean) | Przesunięty składnik daje wagę exp(5u−Xexp(4u)) i czynnik 1/√n. |
| 3 | [`det_auxiliary_summands_shift`](../Nuttall/ShiftedThetaAlgebra.lean) | Vandermonde po zmianie zmiennych i pełny czynnik skalujący pojedynczą krotkę. |
| 4 | [`integral_product_tails_add`](../Nuttall/ProductTailTranslation.lean) | Przesunięcie każdej współrzędnej i odpowiadającej jej granicy całkowania. |
| 5 | [`product_tail_measure_open_eq_closed` i `product_tail_measure_restrict`](../Nuttall/ProductTailTranslation.lean) | Końce przedziałów nie zmieniają miary produktu. Dodatnie dolne granice można wyrazić przez ograniczenie wspólnej miary na ortancie. |
| 6 | [`shiftedMomentTerm_tsum_eq_sum` i `det_shiftedMomentTerm_eq_indicator`](../Nuttall/ShiftedMomentCutoff.lean) | Suma R ma skończoną podporę w każdym punkcie. Warunki aktywności można umieścić w kolumnach wyznacznika. |
| 7 | [`det_sum_columns` i `tendsto_auxiliary_determinant_truncations`](../Nuttall/ThetaDeterminantTruncations.lean) | Rozwinięcie skończonych sum po indeksach i granica punktowa do wyznacznika szeregu. |
| 8 | [`tendsto_weighted_truncated_moment`](../Nuttall/TruncatedMomentConvergence.lean) | Wspólne ograniczenie dominujące oraz przejście do granicy w całce dla każdego wpisu momentowego. |
| 9 | [`integral_truncated_determinants_eq_sum`](../Nuttall/IntegratedThetaTruncations.lean) i [`tendsto_truncated_andreief`](../Nuttall/TruncatedMomentConvergence.lean) | Zamiana skończonej sumy z całką z uzasadnieniem całkowalności oraz granica nieprzesuniętych całek wielokrotnych. |
| 10 | [`integral_fixed_indices_shift`](../Nuttall/ShiftedThetaIntegral.lean) | Dokładna zmiana zmiennych w całce dla każdej krotki dodatnich indeksów, z granicami uᵢ≥aₙᵢ. |

**Następny cel.** Pokaż, że wkład krotek zawierających indeks 0 znika przez zerową kolumnę. Przenieś każdą pozostałą całkę na wspólny ortant uᵢ>0, korzystając z lematu o ograniczeniu miary i wyznacznika z funkcjami charakterystycznymi. Wyłącz skalary wspólne dla wszystkich krotek, a skończoną sumę wstaw w kolumny, uzyskując obcięte R. Dla przejścia do granicy po przesunięciu udowodnij dominację niezależną od obcięcia. Przy u≥0 aktywnych jest najwyżej ⌈exp(2u)⌉ indeksów, a 0≤u−aₙ≤u dla aktywnego n≥1. To daje oszacowanie (wielomian w u)exp(2u), które można połączyć z wykładniczym czynnikiem Vandermonde’a i zanikiem exp(−Xexp(4u)). Wtedy porównaj obie granice i rozlicz p!2ᵖ, uzyskując `eq:anorm`.

## Ścieżka do twierdzeń 1.2 i 4.1

**A — znaczenie tezy.** Słabe RR dotyczy wszystkich rosnących dodatnich węzłów obu zmiennych i wszystkich 1≤p≤r. W Lean m(r) jest infimum poziomów w ℕ∞, więc przy braku skutecznego poziomu wynosi nieskończoność. Wystarczalność ścisłego testu i monotoniczność względem rzędu są sformalizowane poniżej. Słabe RR zachowuje się przy całkowaniu ogonowym i wyklucza ujemny podpisany wrońskian, również w t=0. Ścisły znak wrońskianów na otwartej półosi zachowuje się dzięki `psi_succ_signed_wronskian_pos_on_tail`.

**U1 — pełna normalizacja z §4.1 i przygotowanie U3.** Wszystkie pozycje poniżej przeszły `lake build Nuttall` lokalnie oraz w [CI commita `c8fdbac`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45984688802/job/140457170000). Kroki 7 i 8 korzystają dodatkowo z zarejestrowanego aksjomatu `Literature.andreief`. Pozostałe mają trzy standardowe aksjomaty Lean. Dla 1≤p i 2p≤m przy t≥0 otrzymujemy równanie `eq:anorm` z czynnikiem (Xeᵗ/2)ᵖ(4X)ᵖ⁽ᵖ⁻¹⁾⁄²/p!. Macierz przesuniętych momentów jest transponowana względem zapisu w preprincie, co nie zmienia wyznacznika.

| Krok | Deklaracja | Wynik |
|---|---|---|
| 1 | [`integral_fixed_indices_common_orthant`](../Nuttall/ShiftedThetaOrthant.lean) | Wspólna miara na ortancie, czynniki 1/√n w kolumnach i zerowanie krotek z n=0. |
| 2 | [`shiftedMomentTruncated_eq_of_ge_ceil`](../Nuttall/ShiftedMomentBounds.lean) | Dla każdego węzła od pewnego indeksu przycięta suma jest dokładnie równa pełnej sumie. |
| 3 | [`abs_shiftedMomentTruncated_le` i `abs_shiftedMoment_le`](../Nuttall/ShiftedMomentBounds.lean) | Wspólne ograniczenie 4exp(3u) dla u≥0. |
| 4 | [`tilted_thetaOrthantWeight_le`](../Nuttall/ShiftedMomentBounds.lean) | Waga superwykładnicza po przemnożeniu przez exp(Au) jest ograniczona stałą razy exp(−u). |
| 5 | [`integrable_shiftedOrthant_term` i `integrable_shiftedOrthant`](../Nuttall/ShiftedOrthantConvergence.lean) | Całkowalność bezwzględna ustalonych krotek i całego integrandu, użyteczna także przy kontroli ogona U3. |
| 6 | [`tendsto_shiftedOrthant_integral`](../Nuttall/ShiftedOrthantConvergence.lean) | Zbieżność całek po obcięciu sumy theta, przez twierdzenie o zbieżności zdominowanej. |
| 7 | [`andreief_integral_eq_shifted`](../Nuttall/ShiftedWronskian.lean) | Złożenie skończonych całek po zmianie zmiennych i identyfikacja ich wspólnej granicy. |
| 8 | [`signed_wronskian_eq_shifted_orthant` i `signed_wronskian_pos_iff_shifted_orthant`](../Nuttall/ShiftedWronskian.lean) | Dokładna normalizacja `eq:anorm` i równoważność ścisłej dodatniości. |
| 9 | [`signed_wronskian_order_one_pos`](../Nuttall/FirstWronskian.lean) | Dodatniość w rzędzie 1 dla każdego poziomu całkowania. |
| 10 | [`integral_pos_of_relative_tail`](../Nuttall/RelativeIntegralTail.lean) | Ogólne domknięcie argumentu U3. Po wykazaniu dodatniej masy i nieujemnego znaku na części centralnej wystarczy, żeby masa bezwzględna dopełnienia stanowiła mniej niż połowę całości. |

**U2 — pierwsza redukcja zweryfikowana.** [`iteratedDeriv_shiftedMoment`](../Nuttall/ShiftedMomentDerivatives.lean) używa lokalnie stałego zbioru aktywnych indeksów i identyfikuje pochodną rzędu i z momentem o indeksie niższym o i. [`shiftedMoment_wronskian_reverse_columns`](../Nuttall/ShiftedMomentDerivatives.lean) daje macierz Hankela z wpisem R_{L+k−1−i−j} po odwróceniu kolumn, przy k≤L i poza węzłami. Obie deklaracje zależą od trzech standardowych aksjomatów Lean.

**U2 — rdzeń macierzy przesunięcia.** Dziesięć kroków przeszło `lake build Nuttall` lokalnie i w [CI commita `64f2cdd`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45986552990/job/140463570245). Audyt wykazał tylko trzy standardowe aksjomaty Lean. W zapisie Lean zewnętrzny wielomian ma zmienną w, a jego współczynniki są wielomianami w z. Norma jest euklidesową normą operatorową Mathlib.

| Krok | Deklaracja | Wynik |
|---|---|---|
| 1 | [`bilinearPolynomial_shift`](../Nuttall/ShiftCore.lean) | Zapis postaci 1−wz−d(1−w)(1−z) zgodny z preprintem. |
| 2 | [`coeff_bilinearPolynomial_pow`](../Nuttall/ShiftCore.lean) | Współczynnik przy wⁱ po wyciągnięciu czynnika dwumianowego jest iloczynem dwóch potęg form liniowych w z. |
| 3 | [`shiftCore_zero`](../Nuttall/ShiftCore.lean) | Przy k≤M+1 zachodzi C₀=Jₖ. |
| 4 | [`bilinearCoeff_scale` i `bilinearCoeff_const_mul`](../Nuttall/ShiftCoreScaling.lean) | Podstawienie sw,sz mnoży współczynnik przez sⁱ⁺ʲ, a skalowanie całej formy przez s daje czynnik sᴹ. |
| 5 | [`shiftReflection_mul_transpose`](../Nuttall/ShiftCoreScaling.lean) | Macierz odbicia jest ortogonalna dla 0≤d≤1. |
| 6 | [`shiftCore_eq_scaled_reflectionPower`](../Nuttall/ShiftCoreScaling.lean) | Przy 0≤d<1 wpis C_d jest współczynnikiem potęgi odbicia razy s_d^{M−i−j}. |
| 7 | [`shift_residual_exponent`](../Nuttall/ShiftCoreScaling.lean) | Przy 1≤k≤p≤r wykładnik 2r−p−k znika dokładnie dla p=k=r. |
| 8 | [`shiftReflectionPower_transpose_mul`](../Nuttall/ShiftReflectionOrthogonality.lean) | Ortogonalność pełnej potęgi symetrycznej w bazie z normalizacją dwumianową. |
| 9 | [`norm_shiftReflectionPower_le_one`, `shiftCore_eq_diagonal_mul`, `norm_shiftCore_le_pow`](../Nuttall/ShiftCoreNorm.lean) | Po obcięciu do k współrzędnych dla 0≤d<1 i 2(k−1)≤M otrzymujemy ‖C_d‖≤s_d^{M−2(k−1)}. |
| 10 | [`norm_shiftCore_le_one`](../Nuttall/ShiftCoreNorm.lean) | Oszacowanie ‖C_d‖≤1 przenosi się przez ciągłość na d=1. |

**U2 — poprawka wielomianowa zweryfikowana.** Całe `lake build Nuttall` przeszło lokalnie i w [CI commita `5201466`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45987060820/job/140465274294). Nowe deklaracje zależą tylko od trzech standardowych aksjomatów Lean. [`normalizedShiftCoefficients_geometric_left` i `normalizedShiftCoefficients_geometric_right`](../Nuttall/ShiftGeometricPrefix.lean) identyfikują ucięte szeregi geometryczne z mnożeniem przez U i Uᵀ przy k≤M+1. [`shiftCorrectionMultiplier_clear`](../Nuttall/ShiftCorrection.lean) po usunięciu mianowników wyznacza jawne reszty wielokrotne wᵏ lub zᵏ. [`normalized_shifted_polynomial_with_correction`](../Nuttall/ShiftCorrection.lean) daje A_d=C_d−u/(M+1)(V_dC_d+C_dV_dᵀ) na poziomie współczynników.

**U2 — kongruencja macierzy Hankela zweryfikowana.** Dziesięć kroków przeszło `lake build Nuttall` lokalnie i w [CI commita `e3ea142`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45988911850/job/140471464202). W tych deklaracjach M=L+k−2 jest indeksem w Lean, czyli o jeden mniejszym od indeksu R w preprincie. Warunek 2(k−1)≤M zapewnia prawidłowy indeks każdego wpisu.

| Krok | Deklaracja | Wynik |
|---|---|---|
| 1 | [`shiftHankelBasisTerm_coeff_eq_zero` i `shiftHankelBasisTerm_coeff_diag`](../Nuttall/ShiftHankelBasis.lean) | Współczynniki kolumny wⁱ w wyrazie uᵃ/a! · wᵃ(1−w)^{M−a} znikają dla i<a. Przekątna przed normalizacją to uᵃ/a!. |
| 2 | [`det_shiftHankelBasis_pos`](../Nuttall/ShiftHankelBasis.lean) | Wyznacznik dolnotrójkątnej zmiany bazy jest dodatni przy u>0 i k≤M+1. |
| 3 | [`normalizedShiftCoefficients_hankelPolynomial`](../Nuttall/ShiftHankelBasis.lean) | Ekstrakcja i normalizacja niskich współczynników daje dokładną kongruencję S H Sᵀ. |
| 4 | [`hankelPowerMatrix_coeff`](../Nuttall/ShiftHankelPower.lean) | Rozwinięcie trójmianu, przeliczenie trzech silni i odcięcie wysokich wierszy i kolumn dają dokładnie czynnik uᴹ/M!. |
| 5 | [`ShiftCoeffEq.mul`](../Nuttall/ShiftHankelTruncation.lean) | Równość na bloku współczynników zachowuje się po pomnożeniu przez ten sam wielomian. |
| 6 | [`shiftHankelPolynomial_succ_prefix`](../Nuttall/ShiftHankelTruncation.lean) | Dwa skończone szeregi geometryczne przenoszą bazę z wykładnika M+1 do M na zachowanym bloku. |
| 7 | [`geometricPrefix_shiftForm`](../Nuttall/ShiftHankelTruncation.lean) | Dodatkowa potęga formy daje wcześniej udowodniony mnożnik poprawki po odcięciu reszt wᵏ i zᵏ. |
| 8 | [`shiftHankel_single_congruence`](../Nuttall/ShiftHankelCongruence.lean) | Jeden przesunięty składnik daje A_d z pełnym czynnikiem uᴹ/M!. |
| 9 | [`shiftHankel_congruence` i `shiftedMomentHankel_weighted_det_pos_iff`](../Nuttall/ShiftHankelCongruence.lean) | W macierzy pełnych momentów kongruencja obejmuje wszystkie aktywne indeksy z wagami 1/√n i zachowuje znak wyznacznika z dowolnym wspólnym czynnikiem. |
| 10 | [`shiftedMomentWronskian_pos_iff`](../Nuttall/ShiftedMomentWronskianReduction.lean) | Przy k≤L i u>0 poza węzłami ścisła dodatniość zwykłego wrońskianu odpowiada ścisłej dodatniości wyznacznika sumy A_d z podpisem odwrócenia kolumn. |

**U2 — oszacowanie poza centralnym kwadratem zweryfikowane.** Weryfikacja w tym samym przebiegu CI. [`shiftScale_le_exp_neg` i `abs_shiftCore_le_offCentral`](../Nuttall/ShiftOffCentral.lean) dają s_d≤exp(−d) na [0,1] oraz ograniczenie exp(−d√M/16) na moduł każdego wpisu C_d spoza centralnego kwadratu przy 0≤d<1.

**U2 — oszacowanie współczynnika na okręgu.** Średnia Fouriera i ograniczenie logarytmiczne przeszły powyższy przebieg CI. Pełne oszacowanie współczynnika przeszło `lake build Nuttall` lokalnie i w [CI commita `e0d2ab8`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45989532464/job/140473555677). Audyt wykazał tylko trzy standardowe aksjomaty Lean w nowych deklaracjach. [`norm_polynomialCoeff_le_circleAverage`](../Nuttall/ShiftCircleCoefficient.lean) ogranicza każdy współczynnik zespolonego wielomianu przez średnią modułu na okręgu jednostkowym za pomocą współczynników Fouriera Mathlib. [`shiftCentralLogBound`](../Nuttall/ShiftCentralLogBound.lean) dla −1<x<1 i 0≤j≤M przy M>0 daje logarytmiczne ograniczenie 4β²/M−Mx²/16, gdzie β=M/2−j.

[`shiftCentral_circle_product_bound`](../Nuttall/ShiftCentralCircle.lean) formalizuje kwadraty modułów 1±2cd cos θ i przechodzi przez x=±1 przez domknięcie przedziału. [`shiftAngularGaussian_average`](../Nuttall/ShiftAngularGaussian.lean) ogranicza średnią exp(−b cos²θ) przez √π/(2√b), za pomocą symetrii, nierówności `Real.mul_le_sin` i całki gaussowskiej z Mathlib. [`norm_central_shift_polynomialCoeff_le`](../Nuttall/ShiftCentralCoefficient.lean) składa oba kroki z ograniczeniem Fouriera i daje exp(4β²/M)√π/(cd√M) dla M>0, 0≤j≤M, c,d>0 i c²+d²=1.

**U2 — oszacowanie operatorowe `eq:shift` zweryfikowane.** Dziesięć kroków przeszło `lake build Nuttall` lokalnie i w [CI commita `f0f6953`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45990606214/job/140477165192). Audyt nowych deklaracji pokazuje wyłącznie trzy standardowe aksjomaty Lean. Zakres to M>0, 0<d<1 oraz 2(k−1)≤M.

| Krok | Deklaracja | Wynik |
|---|---|---|
| 1 | [`bilinearCoeff_symm`](../Nuttall/ShiftCentralEntry.lean) | Symetria współczynników dwuliniowej formy i jej potęg wynika ze splotu współczynników. |
| 2 | [`shiftReflectionPower_symm_entry`](../Nuttall/ShiftCentralEntry.lean) | Symetria przechodzi przez normalizację dwumianową. |
| 3 | [`choose_monotone_to_half`](../Nuttall/ShiftCentralEntry.lean) | Współczynniki dwumianowe są monotoniczne do środka, więc dla j≤i≤M/2 prefaktor jest najwyżej 1. |
| 4 | [`shiftReflectionPower_entry_formula`](../Nuttall/ShiftCentralEntry.lean) | Dokładny wzór na wpis to prefaktor √(choose M j / choose M i) razy współczynnik wielomianu z poprzedniego kroku U2. |
| 5 | [`exp_small_mul_sqrt_pi_le_two`](../Nuttall/ShiftCentralEntry.lean) | W kwadracie centralnym exp(4β²/M)√π≤2, z jawnymi oszacowaniami exp(1/64) i π. |
| 6 | [`abs_shiftReflectionPower_entry_central`](../Nuttall/ShiftCentralEntry.lean) | Ograniczenie 2/(cd√M) na znormalizowany wpis odbicia w dowolnej kolejności indeksów. |
| 7 | [`norm_matrix_le_sqrt_sum_sq`](../Nuttall/ShiftMatrixEnvelope.lean) | Norma operatorowa jest ograniczona przez normę Frobeniusa, przez nierówność Cauchy'ego–Schwarza w każdym wierszu. |
| 8 | [`norm_matrix_le_of_entry_envelope`](../Nuttall/ShiftMatrixEnvelope.lean) | Ograniczenie b·vᵢvⱼ na moduł wpisu prowadzi do normy ≤b∑vᵢ². |
| 9 | [`shift_geometricWeight_sum_le`](../Nuttall/ShiftMatrixEnvelope.lean) | Suma kwadratów wag jest najwyżej 1/(1−s²). |
| 10 | [`norm_shiftCore_le_eq_shift`](../Nuttall/ShiftOperatorBound.lean) | Rozkład na kwadrat centralny i jego dopełnienie daje oba składniki dokładnej nierówności `eq:shift`. |

**U2 — oszacowanie poprawki zweryfikowane.** Całe `lake build Nuttall` przeszło lokalnie i w [CI commita `2f26cc2`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45992201453/job/140482575455). [`shiftTriangular_entry_le_gaussian`](../Nuttall/ShiftTriangularDecay.lean) ogranicza wpis Uᵢⱼ przez exp(−(i−j)²/N), gdzie N=M+1. [`norm_matrix_le_of_row_col_sum`](../Nuttall/MatrixSchurBound.lean) daje oszacowanie normy przez wspólne ograniczenie nieujemnych sum wierszy i kolumn. [`norm_shiftCorrectionMatrix_le`](../Nuttall/ShiftCorrectionNorm.lean) stosuje półosiową całkę gaussowską i dodatnią przekątną V_d, uzyskując 2‖V_d‖≤1+√(πN). [`norm_correctedShiftCore_sub_le_uniform`](../Nuttall/ShiftCorrectionError.lean) daje ‖A_d−C_d‖≤E‖C_d‖ przy 0≤u≤B, 0<r≤N i 0≤d≤1, z E=B(1/r+√(π/r)).

**U2 — przygotowanie sumy wcześniejszych przesunięć zweryfikowane.** Weryfikacja w tym samym przebiegu CI. [`norm_shiftCore_le_earlierTerms` i `shiftKnot_gap_lower`](../Nuttall/ShiftEarlierTerms.lean) upraszczają mianownik środkowego składnika `eq:shift` do d²√(1−d)√M i ograniczają odstęp od węzła przez (K−n)/(2B exp(2B)) przy n≤K≤exp(2u) i 0<u≤B.

**U2 — rozkład normy względem macierzy znaków zweryfikowany.** Całe `lake build Nuttall` przeszło lokalnie i w [CI commita `0167804`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45992601315/job/140483946709). [`norm_summedCorrectedShiftCore_sub_le_split`](../Nuttall/ShiftCriticalSplit.lean) oddziela n=1, ostatni aktywny indeks K i wcześniejsze dodatnie przesunięcia. Pierwszy wkład ma normę najwyżej E, ostatni najwyżej (1+E)/√2. K=ceil(exp(2u))−1 odtwarza ścisły warunek aktywności również na węźle. Dowód przenosi cały pozostały problem na sumę wcześniejszych norm C_d.

**U2 — przejście od marginesu do znaku zweryfikowane.** CI wykazało wyłącznie trzy standardowe aksjomaty Lean w obu nowych modułach. [`det_pos_of_matrix_norm_sub_one_lt`](../Nuttall/ShiftDeterminantMargin.lean) wykorzystuje odwracalność w kuli jednostkowej oraz ciągłość wyznacznika na odcinku. [`shiftedMomentWronskian_pos_of_norm_margin`](../Nuttall/ShiftDeterminantMargin.lean) stosuje to do J_k. Dla k≤L i u>0 poza węzłami warunek ‖∑ n^{−1/2}A_d−J_k‖<1 daje ścisłą dodatniość zwykłego wrońskianu przesuniętych momentów.

**U2 — suma wcześniejszych przesunięć zweryfikowana.** [CI commita `29449a8`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45995148972/job/140492566662). [`sum_inv_sqrt_succ_le` i `sum_cross_inv_sqrt_le_four`](../Nuttall/ShiftWeightSum.lean) dają teleskopowe oszacowanie przez 2√m oraz dokładną stałą 4 dla sumy ∑_{1≤n<K} 1/√(n(K−n)). [`lastActiveTheta_lt_exp` i `thetaKnot_two_div_le`](../Nuttall/ShiftEarlierSum.lean) zapewniają K<exp(2u) oraz d≥a₂/B dla n≥2. [`norm_earlier_shift_sum_le`](../Nuttall/ShiftEarlierSum.lean) składa te fakty z `eq:shift` i dolną granicą 1−d. Wynik ma jawny majorant `shiftEarlierError`, jednostajny dla 0<u≤B i właściwych wymiarów. [`eventually_shiftCriticalCutoff_bounds`](../Nuttall/ShiftCriticalCutoff.lean) dowodzi dla dokładnego B z pracy, że w końcu B≤r^{1/32} i exp B≤r^{3/8}.

**U2 — jednostajny margines bloku krytycznego zweryfikowany.** Całe `lake build Nuttall` przeszło lokalnie oraz w [CI commita `e2685f3`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45995805793/job/140494778256). Poniższe kroki kończą część asymptotyczną lematu `lem:critical`.

| Krok | Deklaracja | Wynik |
|---|---|---|
| 1 | [`sum_inv_sqrt_succ_le`](../Nuttall/ShiftWeightSum.lean) | Teleskopowanie daje sumę do m ograniczoną przez 2√m. |
| 2 | [`sum_cross_inv_sqrt_le_four`](../Nuttall/ShiftWeightSum.lean) | Podział przy K/2 i odbicie drugiej połowy dają dokładne ograniczenie przez 4. |
| 3 | [`lastActiveTheta_lt_exp`, `thetaKnot_two_div_le`](../Nuttall/ShiftEarlierSum.lean) | Ścisłe K<exp(2u) i dodatnie d≥a₂/B dla wcześniejszych n≥2. |
| 4 | [`norm_earlier_shift_sum_le`](../Nuttall/ShiftEarlierSum.lean) | Jawny majorant sumy wcześniejszych przesunięć dla wszystkich 0<u≤B. |
| 5 | [`norm_summedCorrectedShiftCore_sub_le_explicit`](../Nuttall/ShiftEarlierSum.lean) | Oszacowanie całej odległości od J_k dla danego skończonego rzędu. |
| 6 | [`eventually_shiftCriticalCutoff_bounds`](../Nuttall/ShiftCriticalCutoff.lean) | Dla dokładnego B z §4.1 zachodzi ostatecznie B≤r^{1/32} i exp B≤r^{3/8}. |
| 7 | [`eventually_earlier_shift_sum_le`](../Nuttall/ShiftCriticalAsymptotic.lean) | Dwa składniki majorantu dążą do zera jednostajnie dla M≥r−1, k≤r i 0<u≤B. |
| 8 | [`eventually_shiftCorrection_budget_le`](../Nuttall/ShiftCriticalMargin.lean) | Budżet poprawki E jest ograniczony przez (1+√π)r^{−15/32} dla dostatecznie dużych r. |
| 9 | [`eventually_shiftCriticalMargin`](../Nuttall/ShiftCriticalMargin.lean) | Dla każdego ε>0 istnieje wspólny próg, od którego odległość od J_k jest najwyżej 1/√2+ε dla wszystkich dopuszczalnych p, k i u. |
| 10 | [`eventually_shiftedMomentWronskian_pos`](../Nuttall/ShiftCriticalMargin.lean) | Wybór ε=1/8 daje dodatniość wszystkich początkowych wrońskianów przesuniętych momentów poza węzłami, dla 1≤k≤p≤r i 0<u≤B. |

**U3 — ciągłość momentów zweryfikowana.** Ten sam przebieg CI. [`continuous_shiftedMoment_succ`](../Nuttall/ShiftedMomentContinuity.lean) dowodzi ciągłości wszystkich dodatnich indeksów Lean na całej prostej, również w węzłach, przez lokalną równość ze skończoną sumą.

**U3 — pochodne i znak w węzłach zweryfikowane.** Całe `lake build Nuttall` przeszło lokalnie i w [CI commita `27b366e`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45996553594/job/140497272292). [`iteratedDeriv_shiftedMoment_of_lt`](../Nuttall/ShiftedMomentKnotDerivative.lean) daje regułę pochodnej na całej prostej aż do dodatniego indeksu momentu. [`eventually_initialShiftedMomentWronskian_pos`](../Nuttall/ShiftedMomentWronskianAtKnots.lean) daje ścisłą dodatniość dla k<p na całym 0<u≤B, także w węzłach. Margines działa w węźle bezpośrednio dzięki globalnej regule pochodnych i kongruencji Hankela.

**U3 — redukcja wyznacznika ewaluacji zweryfikowana.** Zbudowano lokalnie i w [CI commita `cc28bb6`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45998126012/job/140502591692).

| Krok | Deklaracja | Wynik |
|---|---|---|
| 1 | [`det_eval_eq_prod_mul_det_differences`](../Nuttall/EvaluationDeterminant.lean) | Normalizacja przez wartości pierwszej funkcji i odejmowanie sąsiednich wierszy redukują rozmiar macierzy o jeden. |
| 2 | [`det_integral_rows`, `integrable_evaluation_det`](../Nuttall/EvaluationDeterminant.lean) | Rozwinięcie permutacyjne i Fubini zamieniają wyznacznik całek w całkę z wyznacznika i dowodzą jego całkowalności. |
| 3 | [`det_eval_eq_prod_mul_integral_deriv`](../Nuttall/EvaluationDeterminant.lean) | Twierdzenie podstawowe dla absolutnie ciągłych ilorazów daje dokładną formułę z §4.1. |
| 4 | [`strictMono_of_adjacent_Ioc`, `integral_adjacent_Ioc_pos`](../Nuttall/EvaluationDeterminant.lean) | Punkty z kolejnych przedziałów są ściśle uporządkowane. Przeliczalne wyłączenia w każdej współrzędnej zachowują dodatniość całki. |
| 5 | [`det_eval_pos_of_reduced`](../Nuttall/EvaluationDeterminant.lean) | Jeśli wyznacznik rodziny zredukowanej jest dodatni poza zbiorem wyjątków, dodatni jest także wyznacznik wyjściowy. |
| 6 | [`familyWronskian_mul_left`](../Nuttall/WronskianReduction.lean) | Wspólny czynnik działa na macierz pochodnych przez dolną macierz trójkątną. |
| 7 | [`familyWronskian_eq_pow_mul_reduced`](../Nuttall/WronskianReduction.lean) | Wrońskian pochodnych ilorazów ma właściwy znak dzięki dokładnej tożsamości z potęgą pierwszej funkcji. |
| 8 | [`contDiffAt_shiftedMoment_off_knots`, `contDiff_shiftedMoment_of_lt`](../Nuttall/ShiftedMomentRegularity.lean) | Momenty są gładkie poza węzłami. Pochodne z dodatnim indeksem momentu są ciągłe również na węzłach. |
| 9 | [`locallyLipschitz_shiftedMoment_succ`, `absolutelyContinuousOnInterval_iteratedDeriv_shiftedMoment`](../Nuttall/ShiftedMomentRegularity.lean) | Dodatnie indeksy dają lokalną lipschitzowskość, stąd absolutną ciągłość na każdym zwartym przedziale. |
| 10 | [`eventually_lastShiftedMomentWronskian_pos_ae`](../Nuttall/ShiftedMomentRegularity.lean) | Ostatni wrońskian jest dodatni prawie wszędzie na przedziale centralnym. |

**U3 — dodatniość centralnego wyznacznika zweryfikowana.** Pełne `lake build Nuttall` przeszło lokalnie i w [CI commita `3905d5d`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45999491781/job/140507185278). [`locallyLipschitzOn_iteratedDeriv_div`](../Nuttall/LocalJetRegularity.lean) zachowuje lokalną lipschitzowskość pochodnych ilorazu, gdy mianownik jest niezerowy. [`det_eval_pos_of_familyWronskians`](../Nuttall/CentralEvaluationPositivity.lean) składa redukcje indukcyjnie z zachowaniem znaku wrońskianów i przeliczalnego zbioru wyjątków na ostatnim poziomie. [`eventually_shiftedMoment_evaluation_det_pos`](../Nuttall/ShiftedMomentEvaluationPositivity.lean) stosuje to do przesuniętych momentów jednocześnie dla wszystkich (1≤p≤r) i dowolnych ściśle uporządkowanych punktów w (0,B), również gdy punkt wypada na węźle theta. Dla p=1 znak w węźle wynika bezpośrednio z marginesu i warunku (k<2r-p).

**U3 — współczynnik oszacowania ogona zweryfikowany.** Ten sam przebieg CI. [`shiftRelativeTailRatio_mul_lt_quarter`](../Nuttall/ShiftRelativeTailRatio.lean) dowodzi pη<1/4 już dla r≥4, p≤r oraz X≥π. Stała `shiftRelativeTailRatio` jest dokładną formułą η z §4.1. Ta deklaracja sprawdza wielkość współczynnika. Zastosowanie go do całki wymaga jeszcze dowodu względnego oszacowania przekroju.

**U3 — znak podcałkowy i redukcja do oszacowania ogona zweryfikowane.** [CI commita `945fc52`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46000602967/job/140510960226) zbudowało cały moduł `Nuttall`. Redukcja do wrońskianu korzysta z odnotowanej wcześniej tożsamości Andréiefa. [`eventually_shiftedOrthantIntegrand_central_sign`](../Nuttall/CentralOrthantSign.lean) przenosi dodatniość na podcałkową funkcję z §4.1. Na dowolnej permutacji znak obu wyznaczników zmienia się tak samo, a przy zderzeniu węzłów iloczyn znika. [`eventually_signRegularWronskians_two_mul_of_shiftRelativeTailRatio`](../Nuttall/CentralOrthantMass.lean) wykazuje dodatnią masę na uporządkowanym prostokącie w sześcianie i łączy ją z tożsamością Andréiefa. Warunkiem pozostaje jedna nierówność: masa bezwzględna dopełnienia sześcianu jest najwyżej pη razy całkowitą masą bezwzględną.

**U3 — wielomian w centralnym przekroju zweryfikowany.** Ten sam przebieg CI. [`shiftedMoment_linearCombination_eq_polynomial`](../Nuttall/ShiftCentralSlicePolynomial.lean) redukuje kombinację momentów na (0,1/4] do u^{L−1} razy wielomian stopnia ≤p, bo aktywny pozostaje tylko pierwszy składnik theta. [`abs_le_abs_shiftCentralSlicePolynomial_coeff_of_max`](../Nuttall/ShiftCentralSlicePolynomial.lean) daje współczynnik o module co najmniej F przy L≥2, z indeksem maksymalnego znormalizowanego współczynnika.

**U3 — Fubini i dolne ograniczenie wielomianu poza otoczeniami pierwiastków zweryfikowane.** [CI commita `bcf28f4`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46002397295/job/140517086640). [`integral_coordinate_compl_le_of_slice`, `integral_pi_compl_le_of_slices`](../Nuttall/OrthantSliceBound.lean) wydzielają współrzędną i sumują oszacowania dla dopełnienia sześcianu. [`integral_shiftedOrthant_compl_le_of_slices`](../Nuttall/ShiftedOrthantSliceBound.lean) stosuje tę redukcję do całki z §4.1 i pomija punkt brzegowy B przez zerową miarę singletonu. [`coeff_norm_mul_pow_le_eval_norm`, `relative_root_separation`](../Nuttall/ShiftSliceRootBound.lean) wykorzystują faktoryzację nad ℂ z Mathlib i dają dolną granicę wartości wielomianu na podstawie współczynnika i względnej odległości od pierwiastków.

**U3 — przekrój i dopełnienie sześcianu.** Kroki 1–5 sprawdzono w CI powyżej. Kroki 6–10 przeszły w [CI commita `5f579f6`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46003761683/job/140521661243).

| Krok | Deklaracja | Wynik |
|---|---|---|
| 1 | [`integral_coordinate_compl_le_of_slice`](../Nuttall/OrthantSliceBound.lean) | Fubini przenosi oszacowanie przekroju na obszar z jedną współrzędną poza przedziałem. |
| 2 | [`integral_pi_compl_le_of_slices`](../Nuttall/OrthantSliceBound.lean) | Suma wskaźników pokrywa dopełnienie sześcianu i daje mnożnik p. |
| 3 | [`integral_shiftedOrthant_compl_le_of_slices`](../Nuttall/ShiftedOrthantSliceBound.lean) | Redukcja dla właściwej całki używa otwartych półprostych i rozlicza punkt B. |
| 4 | [`coeff_norm_mul_pow_le_eval_norm`](../Nuttall/ShiftSliceRootBound.lean) | Z faktoryzacji przez pierwiastki uzyskujemy dolną granicę wartości wielomianu. |
| 5 | [`relative_root_separation`](../Nuttall/ShiftSliceRootBound.lean) | Odstęp δ od części rzeczywistej pierwiastka daje znormalizowany odstęp δ/3. |
| 6 | [`separated_exp_four_sub_lower`, `abs_exp_four_sub_le`](../Nuttall/ShiftSliceGeometry.lean) | Dolna i górna granica znormalizowanych czynników Vandermonde'a. |
| 7 | [`shiftSliceGoodSet_volume_lower`](../Nuttall/ShiftSliceGeometry.lean) | Po wyłączeniach w przedziale [1/8,1/4] pozostaje objętość co najmniej 1/16. |
| 8 | [`shiftSlice_central_mass_lower`](../Nuttall/ShiftSliceCentralLower.lean) | Z dokładnymi stałymi uzyskano dolną granicę całki z modułu przekroju. |
| 9 | [`abs_shiftedMoment_linearCombination_le_envelope`](../Nuttall/ShiftSliceMomentUpper.lean) | Suma aktywnych wag jest ≤2exp(u). Na całej półosi otrzymujemy wielomianową majorantę kombinacji momentów. |
| 10 | [`exp_four_gamma_envelope`](../Nuttall/ShiftSliceGamma.lean) | Podstawienie y=exp(4u) i całka Eulera dają całkowalność majoranty oraz granicę m!. |

**U3 — pełne oszacowanie względne zweryfikowane.** Pełna kompilacja lokalna oraz [CI commita `96dce6e`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46004454682/job/140523990682) zakończyły się sukcesem. [`abs_shiftedOrthantIntegrand_insertNth`](../Nuttall/ShiftSliceFactorization.lean) wydziela kolumnę momentów z kofaktorami, zależne czynniki Vandermonde'a i wagę wolnej współrzędnej. [`shiftSlice_tail_mass_upper`](../Nuttall/ShiftSliceTailUpper.lean) całkuje górną majorantę poza B z dokładną stałą z §4.1. [`shiftSlice_relative_tail_le`](../Nuttall/ShiftRelativeTailProof.lean) porównuje górną i dolną granicę bez dzielenia przez skalę kofaktorów. Stąd Fubini i suma po współrzędnych dają koszt dopełnienia sześcianu najwyżej pη razy całkowita masa bezwzględna.

**U4 — ścisłe znaki wrońskianów zweryfikowane.** Ten sam przebieg CI. [`eventually_signRegularWronskians_two_mul` i `exists_level_signRegularWronskians`](../Nuttall/ShiftRelativeTailProof.lean) dowodzą odpowiednio, że dla wszystkich dostatecznie dużych r poziom 2r przechodzi ścisły test, i że każdy zadany r≥1 ma pewien skuteczny poziom dla tego testu. Audyt ścieżki używa trzech standardowych aksjomatów Lean oraz wcześniej przyjętej tożsamości Andréiefa.

**A/U — kryterium jądrowe i twierdzenie 1.2.** Pełny `lake build Nuttall` przeszedł w [CI commita `6e210de`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46008815492/job/140538728785). Kryterium jądrowe używa wyłącznie standardowych aksjomatów Lean. Końcowy wynik analityczny zależy także od wcześniej przyjętej tożsamości Andréiefa.

| Krok | Deklaracja | Wynik |
|---|---|---|
| 1 | [`contDiff_auxiliaryTheta`](../Nuttall/PsiSmoothness.lean) | Każda pochodna pomocniczego szeregu theta jest różniczkowalna na ℝ. |
| 2 | [`contDiff_phi`, `contDiff_psi`](../Nuttall/PsiSmoothness.lean) | Φ i wszystkie iterowane całki Ψₘ są gładkie, także dla m=0 i m=1. |
| 3 | [`det_alternating_columns`](../Nuttall/SignedKernelCriterion.lean) | Iloczyn znaków kolumn daje dokładny znak (−1)^{p(p−1)/2}. |
| 4 | [`det_eval_pos_of_contDiff_family`](../Nuttall/SignedKernelCriterion.lean) | Na dodatniej półosi stosujemy kryterium jednowymiarowe z pustym zbiorem wyłączeń. |
| 5 | [`signed_derivative_evaluation_pos`](../Nuttall/SignedKernelCriterion.lean) | Pierwsza aplikacja daje znak macierzy kolejnych pochodnych w przesuniętych rosnących punktach. |
| 6 | [`signed_kernel_evaluation_pos`](../Nuttall/SignedKernelCriterion.lean) | Druga aplikacja daje ścisły znak jądra dla obu rodzin punktów. |
| 7 | [`signRegularWronskians.strictReverseSignRegular`](../Nuttall/ReverseSignRegularity.lean) | Kryterium działa dla każdego poziomu Ψₘ i każdego badanego rzędu. |
| 8 | [`kernelIntegrationOrder`, `kernelIntegrationOrder_mono`, `kernelIntegrationOrder_attained_of_exists`](../Nuttall/ReverseSignRegularity.lean) | Definicja m(r) używa słabych znaków, a minimum jest monotoniczne względem r. Przy istnieniu skutecznego poziomu infimum jest osiągane. |
| 9 | [`exists_reverseSignRegular_psi`, `kernelIntegrationOrder_attained`](../Nuttall/AnalyticUpperBound.lean) | Każdy r ma skuteczny poziom, a m(r) jest skończone i osiągane. |
| 10 | [`eventually_strictReverseSignRegular_psi_two_mul`, `eventually_kernelIntegrationOrder_le_two_mul`](../Nuttall/AnalyticUpperBound.lean) | Dla dostatecznie dużych r poziom 2r daje ścisły znak wszystkich minorów i stąd m(r)≤2r. |

[`kernelIntegrationOrder_five_le_one_of_mainClaim`](../Nuttall/ReverseSignRegularity.lean) wiąże wynik istniejącego certyfikatu W5 z nową definicją. Przyjmuje `W5.MainClaim` jako hipotezę, dzięki czemu kompilacja analitycznej gałęzi pomija ciężkie obliczenia z `W5.NuttallR5`. Specjalizacja daje stronę górną m(5)≤1.

**A — zły znak wrońskianu i zachowanie słabego RR.** Pełny `lake build Nuttall` przeszedł w [CI commita `e382998`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46011982462/job/140549533135). Oba dowody i wynik o dolnej granicy używają tylko standardowych aksjomatów Lean.

| Krok | Deklaracja lub argument | Wynik |
|---|---|---|
| 1 | Macierz Newtona w [ForwardDifferenceKernel.lean](../Nuttall/ForwardDifferenceKernel.lean) | Macierz jest dolnotrójkątna z jedynkami na przekątnej, więc jej wyznacznik wynosi jeden. |
| 2 | `det_kernelGrid_eq_det_forwardDiff` | Przejście od wartości na siatce do różnic skończonych w obu zmiennych zachowuje wyznacznik. |
| 3 | `det_forwardDiff_eq_scaled` | Normalizacja różnic zmienia wyznacznik o dodatni czynnik dla dodatniego kroku siatki. |
| 4 | Rozwinięcie Taylora w [ForwardDifferenceLimit.lean](../Nuttall/ForwardDifferenceLimit.lean) | Różnica rzędu k usuwa potęgi stopnia poniżej k i mnoży składnik stopnia k przez k!. |
| 5 | `tendsto_normalized_fwdDiff` | Każda znormalizowana różnica zbiega do odpowiedniej pochodnej. |
| 6 | [`signed_wronskian_nonneg_of_reverseSignRegular`](../Nuttall/WronskianObstruction.lean) | Granica wyznaczników daje słaby znak wrońskianu dla t>0, a ciągłość rozszerza go na t=0. |
| 7 | `not_reverseSignRegular_psi_of_negative_wronskian` | Świadek o ujemnym podpisanym wrońskianie wyklucza RR na badanym poziomie. |
| 8 | [`det_tail_eq_integral_on_ordered_partition`](../Nuttall/KernelTailPersistence.lean) | Sąsiednie różnice wierszy zmieniają całki ogonowe w całki na rozłącznych, uporządkowanych przedziałach. |
| 9 | `reverseSignRegular.psi_succ`, `reverseSignRegular.psi_of_le` | Słabe RR przechodzi na każdy wyższy poziom całkowania. |
| 10 | `kernelIntegrationOrder_succ_le_of_negative_wronskian`, `kernelIntegrationOrder_five_eq_one_of_witnesses` | Ujemny podpisany wrońskian na poziomie m wymusza m(r)≥m+1. Dla r=5 deklaracja łączy certyfikat górny i ujemnego świadka dla Φ w t=0. |

**S — świadek (W_5(\Phi;0)<0) i dokładne minimum.** Pełne [CI `feed50c`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46182266696/job/141094279384) potwierdziło kompilację i audyt. Szybki cel `lake build Nuttall.FiveIntegrationOrder` sprawdza samodzielny dowód dolnej granicy. Osobny cel `lake build W5.NuttallR5IntegrationOrder` dołącza istniejący dowód dodatniości pierwszej całki na całej półosi. Standardowe CI sprawdza nowy świadek i twierdzenie składające oba kierunki dla założenia `W5.MainClaim`. Pełne odtworzenie osobnego celu korzysta z tego samego kodu `W5.nuttall_r5`, zweryfikowanego wcześniej w rewizji `dfaede6d`, wraz z jego dotychczasowymi założeniami o obliczeniach natywnych. W razie zimnego cache można użyć sześciu [artefaktów odtworzenia](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45453506606), jeśli źródła w archiwach i wersja Lean są zgodne.

| Krok | Deklaracja | Wynik |
|---|---|---|
| 1 | [`iteratedDeriv_phi_eq_auxiliary`](../Nuttall/PhiJetSeries.lean) | Pochodne Φ wyrażają się przez dwie sąsiednie pochodne szeregu pomocniczego. |
| 2 | `iteratedDeriv_phi_eq_tsum`, `auxiliaryWeightedSummand_origin` | Wyrażenie w zerze jest szeregiem, którego czynnik gaussowski to potęga e^(−π). |
| 3 | [`coeff_auxiliaryDerivativePolynomial`](../Nuttall/PhiJetCoefficients.lean) | Rekurencja całkowita oblicza rzeczywiste współczynniki wielomianów pochodnych, łącznie z zerami ponad stopniem. |
| 4 | `eval_phiJetPolynomial` | Wystarcza dziesięć współczynników na każdy z dziewięciu potrzebnych rzędów. |
| 5 | [`exp_neg_pi_bounds`](../Nuttall/OriginGaussianBounds.lean) | Taylor i granice π z Mathlib zamykają e^(−π) w przedziale wymiernym. |
| 6 | [`phiOriginTail_abs_le`](../Nuttall/PhiOriginTail.lean) | Od indeksu 8 bezwzględny ogon każdej sumy jest najwyżej 10⁻¹². |
| 7 | [`phiOriginJet_bounds`](../Nuttall/PhiOriginCertificate.lean) | Sprawdzone przedziały dla indeksów 0–7 wraz z ogonem zamykają pochodne Φ rzędu 0–8. |
| 8 | [`determinant_containsReal`, `phiOriginHankelBox_upper`](../Nuttall/OriginWronskianInterval.lean) | Rozwinięcie Laplace’a z dokładnymi końcami wymiernymi ogranicza wyznacznik z góry przez −2111237149457137148. |
| 9 | `phi_origin_wronskian_neg`, [`one_le_kernelIntegrationOrder_of_five_le`](../Nuttall/FiveIntegrationOrder.lean) | Świadek w zerze dowodzi m(r)≥1 dla każdego r≥5. |
| 10 | [`kernelIntegrationOrder_five_eq_one`](../W5/NuttallR5IntegrationOrder.lean) | Istniejący certyfikat dla Ψ₁ domyka górną stronę m(5)=1. |

**S — rząd pierwszy.** [`kernelIntegrationOrder_one_eq_zero`](../Nuttall/FirstIntegrationOrder.lean) przenosi `W5.Phi_pos` na ścisły znak minora 1×1 i wykazuje m(1)=0. Pełny `lake build Nuttall` i audyt trzech standardowych aksjomatów przeszły w [CI commita `0f0ea85`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46015136528/job/140560209577).

**S — rzędy 2–4.** Część analityczna, pierwsza komórka i redukcja do skończonego testu przeszły pełny `lake build Nuttall` w [CI commita `323feeb`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46021816417/job/140583073025). Audyt końcowej implikacji wykazał wyłącznie trzy standardowe aksjomaty Lean. Redukcja miała jedną hipotezę, `phiCompactGridChecked`, którą sprawdzono w osobnych paczkach opisanych poniżej. Obejmuje 51 komórek i cztery podpisane wyznaczniki na każdej. Odtworzenie w Pythonie na dokładnych ułamkach przyjęło wszystkie komórki. Lean zweryfikował osobno wszystkie cztery testy dla pierwszej komórki w `phiCompact_first_cell_pass`. Próba zamknięcia całej koniunkcji jednym obliczeniem jądra Lean została przerwana kodem 137 w lokalnym wykonawcy. Rozwinięcie bezpośrednie w X z suplementu zastępuje w tym zakresie ogólny test Taylora w t. Na [3,16] używamy 51 zamkniętych komórek, zmienionych przez dokładny wariant wymierny. Poza 16 stosujemy dominację wierszową zamiast oszacowania przez zespoloną całkę Gaussa.

| Krok | Deklaracja lub plik | Rola w dowodzie |
|---|---|---|
| 1 | [`phiCompactPolynomial_eq_rows`](../Nuttall/PhiCompactNormalization.lean) | Algebraiczna identyfikacja znormalizowanych współczynników gaussowskich z wierszami działającymi na zwykłe pochodne. |
| 2 | [`phiCompactTerm_summable`](../Nuttall/PhiCompactTransfer.lean) | Przeniesienie znormalizowanego szeregu przez macierz z oryginalnymi pochodnymi i istniejące lemmy o sumowalności. |
| 3 | `phiCompactMatrix_signed_det_pos_iff` | Kongruencja trójkątna przenosi znak na rzeczywisty wrońskian. |
| 4 | [`phiCompactExpBox_containsReal`](../Nuttall/PhiCompactExponential.lean) | Taylor z resztą i zaokrąglenie na zewnątrz pozwalają odzyskać exp(−X) wyłącznie z końców wymiernych. |
| 5 | [`phiCompactTail_abs_le`, `phiCompactFarTail_abs_le`](../Nuttall/PhiCompactTailBound.lean) | Wspólna majoranta geometryczna ogranicza pominiętą część szeregu na przedziale zwartym i na półosi od X=16. |
| 6 | [`phiCompactBlockBox_containsReal`](../Nuttall/PhiCompactInterval.lean) | Trzy niezerowe składniki oraz oszacowanie ogona ograniczają rzeczywiste wpisy znormalizowanej macierzy. |
| 7 | [`phiCompactWronskian_pos`](../Nuttall/PhiCompactCells.lean) | Pokrycie całego [3,16] jest dowodzone w Lean. Wynik używa jawnej hipotezy przejścia skończonych testów. |
| 8 | [`det_pos_of_row_diagonal_margin`](../Nuttall/MatrixRowMargin.lean) | Dodatnia przekątna i ścisła dominacja wierszowa dają dodatni wyznacznik. |
| 9 | [`phiFarWronskian_pos`](../Nuttall/PhiFarSign.lean) | Pierwszy składnik i jednolity błąd szeregu spełniają test na X≥16. |
| 10 | [`kernelIntegrationOrder_eq_zero_of_le_four_of_compact_check`](../Nuttall/ZeroIntegrationOrder.lean) | Oba zakresy oraz kryterium jądrowe składają się w wynik dla wszystkich r≤4, po potwierdzeniu testu. |

**S — końcowa weryfikacja siatki.** Pełny `lake build Nuttall` przeszedł w [CI commita `6501742`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46023478613/job/140588773252). Wszystkie 51 komórek, 204 podpisane wyznaczniki, pokrycie, złożenie ogona i twierdzenie m(r)=0 dla r≤4 są zweryfikowane. Audyt obu końcowych twierdzeń wykazał tylko `propext`, `Classical.choice` i `Quot.sound`. [PhiCompactReplay.lean](../Nuttall/PhiCompactReplay.lean) składa 11 niezależnych celów kompilacji. Każdy cel zawiera co najwyżej pięć osobnych deklaracji arytmetycznych i zapisuje wynik w osobnym pliku `.olean`. Pierwsza komórka korzysta z poprzedniego dowodu. Surowe wyniki wymierne są redukowane przez `decide +kernel`. Zgodność list komórek i pokrycie sprawdza ta sama siatka co w dowodzie części zwartej. [ZeroIntegrationOrder.lean](../Nuttall/ZeroIntegrationOrder.lean) udostępnia końcowe `kernelIntegrationOrder_eq_zero_of_le_four`.

**S — przygotowanie świadka rzędu 8.** [CI commita `2f1dc13`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46025106376/job/140594367144) zweryfikowało dwa pierwsze lemmy i wykorzystało cache wszystkich 11 paczek rzędu czwartego. [`iteratedDeriv_succ_psi_one_eq_tsum`](../Nuttall/PsiHankelJets.lean) daje formułę każdej pochodnej Ψ₁ dodatniego rzędu. [`two_le_kernelIntegrationOrder_of_psiOne_corner`](../Nuttall/PsiEightWitness.lean) redukuje wykluczenie poziomu 1 do trzech nierówności: dolnego ograniczenia wyrazu Ψ₁(t), ujemności wyznacznika po podstawieniu tego ograniczenia i niedodatniości dopełnienia algebraicznego wpisu (0,0). Pozwala to zastąpić dokładną kwadraturę słabszym jednostronnym oszacowaniem.

**S — dolny przedział dla świadka rzędu 8.** Pełny `lake build Nuttall` przeszedł w [CI commita `c8d6e94`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46026032316/job/140597547036). Nowe deklaracje używają tylko standardowych aksjomatów Lean. [`psi_one_at_rankEight_witness_ge`](../Nuttall/PsiEightCornerBound.lean) wykazuje Ψ₁(5/64)≥29/1000. Wykorzystuje `psi_one_ge_auxiliary_mul_rate`, tożsamość 2Ψ₁=g−∫g i wykładniczą majorantę g(s)≤g(t)e^(−12(s−t)). [`SchurIntervalChain.det_containsReal`](../Nuttall/SchurIntervalChain.lean) pozwala zaokrąglać przedziały na zewnątrz po każdym dopełnieniu Schura. [`two_le_kernelIntegrationOrder_of_rankEight_schur`](../Nuttall/PsiEightSchur.lean) sprowadza m(8)≥2 do obramowania pozostałych wpisów i dwóch sprawdzeń znaku.

**S — świadek rzędu 8 zweryfikowany.** Pełny `lake build Nuttall` przeszedł w [CI commita `306a9da`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46028702755/job/140606660247). Audyt obu końcowych twierdzeń wykazał wyłącznie `propext`, `Classical.choice` i `Quot.sound`. [PsiEightReplay.lean](../Nuttall/PsiEightReplay.lean) domyka bez dodatkowych hipotez `psiOne_wronskian_at_rankEight_witness_neg` i `two_le_kernelIntegrationOrder_eight`. Wykorzystuje dolny róg 29/1000 i dwa łańcuchy Schura dla macierzy zastępczej oraz jej dopełnienia algebraicznego przy (0,0). Oba górne końce przedziałów wyznaczników są ściśle ujemne. Dane przechowują dokładne końce wymierne w skali 10¹². Lean sprawdza obie strony wszystkich 14 przedziałów pochodnych, separację pivotów, zawieranie po każdym zaokrągleniu i końcowe znaki przez `decide +kernel`.

| Krok | Deklaracja | Wynik |
|---|---|---|
| 1 | `phiJetPolynomial_natDegree_le`, `eval_phiJetPolynomial_of_lt` | Jawna skończona suma dla każdego potrzebnego wielomianu pochodnej. |
| 2 | `auxiliaryWeightedSummand_le_exp_of_coeff_bound` | Oszacowanie składnika szeregu przez skończoną sumę modułów współczynników i czynnik gaussowski. |
| 3 | `rankEight_phiJetTail_abs_le` | Wspólna reszta 10⁻¹² od indeksu dziewiątego dla rzędów 0–13 funkcji Φ. Hipotezy `t ≤ 1` i `4 ≤ π exp(4t)` spełnia punkt 5/64. |
| 4 | `expTimeBox_containsReal`, `coordinateBox_containsReal`, `gaussianBox_containsReal` | Wymierne przedziały dla czynników wykładniczych w punkcie 5/64, z twierdzeń Taylora i przedziału dla π. |
| 5 | `jetTermBox_containsReal`, `psiEightJetRawBox_containsReal` | Skończona suma przedziałowa i reszta dają rzeczywiste obramowanie pochodnych Ψ₁ rzędu 1–14. |
| 6 | `jetBounds_enclose_raw`, `psiEightWitnessBox_containsReal` | Zaokrąglenie przedziałów i przejście do wszystkich wpisów macierzy Hankela z dolnym rogiem. |
| 7 | `cornerChain` | Sprawdzenie macierzy 8×8 z rogiem 29/1000 i wszystkich kolejnych dopełnień Schura. |
| 8 | `cofactorChain` | Niezależne sprawdzenie dopełnienia algebraicznego 7×7 i wszystkich jego kroków Schura. |
| 9 | `psiOne_wronskian_at_rankEight_witness_neg` | Znak prawdziwego W₈(Ψ₁;5/64) przez afiniczną zależność od wpisu (0,0). |
| 10 | `two_le_kernelIntegrationOrder_eight` | Świadek wyklucza słabe RR na poziomie pierwszym i dowodzi m(8)≥2. |

**S — kongruencja dla certyfikatów zwartych zweryfikowana.** Pełny `lake build Nuttall` przeszedł w [CI commita `ad346b8`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46030841107/job/140613917043). Audyt lematu wykazał tylko trzy standardowe aksjomaty Lean. [MatrixCongruenceMargin.lean](../Nuttall/MatrixCongruenceMargin.lean) dowodzi `signed_leading_det_pos_of_triangular_congruence`. Dla rzeczywistej macierzy A i dolnotrójkątnej U z niezerową przekątną jedna nierówność normy wierszowej dla UAUᵀ względem J=diag((-1)ⁱ) implikuje ścisłe podpisane znaki wszystkich minorów początkowych. Obcięcie do p≤n komutuje z kongruencją, a jej mnożnik w wyznaczniku jest dodatnim kwadratem. Ten sam lemat stosuje się do (2.1) oraz do certyfikatu Ψ₂.

**S — reszta Taylora i oszacowanie na dysku zweryfikowane.** Pełny `lake build Nuttall` przeszedł w [CI commita `f2aa740`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46033037050/job/140621387589). Audyt obu wyników wykazał trzy standardowe aksjomaty Lean. [CompactTaylor.lean](../Nuttall/CompactTaylor.lean) dowodzi `cellTaylor_error_le` dla wszystkich |v|≤1, w tym środka i końców komórki. Resztę ogranicza norma pochodnej rzędu d+1 na całym przedziale. [PhiComplexDisk.lean](../Nuttall/PhiComplexDisk.lean) dowodzi `phiComplexSummand_norm_le_disk` na zamkniętym dysku o promieniu 1/8 przy c≤2 oraz przenosi je przez twierdzenie Cauchy’ego na każdy rząd pochodnej pojedynczego składnika. Do użycia przy rzeczywistych wpisach trzeba zidentyfikować pochodne składników i zsumować oszacowania. Następnie reszta dla Ψ₁ wynika z relacji Ψ₁′=−Φ.

**S — rzeczywiste pochodne i dane przedziałowe zweryfikowane.** Pełny `lake build Nuttall` przeszedł w [CI commita `1e66313`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46034330312/job/140625787556). Audyt nowych wyników wykazał trzy standardowe aksjomaty Lean. `phiJetSummand_norm_le` identyfikuje pochodne rzeczywistych składników z ograniczonymi pochodnymi zespolonymi. `iteratedDeriv_phi_compact_norm_le` daje Cauchy’ego granicę 10⁶·j!·8ʲ na [0,2], a `phiJet_from_twenty_five_norm_le` daje błąd 2⁻⁹⁰⁰·j!·8ʲ po zachowaniu 24 niezerowych składników. Ogólnie `phiJet_geometric_tail` pozwala dowolnie dobrać liczbę składników. `phiJetPrefixBox_containsReal` zamyka skończoną sumę dla dowolnego rzędu, gdy dane są przedziały dla exp(t), X i exp(−X). `psi_one_at_two_bounds` dowodzi przedziału [0,2⁻⁵⁰⁰] w punkcie 2. `psiPanel_error_le` przenosi go w lewo za pomocą wielomianu Taylora z jawną granicą na pierwszą pominiętą pochodną. `signed_leading_det_pos_of_compactPolynomial` sprawdza podpisane minory na podstawie przedziałów dla przekształconych współczynników oraz błędu, a `congruence_entry_abs_le` przenosi błąd pojedynczego wpisu przez kongruencję.

**S — reguła kwadratury i wpisy pierwszej komórki zweryfikowane.** Pełny `lake build Nuttall` przeszedł w [CI commita `9271327`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46036173838/job/140632034655). Audyt reszty pierwszej komórki, złożenia paneli i obramowania wpisów pokazał trzy standardowe aksjomaty Lean. `psiOneUniformGridBox_containsReal` składa wszystkie panele z jednej reguły i zachowuje rzeczywisty przedział wartości Ψ₁ na każdym lewym końcu. `phiCompactJetBox_containsReal` łączy ocenę skończonej sumy z dowiedzionym ogonem. W środku pierwszej komórki [0,1/128], przy c=h=1/256, `psiOneFirstCellJetBox_containsReal` używa siedmiu niezerowych składników i formalnych przedziałów wykładniczych. `psiOne_compact_cell_contains_hankel` obejmuje l≤12, 25 współczynników i każdy |v|≤1, z błędem co najwyżej 10⁻¹⁹ przed kongruencją. Reguła wpisów przyjmuje przedział dla Ψ₁(1/256), który dostarcza konkretna kwadratura poniżej.

**S — konkretna kwadratura rogu pierwszej komórki zweryfikowana.** [CI commita `30265e4`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46036904966/job/140634499633) zbudowało cały `Nuttall` i potwierdziło wyłącznie trzy standardowe aksjomaty `psiOne_first_cell_corner_containsReal`. `psi_one_short_seed_bounds` domyka słabszy przedział [0,10⁻⁷] dla dowolnego punktu od 1/2, co pozwala zacząć od 129/256. `psiGridPhiJetBox_containsReal` składa przedziały wykładnicze dla wymiernych czasów z istniejących małych przedziałów exp(−x). `psiOne_first_cell_corner_containsReal` używa przesuniętej siatki 16 paneli długości 1/32, 20 wyrazów na panel i siedmiu niezerowych składników theta, a potem zamyka rzeczywisty róg Ψ₁(1/256). Zaokrąglenia wejściowych przedziałów na zewnątrz w skali 10²³ ograniczają wzrost mianowników.

**S — kongruencja współczynników przedziałowych zweryfikowana.** Ten sam przebieg CI potwierdził trzy standardowe aksjomaty. `compactIntervalCongruence_containsReal` wylicza wszystkie obramowania po zastosowaniu bazy wymiernej, używając wyłącznie mnożeń i sum przedziałów z udowodnioną semantyką rzeczywistą.

**S — pierwsza komórka zweryfikowana w Lean.** Pełny `lake build Nuttall` przeszedł w [CI commita `c030d1c`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46043167851/job/140655741505). Audyt `psiOne_first_cell_signed_wronskians` wykazał wyłącznie trzy standardowe aksjomaty Lean. Deklaracja dowodzi właściwych ścisłych znaków wrońskianów Ψ₁ dla każdego p≤7 i każdej t∈[0,1/128]. `phiJetCoeffRow_getElem` weryfikuje tabulację rekurencji całkowitej przez całe wiersze, aby stopień 36 nie wymagał ponownego rozwijania niższych rzędów.

**S — sprawdzenie danych pierwszej komórki.** [Log kompilacji `44eca65`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46042156895/job/140652333541) potwierdził przedział rogu, 36 przedziałów pochodnych i `psiOne_first_cell_margin_checked`, który daje granicę 13/25 dla wszystkich siedmiu wierszy. Audyty tych trzech deklaracji wykazały tylko standardowe aksjomaty Lean. Kompilacja tego commita zatrzymała się w osobnym dowodzie trójkątności macierzy.

**S — siatka dla pozostałych komórek.** Sprawdzono sumy kontrolne wszystkich 105 plików suplementu i pokrycie [0,1/2] przez 67 wierszy `small/cells.csv`. W niezależnym rachunku wymiernym 22 wspólne panele długości 1/32 propagują przedział startowy [0,10⁻¹⁶] przy 11/16, a ostatni krótki panel dochodzi do środka każdej komórki. Każdy panel ma 36 wyrazów. Kandydaci na bazę z mianownikiem 1024 i współczynniki zaokrąglone na zewnątrz w skali 2⁹⁰ dały granice normy poniżej 664164877/10⁹ w każdej z 67 komórek, po doliczeniu reszty przed kongruencją równej 10⁻¹⁹. Granice wymagają jeszcze odtworzenia w Lean. Wykorzystaj wspólne obliczenia w węzłach 1/32, dokładny przedział wykładniczy z `W5.ThetaGammaBinExpNegBox` i jedną regułę reszty dla h≤1/256. Po odtworzeniu siatki połącz wyniki z ogonem. Do dokładnego m(8)=2 potrzebna jest osobno górna granica na poziomie Ψ₂.

**S — rozszerzenie testu na całą siatkę.** Pełny `lake build Nuttall` przeszedł w [CI commita `8f97d3f`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46044232600/job/140659349498), z wyłącznie trzema standardowymi aksjomatami Lean. `psiOne_compact_scaled_entry_error_le` podaje resztę dla dowolnego środka c i h∈[0,1/256], przy [c−h,c+h]⊆[0,2]. `psiOne_compact_cell_signed_wronskians` przyjmuje przedziały 25 współczynników, trójkątną bazę i sprawdzoną granicę sum wierszowych. Pierwsza komórka używa tej deklaracji. `psiOneCompactCells_cover` sprawdza pokrycie [0,1/2], a `psi_one_precise_compact_seed_bounds` daje [0,10⁻¹⁶] dla wartości Ψ₁ przy t∈[11/16,1].

**S — kwadratura ze wspólnych węzłów.** Pełny `lake build Nuttall` przeszedł w [CI commita `f0dbc4a`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46047310635/job/140669682832). `psiOneCompactCornerFromAnchorBox_containsReal` przenosi obramowanie Ψ₁ ze wspólnego węzła do środka komórki. `psiOneCompactCoefficientBox_containsReal` zamienia przedziały wartości i pochodnych na współczynniki po przeskalowaniu. `psiOneCompactBasis_lower`, `psiOneCompactBasis_diagonal_ne_zero` i `psiOneCompactBasis_row_le` sprawdzają trójkątność, niezerową przekątną i wspólną granicę sum wierszowych dla 67 baz. Audyty używają wyłącznie trzech standardowych aksjomatów. `psiOne_compact_grid_signed_wronskians` składa znaki komórek na całym [0,1/2] pod warunkiem przejścia ich testów.

**S — skrajna prawa komórka zweryfikowana.** Pełny `lake build Nuttall` przeszedł w [CI commita `6346f4b`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46065173408/job/140728636189). `psiOne_compact_last_cell_signed_wronskians` daje ścisłe znaki przez rząd 7 na [127/256,1/2]. `psiOneCompactHalfAnchor_containsReal` dostarcza wspólną kotwicę w 1/2. Oba twierdzenia oraz `psiOneLastCellCornerSnapshot_containsReal` używają trzech standardowych aksjomatów Lean. Wcześniejsze [CI commita `9c9dea2`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46063463842/job/140723032519) zweryfikowało wszystkie 252 przedziały pochodnych i 7 paneli, po czym zapisało je w cache. Rozdzielenie obliczeń skróciło pierwsze odtworzenie paneli do niespełna siedmiu minut w kroku kompilacji. Złożenie paneli i końcowy znak odtworzono z tego cache.

**S — komórka 60 i wspólne kotwice.** [CI commita `71ce7b8`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46065551657/job/140729869965) zbudowało moduły komórki 60, wraz z końcowym twierdzeniem i jego audytem. Wykazało wyłącznie trzy standardowe aksjomaty. Pełne [CI commita `67579ee`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46066978021/job/140734548600) potwierdziło także wspólne kotwice i twierdzenie składające certyfikat; audyty używają trzech standardowych aksjomatów Lean. `psiOne_compact_cell60_signed_wronskians` dla [15/32,61/128] używa kotwicy w 1/2 i krótkiego panelu długości 7/256. Niezależny rachunek wymierny sprawdził 89 węzłów oraz 469 sum wierszy. Maksimum z resztą jest mniejsze niż 664424843/10⁹ i występuje w komórce 60. Dane odtwarza `python tools/preprint_psi_one_compact_probe.py --output compact-grid.json`. `psiOne_compact_certified_grid_signed_wronskians` składa dowód z pokrycia, wspólnych paneli, krótkiej kwadratury, pochodnych i testów macierzowych. W pełnej siatce te hipotezy wymagają osobnego odtworzenia.

**S — następna deklaracja.** Odtwórz pierwsze 53 komórki w paczkach. Przy skali D=2⁹⁰ sprawdzaj w jądrze sumę całkowitą mniejszą niż ⌊7D/10⌋. Po podzieleniu przez D i doliczeniu reszty 7·10⁻¹⁹·(20 000 000)² otrzymasz normę mniejszą niż 1. Użyj `kernelIntegrationOrder_eq_one_of_psiOne_compact_prefix` do spięcia pierwszych 53 indeksów.

**S — koszt obliczania pochodnych.** Dla prawej komórki potwierdzony w CI commita `6346f4b`. `compactFixedHorner_containsReal` i `psiFixedGridPhiJetBoxOfInputs_containsReal` stosują Hornera, mnożenia i potęgi w skali 2⁷⁶⁸ oraz końcowe obramowanie pochodnych w skali 2⁹⁰. Lokalny audyt `compactFixedHorner_containsReal`, `phiCompactPreciseExpBox_containsReal` oraz `psiOne_compact_fixed_cell_signed_wronskians` wykazał trzy standardowe aksjomaty. Reguła dla wykładniczej używa Hornera dla zredukowanego argumentu i istniejącej reszty dla 65 wyrazów. Niezależny rachunek odtworzył wszystkie 89 wejściowych trójek przedziałów na siatce, potwierdził zawieranie w dotychczasowych obramowaniach paneli i 36 pochodnych prawej komórki oraz dał granicę 664164876/10⁹ dla wszystkich 67 komórek przy indywidualnych sumach wierszowych baz.

**S — uruchomienie przyspieszonej weryfikacji.** Zmieniono nazwę grupy współbieżności, ponieważ starszy przebieg wciąż wyświetlał stan aktywny po upływie 45-minutowego limitu, a [przebieg commita `e6c2bc5`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46053456766) czekał bez przydzielonego zadania. Dowód reszty dla wykładniczej importuje teraz bezpośrednio arytmetykę przedziałową. Test normy ostatniej komórki importuje tylko przeskalowanie współczynników i regułę macierzową.

**S — oszacowanie zaburzenia i znak wyznacznika na ogonie.** Lokalny Lean potwierdził `sixteen_le_theta_tail_coordinate` dla t≥1/2, `phiRankEightGaussianMajorantRow_lt` dla ośmiu wierszy, `phiRankEightGaussianMatrix_norm_le` dla bloku p≤8 oraz `phiRankEightTailEnvelope_summable_le` z granicą 1/1000 dla X≥16. `det_pos_of_quadratic_entry_margin` wykazuje dodatniość wyznacznika macierzy z dodatnim marginesem formy kwadratowej po zaburzeniu jej wpisów. Audyty wykazały wyłącznie trzy standardowe aksjomaty. Pełne [CI commita `67579ee`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46066978021/job/140734548600) również przeszło. Do znaku wrońskianów pozostają macierz mnożenia przez 1+u/√X, zależność macierzy współczynników od oryginalnego wrońskianu oraz ścisłe zachowanie znaków przy całkowaniu.

**S — pierwszy składnik Gaussa i macierz przesunięcia.** Lokalny Lean potwierdził `phiRankEightGaussian_one`, czyli przekątną znakową dla q=1, oraz oba ograniczenia normy macierzy P i jej transpozycji przez 7/4 dla X≥16, p≤8. Pełny `lake build Nuttall` przeszedł w [CI commita `86f0593`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46067824442/job/140737319791). Audyt normy ogona i marginesu pierwszego bloku wykazał tylko standardowe aksjomaty. `phiRankEightTailMatrix_summable_norm_lt` jest zweryfikowane. Wykazuje sumowalność znormalizowanych bloków od drugiego kwadratu i ogranicza normę sumy przez 1/1000 dla 1≤p≤8, X≥16. `phiRankEightDominantBlock_quadratic_le` wykazuje margines 2X−2p−1 dla przekątnej i części antysymetrycznej. `phiRankEightFirstTerm_signed_eq` identyfikuje pierwszy składnik po przemnożeniu przez przekątną znakową. `phiRankEightNormalized_det_pos` wykazuje dodatniość tak podpisanego wyznacznika znormalizowanej macierzy dla 1≤p≤8, X≥16. Oba twierdzenia przeszły `lake build Nuttall` i audyt trzech standardowych aksjomatów w [CI commita `de2080f`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46068531715/job/140739732835). Następnie udowodnij `phiRankEightPolynomial_eq_rows`, rozszerzając tożsamość wielomianową z rzędu 4 na rząd 8. Do wyniku dla Ψ₁ i Ψ₂ pozostaje ścisłe zachowanie znaku przy całkowaniu. Niezależny rachunek w ℚ[X,q] porównał wszystkie 36 niezależnych par indeksów poniżej 8. Wagi zmiany zmiennych to współczynniki szeregu exp(Xu)(1+u)^(−5/4)(log(1+u)/4)^a/a!.

**S — identyfikacja współczynników rzędu 8.** [CI commita `6102cd4`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46069347793/job/140742279082) potwierdziło dodatni wyznacznik zmiany zmiennych, zgodność 15 rzędów pochodnych oraz tożsamość dla wpisu (7,7). `phiRankEightPolynomial_eq_rows` rozszerza sprawdzanie na wszystkie pary poniżej 8. `phiRankEightGaussian_eq_scaled_compact` identyfikuje współczynniki Gaussa po przeskalowaniu baz. [CI commita `df3b2cc`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46069812043/job/140743788810) zbudowało przeskalowanie Gaussa. W porównaniu wielomianów pozostał cel True ∨ q = 0 dla (0,0). Dodano jego uproszczenie i podzielono obliczenia na cztery moduły. `phiRankEightTerm_eq_scaled_compact` identyfikuje cały blok jednego kwadratu. `phiRankEightFarWronskian_pos` przenosi znak na wrońskian Φ przez kongruencję i sumę szeregu. Pełny `lake build Nuttall` przeszedł w [CI commita `54ef17d`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46071751490/job/140750099771). `phiRankEightFarWronskian_pos` daje ścisły znak dla oryginalnego wrońskianu Φ przy X≥16 oraz p≤8. Audyty wszystkich nowych twierdzeń wykazały trzy standardowe aksjomaty Lean. Następna deklaracja to `psi_succ_signed_wronskian_pos_on_tail`, zachowanie ścisłego znaku przy całkowaniu ogonowym.

**S — komórka 59 zweryfikowana.** [CI commita `df3b2cc`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46069812043/job/140743788810) zbudowało kotwicę oraz końcowe twierdzenie komórki; audyty wykazały trzy standardowe aksjomaty Lean. `psiOneCompactFifteen32Anchor_containsReal` weryfikuje wspólną kotwicę w 15/32 z panelu do 1/2. `psiOne_compact_cell59_signed_wronskians` używa tej kotwicy dla [59/128,15/32]. Dane pochodzą z dokładnego rachunku wymiernego dla siatki.

**S — zachowanie znaku po całkowaniu.** Lokalny Lean sprawdził `det_gridWithLast_eq_det_forwardDiff`, `det_firstJets_lastValue_nonneg`, `det_updateRow_integral` i `iteratedDeriv_det_updateRow`. Dają nieujemność wyznacznika z ostatnim wierszem wartości oraz pozwalają scałkować ten wiersz i obliczyć jego pochodną. `exists_pos_on_right_of_iteratedDeriv_ne_zero` wyklucza identyczne znikanie podcałkowej na otwartej półosi. Pełny `lake build Nuttall` potwierdził te kroki w [CI commita `40aea45`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46072204989/job/140751560025). `iteratedDeriv_psi_succ_eq_integral_Ioi` zapisuje wiersz pochodnych Ψₘ₊₁ przez całki odpowiednich pochodnych Ψₘ. `psi_succ_signed_wronskian_pos_on_tail` składa te lemmy. `psi_signed_wronskian_pos_on_half_tail` stosuje je dla t≥1/2 i p≤8. Pełny [przebieg CI commita `ef7dca9`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46072912312/job/140753839801) potwierdził deklaracje i trzy standardowe aksjomaty. Ten sam przebieg sprawdził wnioski warunkowe w [SmallIntegrationOrdersFromCompact.lean](../Nuttall/SmallIntegrationOrdersFromCompact.lean). Górne ograniczenia wymagają jeszcze odpowiednich kompaktowych certyfikatów Ψ₁ i Ψ₂.

**S — skrócony zakres kompaktowy.** W [PhiRankEightTailSigns.lean](../Nuttall/PhiRankEightTailSigns.lean) dolne oszacowanie wykładniczej przez sześć wyrazów szeregu i π przez 3,14 daje X(53/128)>16. [PsiCompactGridPrefix.lean](../Nuttall/PsiCompactGridPrefix.lean) składa pokrycie [0,53/128] z pierwszych 53 przedziałów istniejącej siatki. Z tego zakresu Lean sprawdził wcześniej komórkę 0. Pełne [CI commita `99ad002`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46073253441/job/140754936551) potwierdziło skrócone pokrycie oraz twierdzenie o znakach dla t≥53/128. Dla komórki 52 i kotwicy 7/16 rachunek wymierny potwierdził 72 obramowania pochodnych oraz siedem marginesów macierzy. Wprowadzono `psiOne_compact_cell52_signed_wronskians` na [13/32,53/128] i kotwicę `psiOneCompactAnchor14_containsReal`. Pełne [CI commita `4312fbc`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46082236115/job/140783598882) sprawdziło obie deklaracje i wyłącznie trzy standardowe aksjomaty Lean. Sprawdzenie marginesów komórki trwało 132 s, a końcowy moduł 66 s. Użyj `kernelIntegrationOrder_eq_one_of_psiOne_compact_prefix` dla rang 5–7. Dla rangi 8 potrzebna jest osobna kontrola Ψ₂ na tym samym odcinku.

**S — blok Ψ₁ na prawo od 3/8.** Dodano cztery komórki 48–51 ze wspólną kotwicą 13/32. `psiOne_compact_right_block_signed_wronskians` łączy je z komórką 52 i ogonem. Marginesy korzystają z `compactDyadicCoefficient`, które skaluje całkowite końce przedziału pojedynczym dzieleniem z zaokrągleniem na zewnątrz. Ścisłe znaki na [3/8,∞) potwierdził [log CI commita `6a86dea`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46084474802/job/140790701880). Cały przebieg zatrzymał się na technicznym dowodzie trójkątności bazy Ψ₂.

**S — wspólny dowód dla generowanych komórek Ψ₁.** `psiOne_compact_dyadic_snapshot_sound` składa sprawdzenia z wejść, przedziałów pochodnych, krótkiej kwadratury i marginesów. `tools/preprint_emit_psi_one_compact_cells.py` emituje te moduły na podstawie obliczeń wymiernych. Komórka 44 i kotwica 12/32 przeszły sprawdzenie w [CI commita `8b002ff`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46083562009/job/140787856698).

**S — kolejny blok i rozdzielenie kosztownych kontroli.** Dla Ψ₁ komórki 45–47 uzupełniają blok od 11/32. Generator oddziela sprawdzanie pochodnych Φ od kontroli macierzy i od dowodu końcowego. Dla Ψ₂ kotwica 13/32 i komórki 48–51 używają istniejących danych Ψ₁. `psiTwo_compact_upper_grid_signed_wronskians` spina je z komórką 52. Pełny [przebieg CI commita `c688207`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46084976207/job/140792322104) zbudował 9404 cele. Potwierdził ścisłe znaki Ψ₁ do rzędu 7 na [11/32,∞) i Ψ₂ do rzędu 8 na [3/8,∞), z wyłącznie trzema standardowymi aksjomatami Lean. Potwierdził również kotwicę Ψ₁ w 11/32. Sprawdzenie marginesów Ψ₂ trwało 295–359 s na komórkę.

**S — rozszerzenie w lewo.** Komórki Ψ₁ 40–43 wykorzystują sprawdzoną kotwicę 11/32 i składają prawy odcinek od 5/16. Komórka Ψ₂ 47 używa tej samej tablicy pochodnych i lewego końca 47/128. `psi_compact_replay_with_cutoff` przechodzi od zweryfikowanego prawego odcinka i jawnych hipotez o pozostałych komórkach do końcowego certyfikatu. Pełny [przebieg CI commita `5c2cf1a`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46086242978/job/140796363102) potwierdził te deklaracje.

**S — komórki Ψ₁ 36–39 i Ψ₂ 40–46.** `psiOne_compact_from_cell36_signed_wronskians` daje ścisłe znaki dla Ψ₁ do rzędu 7 od 9/32. `psiTwo_compact_from_cell40_signed_wronskians` daje analogiczny zakres dla Ψ₂ do rzędu 8 od 5/16. Kotwica Ψ₁ w 10/32 i kotwica Ψ₂ w 11/32 korzystają z istniejących reguł kwadratury. W [CI commita `14be04d`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46138903557/job/140960260400) przeszedł cały blok Ψ₁ oraz komórki Ψ₂ 40–43 i 45–46. Marginesy Ψ₂ przeszły dla wszystkich siedmiu komórek. Komórka Ψ₂ 44 wymagała przeniesienia istniejących dowodów pochodnych do wspólnego modułu `PsiCompactCell44Jets`. Pełny [przebieg CI commita `f5d6395`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46140615737/job/140965481485) odtworzył zapisany cache i potwierdził brakującą komórkę, oba ciągłe zakresy i deklaracje końcowe z hipotezami. Audyt nowych deklaracji wykazał trzy standardowe aksjomaty Lean. `kernelIntegrationOrder_eq_one_of_psiOne_firstThirtySix` oraz `kernelIntegrationOrder_eight_eq_two_of_psiTwo_firstForty` wymagają znaków w pozostałych niższych komórkach.

**S — komórki Ψ₁ 32–35 i Ψ₂ 36–39.** `psiOne_compact_from_cell32_signed_wronskians` odtwarza blok dla Ψ₁ od 1/4. `psiTwo_compact_from_cell36_signed_wronskians` odtwarza blok dla Ψ₂ od 9/32. `kernelIntegrationOrder_eq_one_of_psiOne_middleCells` łączy ten blok ze sprawdzoną komórką 0 i wymaga znaków na komórkach 1–31. `kernelIntegrationOrder_eight_eq_two_of_psiTwo_firstThirtySix` wymaga komórek 0–35. Obliczenia całkowite sprawdzono niezależnie na danych generatora. Pełny [przebieg CI commita `ec1d210`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46141012632/job/140966724835) potwierdził wszystkie osiem komórek, oba ciągłe zakresy i deklaracje z hipotezami. Audyt wykazał tylko trzy standardowe aksjomaty Lean.

**S — komórki Ψ₁ 24–31 i Ψ₂ 28–35.** `psiOne_compact_from_cell24_signed_wronskians` składa ścisłe znaki do rzędu 7 od 3/16, a `psiTwo_compact_from_cell28_signed_wronskians` składa znaki do rzędu 8 od 7/32. Oba bloki używają tych samych wydzielonych obramowań pochodnych Φ dla wspólnych komórek. `kernelIntegrationOrder_eq_one_of_psiOne_cellsOneThroughTwentyThree` wymaga znaków w komórkach 1–23, a `kernelIntegrationOrder_eight_eq_two_of_psiTwo_firstTwentyEight` w komórkach 0–27. Pełny [przebieg CI commita `19b602a`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46145529146/job/140980632774) potwierdził odtworzenie szesnastu komórek i oba złożenia z hipotezami. Audyt nowych deklaracji wykazał trzy standardowe aksjomaty Lean.

**S — komórki Ψ₁ 16–23, Ψ₂ 20–27 i komórka początkowa Ψ₂.** `psiOne_compact_from_cell16_signed_wronskians` daje ścisłe znaki do rzędu 7 od 1/8, a `psiTwo_compact_from_cell20_signed_wronskians` do rzędu 8 od 5/32. `psiTwo_compact_cell0_signed_wronskians` pokrywa [0,1/128], także oba końce. Stosuje istniejący tester dyadyczny i ważoną kwadraturę od kotwicy 1/32. Generator Ψ₁ emituje dla komórki 0 tylko obramowanie i dowód pochodnych, aby użyć ich w Ψ₂. `psi_compact_replay_with_origin` składa oba krańce i znaki w komórkach pośrednich. Przy złożeniu minimum w Lean nadal potrzeba Ψ₁ 1–15 i Ψ₂ 1–19. W [CI commita `602601f`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46147564263/job/140986848290) przeszło szesnaście komórek na prawym odcinku oraz margines komórki początkowej. Złożenie komórki początkowej wymagało jawnej konwersji między zapisem wymiernym i rzutowaniem indeksu naturalnego kotwicy w 1/32. Po jawnym uzgodnieniu typów argumentu kotwicy i końców przedziału [pełne CI commita `02c320b`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46150735288/job/140996614135) odtworzyło cache i potwierdziło komórkę początkową oraz oba złożenia z hipotezami. Audyt wykazał trzy standardowe aksjomaty Lean.

**S — komórki Ψ₁ 8–15 i Ψ₂ 12–19.** `psiOne_compact_from_cell8_signed_wronskians` składa ścisłe znaki do rzędu 7 od 1/16, a `psiTwo_compact_from_cell12_signed_wronskians` do rzędu 8 od 3/32. Po dołączeniu komórek początkowych do wyprowadzenia minimów pozostają komórki Ψ₁ 1–7 i Ψ₂ 1–11. Szesnaście certyfikatów i oba złożenia z hipotezami potwierdził [pełny przebieg CI commita `f00417f`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46151072047/job/140997625456).

**S — pilotaż szybszego testu marginesu.** `psiTwoCompactPointRow_eq` przenosi test komórki Ψ₂ 19 na rachunek z dwoma iloczynami końców dla mnożenia przez przedział punktowy. Wariant pomija mnożenie pozostałych przedziałów przez zerowe wpisy bazy. Równość zachowuje całe dotychczasowe obramowanie, a test korzysta z `decide +kernel`. W tym samym CI moduł marginesu komórki 19 przeszedł w 111 s, moduły komórek 12–18 trwały 210–283 s. Generator używa teraz tej dokładnej równości dla jedenastu komórek ostatniego bloku.

**S — twierdzenie 2.1 zweryfikowane.** [Pełne `lake build Nuttall` dla commita `2916047`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46154942551/job/141009437162) odtworzyło ostatnich 18 certyfikatów (Ψ₁ 1–7, Ψ₂ 1–11) oraz złożenie w [SmallIntegrationOrders.lean](../Nuttall/SmallIntegrationOrders.lean). `signRegularWronskians_one_seven` i `signRegularWronskians_two_eight` obejmują całe t≥0, włącznie z zerem. `signRegularWronskians_zero_four` z [ZeroIntegrationOrder.lean](../Nuttall/ZeroIntegrationOrder.lean) daje znaki dla Φ do rzędu 4. `kernelIntegrationOrder_small` składa dokładne minima dla 1≤r≤8 bez dodatkowych hipotez certyfikacyjnych. Audyt `#print axioms` końcowych deklaracji w `SmallIntegrationOrders` wykazał wyłącznie `propext`, `Classical.choice` i `Quot.sound`.

**S — weryfikacja certyfikatu Ψ₂ w Lean.** `psi_two_panel_error_le` oszacowuje błąd ważonej kwadratury. `psiTwoPanelBox_containsReal` i `psiTwoCompactAnchorFromPanels_containsReal` przenoszą obramowania. `psiTwo_compact_fixed_cell_signed_wronskians` redukuje znaki w komórce do kontroli całkowitych sum wierszy. Pilotaż `psiTwo_compact_cell52_signed_wronskians` wykorzystuje kotwicę Ψ₂ w 7/16 i tę samą tablicę pochodnych Φ co Ψ₁. W [CI commita `718e959`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46083237924/job/140786824964) sprawdzono `compactDyadicCoefficient_containsReal`, błąd ważonej kwadratury, poprawność przedziału i ogólną propagację kotwic Ψ₂. Zweryfikowano też złożenie prefiksu dla Ψ₁ pod warunkiem dostarczenia znaków w komórkach. W [CI commita `8b002ff`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46083562009/job/140787856698) przeszła kotwica Ψ₂ w 7/16 oraz wszystkie osiem marginesów komórki 52. Końcowe przeniesienie znaku Ψ₂ i połączenie prawego bloku Ψ₁ przeszły opisany powyżej przebieg `c688207`. `kernelIntegrationOrder_eight_eq_two_of_psiTwo_prefix_replay` złoży wynik z pozostałych komórek po sprawdzeniu komórki 52.

**S — kompaktowy certyfikat Ψ₂.** [PsiTwoPanelIdentity.lean](../Nuttall/PsiTwoPanelIdentity.lean) przenosi wartości Ψ₂ z prawego końca każdego panelu z pomocą Ψ₁ i całki ważonej Φ. Zawiera też oszacowanie Ψ₂ w 11/16 i resztę Taylora dla przeskalowanych wpisów macierzy rzędu 8. Pełny [przebieg CI commita `077b135`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46073853591/job/140756886458) potwierdził wszystkie trzy twierdzenia, każde z trzema standardowymi aksjomatami Lean. Niezależny [rachunek wymierny](../tools/preprint_psi_two_compact_probe.py) sprawdza 53 komórki i po doliczeniu reszt daje normę poniżej 559/1000. Dla panelu o długości h waga j-tej pochodnej w całce ważonej wynosi h^(j+2)/((j+2)j!). Dane wejściowe generuje `preprint_psi_one_compact_probe.py --output`. Odtwórz kwadraturę ważoną i sprawdzenie norm w Lean.

**S — niezależny ogon.** Dla rang do 8 można sprawdzić sumy wierszowe z jawnych współczynników `G_q` z §2.4. Po podstawieniu X=16, q=4 i zastąpieniu q−1 przez q, największa suma majorant współczynników ma granicę 2⁴⁶. Użyj max(i!,j!) jako majoranty √(i!j!). Dla większych X i q wyłącz czynniki (X/16)⁸ i (q/4)¹⁴. Wykładniczy czynnik exp(−(q−1)(X−16)) kompensuje cały pierwszy czynnik. Z `B_n` dostaje się 7q²X oraz iloraz kolejnych majorant co najwyżej (3/2)³²(3/8)⁸⁰<1/2. Rachunek wymierny potwierdził granicę perturbacji 2·1792·2⁴⁶·(3/8)⁴⁸<10⁻³. Identyfikacja współczynników i znak wrońskianu Φ są zweryfikowane. Ścisłe zachowanie znaków po całkowaniu i wystarczalność zakresu t≥53/128 potwierdzono w przebiegach CI opisanych powyżej.

Proponowane liczniki wierszy dolnego trójkąta macierzy U w pierwszej komórce. Mianownik każdego wpisu wynosi 1024.

```text
4167
4252 9203
4287 9537 14068
4267 15198 14568 19486
3746 13569 39258 17881 34880
-3377 -11171 -36360 -4682 -32721 10292
3908 13208 35324 8445 33545 -9189 4694
```

**F — od dostatecznie dużych rzędów do każdego r.** Zaimplementuj jawny próg i połącz poniższe zakresy jednym dowodem pokrycia. Samo istnienie niejawnego R₀ nie uzasadnia startu przy 10¹¹. Dla każdego zakresu sprawdzaj wszystkie mniejsze minory przy jednym poziomie 2r.

| Rzędy | Dane i zadanie |
|---|---|
| 1–32 | Z `historical32/` odtwórz 459+1845+8615=10 919 komórek, w tym dodatkową zmianę skali dla 3017 komórek. Sprawdź złączenia przedziałów t i X, dwa końce każdego zakresu, ogon i osobne przypadki 1,2. |
| 33–649 | Warstwy parzystości dla h≥1. Dla centralnego p=k=r użyj podpisanego skalarnego dopełnienia Schura z §4.3. |
| 650–1311 | Warstwy pokrywają wszystkie h≥0. Do sprawdzenia pozostają granice warstw i przynależność przypadków brzegowych. |
| 1312–1449 | Zweryfikowano trzy dodatkowe bloki skalarne wraz z oszacowaniem ogona. |
| 1450–10¹¹−1 | Wszystkie 116 bloków mają ścisły znak. Certyfikaty skalarne obejmują 99 bloków, a certyfikaty analityczne pozostałe 17. Wspólne oszacowanie ogona zamyka cały zakres. Dane w `upper/` oraz `upper/kod/verify.py`. |
| Od 10¹¹ | `kernelIntegrationOrder_le_two_mul_of_large_rank` dowodzi jawnego progu. Pełne CI potwierdziło wszystkie przypadki K<2, u≤4 i u>4. |

## Wspólna weryfikacja danych i pozostałe wyniki

**Checker i dodatek A.** Najpierw połącz dokładne przedziały wymierne/dyadyczne z nierównościami rzeczywistymi. Udowodnij raz poprawność operacji, ograniczeń normy, kongruencji trójkątnej dla bloków początkowych i zmiany znaku wykluczającej poziom. Połącz przybliżenia wpisów z rzeczywistymi momentami i pochodnymi. Obejmuje to ogony szeregu theta, reszty Taylora/Cauchy’ego, kwadratury i zaokrąglenia właściwe dla danej rodziny. Użyj kodu `W5/` tam, gdzie pasują obiekt, norma i wymiar. Generator może proponować bazę lub świadka. Dowodem jest poprawność checkera i sprawdzenie danych wraz z pokryciem. Zbiorczo sprawdzaj komórki lub paczki, a wielkość paczek dobieraj z czasów CI. Rozpakuj `certificates.zip` do katalogu roboczego i wykonaj `sha256sum -c SHA256SUMS` z jego katalogu głównego. `python verify_release.py` to szybka kontrola danych z dodatku B. Zależności formalne muszą obejmować użyte bajty certyfikatu albo wygenerowany z nich moduł Lean.

**S — minima 1–8.** Dla Φ do rzędu 4 użyj zweryfikowanego certyfikatu. Na [0,53/128] odtwórz pierwsze 53 komórki Ψ₁ do rzędu 7 oraz nowy certyfikat Ψ₂ do rzędu 8. Połącz je z ogonem sprawdzonym w `PhiRankEightTailSigns`. W przypadku r=5 można bezpośrednio użyć `W5.nuttall_r5` na całej półosi. W₅(Φ;0)<0 obsługuje punktowy certyfikat opisany powyżej. Wykaż z przedziałów W₈(Ψ₁;5/64)<0. Przez A połącz obie strony każdego minimum. Oczekiwane wartości to kolejno 0,0,0,0,1,1,1,2.

**L — §3.** Zdefiniuj liczbę zmian znaku i udowodnij ograniczenie zmian znaku pochodnych z własności zmniejszania wahań. Dla wysokich pochodnych Φ wyprowadź wzór współczynnikowy, jednostajną asymptotykę pary punktów siodłowych i separację składników theta na rozłącznych przedziałach. Zsumuj dolne ograniczenia i uzyskaj współczynnik 2/π² z lematu 3.2. Dopiero potem wprowadź część całkowitą k i przenieś wynik przez słabe RR na tw. 3.1. Warunek odbioru: dokładna nierówność dla każdego ε>0, łącznie z zależnością progu od ε.

**L — punkt wznowienia.** [Commit `7b322a3`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/commit/7b322a3f2101c0a6fec5f07ac9fb9d7b97aa028a) zawiera lokalnie skompilowany moduł `FiniteSignVariationLimit`, w tym `derivative_signVariations_le_of_forwardDifference`. Zawiera też `reversedKernelGrid_minor_nonneg`, sprawdzony w izolowanym teście Lean z definicjami z repozytorium. Pełna kompilacja tej gałęzi pozostaje do sprawdzenia. Kolejny cel to zastosowanie twierdzenia o zmniejszaniu liczby zmian znaku do wektora współczynników dwumianowych w prostokątnej siatce.

**L — własność zmniejszania liczby zmian znaku.** `reverseSignRegular.derivative_signVariations_le` łączy nieujemność wszystkich uporządkowanych minorów odwróconej prostokątnej siatki z wektorem dwumianowym i granicą różnic w przód. Zakłada słabe `RR_r`, `p<r`, gładkość `ContDiff ℝ p` i skończoną, ściśle rosnącą próbkę dodatnich argumentów z niezerowymi pochodnymi. Używa wyłącznie kierunku TN ⇒ nierówność zmian znaku z tw. 1.1(1) ⇒ pierwsze zdanie (2) Choudhury’ego, Kannana i Kharego, BLMS 53 (2021), 981–990, doi:10.1112/blms.12475. Deklaracja `Nuttall.Literature.variationDiminishing` obejmuje rzeczywistą macierz prostokątną o dodatnich wymiarach, nieujemne minory wszystkich rozmiarów i dowolny rzeczywisty wektor. Licznik usuwa zera, zgodnie ze źródłem. Pełne [CI commita `e613100`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46160303321/job/141025908260) skompilowało moduł i potwierdziło trzy standardowe aksjomaty oraz `Literature.variationDiminishing`.

**L — warunkowe tw. 3.1 i geometria przedziałów.** `kernelIntegrationOrder_succ_le_of_phi_oscillation` wyklucza wszystkie poziomy do m, jeśli przy m+k<r ściśle rosnąca próbka w dodatnich punktach o niezerowych wartościach pochodnej k-tego rzędu ma więcej niż m+k zmian znaku. `eventually_exists_logarithmic_oscillation_index` konstruuje k=⌊Cr/log r⌋ dla aC>1. `eventually_kernelIntegrationOrder_lower_of_phi_oscillations` wyprowadza tw. 3.1 dla każdego ε>0 przy hipotezie `EventuallyPhiOscillationAtRate a` dla wszystkich 0<a<2/π². `phiOscillationBands_separated` i `phiOscillation_competitor_parameter_abs_ge` dają rozłączność pasm i dolne ograniczenie odległości parametrów konkurencyjnych składników. `signVariations_eq_length_sub_one_of_alternating` oraz `signVariations_add_le_append` liczą zmiany znaku w próbkach naprzemiennych i przy ich składaniu. Pełne [CI commita `6147ccf`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46160749281/job/141027285800) skompilowało ten zestaw. Audyt warunkowego tw. 3.1 wykazał standardowe aksjomaty Lean i dwa jawne wyniki literaturowe `Literature.andreief` oraz `Literature.variationDiminishing`.


**H — §5.** Sformalizuj przedziały momentów z kwadratury Fouriera, reszty i błędy arytmetyki stałoprzecinkowej. Wspólny checker macierzy otrzymuje: r=500, m=767, t=15/8192 oraz r=142, m=196, t=0. Odtwórz wzory znaków, porównania na sąsiednich poziomach jak w pracy i uwzględnij ciągłość w zerze. A i F dają odpowiednio 768≤m(500)≤1000 oraz 197≤m(142)≤284. Siatka 742 punktów ma status obliczenia pomocniczego.

**D — §6.1 i dodatek C.** Ustal normalizację β_j (zero dla ujemnych indeksów), D(n,r), F, a₀ i D_a. Udowodnij osobno każdy wiersz tw. 6.2:
1. n≥r≥1, z F, zachowania znaków i kryterium minorów kolejnych;
2. wszystkie n≥0, r≤9 561 277 002 984, z kryterium sektorowego C.1 i zweryfikowanej informacji o zerach;
3. n≤1 810 540 931 075 dla każdego r≥1, z twierdzenia Sry, tożsamości Jacobiego–Trudiego i Andréiefa, łącznie z zakresem r<n;
4. n≤110 000 000 000, ilościowy wynik fazowy D_a>0,069 a₀ʳPʳ z C.2–C.3;
5. 1≤n≤12 363 153 437 137 przy dodatkowym r+1>12Mₙ/(1−qₙ)² z C.4;
6. zbiór G o dolnej gęstości ≥1 669 159/2 478 195 i dla każdego n∈G osobny próg R(n). Zweryfikuj status zewnętrznego wyniku o proporcji zer i jego hipotezy przed dodaniem do rejestru literatury; jeśli pozostaje hipotezą, zachowaj to jawnie w statusie wiersza.

Certyfikuj zaokrąglenia stałych z `determinants/check_constants.py`. Te sześć twierdzeń ma różne kwantyfikatory. Przenieś je do końcowego modułu w postaci rozróżnialnych deklaracji.

**K — §6.** Z L i F złóż 1≤liminf m(r)/r≤limsup m(r)/r≤2. Dla nieparzystych r≥3 przy m=2r−1 wyprowadź zmianę znaku pomocniczego wrońskianu przy pierwszym dodatnim węźle (log 2)/2, z odpowiednimi stronami węzła. Istnienie granicy, dokładne minima dla 142 i 500 oraz RH pozostają poza katalogiem twierdzeń wersji 7.

**Z — odbiór.** Każdy wiersz mapuje się na publiczną deklarację, numer twierdzenia w pracy, import z modułu zbiorczego i zweryfikowany commit. Zbuduj całość na czystej kopii kodu z przypiętymi zależnościami, bez przywracania cache projektu, i wypisz `#print axioms` głównych wyników. Sprawdź brak `sorryAx`, rejestr założeń literaturowych oraz zakres zaufania do `native_decide`. Przy publikacji podaj polecenie odtworzenia, identyfikator rewizji i log. Twierdzenie pozostaje warunkowe, dopóki ma choć jedną hipotezę zawierającą potrzebny nowy wynik.

**K — macierz przesunięcia w pierwszym węźle, tw. 6.3.** `shiftCore_one_firstKnot_entries` dowodzi jawnego wzoru dla C₁ przy M=2ℓ−1 i ℓ≥1. Dwa wpisy pozadiagonalne mają wartość 1, ostatni diagonalny −2ℓ, a pozostałe są zerowe. `shiftCore_one_firstKnot_correction` dowodzi, że V₁C₁+C₁V₁ᵀ ma tylko ostatni wpis diagonalny równy 2. Oba cele skompilowano lokalnie z trzema standardowymi aksjomatami. Weryfikacja zbiorcza w CI jest otwarta. Pozostaje przenieść znak z poprawionej macierzy na oryginalny wrońskian przy k=L+1 poza węzłami i oszacować granice jednostronne przy a=(log 2)/2. Dotychczasowy lemat kongruencji obejmuje 2(k−1)≤M, a tutaj M=2(k−1)−1.

**K — norma lewej granicy, tw. 6.3.** `norm_firstKnot_unshifted_correction_le` potwierdza ograniczenie \(\|V_0\|_2\le\ell+1/2\) dla ℓ≥1. `norm_firstKnot_unshifted_perturbation_lt_half` ogranicza normę poprawki dla ℓ≥2 i 0≤u≤3/8 przez 1/2 ściśle. `firstKnot_inverse_norm_le_two` przenosi ograniczenie na normę istniejącej odwrotności. `firstKnot_schur_neg_of_bounds` daje ujemne dopełnienie Schura przy jawnych oszacowaniach ostatniej kolumny i wpisu diagonalnego. Lokalny `lake build Nuttall.ShiftFirstKnotNorm` przeszedł z trzema standardowymi aksjomatami Lean. Pełne sprawdzenie w CI jest otwarte. Pozostają kongruencja na bloku krytycznym oraz wyznacznik prawej granicy.

**K — znaki po obu stronach pierwszego węzła, tw. 6.3.** Dla ℓ=r−1 i M=2ℓ−1 kongruencja obejmuje blok ℓ+1, w którym prawa dolna pozycja pochodzi z pierwszej pochodnej ponad indeks momentu. Lematy `firstKnot_left_limit_pos` i `firstKnot_right_limit_neg` ustalają znak obu macierzy granicznych. W prawym bloku argument używa oszacowań \(\|B-J\|_2<1/2\), \(\|b\|_2<\sqrt3/2\) oraz \(c<-3/2\) i ujemnego dopełnienia Schura. `shiftedMomentWronskian_firstKnot_sign_change` wymaga tylko 3≤r i `Odd r`. Lokalna zmiana znaku zachodzi na dwóch otwartych przedziałach przylegających do \(\tfrac12\log 2\). Pełne [`lake build Nuttall` dla drzewa commita `6428494`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46157460378/job/141017228454) sprawdziło twierdzenie wraz z kongruencją, obiema granicami i przejściem od pochodnych do wrońskianu. Audyt końcowej deklaracji wykazał wyłącznie `propext`, `Classical.choice` i `Quot.sound`. Następny niezależny krok to zastosowanie zmniejszania liczby zmian znaku do skończonych różnic w tw. 3.1.


## Jak skrócić czas kompilacji

Punkt odniesienia (commit `824d9ca`): [pierwszy przebieg](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45967568402/job/140399822304) zbudował W5.Statement, Nuttall.Existence i Nuttall oraz zapisał cache projektu. [Powtórzenie na nowym runnerze](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/45967568402/job/140400739827) odtworzyło ten sam klucz (880 107 bajtów). Krok `lake build Nuttall` trwał odpowiednio 14,8 s i 4,4 s; za drugim razem log podaje `Replayed Nuttall.Existence`. Czasy wyłączają przygotowanie zależności. Mathlib jest pobierany z upstream, co przy obecnym małym celu zajmuje większą część całego przebiegu. Przy rozbudowie mierz oba etapy osobno. Zapis częściowego cache po błędzie jest skonfigurowany; oba pomiary dotyczyły udanych kompilacji.

- Lokalnie zachowaj checkout i `.lake`. Po zmianie dowodu użyj `lake build Nuttall.Existence` lub celu aktualnie zmienianego modułu. Po połączeniu modułów uruchom `lake build Nuttall`. Lake korzysta z poprzednich wyników i śladów zależności. Zmiana centralnej definicji może prawidłowo uruchomić przebudowę jej użytkowników. Z tego powodu trzymaj ciężkie obliczenia i końcowe zestawienia w modułach importujących definicje, nie odwrotnie.
- Na CI workflow [preprint.yml](../.github/workflows/preprint.yml) pobiera gotowe biblioteki przez `lake exe cache get Mathlib`. Osobny cache projektu obejmuje `.lake/build` wraz ze śladami Lake. Klucz zgodności zawiera system, architekturę i skrót narzędzi oraz rozwiązanych zależności. Dokładny wpis ma dodatkowo skrót źródeł. Po zmianie Lean, Mathlib albo schematu kompilacji rozpocznij od zgodnego zestawu. Przy podejrzeniu błędu cache odtwórz problem w świeżym katalogu budowy.
- Po zmianie pliku Lean workflow próbuje odtworzyć najbliższy zgodny wpis, a następnie zawsze wywołuje Lake. Po błędzie kompilacji może zapisać już zbudowane moduły. Lake wznowi pracę od nieaktualnych lub brakujących celów; przerwany dowód w jednym pliku jest kompilowany ponownie od początku tego modułu. Nie czyść całego cache przy błędzie elaboracji.
- Push na gałąź kanoniczną tworzy cache dostępny dla PR-ów do niej. Wpis zapisany na scalającej rewizji PR ma zakres tego PR. Po scaleniu polegaj na przebiegu kanonicznym. Aktualizacje samego planu i instrukcji pomijają preprint CI. Zmiany konfiguracji cache oraz kodu powinny mieć log rzeczywistej kompilacji.
- Aktualizując checker, certyfikat lub importowane dane, w tym samym PR uwzględnij wejście w zależnościach Lake, filtrach uruchamiania i kluczu cache. Przetestuj zmianę przykładowego wejścia, aby wykazać unieważnienie odpowiedniego dowodu. Przy błędzie najpierw odczytaj najwcześniejszy błąd właściwego modułu, potem ponów jego cel.
- Korzystaj ze standardowego publicznego runnera. Mierz osobno pobranie Mathlib, odtworzenie cache, kompilację i zapis. Zachowuj większe archiwa lub zwiększaj liczbę równoległych zadań tylko po pomiarze, gdy przynosi to zysk. Przy presji na limit pozwól wygasać starym kopiom. Nie zmieniaj płatnego limitu konta w ramach aktualizacji dowodów.

## Rejestr twierdzeń przyjętych z literatury

- `Nuttall.Literature.andreief`. Tożsamość determinantowa Andréiefa, P. J. Forrester, *Meet Andréief, Bordeaux 1886, and Andreev, Kharkov 1882–83*, równanie (1.7) i §2.1. W Lean przyjmuje σ-skończoną miarę rzeczywistą i całkowalność każdego produktu fᵢgⱼ. Zastosowanie w `Nuttall.signed_wronskian_eq_andreief_integral` sprawdza te warunki dla wag i pochodnych szeregu theta. [Źródło](https://arxiv.org/abs/1806.10411)

**L — współczynniki Cauchy’ego i geometria koła krytycznego.** `iteratedDeriv_phiComplexSummand_eq_oscillationCoefficient` formalizuje dokładne przeskalowanie pojedynczego składnika, z czynnikiem 4ᵏk!eᶻ i parametrem y=ka. `phiOscillationCoefficient_eq_circleIntegral` oraz `phiOscillationCoefficient_eq_angularIntegral` dają wzory całkowe dla dowolnego dodatniego promienia. `phiOscillation_exp_re_nonneg_and_zeros` wskazuje oba punkty maksymalnego modułu czynnika wykładniczego dla dodatniego rzeczywistego y na kole o promieniu π/2. Pełne [CI commita `3fe72b6`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46161271719/job/141028901425) skompilowało te wyniki, z trzema standardowymi aksjomatami Lean w audycie. Kolejny blok opisano poniżej.

**L — krzywizna siodła.** Na [gałęzi roboczej, commit `22f113a`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/commit/22f113af0b63ea13daabf922785409006749ca60) moduł `PhiOscillationSaddleCurvature` przeszedł lokalną kompilację i audyt. `phiOscillationAngularPhase_derivatives_at_saddle` przy równaniu a w eʷ=−1 dowodzi zerowania pierwszej pochodnej fazy kątowej oraz dokładnej wartości −(1+w) drugiej pochodnej. Moduł został następnie włączony do wspólnej kompilacji potwierdzonej poniżej.

**L — szereg współczynników, oszacowanie konturu i lokalna gałąź siodła.** `iteratedDeriv_phi_eq_oscillationCoefficient_tsum` zapisuje każdą rzeczywistą pochodną Φ jako sumę części rzeczywistych współczynników z czynnikiem 4ᵏk!eᵗ, a `summable_phiOscillationCoefficient_re` potwierdza sumowalność bezwzględną. `norm_phiOscillationCoefficient_le_of_circle_bound` dla y≥0 i ρ>0 przelicza górne ograniczenie B na −Re(exp w) po okręgu na jawne oszacowanie współczynnika z czynnikiem exp(yB)/ρᵏ. `exists_phiOscillationSaddleBranch` dla 1+w₀≠0 dostarcza analityczną lokalną gałąź w(x) exp(w(x))=w₀ exp(w₀) exp(−x) oraz w′(0)=−w₀/(1+w₀). `phiOscillationSaddleValue_derivatives_at_zero` wyprowadza P′(0)=1/w₀ i P″(0)=1/(w₀(1+w₀)) dla P=1/w−log w przy w₀ w obszarze głównej gałęzi logarytmu. Moduł krzywizny włączono do wspólnej kompilacji. Pełne [CI commita `74e1027`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46162921989/job/141034023425) potwierdziło ten blok z trzema standardowymi aksjomatami Lean. Dla 0<ρ≤π/2 lemat `norm_phiOscillationCoefficient_le_inner_circle` daje jawny czynnik exp(−y exp(−ρ) cos ρ). `exists_phiOscillationCriticalSaddle` ustala w górnym siodle dokładne wartości Re P′(0)=0, Im P′(0)=−1/(π/2) i Re P″(0)=−1/(1+(π/2)²). `phiOscillation_dominant_term_sign` przenosi znak na pełną pochodną pod warunkiem ścisłej dominacji w szeregu.

**L — jednostajna reszta kwadratowa.** `phiOscillationSaddle_uniform_local_quadratic` daje dla |v|≤1/2 resztę ≤2(A exp(W exp 1)+1)|v|³, gdy |a|≤A, |w|≤W i zachodzi równanie a w eʷ=−1. `exists_phiOscillation_uniform_gap_on_compact` daje dodatnią dolną granicę Re(exp w) na zwartym podzbiorze dysku |w|≤π/2, który omija ±iπ/2. Oba wyniki przeszły pełne [CI commita `c2d05e6`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46163315140/job/141035244339) i audyt trzech standardowych aksjomatów Lean. Następny blok rozwija wynik na ruchome kontury.

**L — strata na ruchomym konturze.** `phiOscillationSaddle_moving_phase_gap` dla zwartego zbioru kątów omijającego dwa kąty krytyczne daje stałą stratę w części rzeczywistej fazy względem poruszającego się siodła, gdy w i a są ciągłe w zerze, w(0)=iπ/2 i a(0)>0. `phiOscillationSaddle_local_real_phase_loss` daje stratę co najmniej cv²/4 dla rzeczywistej odchyłki v ze spełnionym warunkiem na resztę, gdy Re(1+w)≥c. Pełne [CI commita `1f0b235`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46163627597/job/141036219646) skompilowało te wyniki i wykazało trzy standardowe aksjomaty Lean. Następna deklaracja to `phiOscillationSaddle_gaussian_neighborhood_asymptotic`: normalizacja v przez √k, granica całki w otoczeniu siodła i kontrola domknięcia całki do całej osi.

**L — skala Gaussa i ogony.** `PhiOscillationGaussianScale` formalizuje skalę odcięcia k⁻²⁄⁵, wykładnik k⁻¹⁄⁵ w reszcie i wartość pełnej zespolonej całki Gaussa dla Re q>0. `phiOscillationSaddle_scaled_phase_error` ogranicza resztę wykładnika przez Ck⁻¹⁄⁵ wewnątrz odcięcia, a `phiOscillationSaddle_outer_local_decay` ogranicza moduł względnego czynnika wykładniczego przez exp(−ck¹⁄⁵/4) w pozostałej części otoczenia z lokalną stratą fazy. `phiOscillation_gaussian_truncation_le` i `phiOscillation_gaussian_tail_tendsto_zero` dają wspólne oszacowanie błędu obcięcia dla Re q≥c>0 i zanik tej granicy przy rosnącym odcięciu. Pełne [CI commita `3be4fc8`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46165431001/job/141041817446) skompilowało wszystkie deklaracje i wykazało wyłącznie trzy standardowe aksjomaty Lean. Następna deklaracja to `phiOscillationSaddle_inner_integral_le`, oszacowanie znormalizowanej całki na odcięciu po podstawieniu x=√k v.

**L — całka w stałym otoczeniu jednego siodła.** `phiOscillationSaddle_inner_integral_le` porównuje całkę po podstawieniu x=√k v z pełną zespoloną całką Gaussa. `phiOscillationSaddle_amplitude_error` ogranicza odchylenie znormalizowanego czynnika amplitudy od 2a² exp(9w/4), jednostajnie dla ograniczonych a i w. `phiOscillationSaddle_gaussian_neighborhood_asymptotic` daje jednostajną granicę na ustalonym oknie |v|≤δ przy Re(1+w)≥c>0, równaniu siodła oraz ograniczeniach δ≤1/2 i 2(A exp(W exp 1)+1)δ≤c/4. Po normalizacji przez √k wartością wiodącą jest 2a² exp(9w/4)(2π/(1+w))^(1/2). `phiOscillation_angular_integrand_factor` identyfikuje tę amplitudę i fazę z przesuniętym kątowym integrandem Cauchy’ego dla k≥1 i w≠0. Pełne [CI commita `5988442`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46166181411/job/141044102504) zbudowało wszystkie moduły. Audyt nowych deklaracji wykazał wyłącznie trzy standardowe aksjomaty Lean.

**L — rozkład całki na dwa sprzężone siodła.** `phiOscillation_angular_window_conj` identyfikuje wkład dolnego okna jako sprzężenie wkładu górnego dla rzeczywistego parametru. `phiOscillation_angular_window_factor` daje dokładny czynnik k² exp(k(1/w−log w)) i lokalną całkę znormalizowaną. `phiOscillationCoefficient_two_saddle_decomposition` rozkłada współczynnik na Re wkładu górnego podzieloną przez π i błąd ograniczony przez punktową stratę wykładnika na dopełnieniu. Wymaga rozłącznych okien mieszczących się w [−π,π], k≥1, a>0 i równania siodła. `phiOscillation_movingComplement_subset` umieszcza dopełnienia obu przesuwających się okien we wspólnym zbiorze zwartym omijającym ±π/2. Pełne [CI commita `a1ed6e6`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46166674519/job/141045635017) zbudowało moduły, a audyty wykazały tylko trzy standardowe aksjomaty Lean.

**L — jednostajna asymptotyka współczynnika pojedynczego składnika theta.** `exists_phiOscillation_uniform_contour` wybiera jeden rzeczywisty przedział |x|≤τ i jednolite marginesy krzywizny oraz straty wykładnika dla a=exp(x)/(π/2). `phiOscillationCoefficient_normalized_error_le` ogranicza błąd po normalizacji przez √k/(k² exp(k Re z)), gdzie z=1/w−log w, przez błąd Gaussa podzielony przez π oraz składnik O(√k exp(−kγ)). `phiOscillationCoefficient_two_saddle_asymptotic` daje dla każdego ε>0 jeden próg k naturalnego i w każdym |x|≤τ błąd mniejszy od ε wobec Re(e^(ik Im z)·2a² exp(9w/4)·(2π/(1+w))^(1/2))/π. Pełne [CI commita `940474b`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46167107774/job/141046979757) potwierdziło kompilację i wyłącznie trzy standardowe aksjomaty Lean.

**L — lokalna ekspansja z §3.1.** `phiOscillationCoefficient_local_expansion` na wspólnym przedziale |x|≤τ daje zbieżność jednostajną po normalizacji przez k^(3/2) exp(kH(x)), z wyrazem wiodącym 2 Re(A(x) exp(ikΘ(x))) i amplitudą A(x)=2a(x)² exp(9w(x)/4)/sqrt(2π(1+w(x))) na głównej gałęzi. Na tym przedziale |A(x)| ma dodatnią dolną granicę. `phiOscillationSaddle_real_profile` pozwala wybrać współczynniki dolnego i górnego ograniczenia H(0)−H(x) dowolnie blisko β/2, gdzie β=1/(1+(π/2)²), oraz odpowiadające jednostajne oszacowanie Θ′(x)≤−(1−η)/(π/2) dla dowolnego η>0. `phiOscillationCoefficient_im_eq_zero` stwierdza rzeczywistość współczynnika. `phiOscillation_outer_radial_envelope` i `phiOscillation_inner_radial_envelope` dają jawne oszacowania punktowe po obu stronach promienia krytycznego. Pełne [CI commita `c1f00a7`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46167781676/job/141049061021) skompilowało ten blok i wykazało wyłącznie trzy standardowe aksjomaty Lean.

**L — separacja składników w §3.2.** `exists_phiOscillation_fixed_contours` wybiera dwa stałe promienie dla parametrów poza przedziałem siodłowym. `exists_phiOscillation_nonlocal_bounds` daje wspólne C, γ, β>0, czynnik Ck²(1+a)² oraz straty wykładnika γ dla a≤a₋ i γ+β(a−a₊) dla a≥a₊. Punktem odniesienia jest H(0)=−log(π/2) z `phiOscillation_critical_height`. `phiOscillation_local_competitor_height_gap` przenosi rozdzielenie parametrów i dwustronną stratę kwadratową na lukę (b₁α²−b₂h²)/n² między wysokościami składnika głównego i lokalnego konkurenta, jeżeli α+h≤2n/(n+1). `phiOscillation_relative_error_le_inv` potwierdza zanik docelowego czynnika n√k exp(−ck/n²) jednostajnie dla n≤√k/log k, jawnie przez 1/k dla log k≥max(1,2/c). Pełne [CI commita `1ce9b02`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46168234972/job/141050500914) zbudowało moduły i potwierdziło audyt trzech standardowych aksjomatów Lean.

**L — sumowanie oszacowań składników theta.** `phiOscillation_bounded_index_count` daje skończoność oraz granicę (√(a₊/a_min)+2)n na liczbę j z aₙ(j/n)²≤a₊, gdy aₙ≥a_min>0 i n≥1. `phiOscillation_gaussian_tsum_ratio_le` daje granicę 1+n√(π/b)/2 dla sumy exp(−b(j/n)²). `exists_phiOscillation_high_tsum_le` ogranicza ogon ważony wielomianem (1+aⱼ)² przez Cn jednostajnie dla aₙ w ustalonym dodatnim przedziale i k≥1. `exists_phiOscillation_theta_sum_le` łączy oba zakresy, dając Cn(L+M), gdy składniki w pierwszym zakresie są ograniczone przez L, a w ogonie przez M razy wskazaną wagę. Pełne [CI commita `99f08a7`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46168666508/job/141051861171) zbudowało ten blok. Audyt wszystkich czterech nowych twierdzeń wskazuje trzy standardowe aksjomaty Lean.

**L — jednostajna dominacja na pasmach.** `phiComplexCoordinate_at_band` zapisuje dokładną współrzędną przez (j/n)². `phiOscillation_competitor_sum_le` składa trzy zakresy parametrów przy lokalnym oszacowaniu współczynnika i dwóch jawnych marginesach względem straty na konturach. `phiOscillation_competitor_uniform_le_inv` zapewnia te marginesy jednostajnie dla log k≤n≤√k/log k i |x|≤h/n. `phiOscillation_band_asymptotic` dla 0<h<1 i (1+η)h²<1−η wyprowadza lokalne oszacowanie z rozwinięcia siodłowego oraz daje na tych samych pasmach błąd konkurentów po normalizacji ograniczony przez C/k. `phiOscillation_phase_samples` daje N+1 uporządkowanych rozwiązań na siatce dla ciągłej ściśle malejącej fazy o rozpiętości co najmniej (N+1)d. Pełne [CI commita `549b60f`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46180235194/job/141087911165) potwierdziło kompilację oraz audyt trzech standardowych aksjomatów Lean.

**L — zliczenie oscylacji.** `phiOscillation_band_lattice_sign` używa fazy kΘ(x)+arg A(0). Ciągłość amplitudy na kurczących się pasmach daje błąd dowolnie mały po zastąpieniu A(x) przez A(0). Jednostajna granica C/k pozwala przenieść ścisły znak składnika głównego na pełną pochodną Φ. `phiOscillation_band_samples` daje na każdym paśmie uporządkowane punkty naprzemiennych znaków. `phiOscillation_band_geometry` potwierdza dodatniość i rozłączność pasm. `phiOscillation_band_counts` uwzględnia sumę odwrotności, całkowite zaokrąglenia i stratę najwyżej dwóch zmian na pasmo. `eventually_phiOscillationAtRate` składa pasma i daje dokładną granicę z lematu 3.2 dla każdego a<2/π², a `eventually_kernelIntegrationOrder_lower` podstawia ją do twierdzenia 3.1. Pełne [CI `61f35e5`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46181185421/job/141090860899) zweryfikowało oba twierdzenia. Audyt lematu 3.2 wykazał trzy standardowe aksjomaty Lean, a twierdzenie 3.1 korzysta dodatkowo z wcześniej przyjętych `Literature.andreief` i `Literature.variationDiminishing`.

**K — wniosek 6.1.** `kernelIntegrationOrder_ratio_bounds` dowodzi 1≤liminf m(r)/r≤limsup m(r)/r≤2. Dolna strona bierze twierdzenie 3.1 dla ε=1 i dzieli przez r>0. Górna strona używa nierówności m(r)≤2r dla dostatecznie dużych r z etapu U. Pełne [CI `f9b2426`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46181536951/job/141091974331) potwierdziło wniosek. Audyt wykazuje trzy standardowe aksjomaty Lean oraz wcześniej zadeklarowane wyniki Andréiefa i zmniejszania liczby zmian znaku.

Jawny próg od 10¹¹ został zweryfikowany. Pozostałe zakresy wymagają ścisłego odtworzenia certyfikatów skończonych.

**F — ilościowa kontrola odcięcia.** `shiftCriticalCutoff_large_rank_bounds` dla rzeczywistego r≥10¹¹ dowodzi B(r)>7 oraz B′(r)=(1+1/log(384r))/(4r), skąd rB′(r)<13/50. `shiftCriticalCutoff_large_rank_start_le` daje B(10¹¹)<193/25. Obie deklaracje przeszły kompilację lokalną i audyt trzech standardowych aksjomatów Lean. Pełne [CI `feed50c`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46182266696/job/141094279384) potwierdziło kompilację i audyt.
**F — ilościowa kontrola poprawki.** `shiftCriticalCorrection_strictAntiOn` dowodzi ścisłej monotoniczności malejącej E=B(1/r+√(π/r)) od rzeczywistego progu 10¹¹. `shiftCriticalCorrection_large_rank_lt` daje na tej półosi E<0,000044, na podstawie racjonalnej granicy w punkcie startowym. Obie deklaracje przeszły kompilację lokalną i audyt trzech standardowych aksjomatów Lean. Pełne [CI `feed50c`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46182266696/job/141094279384) potwierdziło kompilację i audyt.

**F — ilościowa kontrola P, Q, D.** Moduł `ShiftEarlierQuantitative` dowodzi ścisłego malenia każdego z tych wyrażeń od r=10¹¹ dla b=4 oraz dla b=B(r). `shiftEarlier_four_bounds` daje odpowiednio P<0,013, Q<0,013, D<0,001 zaś `shiftEarlier_cutoff_bounds` daje P<0,303, Q<0,672, D<0,001. Obie granice obowiązują od progu i pozostawiają ścisły margines po dodaniu ostatniego indeksu. Kompilacja lokalna i audyt trzech standardowych aksjomatów Lean zakończyły się powodzeniem. Pełne [CI `7408cad`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46183918828/job/141099452195) potwierdziło wynik. Oddzielne oszacowania sumuje zweryfikowane `norm_earlier_shift_sum_le_quantitative`.

**F — pokrycie bloków 1450–10¹¹−1.** `preprintRankBlocks_cover` sprawdza inkluzywne końce 116 bloków z `upper/wyniki/1450.log` i dowodzi, że żaden rząd w docelowym zakresie nie jest pominięty. `exists_rankBlock_of_check` dowodzi poprawności sprawdzania pokrycia, a konkretne dane sprawdza `decide`. Moduł przeszedł kompilację lokalną i audyt. Pełne [CI `9ee92ad`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46184767958/job/141102088117) potwierdziło wynik. Pozostaje certyfikacja marginesu każdego bloku i pokrycia indeksów aktywnych wyrazów theta.

**F — jawny próg analityczny.** `norm_earlier_shift_sum_le_quantitative` dowodzi ograniczenia P+Q+D dla wcześniejszych wyrazów sumy theta. `norm_summedCorrectedShiftCore_sub_lt_of_large_rank` dodaje ostatni wyraz i poprawkę E, dając normę ściśle poniżej 1 dla każdego r≥10¹¹. `signRegularWronskians_two_mul_of_large_rank` rozciąga dodatni znak na węzły, wyznaczniki ewaluacyjne i cały obszar całkowania za pomocą wcześniej zweryfikowanego oszacowania względnego ogona. Wynik `kernelIntegrationOrder_le_two_mul_of_large_rank` daje m(r)≤2r dla każdego naturalnego r≥10¹¹. Pełne [CI `d527c3b`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46185158016/job/141103320844) potwierdziło kompilację oraz audyt. Oszacowania normy używają tylko standardowych aksjomatów Lean. Przejście całkowe używa przyjętej tożsamości Andréiefa.

**F — pokrycie skalarnych przedziałów K.** `preprintScalarRankBlocks_checked` sprawdza wszystkie 99 bloków skalarnych z `upper/wyniki/1450.log` na zakresie 1450–16405452. `scalarCutoffIndex_bounds` potwierdza, że końcowy K jest częścią całkowitą exp(2b), używając wymiernego szeregu Taylora. `scalarBlockCover_of_check` odzyskuje wcześniejsze indeksy przy ścisłym K<K_b i wymaga ponownego sprawdzenia K=K_b. Hipoteza o oszacowaniach centralnych jawnie obejmuje wszystkie r od dolnego końca bloku. `scalarRankBlock_dimensions` potwierdza granice na parametry macierzy, a `scalarLookupBin_bounds` wyprowadza przedział tablicy norm z podanych obwiedni logarytmów. Pełne [CI `39cd5b3`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46186588547/job/141107772993) potwierdziło kompilację i audyt. Pozostają rachunek norm, certyfikacja logarytmów, ogony dla odcięć blokowych i 17 bloków analitycznych.

**F — skalarna suma z zaokrągleniem.** `scalarLogBin_bounds` certyfikuje stałoprzecinkowe logarytmy przez wymierne przedziały wykładnicze. Ten sam przedział służy do sprawdzenia podłogi exp(2b). `scalarWeight_sound` sprawdza wagi przez podniesienie do kwadratu, a `scalarNormScore_sound` składa rzeczywiste oszacowania wyrazów w całkowitoliczbową sumę z zaokrągleniem w górę. `scalarNormBinProduct_bound` i `scalarNormBin_scale_bound` formalizują dwa składniki obwiedni w binach. `firstScalarCell_score` odtwarza 1037025/1048576 dla K=97 w pierwszym bloku rang. Lean certyfikuje też wagi, biny logarytmów i wymierny koszt pierwszego wyrazu. `firstScalarCell_margin_of_normBounds` daje ścisły margines przy jawnej hipotezie o wpisach tablicy norm. Dla K<2 korzystamy bezpośrednio z `norm_summedCorrectedShiftCore_sub_lt_of_lastActiveTheta_lt_two`. Pełne [CI `07b87ab`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46187065213/job/141109234698) potwierdziło kompilację i audyt.

**F — część symetryczna i współczynniki centralne.** `realMatrixSymmetricPart_shiftCore_parity` wyzerowuje wpisy między różnymi parzystościami. `norm_le_of_matrixColor_bounds` daje wspólną granicę normy operatorowej z obu bloków. `signed_det_pos_of_shiftSymmetric_margin` i jego wersje dla wrońskianów przekładają margines symetryczny na ścisły znak, z uwzględnieniem węzłów dla k<L. `shiftScalarCircleModuli_average_le` uzyskuje poprawiony czynnik Gaussa z parametrem M−2t−2t². `abs_shiftReflectionPower_entry_scalar_central` daje stałą 0,887 dla centralnych wpisów po normalizacji. Celowany build części macierzowej i obwiedni przeszły lokalnie. Pełne [CI `b8ab2d3`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46187836949/job/141111640686) potwierdziło kompilację i audyt.

**F — ostrzejsze oszacowanie centralne i norma Frobeniusa.** `shiftAngularGaussian_average_le_585` daje stałą 0,585 dla parametru Gaussa co najmniej 16. `abs_shiftReflectionPower_entry_scalar_central_le_585` przenosi ją na znormalizowane wpisy. W obu przypadkach tablicy wspólna redukcja współczynnika wykorzystuje tę samą symetryzację i wzór Cauchy’ego. `norm_shiftScalarNearParity_le` daje normę centralnej kompresji pojedynczej parzystości z czynnikiem 1/(1−s⁴). Celowane kompilacje i audyt zakończyły się powodzeniem. Pełne [CI `de08e3e`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46188446952/job/141113541008) potwierdziło kompilację i audyt.

**F — zewnętrzna część bloków parzystości.** `norm_shiftScalarParity_sub_near_le` daje 2s^t dla pozostałości po odjęciu centralnej kompresji. `norm_realMatrixSymmetricPart_shiftCore_le` składa oba bloki i daje C/(1−s⁴)+2s^t dla części symetrycznej podpisanej macierzy C_d, gdzie C ogranicza centralne wpisy T. Celowany build i audyt zakończyły się powodzeniem. Pełne [CI `1e5a9d1`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46188717514/job/141114384296) potwierdziło kompilację i audyt.

**F — poprawka dla dodatnich przesunięć.** `norm_shiftCorrectionMatrix_diagWeight_le` sprawdza majorantę Frobeniusa V_d D_0 z zachowaniem dokładnej wartości przekątnej. `norm_shiftScalarCorrection_terms_le` składa oba składniki z czynnikiem 2s^h przed przemnożeniem przez u/N. Dowody i audyt przeszły lokalnie. Pełne [CI `5a902dc`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46189176329/job/141115837711) potwierdziło kompilację i audyt.

**F — pierwszy wyraz theta i składanie norm.** `norm_firstScalarSigned_term_le` dowodzi kosztu b(1/r+√(π/r)/2) dla pierwszego wyrazu. `norm_scalarCorrected_fine_le` łączy części centralną i zewnętrzną z poprawką dla dodatniego przesunięcia. `norm_scalarCorrected_coarse_le` daje wspólną granicę opartą na kontrakcji. `scalarNormBin_parity_denominator`, `scalarNormBin_correction_sq` i `scalarNormBin_power_of_check` dają pierwsze reguły certyfikujące zaokrąglenia tablicy. Celowane kompilacje i audyt przeszły lokalnie. Pełne [CI `c37a0b5`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46190464153/job/141119827924) potwierdziło kompilację i audyt. Następny krok to użycie dokładnego checkera norm dla wszystkich binów komórki K=97.

**F — obliczenia tablicy dla komórki K=97.** `scalarNormBin_base_of_check`, `scalarNormBin_correction_cost_of_check` i `scalarNormBin_large_of_bound` przekładają kontrolowane liczby całkowite na granice norm. `FirstScalarNormData.firstScalarNormTable_checked` sprawdza wszystkie wpisy wymagane przez przedziały logarytmów pierwszej komórki. Potęgi są liczone dokładnie i zaokrąglane raz w górę. `firstScalarCell_off_knots` wykazuje, że u≤2,29 i K=97 wykluczają węzły theta. Celowane kompilacje przeszły lokalnie. Pełne [CI `9de3ba5`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46191246816/job/141122277458) potwierdziło kompilację i audyt. Następna deklaracja to `firstScalarCell_termwise_norm`, która składa te wyniki dla każdego dodatniego przesunięcia w komórce.

**F — maksimum tablicy w zakresie indeksów.** `scalarRangeMax_of_mem` certyfikuje pojedyncze okno długości 2^e, a `scalarRangeMax_lookup` pokrywa zakres binów dwoma oknami jak w `verify.py`. Celowany build i audyt przeszły lokalnie. Pełne [CI `b08d1f9`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46192157654/job/141125189311) potwierdziło kompilację i audyt. Lemat jest niezależny od dowodu macierzowej dodatniości dla K=97. Kolejny krok to użycie go w skalarnej sumie dla wszystkich K od 2 do 97 pierwszego bloku.

**F — przejście od tablicy do wrońskianu K=97.** `firstScalarCell_termwise_norm` wiąże obliczoną tablicę z normami poszczególnych przesunięć. `firstScalarCell_certified_margin` dowodzi ścisłego marginesu dla pełnej sumy theta. `shiftedMomentWronskian_pos_of_firstScalarCell` daje dodatniość dla r≥1450, 1≤k≤p≤r, 0<u≤2,29 i K=97. Podział dowodu minimum i kontroli pierwiastka na lematy parametryczne usunął nadmierną redukcję jądra. Pełne [CI `9d25419`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46241249329/job/141278318942) potwierdziło kompilację i standardowe aksjomaty. Następna deklaracja to formalne ograniczenie skalarnej sumy dla wszystkich K od 2 do 97 pierwszego bloku.

**F — tablica maksimów dla kolejnych komórek.** `scalarSparseLevel_getD` dowodzi równoważności obliczanych tablic z definicją okna. `scalarSparseQuery_sound` wybiera szerokość przez `Nat.log2` i ogranicza każdy wpis w żądanym zakresie. `scalarSparseCachedQuery_eq` umożliwia użycie tych samych obliczonych poziomów dla wszystkich sum. Celowana kompilacja i audyt przeszły lokalnie. Pełne [CI `3d173df`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46241547866/job/141279260409) potwierdziło kompilację i audyt. Następny krok to dokładny replay skalarnej sumy dla wszystkich K od 2 do 97.

**F — przedziały tablicy dla całego pierwszego bloku.** `scalarFirstBlock_lookup` obejmuje każde K od 2 do 97 i każdy aktywny n od 2 do K, używając sprawdzonych logarytmów. `scalarFirstBlockBins_lower` zawęża potrzebne wpisy do indeksów od 619 do 4095. Kompilacja modułu i audyt przeszły lokalnie. Pełne [CI `7b176ae`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46242183807/job/141281245622) potwierdziło kompilację i standardowe aksjomaty. Obliczenie `#eval` dało maksymalną sumę całkowitą 1037021 przy skali 1048576. Jedno sprawdzenie całej sumy przez jądro przekroczyło pamięć. Jądro sprawdziło próbkę 128 dokładnych wartości tablicy. Następna deklaracja to `firstScalarBlockScoreMax_checked`, po sprawdzeniu porcji tablicy i przeliczeniu wszystkich komórek z użyciem tych wartości.

**F — analityczne pokrycie pierwszych dwóch komórek.** Deklaracje z `FiniteScalarInitialCells.lean` stosują istniejące oszacowanie ostatniego wyrazu. Dla r≥256 oraz K≤2 kontrolują pełną normę, skąd wynika dodatniość poza węzłami oraz w węzłach przy k<2r−p. Pełne [CI `3a8965d`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46242920461/job/141283557993) potwierdziło kompilację i standardowe aksjomaty. W pierwszym bloku pozostają sumy dla 3≤K≤96.


**F — pierwszy blok skalarny i poziom 2r dla r≤8, oczekuje na CI.** `FiniteScalarFirstEnvelope` sprawdza granicę normy korzystając z tablicy rzadkich maksimów. `FiniteScalarFirstBlock` sprawdza wyniki dla 3≤K≤96 i składa części centralne na 0<u≤2,29, włącznie z węzłami dla k<2r−p. `signRegularWronskians_two_mul_of_rank_le_eight` podnosi poziom całkowania do dokładnie 2r, włącznie z t=0. Do `r=1450…1454` pozostaje skończone oszacowanie ogona całki. Status tw. 4.1 pozostaje otwarty.


**F — obliczenie sum pierwszego bloku.** Zamiast ręcznie zmaterializowanej obwiedni użyto tablicy rzadkich maksimów z `FiniteScalarSparseTable`. `firstScalarNormTable_le_rangeNormBound` przeszedł lokalny build i korzysta wyłącznie z trzech standardowych aksjomatów Lean. Obliczenie dla 3≤K≤96 przeszło lokalnie z jedną zależnością od `native_decide`. Warianty jądrowe przekraczały pamięć i głębokość redukcji. Pełny build z przejściem do wrońskianu oczekuje na CI.


**F — odcięcia ogonów i średnia logarytmiczna.** `preprintFiniteSliceCutoff_checked` sprawdza 116 odcięć z `upper/wyniki/1450.log`, a `finiteSliceCutoff_sound` dowodzi obu rzeczywistych nierówności z §4.3. `integral_log_clipped_distance_lower` i `exp_setAverage_log_le_setAverage` dają dolną granicę średniej logarytmicznej odległości i krok Jensena. `lake build Nuttall.FiniteSliceCutoffs Nuttall.ShiftSliceLogDistance` przeszedł lokalnie, a audyt wykazał trzy standardowe aksjomaty. Pełne CI w toku. Pozostaje powiązać te lematy z czynnikami w gęstości przekroju i oszacować masę zewnętrzną.


**F — czynniki w przekroju centralnym.** Pełny [CI `3c77202`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46311837154) zweryfikował 116 odcięć i lematy logarytmiczne. `clippedDistance_mul_rootScale_le` i `clippedDistance_mul_vandermondeScale_le` łączą odległości obcięte w 1/3 z unormowanymi czynnikami pierwiastków i Vandermonde’a. Oba lematy przeszły kontrolę Lean z trzema standardowymi aksjomatami. Następny krok to złożenie iloczynów czynników i całkowanie logarytmu, aby uzyskać względną granicę masy ogona.


**F — składanie czynników i jednostajna granica prefaktora.** [Pełne CI `fc78997`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46312547915) zweryfikowało znormalizowane nierówności czynników. `integral_prod_lower_of_log_integrals` i `log_scaled_clipped_distance` składają średnie logarytmiczne. `coeff_norm_mul_prod_le_eval_norm` przenosi tę kontrolę na wielomian z osobnym ograniczeniem dla każdego pierwiastka. `exists_preprintFiniteSliceCutoff` wybiera sprawdzone odcięcie dla każdego rzędu w zakresie 1450≤r<10¹¹, a `finiteTail_prefactor_lt` przenosi nierówność na każdą skalę X≥π. Wszystkie wymienione deklaracje przeszły lokalną kontrolę z trzema standardowymi aksjomatami. Pozostaje złożyć je na rzeczywistej gęstości przekroju.


**F — wspólny dowód ogona i pełny pierwszy zakres, zweryfikowane.** [Pełne CI `194cf15`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46313141065) zweryfikowało dodatniość centralną na 0<u≤2,29 i ścisłe znaki dla r≤8 przy 2r całkowaniach. Jedna skończona kontrola sum polega na `native_decide`. [Pełne CI `edadbfd`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46313143763) zweryfikowało obliczenia odcięć, prefaktor i składanie średnich logarytmicznych. `shiftSlice_finite_central_mass_lower` i `shiftSlice_finite_tail_mass_upper` wiążą oszacowania z gęstością przekroju. `shiftedOrthant_finite_relative_tail_le` składa przekroje, a `signRegularWronskians_two_mul_of_firstFiniteRankBlock` domyka zakres 1450≤r≤1504, ponieważ pierwszych 11 bloków ma to samo odcięcie 2,29. Pozostałe skończone zakresy wymagają certyfikatów znaku.

[Pełne `lake build Nuttall` dla rewizji `3c28d9a`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46314403038/job/141507856093) potwierdza ścisłe znaki przy poziomie 2r oraz `kernelIntegrationOrder_le_two_mul_of_firstFiniteRankBlock`. Audyt tej deklaracji wykazał trzy standardowe aksjomaty Lean, przyjętą tożsamość Andréiefa oraz jeden certyfikat sum obliczony przez `native_decide`. `shiftedOrthant_finite_relative_tail_le` stosuje się do wszystkich bloków z `preprintFiniteSliceCutoffs`. Następny brakujący przypadek skalarny ponownie sprawdza złączenie K=97 i dodaje K=98,99 do odcięcia 2,30. Pełne twierdzenie 4.1 pozostaje otwarte dla pozostałych rang.

**F — certyfikaty wszystkich 99 bloków skalarnych.** `FiniteScalarRowCertificate` sprawdza przedziały logarytmów i ważone sumy dla grup aktywnych indeksów theta. `FiniteScalarRowReplay` dowodzi, że każdy dodatni wynik checkera daje ścisły margines macierzy. `signRegularWronskians_two_mul_of_scalarRankBlocks` składa część centralną i ogon dla wszystkich 1450≤r≤16 405 452, wszystkich 1≤p≤r i t≥0. `kernelIntegrationOrder_le_two_mul_of_scalarRankBlocks` daje m(r)≤2r na tym przedziale. [Pełne CI commita `f676a86`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46319010674/job/141522526768) potwierdziło kompilację i audyt. Końcowy dowód zależy od trzech standardowych aksjomatów Lean, tożsamości Andréiefa i dwóch obliczeń `native_decide` dla przedziałów logarytmów oraz całkowitoliczbowych sum.

**F — wszystkie rzędy od 1450.** `FiniteAnalyticShiftBound` kontroluje ścisły margines ostatnich 17 skończonych bloków przez granice sum ważonych, a `FiniteAnalyticRankCertificates` sprawdza potrzebne nierówności wymierne na tych blokach. `signRegularWronskians_two_mul_of_rank_ge_1450` obejmuje każdy r≥1450 i wszystkie 1≤p≤r oraz t≥0. Z niego `kernelIntegrationOrder_le_two_mul_of_rank_ge_1450` daje m(r)≤2r. [Pełne CI commita `785606e`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46320585973/job/141527532761) potwierdziło kompilację i audyt. Końcowy wynik korzysta z trzech standardowych aksjomatów Lean, tożsamości Andréiefa oraz trzech testów `native_decide`.

**F — odcięcia i dwie początkowe komórki dla małych rzędów.** `shiftedOrthant_smallRank_relative_tail_le` kontroluje względną masę ogona dla każdego 9≤r≤32. `shiftedMomentWronskian_pos_of_smallRank_initialCells` i wariant w węzłach dają ścisły znak przy K≤2 dla r≥9. `signRegularWronskians_two_mul_of_smallRank_centralCells` składa te wyniki i wskazuje brakujące przypadki K≥3 aż do sprawdzonego odcięcia. [Pełne CI commita `a4fa56c`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46321323659/job/141529868153) potwierdziło kompilację. Oszacowanie ogona i pierwsze dwie komórki korzystają wyłącznie z trzech standardowych aksjomatów Lean, a twierdzenie składające korzysta również z tożsamości Andréiefa.

**F — trzy dodatkowe bloki skalarne.** Dla mniejszych rzędów siatka okien w oszacowaniu parzystości obejmuje kolejne wartości całkowite, a rozgałęzienie stosuje próg deficytu 16. Checker i oszacowanie ogona dają `signRegularWronskians_two_mul_of_lowerScalarRankBlocks` dla 1312≤r≤1449. `kernelIntegrationOrder_le_two_mul_of_rank_ge_1312` składa ten zakres z wynikiem dla r≥1450. [Pełne CI commita `8c8a1c5`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46322459666/job/141533509980) potwierdziło kompilację i audyt. Końcowy dowód dla r≥1312 korzysta z trzech standardowych aksjomatów Lean, tożsamości Andréiefa i czterech sprawdzeń `native_decide`.

**F — wzór do sprawdzenia komórek dla małych rzędów.** [`bilinearCoeff_eq_chooseSum`](../Nuttall/ShiftCoefficientFormula.lean) oblicza współczynnik z sumy dwumianowej. `correctedShiftCore_apply_chooseSums` wyraża wpis macierzy poprawionej przez dwie sumy prefiksowe dla k≤M+1 i dowolnych rzeczywistych u oraz d. Obie deklaracje przeszły lokalny `lake build Nuttall.ShiftCoefficientFormula` oraz [pełny CI commita `7338069`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46369032267/job/141681335154).

**F — checker komórek dla małych rzędów.** `SmallShiftMatrix.score_sound` wiąże całkowitoliczbowy wynik z normą operatorową i obejmuje wszystkie mniejsze wiodące bloki tej samej macierzy. `SmallRankCentralGrid.signs_of_checked_grid` sprowadza przypadek 9≤r≤32 do sprawdzenia siatki do ustalonego odcięcia. Siatka dzieli komórki do wskazanej głębokości i ogranicza każdą z nich wymiernymi oszacowaniami sąsiednich węzłów. Oba moduły przeszły [pełny CI commita `9e17a0d`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46370821271/job/141686974698).

**F — certyfikat r=9, zweryfikowane.** `signRegularWronskians_two_mul_rank_nine` daje wynik dla 18 całkowań, wszystkich 1≤p≤9 i t≥0. Dane to odcięcie u≤1, maksymalny indeks K=7 i siatka 1/128 z maksymalnie pięcioma podziałami każdej komórki. `kernelIntegrationOrder_le_two_mul_of_rank_le_nine` składa tę deklarację z wcześniejszym zakresem r≤8. [Pełny CI commita `9e17a0d`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46370821271/job/141686974698) potwierdził trzy standardowe aksjomaty Lean, przyjętą tożsamość Andréiefa i jeden test siatki przez `native_decide`. Następny skończony przypadek to r=10, dla którego dotychczasowe odcięcie również wynosi u≤1.

**F — centralny wpis w teście Schura.** [`shiftCore_last_diag_eq_shiftedLegendre`](../Nuttall/ShiftLegendreCentral.lean) utożsamia podpisany centralny wpis macierzy bez poprawki z wielomianem Legendre’a rzędu ℓ w punkcie 1−2d², gdzie ℓ=r−1 w przypadku p=k=r. Dowód korzysta ze wzoru dwumianowego, reguły Leibniza i wzoru Rodriguesa z Mathlib. [Pełne CI commita `d766595`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46372322377/job/141691775931) potwierdziło trzy standardowe aksjomaty Lean. Do domknięcia przypadków Schura pozostają ograniczenia kolumny sprzęgającej i pozostałych bloków, test nierówności Schura oraz sprawdzenie przedziałów.

**F — rząd 10 i szybszy rachunek przedziałowy.** Checker buduje tablice potęg przyrostowo, dzieli przez skalę dwójkową przez przesunięcie bitowe i mnoży przez całkowite współczynniki dwumianowe bez dodatkowych zaokrągleń. `signRegularWronskians_two_mul_rank_ten` używa siatki początkowej 1/128 z odcięciem u≤1 i K≤7. Dopuszcza maksymalnie siedem dyadycznych podziałów komórki. [Pełne CI commita `db1b933`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46372779254/job/141693256304) zweryfikowało certyfikat dla 20 całkowań oraz ponownie certyfikat dla 18 całkowań. `kernelIntegrationOrder_le_two_mul_of_rank_le_ten` korzysta z trzech standardowych aksjomatów Lean, tożsamości Andréiefa i dwóch sprawdzeń siatek przez `native_decide`. Następny przypadek to r=11 z tym samym odcięciem u≤1.

**F — liczbowa nierówność Schura i macierz porównawcza.** [`det_pos_of_symmetricPart_preprintParitySchur`](../Nuttall/ShiftScalarSchur.lean) wyprowadza dodatni wyznacznik z trzech testów §4.4 pod warunkiem podanych oszacowań bloków, sprzężenia i centralnego wpisu. `quadraticLower_sub_one_of_symmetricPart_error_le` uzasadnia odjęcie e₁I na podstawie granicy normy pominiętej poprawki. [`sum_firstCorrectedShift_last_off_sq_le`](../Nuttall/ShiftSchurFirstColumn.lean) daje oszacowanie g₀² dla pierwszego wyrazu theta, a `firstCorrected_add_uncorrected_central_diag` daje dokładnie 1−u/N+Sℓ na przekątnej macierzy porównawczej. `norm_shiftSchurComparison_error_le` ogranicza jej błąd sumą norm poprawek wyrazów n≥2. [Pełne CI commita `8ca9567`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46375067614/job/141700552391) potwierdziło kompilację oraz trzy standardowe aksjomaty Lean.

**F — oszacowanie e₁ i rozkład na parzystości.** [`norm_shiftSchurComparison_error_le_budget`](../Nuttall/ShiftSchurComparisonEstimate.lean) podstawia dokładną sumę e₁ z §4.4, wykorzystując udowodnione wcześniej oszacowanie dwóch składników poprawki. `shiftSchurComparison_cross_parity_zero` wykazuje zera pomiędzy indeksami różnej parzystości, również po zachowaniu poprawki pierwszego wyrazu theta. [Pełne CI commita `d4e56b5`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46375529790/job/141702035800) potwierdziło obie deklaracje z trzema standardowymi aksjomatami Lean.

**F — odcięcie centralnego indeksu.** `shiftSchurComparison_leading_submatrix` pozwala usunąć centralny wiersz i kolumnę, zachowując stopień M i otrzymując macierz porównawczą dla mniejszego wiodącego bloku. [Pełne CI commita `fbb5271`](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46375989025/job/141703505491) potwierdziło kompilację i trzy standardowe aksjomaty Lean. Pozostają granice norm obu bloków i kolumny sprzęgającej dla pozostałych wyrazów oraz skończone sprawdzenia wartości wielomianów Legendre’a na przedziałach.

**F — warstwy parzystości.** [Pełne CI 78ff9c3](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/46921122505) przeszło. `ShiftParityLayerWeights` formalizuje dokładne sumowanie po maksimum dwóch indeksów i geometryczną granicę pominiętych warstw. `norm_shiftLayerParity_le` składa warstwy w ograniczenie normy pojedynczego bloku; `norm_signedShiftCore_le_of_layerParity` składa oba bloki. `abs_shiftReflectionPower_entry_gaussianMean` przenosi pełną średnią kątową na wpisy macierzy bez zastępowania jej wspólnym ograniczeniem odwrotnego pierwiastka. Lokalny Lean zweryfikował wymienione deklaracje z trzema standardowymi aksjomatami. Następny krok: skończona tablica wartości średniej, łącznie z zaokrągleniami.

**F — średnia Gaussa, kompresje i odcięcia, oczekuje na CI.** `ShiftParityLayerBucket` sprowadza blok do czterech możliwych odległości początkowych. `ShiftParityGaussian` wiąże go z parametrami Gaussa, `ShiftGaussianTaylor` daje wymierny górny majorant, a `ShiftParityLayerScore` potwierdza monotoniczność sumy. `PreciseFiniteSliceCutoff` pozwala sprawdzać dokładniejsze odcięcia za pomocą jawnego oszacowania logarytmu prefaktora. Te lematy przeszły celowane sprawdzenia Lean; pozostają skończone tablice i złożenie twierdzenia.

**F — rzędy 11–13, oczekują na sprawdzenie CI.** Certyfikaty Lean otrzymały siatkę H=128 i głębokości 9, 11 i 13; niezależne testy całkowitoliczbowe przeszły odpowiednio 63, 65 i 69 komórek bazowych. Wynik obliczeń pomocniczych nie zastępuje formalnego sprawdzenia.

**F — odcięcia 33–1311 i rachunek w węzłach Schura, oczekuje na CI.** `exists_middlePreciseSliceCutoff` sprawdza 99 wymiernych wierszy bez przyjmowania dodatkowych aksjomatów. `ShiftGaussianBin` zamienia średnią Gaussa na sprawdzony wpis tablicy z zaokrągleniem w górę. `shiftedLegendre_eval_recurrence` formalizuje trójwyrazową rekurencję na podstawie współczynników Mathlib, a `SchurInterpolationMargin` daje lokalny błąd interpolacji równy najwyżej K·h²/8 i odzyskuje globalne oszacowanie z zakresu próbek. `PolynomialUnitLipschitz` daje niezależne oszacowanie pochodnej dla ograniczonych wielomianów na [0,1]. Celowane kontrole Lean przeszły; formalizacja znaków dla całego zakresu pozostaje otwarta.

**F — dokładne wielomiany dla małych rzędów, oczekuje na CI.** `scaledShiftCoeffInt_eq_coeff` identyfikuje wykonywalną całkowitoliczbową sumę ze współczynnikiem przeskalowanego wielomianu. `centeredIntegerCoeff_eq_taylor` i `eval₂_sub_eval_center_le_integerRemainder` sprawdzają przesunięcie środka i błąd na przedziale. Lean potwierdził te deklaracje z trzema standardowymi aksjomatami. Oszacowania nie sprawdzają jeszcze znaków dla żadnego dodatkowego rzędu.

**F — geometria deficytu warstw, oczekuje na CI.** `parityBucketMinimumDimension_le` wyprowadza minimalny stopień wielomianu z dolnej granicy rzędu i górnej granicy deficytu. `parityDeficit_bucket_cover` sprawdza pokrycie trzech dokładnych deficytów, szerszego przedziału i jego dopełnienia. Celowane kontrole Lean przeszły. Pozostaje złożyć sprawdzenie skończonych tablic i przypadek Schura.

**F — węzły Schura i stabilność rekurencji, oczekuje na CI.** `abs_schurCosineNode_error` ogranicza błąd wymiernego węzła cosinusowego przez 2⁻⁶⁰, a `abs_legendre_error_le_degree_bound` kontroluje przyrost błędu rekurencji Legendre’a na całym przedziale domkniętym. `norm_eval_cosine_substitution_le` daje oszacowanie dla podstawienia zespolonego używanego w dowodzie interpolacji. Lean potwierdził te deklaracje z trzema standardowymi aksjomatami. Próby znaku dla całej tablicy Schura jeszcze nie są formalnie potwierdzone.

**F — logarytmiczne ćwiartki i normalizacja, oczekuje na CI.** `exists_parityWindow_real` obejmuje wszystkie punkty czterema wymiernymi przedziałami, a `parityWindow_lookup_bounds` poprawnie ogranicza indeks tablicy dla aktywnego składnika aż do prawego węzła. `wideReciprocalSqrtFloor_sound` sprawdza dowolną dodatnią skalę całkowitoliczbową. Celowane kontrole Lean przeszły. Pozostaje sprawdzenie skończonych tablic norm i znaków.

**F — błąd węzłowy i druga pochodna, oczekuje na CI.** `abs_shiftedLegendre_node_error` łączy błąd argumentu i lokalne błędy rachunkowe z błędem wartości wielomianu. `norm_iteratedDeriv_two_eval_complex_cos_le` ogranicza drugą pochodną przez 4n² razy równomierne ograniczenie wielomianu, korzystając z oszacowania Cauchy’ego na promieniu 2/n. Celowane kontrole Lean potwierdziły obie deklaracje bez dodatkowych aksjomatów. Pozostaje zastosować je do pełnej tablicy węzłów.

**H — algebra testu kongruencji dla świadków punktowych, oczekuje na CI.** `abs_pointCongruence_total_residual_le` dowodzi, że reszta dolnego trójkąta i błąd momentów dają wspólny promień UR+EU². `pointCongruence_det_sign_of_residual` przenosi znak iloczynu przekątnych na wyznacznik po sprawdzeniu marginesu przekątniowego i niezerowej przekątnej bazy. Pozostają formalna kontrola współczynników momentowych, liczbowe sprawdzenie danych i podstawienie do świadków 142 i 500. Nie wyprowadzono jeszcze nowych granic m(r).


**Lemat ogonowy §2.4 dla dowolnego rzędu: część skalarna zweryfikowana w Lean.** [`PhiGeneralTailEnvelope.lean`](../Nuttall/PhiGeneralTailEnvelope.lean) daje margines logarytmiczny dla q≥4, kontrolę spadku współczynnika Gaussa dla X≥p i sumowalne ograniczenie 27X∑ₙ≥₂ n⁴ exp(−n²X/12)<1 dla X≥144. Sprawdzenie modułu i audyt potwierdziły tylko trzy standardowe aksjomaty Lean. Pozostają ogólny szacunek normy macierzy współczynników i przeniesienie dowolnego wymiaru do wrońskianu. Nie jest to jeszcze pełny lemat ogonowy ani dowód twierdzenia 4.1.


**F — sprawdzony rdzeń tabeli norm dla warstw parzystości.** `ShiftParityGaussianReplay` i `ShiftParityNormTable` dowodzą ograniczeń Gaussa oraz przejścia od kwadratowego wyniku dla binu do normy. Moduły sprawdzono lokalnie z trzema standardowymi aksjomatami. Nadal brakuje końcowej tabeli i sprawdzenia znaków kolejnych rang. `MatrixPivotSign` dowodzi, jak wyznaczyć znak iloczynu z samych znaków pivotów, dla certyfikatów z §5; nie dowodzi ich wartości numerycznych.


**F — korekta, koszty komórek i przedziały deficytu sprawdzone w Lean.** `ShiftParityCorrectedTable`, `ShiftParityCellCost` i `ShiftParityBinEnvelope` łączą zapas warstw z korektą i certyfikowanymi zaokrągleniami. `ShiftParityNormTable` używa krótszego pomocniczego lematu o pierwiastku, bez zmieniania sprawdzanych wyrażeń. Nadal nie ma certyfikatu znaku dla nowej rangi. Dla ogólnego lematu ogonowego §2.4 `MatrixQuadraticOperatorMargin` udowadnia przejście od normy euklidesowej perturbacji do znaku wyznacznika bez straty zależnej od wymiaru. Wszystkie te moduły przeszły kontrolę Lean z trzema standardowymi aksjomatami.


**F — sprawdzono poprawność kontrolera okien, pokrycie blokami i przedziały scentrowane.** `ShiftParityWindowScore` przechodzi od sprawdzonej tabeli do ścisłej normy sumy w każdym oknie. `MiddleParityRowData` sprawdza samo pokrycie rang 33–1311 i zgodność odcięć, nie znaki. Oba wykorzystują jawnie oznaczone obliczenia `native_decide`. `CenteredShiftInterval` dowodzi zawierania współczynników dla translacji całkowitoliczbowej i mnożenia przez przedział odwrotności pierwiastka; opiera się tylko na standardowych aksjomatach Lean. Sprawdzanie konkretnych nowych znaków pozostaje otwarte.


**F — ścisłe przyspieszenie checkera i lemat dla świadków.** `ShiftParityFastScore` oblicza przez rekurencję dokładnie ten sam wynik wymierny; `ShiftParityNormTable` używa nowego obliczenia bez zmiany tezy. Dla świadków z §5 `PointWitnessMixedJet` dowodzi tożsamości wrońskianu z macierzą mieszaną oraz zachowania znaku przy dodatnich skalowaniach. Ten lemat nie dowodzi jeszcze oszacowań wpisów ani znaku konkretnego świadka. Oba kroki przeszły sprawdzenie Lean z trzema standardowymi aksjomatami.


**F — pierwszy środkowy certyfikat liczbowy przeszedł Lean.** `MiddleFirstParityRow` sprawdził blok rang 33–34 z dodatnim deficytem. To nadal nie obejmuje zerowego deficytu ani złożenia ścisłych znaków wrońskianów. `ShiftParityIntegerScore` dowodzi równości szybszej rekurencji całkowitoliczbowej i oryginalnego oszacowania wymiernego z trzema standardowymi aksjomatami. `ShiftGaussianTaylorReplay` porównuje wszystkie 1025 liczb statycznej tabeli z wcześniejszym wzorem. `ShiftParityWindowScore` buduje tablicę przed utworzeniem funkcji odczytującej; na tej wersji pierwsza weryfikacja zajęła 9 sekund. Dla statycznej tabeli, tabeli logarytmów i pierwszego bloku audyt jawnie wykazuje `native_decide`. `MiddleParityReplayChunks` dowodzi zwykłym jądrem podziału wszystkich 87 wierszy i połączenia wyników, ale nie stwierdza jeszcze, że wszystkie ich wartości przeszły sprawdzenie.


**F — w Lean sprawdzono komplet wartości tabeli parzystości.** `MiddleParityReplayAll` składa 22 przebiegi dla 87 wierszy rang 33–1311. Sprawdzono dodatni deficyt dla rang 33–649 oraz oba przypadki, w tym zerowy deficyt, dla 650–1311. Końcowy audyt tabeli wskazuje trzy standardowe aksjomaty i 22 wyraźnie oznaczone sprawdzenia `native_decide`; twierdzenie składające nie powtarza obliczeń. Kolejny krok to analityczne przejście od tych ściśle sprawdzonych marginesów do znaków wrońskianów oraz pozostały przypadek Schura dla 33–649. Nie jest to jeszcze pełne twierdzenie 4.1.

**F — ścisłe znaki i granica m(r)≤2r dla 11–16.** Moduł [`UpperBoundRank11To16`](../Nuttall/UpperBoundRank11To16.lean) obejmuje całą półprostą, w tym węzły. Dla 11–13 zastosowano przedziały scentrowane, a dla 14–16 obliczanie współczynników z wykorzystaniem symetrii macierzy. Audyt celowanego sprawdzenia ujawnia `Literature.andreief` i dwa fakty `native_decide`. Niezależnie domknięto ścisłe znaki na całej półprostej dla r=33 oraz 312–1311; zob. [`UpperBoundRank312To1311`](../Nuttall/UpperBoundRank312To1311.lean). Pełny build tej rewizji jest jeszcze do potwierdzenia.

**F — rząd 34.** [`MiddleSchurFineRank34Checked`](../Nuttall/MiddleSchurFineRank34Checked.lean) daje ścisłe znaki na całej półprostej oraz m(34)≤68. Wspólny kontroler wybiera krótki test bezwzględny, a gdzie trzeba, sprawdza podpisaną sumę wielomianów Legendre’a przy ścisłym błędzie interpolacji. Lokalne sprawdzenie Lean przeszło; pełny CI jeszcze otwarty.

**F — rząd 17.** [`UpperBoundRank17`](../Nuttall/UpperBoundRank17.lean) daje ścisłe znaki i m(17)≤34 na całej półprostej. Celowane sprawdzenie Lean ujawnia `Literature.andreief` i jedno sprawdzenie `native_decide`.

**D — pierwszy wiersz §6.2 sprowadzony do §4.1.** [`thetaMomentDeterminant_pos_of_wedge_of_signs`](../Nuttall/MomentDeterminantWedge.lean) daje ścisłą dodatniość dla \(n\ge r\ge1\), jeżeli ścisłe znaki z §4.1 są znane w rzędach do \(r\). Kryterium zwartych podwyznaczników jest udowodnione w Lean przez różnice sąsiednich wierszy i skończone rozwinięcie multilinearne, nie jako dodatkowy aksjomat. Audyt celowanego sprawdzenia wskazuje tylko trzy standardowe aksjomaty Lean. Bezwarunkowe twierdzenie dla całego pierwszego wiersza nadal wymaga domknięcia §4.1.

**F — rząd 35.** [`MiddleSchurFineRank35Checked`](../Nuttall/MiddleSchurFineRank35Checked.lean) potwierdza w Lean ścisłe znaki na całej półprostej i m(35)≤70. Audyt zachowuje jawną zależność od Andréiefa i obliczeń `native_decide`.

**F — rząd 36.** [`MiddleSchurFineRank36BatchedChecked`](../Nuttall/MiddleSchurFineRank36BatchedChecked.lean) daje ścisłe znaki na całej półprostej i m(36)≤72. Sprawdzony w Lean wariant dzieli obliczenia węzłów i rekurencji Legendre’a bez zmiany predykatu certyfikatu.

**D — przypadki brzegowe §6.2.** [`MomentDeterminantBoundary`](../Nuttall/MomentDeterminantBoundary.lean) daje bezwarunkowo \(D(0,r)=\beta_0^r>0\) oraz \(D(n,1)=\beta_n>0\). Audyt celowanego sprawdzenia pokazuje tylko trzy standardowe aksjomaty Lean.

**F — rząd 18.** [`UpperBoundRank18`](../Nuttall/UpperBoundRank18.lean) daje ścisłe znaki i m(18)≤36 na całej półprostej. Trzy osobno sprawdzone pasma aktywnych wyrazów theta składają się w pełny certyfikat w Lean. Audyt ujawnia jawną zależność od Andréiefa i trzech sprawdzeń `native_decide`.

**F — rzędy 37–38.** [`MiddleSchurFineGroup37To38FastChecked`](../Nuttall/MiddleSchurFineGroup37To38FastChecked.lean) daje ścisłe znaki i granicę `m(r)≤2r` na całej półprostej. Sprawdzanie węzłów liczy tabelę kolejnych stopni Legendre’a raz dla każdego argumentu, a zweryfikowana nierówność odtwarza granice dla każdego rzędu w bloku. Celowana kompilacja przeszła lokalnie, wraz z audytem zależności od Andréiefa i sprawdzeń `native_decide`; pełny build jest osobnym krokiem.

**H — wzory na wejścia świadków.** Celowany Lean potwierdził w [PointWitnessInputFormula.lean](../Nuttall/PointWitnessInputFormula.lean) wzory na dodatnie indeksy jako momenty ogonowe i na ujemne indeksy jako przeskalowane pochodne Φ, wraz z punktem przejścia, bez nowych aksjomatów. To nie jest jeszcze certyfikat liczbowy żadnego ze świadków.

**D — znaki i całkowalność w podwójnej całce z §6.2.** Celowany Lean potwierdził dodatniość iloczynu trzech wyznaczników dla uporządkowanych węzłów przy założeniu ścisłej całkowitej dodatniości użytej gęstości. [TripleDeterminantIntegrability.lean](../Nuttall/TripleDeterminantIntegrability.lean) uzasadnia całkowalność rozwinięcia iloczynu przy bezwzględnej całkowalności par czynników z gęstością. Moduły te używają tylko trzech standardowych aksjomatów Lean. Nadal trzeba podstawić konkretną gęstość, powiązać jej momenty z odwrotnością i sprawdzić pozostałe warunki twierdzenia.

**H — algebra kwadratury Fouriera.** [FourierHalfPeriodQuadrature.lean](../Nuttall/FourierHalfPeriodQuadrature.lean) integruje skończony wielomian Fouriera na półokresie i oddzielnie szacuje aliasy oraz pominięte częstotliwości przy założeniu geometrycznego ograniczenia współczynników. Dokładna zależność od wag jest zachowana. Audyt: tylko trzy standardowe aksjomaty Lean. Nadal trzeba udowodnić szczególne granice współczynników, periodyzacji i arytmetyki dla funkcji theta użytych przez świadków.

**D — granica momentowa Laplace’a.** [LaplaceDensityMomentLimit.lean](../Nuttall/LaplaceDensityMomentLimit.lean) różniczkuje transformatę gęstości dla s>0 i przez zbieżność monotoniczną odzyskuje niezdyskontowany moment z granicy jednostronnej, nie zakładając z góry jego skończoności. Pozostaje powiązanie konkretnej transformaty z odwrotnością i z odpowiednimi współczynnikami determinantu. Audyt: tylko trzy standardowe aksjomaty Lean.

**§5, arytmetyka certyfikatów.** Lean sprawdza pakowanie współczynników całkowitych z obu znakami, dekodowanie ciągów, splot wielomianowy oraz ograniczenie rozmiaru współczynnika przez normę wiersza i ograniczenie danych. Nie jest to jeszcze odtworzenie konkretnych świadków ani dowód oszacowania błędów rzeczywistych współczynników.

**§6, współczynniki odwrotności.** Jeśli transformata Laplace’a zgadza się po prawej stronie z gładką funkcją, Lean wyprowadza podpisane momenty z jej znormalizowanych pochodnych w zerze. Lokalna tożsamość iloczynu funkcji odwrotnych daje dokładny splot Toeplitza. Sprawdzone lematy korzystają tylko z trzech standardowych aksjomatów Lean. Nadal trzeba zastosować je do konkretnej gęstości i wykazać warunki całkowania oraz ostre znaki.

**§5, rząd 142.** Lean odtworzył dokładny test reszt i znaków pivotów dla propozycji przy r=142, m=196. Dane do odtworzenia są w `papers/linear-bounds/lean-witness-data/`; skrót SHA-256 pliku to `d98e37eeee694e6d8537377ec874324b4ea9ab7d5e8b0e8c1264c3f767843b90`. Audyt odnotowuje jedno zaufane wywołanie `native_decide` dla przeliczenia całkowitoliczbowego i trzy standardowe aksjomaty. Nadal nie ma formalnej kontroli różnicy między propozycją a rzeczywistymi wpisami Hankela, więc wynik nie dowodzi jeszcze m(142)≥197.

**§6, całka beta.** Lean sprawdza rachunek z dwoma czynnikami wielomianowymi na trójkącie, w tym dokładne czynniki silniowe. Pozostaje dostarczenie warunków całkowalności dla używanej gęstości.

**Dodatek C, próg z tożsamości Cauchy’ego.** Lean sprawdza rachunek skalarnego ograniczenia względnego błędu: z ustalonej szczeliny q<1 i skończonej listy ilorazów dostajemy ograniczenie wykładnicze oraz ścisły próg r+1>12M/(1−q)². Nie jest to jeszcze zastosowanie do wielomianów Schura ani do zer ξ. Trzy standardowe aksjomaty Lean.

**§5, propagacja błędu FFT.** Lean sprawdza akumulację błędu ze wskazanego modelu etapów oraz równoważność szybkiego pakowania i dekodowania dyadycznego z wersją opartą na dzieleniu. Konkretne ograniczenia błędów węzłów i prawdziwych momentów wymagają osobnych dowodów.

**Dodatek C, ucięcie szeregu.** Lean sprawdza karę za pominięcie wyrazów od ustalonego stopnia oraz przejście jednostajnego błędu względnego do granicy. Jeśli czynnik porównawczy jest dodatni, błąd mniejszy od niego zachowuje dodatniość części rzeczywistej. Nie użyto tu jeszcze tożsamości Schura ani informacji o zerach.

**§5, pojedynczy krok FFT i szybszy test reszt.** Lean sprawdza przenoszenie błędu przez operacje dodawania i odejmowania w pojedynczym kroku FFT. Sprawdza też, że szybsza wersja testu reszt, używająca przesunięć bitowych, daje dokładnie ten sam wynik co dotychczasowe obliczenie. To nadal nie zastępuje oszacowania rzeczywistych danych wejściowych.

**§6, całkowalność na trójkącie i kwadrancie.** Lean wyprowadza całkowalność bezwzględną iloczynów w podwójnej całce z odpowiedniego skończonego momentu skalarnego, najpierw na trójkącie, a następnie przez zmianę zmiennych zachowującą miarę. Pozostaje zastosowanie do konkretnej gęstości i domknięcie wyznacznika.

**§4.1, częściowa kontrola obliczeń rzędu 19.** Niezależny moduł całkowitoliczbowy sprawdza pierwsze fragmenty dla pojedynczych kwadratów q=18 i q=19. Te pomocnicze moduły można odtworzyć osobno, np. `lake build Nuttall.CenteredRank19Order19K5Cells104To106`. Każdy test odnotowuje jedno wywołanie `native_decide`. Nie jest to jeszcze certyfikat żadnego nowego pełnego zakresu: pozostaje powiązanie tego wykonania z kryterium analitycznym i dokończenie wszystkich fragmentów.

**§6, analityczna odwrotność.** Z analityczności funkcji i niezerowej wartości w zerze Lean wyprowadza regularność jej odwrotności, splot znormalizowanych współczynników i skończoność momentów gęstości. Dowód nadal potrzebuje identyfikacji konkretnej transformaty oraz warunku o znakach wyznaczników gęstości.

**§4.1, dalsze pomocnicze fragmenty.** Sprawdzono też komórki 107–109 dla q=19 oraz 103–105 dla q=17 w tym samym oknie i rzędzie 19. Nadal nie domyka to żadnego nowego pełnego rzędu.

**§5, propagacja błędu potęg podzielonych przez silnię.** Lean uzyskał czynnik exp(a) dla dwukrokowej rekurencji z ograniczonym błędem lokalnym. Zastosowanie do danych użytych w świadkach pozostaje osobnym krokiem.

**Dodatek C, liczbowy próg sektora.** Lean sprawdził ścisłą nierówność kąta dla r≤9 561 277 002 984 i wysokości 3 000 175 332 800, z jednym dokładnym testem wymiernym dla górnego ograniczenia logarytmu. Nie jest to dowód, że oszacowanie kąta dotyczy wszystkich zer, ani dowód znaku wyznaczników.

**§4.1, łączenie komórek.** Osobne testy rzędu 19 wiodącego bloku q=19 połączono w ciąg komórek 103–109 bez nowego obliczenia natywnego. Nie obejmuje to jeszcze pozostałych bloków ani całego rzędu.

**§6, iterowane całki.** Lean sprawdza dwukrotne użycie istniejącej tożsamości Andréiefa oraz całkowalność przesuniętego momentu po wewnętrznej zmiennej. Audyt całki wyznacznikowej jawnie wskazuje istniejącą tożsamość Andréiefa z literatury; nie dodano nowego aksjomatu. Nadal potrzeba konkretnej identyfikacji gęstości i domknięcia twierdzenia o zakresie dodatniości.

**§4.1, szybsze przesuwanie wielomianu.** Lean sprawdził ścisłą równoważność metody Hornera z poprzednim testem całkowitoliczbowym dla pojedynczego bloku. Pozwala to odtwarzać kolejne fragmenty bez zmiany testu. Analityczne powiązanie i pełny zakres pozostają do sprawdzenia.

**§6, przejście między minorami.** Lean wyprowadza tożsamość dla przesuniętych minorów Toeplitza z jawnych macierzy blokowych i odwrotności. Sprawdza też znak po stronie całki z gęstości, przy zadanych warunkach całkowalności, znakach gęstości i zgodności momentów. Ten ostatni krok korzysta z istniejącej tożsamości Andréiefa; nie zastępuje weryfikacji warunków dla konkretnej gęstości.

**Dodatek C, ograniczenie fazy.** Lean sprawdza zanikanie wkładów nieparzystych pod symetrią skończonych danych, rozwinięcie drugiego momentu fazy przy zanikających wyrazach mieszanych i ograniczenie średniej cosinusa. Nie jest to jeszcze identyfikacja tych danych z rozkładem z funkcji Schura.

**§4.1, obcięty Horner.** Sprawdzono składnik błędu poza zachowanymi współczynnikami i symetrię wielomianu macierzy. Powiązanie ze znakiem wrońskianu wymaga dalszej kontroli zakresów.

**§4.1, sprawdzone całe siatki dla poszczególnych bloków.** Dla r=19 Lean odtworzył wszystkie komórki i okna dla q=1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17. Kod Hornera dzieli wspólny bank współczynników w obrębie jednego bloku. Moduły pomocnicze dokumentują zaufane decyzje natywne. Nie oznacza to jeszcze ścisłych znaków pełnego rzędu 19: potrzeba pozostałych bloków i sprawdzonego połączenia z dowodem analitycznym.

**§4.1, wszystkie siatki całkowitoliczbowe dla rzędu 19.** Lean odtworzył wszystkie komórki we wszystkich oknach dla każdego q od 1 do 19. Wyniki w modułach `CenteredRank19Order*CompleteGrid` nie są jeszcze ścisłymi znakami: trwa sprawdzanie twierdzenia łączącego wykonany test z kryterium analitycznym, węzłami i ogonem. Dla rzędu 20 gotowe są osobne siatki dla q=1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 17.

**§6, pełny schemat dla danej gęstości.** Lean sprawdza przeniesienie od analitycznego odwrotnego przekształcenia Laplace’a do dodatniości przesuniętego minora dla n≤r, z jawnym założeniem ścisłej dodatniości odpowiednich minorów gęstości. Używa istniejącej tożsamości Andréiefa. Do konkretnego wiersza potrzeba jeszcze identyfikacji współczynników i warunków rzeczywistej gęstości.

**§4.1, składanie wyników całkowitoliczbowych.** Moduł `CenteredRank19AllIntegerGrids` łączy osobne wyniki rzędu 19 bez nowego `native_decide`. Lean potwierdził też wszystkie osobne siatki q=1–20 dla rzędu 20. Przejście od obliczeń do znaków na całej półosi pozostaje do sprawdzenia.

**§5, skrócenie dekodowania.** `SignedRadixDyadicSkip` dowodzi, że pominięcie zadanej liczby początkowych cyfr za pomocą pojedynczego przesunięcia bitowego zachowuje wszystkie cyfry potrzebne dalej. Moduł używa tylko standardowych aksjomatów Lean. Lean zweryfikował równoważność skróconego testu wierszy. Nadal potrzeba wykonania pozostałych bloków całkowitoliczbowych i kontroli rzeczywistych wpisów macierzy Hankela.

**§4.1, rząd 21.** Lean potwierdził wszystkie siatki całkowitoliczbowe dla kolejnych bloków q=1–21. Razem z rzędami 19 i 20 daje to trzy kompletne zestawy testów obliczeniowych. Dowód znaków na całej półosi nadal wymaga formalnego połączenia tych testów z kryterium analitycznym.

**§5, od reszt do wyznaczników.** `PointWitnessArithmeticLeading` przenosi wynik całkowitoliczbowy na wszystkie wiodące wyznaczniki pod warunkiem oszacowania rzeczywistych wpisów. `PointWitnessDyadicRowsTrim` pomija współczynniki, które nie mogą wejść do danego wiersza testu. Oba twierdzenia korzystają tylko ze standardowych aksjomatów Lean. Nadal nie dowodzą dolnych ograniczeń dla m(142) ani m(500), bo wymagają oszacowań rzeczywistych wpisów.

**§4.1, złożenie siatek rzędu 21.** Moduł `CenteredRank21AllIntegerGrids` łączy wszystkie sprawdzone przypadki q=1–21 w jedno twierdzenie o wyniku testu całkowitoliczbowego. Nie korzysta z nowego `native_decide` i nie stwierdza jeszcze znaków wrońskianów.

**§5, rozdzielenie błędów kwadratury.** `FourierHalfPeriodError` wyznacza dokładne wagi półokresu i sumuje osobno błędy od pominiętych częstotliwości, aliasów i zaokrągleń. `FourierTailPeriodizationError` przenosi te oszacowania na całkę po półosi przy znanych granicach ogona i obrazów periodycznych. `WitnessTailScalarBound` sprawdza skalarną nierówność wykładniczą używaną w oszacowaniu rzeczywistego ogona. Nadal pozostaje zastosowanie granic do właściwej funkcji theta i do danych użytych w obu świadkach.

**§4.1, rząd 22 i zgodność rachunku.** Lean potwierdził wszystkie siatki q=1–22 i złożył je w `CenteredRank22AllIntegerGrids`. `CenteredRankScoreInterop` dowodzi, że dokładny wynik rachunku całkowitoliczbowego jest równy wynikowi wersji przedziałowej dla tych samych wejść. Nadal nie dowodzi to znaków wrońskianów na całej półosi.

**§5, szereg i parzystość.** `FourierInfiniteAliasError` ogranicza aliasy dla bezwzględnie zbieżnego szeregu przy geometrycznym oszacowaniu współczynników. `WitnessParity` dowodzi zaniku nieparzystych pochodnych funkcji parzystej w zerze, a `WitnessBarePhiGaussian` oszacowania ogona dla sumy określonej wzorem theta. Trwa formalne połączenie z właściwą funkcją theta oraz pozostałymi warunkami odtworzenia świadków.

**§4.1 i §5, składanie sprawdzonych fragmentów.** `CenteredRankGridGeometry` potwierdza zgodność dyskretnych przedziałów oraz zaokrąglonych przesunięć przed użyciem dowodu analitycznego. `PointWitnessDyadicCoverage` składa sąsiednie grupy wierszy w pełny test arytmetyczny po dostarczeniu dowodu dla każdego wiersza. Żaden moduł nie zastępuje odpowiedniego oszacowania analitycznego.

**§5, część zespolona kwadratury.** Lean potwierdził zbieżność szeregu theta na pasie `|Im z| ≤ 1/4`, jego analityczność wewnątrz pasa i oszacowanie sumy po stronie `Re z ≥ 0`. Sprawdził też zasadę przedłużania parzystości z osi rzeczywistej oraz osobne oszacowanie przesuniętych kopii funkcji z wykładniczym ogonem. Nadal trzeba połączyć te części z rzeczywistymi danymi świadków i oszacowaniem współczynników Fouriera.

**§5, dane świadka rzędu 500.** Testy całkowitoliczbowe są zapisywane w osobnych modułach. Lean złożył wiersze 50–234 bez ponownego wykonywania obliczeń; odtworzenie pozostałych bloków i sprawdzenie rzeczywistych wpisów nadal trwają.

**Audyt wersji 7.** [Osobna tabela](formalization-audit-v7.md) zestawia wszystkie 14 oznaczonych twierdzeń, lematów i wniosków oraz sześć przypadków dodatniości wyznaczników z §6.2. Oddziela wynik w tej samej postaci od redukcji warunkowej i podaje zaufane zależności.

**§5, przesunięcie konturu.** Lean potwierdził tożsamość dla prostokąta, jawne oszacowanie boków i przejście do całki po prostej, gdy te oszacowania zanikają. Sprawdził także okresowość fazy dla całkowitych częstotliwości i tożsamość całki po jednym okresie z całką funkcji pierwotnej po całej prostej, przy założeniu całkowalności. Zastosowanie wszystkich hipotez do konkretnego wejścia kwadratury nadal trwa.

**§5, oszacowanie transformaty i węzły FFT.** Lean potwierdził dla właściwej zespolonej funkcji momentowej oszacowanie transformaty po przesunięciu konturu, pod założeniem parzystości na osi rzeczywistej. Sprawdził także dokładną fazę w węzłach, wzór na promień zaniku geometrycznego, stałe wykładnika w obu okresach oraz całkowanie sumowalnego szeregu modów. Pozostaje połączyć składniki z rekonstruowanymi momentami i zaokrągleniami konkretnych danych.

**§4.1, dalsze siatki rzędu 24.** Odtworzono osobne siatki całkowitoliczbowe dla q=17–24, łącznie 24 z 24. To nadal nie daje ścisłych znaków na całej półosi.

**§5, wspólne oszacowanie błędu kwadratury i dane całkowitoliczbowe.** `WitnessFourierQuadratureBudget` sprawdza rachunek ze stałą `10^9` dla błędu pominiętych częstotliwości i aliasów, pozostawiając osobny składnik zaokrągleń. Odtworzono 435 z 500 wierszy całkowitoliczbowych; oszacowania rzeczywistych wpisów nadal nie są zamknięte.

**§4.1, rząd 25.** Lean potwierdził dwanaście pierwszych siatek całkowitoliczbowe. Nie daje to jeszcze znaków dla całego rzędu.

**§5, współczynniki i mnożenie FFT.** `PointWitnessFourierCoefficient` oszacowuje właściwe znormalizowane współczynniki przy hipotezie parzystości na osi rzeczywistej. `FourierRoundedProduct` kontroluje błąd mnożenia na stałej siatce całkowitoliczbowej w obu wynikach kroku FFT. Nadal trzeba zweryfikować pełny algorytm i wejściowe przedziały danych.

**Kompilacja kontrolna.** W [poprzednim przebiegu](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/47037348507/job/144016759020) celowane testy przeszły, a starszy moduł `SmallRankGridCertificates` przekroczył limit przed pełnym `lake build Nuttall`. Kolejny przebieg obejmuje też nowe sprawdzone moduły Fouriera i obliczenia najwyższego bloku rzędów 9 i 10. Te obliczenia są pierwszym etapem przyspieszenia, nie zamiennikiem całego starego modułu.

**§5, próbkowanie i margines danych.** `FourierInfiniteSampleAlias` ogranicza błąd skończonej transformaty próbek szeregu o geometrycznie malejących współczynnikach. `PointWitnessPositiveCenterGuard` przenosi sprawdzone marginesy całkowitoliczbowe na dotychczasowe przedziały wpisów, jeśli rzeczywisty wpis jest dostatecznie blisko obliczonego środka. To nie jest jeszcze dowód tej bliskości dla obu świadków.

**§4.1, starszy test rzędu 9.** Lean potwierdził również niższe bloki w szybszej wersji testów rzędów 9 i 10. Trwa sprawdzenie, czy szybsza wersja zachowuje wszystkie wnioski starego modułu.

**§5, ciągłość i stałe świadków.** `FourierPeriodizedContinuity` dowodzi ciągłości funkcji zsumowanej po przesunięciach o okres pod wykładniczym ograniczeniem. `WitnessFourierDyadicBudget` sprawdza górne ograniczenia dwóch wyrażeń na promienie błędów: 2⁻³⁵⁷⁹ i 2⁻⁶⁴⁴⁷. Trzeba jeszcze wykazać, że te składniki rzeczywiście ograniczają błąd obliczeń z użytymi danymi.

**§5, odtwarzanie szeregu i marginesy świadka 142.** `FourierContinuousRecovery` dowodzi odzyskania ciągłej funkcji okresowej z bezwzględnie sumowalnych współczynników Fouriera. Lean sprawdził też 196 marginesów całkowitoliczbowych dla zaproponowanych środków rzędu 142 i znakowaną rekurencję współczynników wielomianów pochodnych. Przedziały rzeczywistych wpisów nadal nie są zamknięte.

**§4.1, składanie zakresów.** `RankIntervalPartition` sprawdza, że trzy potwierdzone zakresy wraz z dwiema brakującymi częściami pokrywają wszystkie dodatnie rzędy. Jest to podział przypadków, nie dowód znaków w brakujących zakresach.

**§5, dane w punkcie zero.** `PointWitnessRank142OriginData` potwierdza skalę całkowitoliczbową oraz dokładne zera we wszystkich 43 zapisanych pozycjach odpowiadających nieparzystym pochodnym. Powiązanie z pochodnymi rzeczywistej funkcji wymaga lematu o jej parzystości, a pozostałe wpisy nadal wymagają osobnych przedziałów.

**§4.1, szybsze sprawdzanie jednej siatki.** Lean dowiódł, że algorytm Hornera z ponownym użyciem tablicy współczynników zwraca dokładnie ten sam wynik co dotychczasowy test. Nie zmieniono siatki, przedziałów ani głębokości podziału.

**§5, rachunek przedziałowy.** Lean sprawdził błąd szeregu Taylora dla wykładniczej oraz jej części trygonometrycznych. Sprawdził też ostrzejsze ograniczenia wyrażeń na promienie pod warunkiem zmniejszenia składnika błędu zaokrąglenia o jeden bit. Ocena tego składnika dla rzeczywistych obliczeń nadal jest niezależnym zadaniem.

**§5, dalsze granice błędu Fouriera.** `FourierRoundedTightStageBudget` ogranicza przyrost błędu części obliczeniowej transformaty przy dostatecznie drobnej skali. `PointWitnessComplexSpatialError` ogranicza różnicę między całką po półosi a całką z funkcji okresowej, przy założonej parzystości jądra na osi rzeczywistej. Nie zastępują one sprawdzenia danych wejściowych i samych środków.

**§4.1, rząd 26.** Pierwsze siedem siatek przeszło sprawdzenie z ponownie używaną tablicą współczynników. Dowód znaków na całej półosi nie jest jeszcze gotowy.

**§5, transformata na siatce.** `FourierRoundedRadixTwo` łączy błąd zaokrąglonych potęg z błędem kroków rekurencyjnej FFT. Wynik wymaga sprawdzenia wejściowych próbek i pierwiastków z jedności na właściwej skali.

**§5, wejście do transformaty.** `FourierRoundedOddSeed` dowodzi, że zaokrąglone nieparzyste współczynniki wejściowe różnią się od dokładnych o najwyżej jedną jednostkę siatki. Pozostałe warunki transformaty i ocena błędu momentów nadal są w trakcie.

**§5, sprawdzenie wektora FFT i odzyskanie szeregu.** `FourierRoundedRadixVector` sprawdza, że wydajna wersja tablicowa daje te same wartości całkowitoliczbowe co rekurencyjna specyfikacja. `PointWitnessFourierRecovery` odzyskuje okresową funkcję momentów w rzeczywistych punktach oraz w węzłach FFT, pod założeniem parzystości jądra na osi rzeczywistej. Nie są to jeszcze sprawdzone przedziały rzeczywistych wpisów.

**§4.1, sprawdzanie pasm osobno.** `CenteredRankSharedBandSlices` pozwala rozdzielić test na kolejne pasma i potem złożyć ich wyniki bez powtarzania obliczeń.

**§5, niezależne odtwarzanie środków.** `PointWitnessIndependentReplay` przenosi granicę błędu niezależnie wyliczonego środka na wcześniejszy certyfikat, jeśli dokładne porównanie całkowitoliczbowe potwierdza zapas. Nie stwierdza jeszcze, że dane obu świadków spełniają te warunki.

**§5, całkowanie pełnego szeregu Fouriera.** `FourierInfiniteHalfQuadrature` uzasadnia całkowanie bezwzględnie sumowalnego szeregu po połowie okresu i ogranicza wkład wszystkich pominiętych częstotliwości. Nie zakłada, że pominięte współczynniki są zerowe.

**§4.1, złożony certyfikat siatki rzędu 24.** `CenteredRank24AllIntegerGrids` łączy wszystkie 24 kontrole całkowitoliczbowe w jedną deklarację Lean. Sprawdzono też rząd 25 do parametru 13 i rząd 26 do parametru 8. Przejście do ścisłych znaków na całej półosi pozostaje odrębnym krokiem.

**§5, dalsze oceny błędu Fouriera.** `FourierRoundedOddWeightError` ogranicza błąd FFT po uwzględnieniu zaokrąglenia nieparzystych wag wejściowych. `FourierExactInfiniteError` porównuje funkcjonał skończonej siatki ze znormalizowaną całką, rozliczając aliasing pełnego szeregu. Osobno pozostają rzeczywiste dane wejściowe obu świadków i ostateczne przedziały wpisów.

**§5, parzystość rzeczywistego jądra.** `WeightedThetaDerivativeDirect.phi_even_direct` wyprowadza parzystość Φ z transformacji Jacobiego i różniczkowania sumy. Audyt Lean wykazał wyłącznie trzy standardowe aksjomaty. Jest to brakujące uzasadnienie zerowania nieparzystych pochodnych w zerze, nie kontrola parzystych pochodnych.

**§§4.1 i 5, kolejne dane całkowitoliczbowe.** Sprawdzono parametr 14 rzędu 25, parametr 9 rzędu 26 i wiersze 375–379 świadka 500 (łącznie 440 z 500). Nie zamyka to oszacowań rzeczywistych.

**§4.1, dalsze kontrole siatek.** Sprawdzono parametr 15 rzędu 25 i parametr 10 rzędu 26.

**§5, znak składowych nieparzystych.** `FourierRoundedOddSeedPairs` sprawdza przeciwny znak pary urojonych wag i daje dokładną rzeczywistą składową `2 sin / k` w węźle. Nie sprawdza jeszcze całego wektora wag dla obu świadków.

**§4.1, wspólny test dla rzędu 19.** `CenteredRank19SharedCompleteGrid` potwierdza w jednej deklaracji wszystkie 19 testów całkowitoliczbowych; oszacowania na całej półosi nadal wymagają osobnego mostu analitycznego.

**§5, suma wag i wiersze 380–384.** `FourierHalfWeightBudget` ogranicza sumę norm wag po całkowaniu do `600*T` przy częstotliwościach używanych w świadkach. Sprawdzono także 445 z 500 wierszy całkowitoliczbowych, lecz nadal nie domknięto oszacowań rzeczywistych wpisów.

**§4.1, dalsze kontrole siatek.** Sprawdzono pierwszych 16 parametrów dla rzędu 25 i pierwszych 12 dla rzędu 26. Nie oznacza to jeszcze pełnego dowodu znaków.

**§5, końcowe dzielenie wag FFT.** `FourierRoundedSineWeights` sprawdza rachunek błędu także po pomnożeniu przez przybliżenie `2/π` i zaokrągleniu ilorazu. Zweryfikowano 450/500 wierszy całkowitoliczbowych; rzeczywiste wpisy obu świadków są nadal w trakcie.

**§6.2, wariancja pary Schura.** `MomentSchurPairVariance` dowodzi, że średni kwadrat wartości `−d, −d+2, …, d` jest dokładnie `d(d+2)/3`, i ogranicza go przez całkowity wykładnik pary. Nie dowodzi jeszcze rozkładu uwarunkowanego ani granicy wyznacznika.

**§4.1, dalsze siatki.** Sprawdzono parametr 17 rzędu 25 i parametr 13 rzędu 26.

**§6.2, korelacja na skończonym prostokącie.** `MomentSchurProductCorrelation` dowodzi warunku kratowego dla iloczynu wag i niedodatniej kowariancji funkcji rosnącej z funkcją malejącą ograniczoną przez 1. Przejście do nieograniczonych zmiennych geometrycznych pozostaje do formalizacji.

**§5, rzeczywiste wartości jądra i dokładna kwadratura.** `PointWitnessComplexActual` identyfikuje szereg zespolony na osi rzeczywistej z oryginalnym Φ. `PointWitnessFourierAnalyticError` sprawdza składnik błędu dokładnej siatki po periodyzacji, przy przesłance parzystości, a `FourierExactNodeWeights` sprawdza wzór na wagi kwadratury i znak pary sinusowej. Nie jest to jeszcze sprawdzenie błędu zaokrąglonych danych rzeczywistych.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 14 rzędu 26.

**§5, propagacja błędu w węźle.** `WitnessFourierSeedError` łączy błąd masy i wagi z rekurencją silniową oraz sumowaniem błędów po węzłach. Zakłada osobno sprawdzone wartości lokalne. Zweryfikowano 455 z 500 wierszy całkowitoliczbowych.

**§4.1, dalsze siatki.** Sprawdzono parametr 18 rzędu 25 i parametr 15 rzędu 26.

**§5, wspólny promień błędu.** `PointWitnessPositiveFourierBudget` składa kontrolę ogona i obrazów z kontrolą pominiętych częstotliwości. `WitnessFourierNodeRoundBudget` przelicza sumę błędów węzłowych na promienie dyadyczne obu siatek. Nadal trzeba sprawdzić, czy rzeczywiste wartości użyte w obu świadkach spełniają warunki tych lematów.

**Kompilacja.** Przebieg `47047419122` dla `c56e225` zatrzymał się na starszym teście po limicie 65 minut i zapisał skompilowane zależności. Kolejny przebieg najpierw sprawdza nowe lematy, a starszy test uruchamia w ramach pełnego `lake build Nuttall`, zamiast blokować nim inne moduły.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 19 rzędu 25.

**§5, dane na półosi.** `PointWitnessRank142ExactOddJets` sprawdza dokładną zgodność 43 nieparzystych pochodnych w zerze z zerami zapisanymi w certyfikacie. `WitnessNegativePolynomialArray` identyfikuje tablicową rekurencję współczynników z wielomianem formalnym. `FourierFiniteBandPairs` składa przeciwległe częstotliwości. Sprawdzono 460/500 wierszy całkowitoliczbowych; pełne oszacowania rzeczywistych wpisów nadal otwarte.

**§6.2, przejście graniczne korelacji.** `MomentSchurCorrelationLimit` przenosi nierówność z warunkowanych przybliżeń na granicę, jeśli cztery sumy mają odpowiednie granice. Zbieżność dla konkretnego modelu pozostaje osobnym krokiem.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 16 rzędu 26.

**§5, porównanie dwóch tablic środków.** `PointWitnessIndependentReplayData` sprawdza dokładnie, że 196 i 767 środków z niezależnego obliczenia zakodowanych jako różnice od danych certyfikatu mieszczą się w dyadycznym limicie różnicy. To porównanie danych całkowitoliczbowych, nie dowód, że wprowadzone środki pochodzą ze zweryfikowanego FFT ani że odpowiadają rzeczywistym wpisom.

**§5, model akumulatora całkowitoliczbowego.** `WitnessNativeNodeAccumulator` zapisuje dwie rekurencje z suplementu i sprawdza jednostkowe błędy zarówno przy zaokrągleniu w dół, jak i przy obcięciu do zera. To nie jest jeszcze odtworzenie całych danych z węzłów. Sprawdzono 465/500 wierszy całkowitoliczbowych.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 20 rzędu 25.

**§5, powiązanie pary wag ze ścisłym FFT.** `FourierExactPackedNodePair` identyfikuje wkład przeciwległych nieparzystych częstotliwości w dokładnej kwadraturze z odpowiednią parą zapakowanej transformaty. Cała suma i dane wejściowe pozostają odrębnymi krokami.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 17 rzędu 26.

**§5, zapas w obu certyfikatach.** `WitnessFourierReplayHeadroom` sprawdza promienie po dodatkowym bicie dokładności i wykazuje, że pozostaje zapas na potwierdzoną różnicę między dwiema tablicami. Rzeczywiste błędy wejściowe nadal wymagają osobnego sprawdzenia.

**§5, propagacja wartości i zmiana skali.** Sprawdzono indeksowanie par w tablicy FFT, obliczanie prefiksu rekurencji i błąd jednego kroku zwykłego zaokrąglenia w dół. `PointWitnessIndependentReplayScale` przenosi niezależne oszacowanie na przedział certyfikatu przy potwierdzonym zapasie. Odtworzono 470/500 wierszy całkowitoliczbowych; oszacowania rzeczywistych wpisów nadal nie są zamknięte.

**§4.1, dalsze siatki.** Sprawdzono parametr 21 rzędu 25 i parametr 18 rzędu 26.

**§5, rzeczywiste wartości na siatce.** `PointWitnessFourierRecoveryActual` usuwa przesłankę parzystości z odtworzenia wartości po periodyzacji, wyprowadzając ją z transformacji Jacobiego dla konkretnego Φ. To nie jest jeszcze kontrola zaokrąglonych przybliżeń tych wartości.

**§5, oszacowania dodatnich wpisów.** `PointWitnessIndependentPositiveEntries` wiąże promień niezależnego obliczenia bezpośrednio z całkowitoliczbowym przedziałem używanym w dowodzie znaku dla rzędów 142 i 500. Warunkiem pozostaje sprawdzenie błędu konkretnych środków. `WitnessNativeNodeRow` i `WitnessNativeNodeArraySum` sprawdzają wydajne tworzenie wiersza i sumowanie węzłów.

**§5, dokładniejszy budżet zaokrągleń.** `WitnessNativeNodeRoundHeadroom` uzasadnia, że oszacowania sumy błędów węzłowych mieszczą się także w węższym budżecie pozostawiającym zapas na różnicę między odtworzoną i zapisaną tablicą. Konkretne dane węzłowe nadal czekają na sprawdzenie.

**§5, wydajne odtworzenie całych wektorów.** `WitnessNativePositiveVector` sprawdza poprawność jednoprzebiegowego sumowania dla obu siatek. Samo odtworzenie na danych zewnętrznych nie dowodzi ich zgodności z rzeczywistym jądrem.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 19 rzędu 26.

**§5, korzenie i pomijane próbki.** `WitnessRootAnalyticError` wiąże błąd kąta oraz współrzędnych z błędem korzenia i kontroluje zaburzenie współczynnika `2/π`. `PointWitnessZeroNodeTail` sprawdza, że odcięte próbki jądra mieszczą się poniżej jednostki siatki również przy 16000 bitach. Odtworzono 475/500 wierszy całkowitoliczbowych; pozostałe rzeczywiste wartości nadal wymagają osobnych przedziałów.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 22 rzędu 25.

**§5, niezależne oszacowania analityczne.** `WitnessMachinPi` daje dokładny wzór na promień przybliżenia π. `WitnessNativeThetaTail` ogranicza ogon szeregu geometrycznie od pierwszego pominiętego składnika. Odtworzenie środka w obliczeniu numerycznym nie dowodzi jeszcze obejmowania prawdziwych wartości przez rachunek przedziałowy.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 20 rzędu 26.

**§5, niezależne porównanie obliczeń.** Uruchomione w Lean obliczenie tablicy rzędu 142 odtworzyło dokładnie wszystkie 196 środków obliczonych przez natywny kod suplementu. To test odtwarzalności, a nie twierdzenie o przedziałach rzeczywistych próbek.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 23 rzędu 25. Pozostałe kontrole siatki i przejście do pełnej półosi są osobnymi krokami.

**§5, niezależne odtworzenie i kontrola danych.** Lean potwierdził ogólny checker porównujący wykonywalne tablice w ich właściwej kolejności. Uruchomione niezależnie obliczenie tablicy rzędu 500 odtworzyło wszystkie 767 środków obliczonych przez natywny kod suplementu. To, wraz ze zgodnością 196 środków rzędu 142, potwierdza odtwarzalność rachunku całkowitoliczbowego, ale nie jest jeszcze dowodem przedziałów dla rzeczywistych wpisów.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 21 rzędu 26. Nie domyka to jeszcze pełnej półosi dla tego rzędu.

**§6.2, rekurencja wyznacznika.** Lean potwierdził rekurencję dla macierzy trójdiagonalnej. To składnik planowanego dowodu dodatniości minorów czynnika kwadratowego, a nie jeszcze dowód dodatniości ani wyniku z §6.2.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 24 rzędu 25; pozostaje parametr 25 i przeniesienie na pełną półoś.

**§5, trzy początkowe etapy FFT.** `WitnessExactSmallRoots` identyfikuje dokładne początki ciągu pierwiastków, bez przybliżania π. Dalsze etapy nadal wymagają osobnych przedziałów.

**§6.2, permutacje w minorach.** `MomentSectorPermutationBlocks` dowodzi, że para odwróconych sąsiadów z sąsiednimi obrazami zamienia dokładnie własne miejsca, jeśli wszystkie inwersje spełniają te warunki. To krok do rozbicia minorów, nie dowód ich dodatniości.

**§5, dalszy certyfikat wierszy.** Lean potwierdził wiersze 430–434 świadka 500, co daje 480/500 wierszy. Rzeczywiste wpisy macierzy nadal wymagają osobnych przedziałów.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 22 rzędu 26. Nie domyka to jeszcze pełnej półosi.

**§5, waga FFT i siatka π.** Lean potwierdził tożsamość rzeczywistej wagi kwadratury z dokładną postacią FFT dla upakowanych częstotliwości. `WitnessMachinFixed` dodaje ścisły błąd odcięcia i zaokrąglenia wzoru Machina na siatce całkowitoliczbowej. Nadal potrzebna jest weryfikacja rzeczywistych danych wejściowych.

**§5, dalszy certyfikat wierszy.** Po podzieleniu grupy Lean sprawdził również wiersz 415, co daje 481/500 sprawdzonych wierszy.

**§6.2, porządek w paśmie.** Lean potwierdził, że inwersja podparta w paśmie trójdiagonalnym może obejmować tylko sąsiednie współrzędne. Nie domyka to jeszcze dodatniości minorów.

**§4.1, komplet kontroli siatki rzędu 25.** Lean osobno sprawdził ostatni parametr 25. Agregacja tych kontroli oraz analityczne przejście na pełną półoś pozostają osobnymi krokami.

**§5, rzeczywista całka na półosi.** Lean potwierdził identyfikację rzeczywistej wartości momentu z częścią rzeczywistą całki zespolonej. To nie jest jeszcze oszacowanie konkretnych próbek ani dowód znaku świadka.

**§6.2, blok trójkątny i kontinuant.** Lean potwierdził rozkład wyznacznika przy zerowym narożniku oraz dodatniość znormalizowanej rekurencji pod warunkiem kąta `(n+1)θ<π`. Przypadek wybranych minorów i powiązanie z momentami pozostają osobne.

**§4.1, złożenie siatek rzędu 25.** Lean połączył wszystkie 25 sprawdzeń siatki w jedną deklarację. Potwierdził też parametr 23 rzędu 26 i pierwszy parametr rzędu 27. Most do znaków na całej półosi pozostaje odrębny.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 2 rzędu 27. Diagnostyka pełnej kompilacji wskazała, że limit czasu pochłania wspólny moduł starszych certyfikatów rzędów 9–13, nie pozostałe celowane sprawdzenia.

**§5, składanie wierszy.** Sprawdzono wiersz 416, co daje 482/500 sprawdzonych wierszy. Zweryfikowany lemat składa wybrane bloki pod czterema jawnymi przesłankami o pozostałych blokach testu; nadal nie daje przedziałów dla rzeczywistych wpisów.

**§6.2, monotoniczność ograniczenia kąta.** Lean potwierdził monotoniczność obwiedni kątowej na zakresie logarytmu co najmniej 1. Dane o zerach pozostają oddzielnym warunkiem.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 24 rzędu 26. Nie domyka to jeszcze pełnej półosi.

**Lemat o całce ogonowej.** Lean potwierdził zachowanie ścisłych znaków wrońskianów przez całkowanie ogonowe na domkniętej półosi przy globalnej klasie `C^(2r−2)` oraz odpowiednich warunkach całkowalności i zaniku. Nie używa nowych aksjomatów. Pozostaje wersja przy założeniach ograniczonych do półosi, jeżeli taki jest zamierzony zakres ogólnego lematu.

**Świadek rzędu 500.** Lean potwierdził osobno wiersze 417–419 i złożył blok 415–419 bez nowej decyzji natywnej w module scalającym. Nadal pozostają inne bloki i rzeczywiste oszacowania wpisów macierzy.

**§4.1, rząd 26.** Lean odtworzył wszystkie 26 siatek całkowitoliczbowych dla rzędu 26 i złożył je bez nowej decyzji natywnej. Przeniesienie rachunku na całą półoś nadal trwa.

**§5, rachunek wierszowy.** Osobne testy Lean objęły wszystkie 500 wierszy całkowitoliczbowych; trwa ich ponowne złożenie w jedno sprawdzenie danych. Nadal nie dowodzi to, że dane obejmują rzeczywiste wpisy macierzy Hankela. Moduł `WitnessNativeExpMesh` potwierdza przenoszenie przedziałów dla wykładnika w węzłach oraz transformację do zmiennej theta, przy zadanych przedziałach początkowych.

**§6, czynnik kwadratowy w metodzie sektorowej.** Lean potwierdził rozkład wybranego minora macierzy trójdiagonalnej na kolejne bloki główne i wpisy na przekątnej. Lemat daje odpowiedni znak przy założeniu dodatnich wyznaczników bloków głównych; nie jest jeszcze dowodem zakresu sektorowego z tabeli.

**Lemat ogonowy, wersja lokalna.** Lean potwierdził ścisłe znaki po całkowaniu we wnętrzu półosi przy gładkości tylko na otwartej półosi. Używa gładkiego ucięcia po lewej stronie punktu testu i zachowuje ten sam całkowany ogon. Wersja przy tych założeniach celowo nie obejmuje punktu brzegowego.

**§4.1, najwyższy parametr rzędu 27.** Lean osobno sprawdził pasma 5–6 i 7–8, uzupełniając już zweryfikowane pasma 9–11. Nie jest to jeszcze złożone sprawdzenie parametru 27 ani dowód znaku na pełnej półosi.

**§6.2, czynnik kwadratowy.** Lean przeniósł rozkład minorów trójdiagonalnych na zwykłą macierz Toeplitza współczynników czynnika kwadratowego. Sprawdził nieujemność wybranych minorów i ścisłą dodatniość, gdy ich przekątna jest dodatnia, przy założeniu kąta `(R+1)θ<π`. Nie jest to jeszcze sektorowe twierdzenie o momentach.

**§4.1, dalsze siatki rzędu 27.** Lean potwierdził parametr 10 i złożył pięć sprawdzonych pasm parametru 27 bez nowej decyzji natywnej w module scalającym. Pozostałe parametry i przejście na pełną półoś nie wynikają z tego rachunku.

**§6.2, składanie czynników i granica.** Wspólne kryterium znaków obejmuje oba rodzaje czynników: liniowy i sprzężony kwadratowy. Lean potwierdził, że współczynniki skończonych iloczynów odpowiadają mnożeniu macierzy Toeplitza oraz że ustalony minor zachowuje dodatniość w granicy, jeśli ma jednostajne dodatnie ograniczenie od dołu. Nie jest to dowód istnienia takiego ograniczenia dla współczynników funkcji `ξ`.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 11 rzędu 27. Nie zmienia to zakresu dowodu znaków na pełnej półosi.

**§6.2, współczynniki z pary zer.** Lean potwierdził wzory na część rzeczywistą i kwadrat modułu zmiennej przypisanej zeru oraz dodatniość współczynnika liniowego na prostej krytycznej. Wzory nie wymagają wyboru gałęzi argumentu zespolonego. Pozostaje weryfikacja przesłanek dla rzeczywistej listy zer i granicznych współczynników funkcji `ξ`.

**§4.1, dalsze siatki.** Lean potwierdził parametr 12 rzędu 27 oraz parametry 1–3 rzędu 28. Te wyniki nie potwierdzają jeszcze znaków na pełnej półosi.

**§6.2, czynnik z pary zer oraz stała kątowa.** Lean sprawdził zgodność dwóch współczynników czynnika kwadratowego z częścią rzeczywistą i kwadratem modułu zmiennej oraz przeniesienie jawną przesłanką kątową. Ten sam rachunek stałej końcowej ma krótszy ścisły certyfikat, z 80 zamiast 120 wyrazów wykładniczych. Nadal potrzebne są fakty o rzeczywistej liście zer i zbieżność jej unormowanego iloczynu.

**§4.1, dalsze siatki.** Sprawdzono parametr 13 rzędu 27 i parametr 4 rzędu 28.

**§5, rachunek przedziałowy.** Lean potwierdził schemat Hornera z zaokrągleniem na siatce oraz dowód przedziału dla rzeczywistej funkcji wykładniczej ze skracaniem argumentu. Oddzielny checker potwierdza odcięcie ogona z przedziałów podanych z większą precyzją. Nie są to jeszcze zweryfikowane rzeczywiste wartości dla danych obu świadków.

**Lemat ogonowy, punkt brzegowy.** Lean potwierdził ścisłe znaki również w punkcie brzegowym, jeśli funkcja jest gładka w otwartym otoczeniu domkniętej półosi. Sama całkowalność i wyjściowe znaki są nadal potrzebne tylko na półosi. Nie dodano aksjomatów.

**§4.1, dalsze siatki.** Sprawdzono parametr 14 rzędu 27 oraz parametry 5–6 rzędu 28.

**§6.2, redukcje.** Lean połączył skrócony certyfikat granicy kątowej z elementarną redukcją do dwóch nierówności o części rzeczywistej zera. Sprawdził też identyfikację przesuniętego bloku momentowego z prostokątnym wyborem w skończonej macierzy Toeplitza. Fakty o położeniu zer i zbieżność do właściwych współczynników nie wynikają z tych redukcji.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 7 rzędu 28.

**§6.2, czynnik z zera ponad progiem.** Lean połączył jawną symetryczną nierówność dla części rzeczywistej zera z sektorową dopuszczalnością czynnika kwadratowego. Nie dowodzi to samej nierówności o zerach. Zaktualizowano też audyt preprintu o zamknięty brzeg lematu ogonowego, siatki i odtworzenie wierszy świadka.

**§4.1, dalsze siatki.** Sprawdzono parametry 15–16 rzędu 27 oraz parametry 8–9 rzędu 28. Nie zmienia to pokrycia pełnej półosi.

**§5, logarytmiczna kontrola odcięcia.** Lean potwierdził test wykorzystujący górną wymierną granicę logarytmu 2. Umożliwia dowód małego ogona bez reprezentowania wartości wykładniczej poniżej rozdzielczości roboczej. Test wymaga podania rzeczywistego przedziału węzła.

**Lemat ogonowy Φ, część gaussowska.** Lean potwierdził wzór po uzupełnieniu kwadratu w jednym wymiarze oraz iloczyn dwóch takich całek. Nie jest to jeszcze oszacowanie normy macierzy współczynników.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 10 rzędu 28.

**Lemat ogonowy Φ, usuwanie wag.** Lean potwierdził, że na bloku p na p ograniczenie ważonego sumowania kwadratów przenosi się na sumę nieważoną z dokładnym czynnikiem `ρ⁻²⁽ᵖ⁻¹⁾`. Nadal potrzebny jest dowód samej ważonej granicy dla współczynników wykładnika.

**Kompilacja.** Przed pełnym `lake build Nuttall` dodano celowane sprawdzenia aktualnych lematów sektorowych, ogonowych, gaussowskich i przedziałowych; nie zastępują one kompilacji całej biblioteki.

**§4.1, dalsze siatki.** Sprawdzono parametr 17 rzędu 27 i parametr 11 rzędu 28.

**Lemat ogonowy Φ, dokładne oszacowanie skalarne.** Lean potwierdził równanie modułu zespolonego wykładnika po wstawieniu gęstości Gaussa oraz przejście od formuły z promieniem `9/(10q)` do granicy używanej w istniejącym oszacowaniu skalarnym. Wymaga to nadal ważonej granicy dla rzeczywistych współczynników macierzy.

**§6.2, prostokątny minor iloczynu.** Lean potwierdził ścisłą dodatniość prostokątnego minora w granicy dla dopuszczalnych czynników, przy jawnej zbieżności współczynników. Dowód zachowuje jeden dodatni składnik Cauchy'ego–Bineta, a po osiągnięciu przesunięcia kolejne wyznaczniki główne tego składnika są równe jeden. Kod tożsamości Cauchy'ego–Bineta ma osobną licencję i wskazanie pochodzenia. Pozostaje wykazać założenia dla rzeczywistej listy zer funkcji `ξ` oraz ukończyć przeniesienie na właściwe momenty.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 12 rzędu 28.

**Lemat ogonowy Φ, margines bez straty zależnej od wymiaru.** Lean połączył ważone oszacowanie współczynników z właściwą normą Frobeniusa. Potwierdził też, że zaburzenie o normie Frobeniusa mniejszej niż dodatni margines formy kwadratowej zachowuje dodatni wyznacznik. Nadal trzeba uzasadnić ważone oszacowanie dla wykładnika w dwóch zmiennych i przyłożyć oba lematy do rzeczywistej macierzy ogona.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 18 rzędu 27.

**Lemat ogonowy Φ, moment radialny.** Lean potwierdził całkę radialną Gaussa dającą silnię. W dowodzie z dwoma okręgami ten krok odpowiada za normalizację współczynników odpowiednimi silniami; reprezentacja współczynników i złożenie całki pozostają osobne.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 13 rzędu 28.

**§5, skończona suma theta.** Lean potwierdził, że przedziały dla argumentu i pierwszej wartości gaussowskiej przenoszą się na skończoną sumę przez całkowitoliczbową rekurencję. Osobne pozostają oszacowanie reszty, sprawdzenie danych węzłowych obu świadków i złożenie z przedziałami wpisów macierzy.

**Status kompilacji poprzedniej rewizji.** Dla `a075891` sprawdzenia celowane przeszły. Pełne `lake build Nuttall` przekroczyło limit czasu w `SmallRankGridCertificates` (kod 137); zapisano częściowy cache. Nie uznano tego za zaliczenie pełnej kompilacji.

**§4.1, dalsze siatki.** Sprawdzono parametr 19 rzędu 27, parametr 14 rzędu 28 i ostatnie pasmo parametru 28 rzędu 28. Nie rozszerza to jeszcze zakresu dowodu na całej półosi.

**Lemat ogonowy Φ, moduły gaussowskie.** Lean obliczył iterowaną całkę z czterech rzeczywistych współrzędnych, potwierdził skończoną nierówność Bessela dla iloczynu dwóch okręgów oraz dwie całki radialne. Sprawdził też skalarny margines dla perturbacji przy jawnym założeniu o normie iloczynu macierzy. Nadal trzeba powiązać rzeczywiste współczynniki z projekcjami i przenieść całość na wrońskian.

**§4.1, dalszy certyfikat.** Sprawdzono parametr 15 rzędu 28.

**§5, końcowy odcinek siatki.** Lean potwierdził kontrolę węzłów z wpisem zerowym po odcięciu, przy jawnych hipotezach o początku siatki i dokładności we wcześniejszych węzłach. Nie sprawdza to samych wcześniejszych danych.

**Lemat ogonowy Φ, moduły analityczne i normy.** Lean potwierdził unormowaną wartość całki gaussowskiej, wybór skończonego zbioru składników w potrójnym rozwinięciu wykładniczym, oszacowanie normy operatorowej czynnika przesunięcia w przestrzeni euklidesowej i poprawne użycie tej normy przy ograniczaniu normy Frobeniusa iloczynu. Powiązanie ze współczynnikami i pełna tożsamość wrońskianowa dla dowolnego rzędu pozostają otwarte w Lean.

**§4.1, dalsze siatki.** Sprawdzono parametr 20 rzędu 27, parametr 16 rzędu 28 i pasma 9–10 parametru 28 rzędu 28.

**Lemat ogonowy Φ, algebra okręgowa.** Lean potwierdził mnożenie i potęgowanie modów kątowych oraz ich zachowanie pod skalowaniem. Jest to część identyfikacji współczynników wykładnika, nie jeszcze dowód całej identyfikacji.

**§4.1, dalsze siatki.** Sprawdzono parametr 21 rzędu 27, parametr 17 rzędu 28 i pasma 7–8 parametru 28 rzędu 28.

**Lemat ogonowy Φ, współczynniki i skala.** Lean potwierdził ciągły funkcjonał wybierający mod iloczynu dwóch okręgów oraz zasadę, że w zbieżnym szeregu wkład dają tylko wyrazy o właściwej parze częstotliwości. Sprawdził też specjalizację całki Gaussa do promienia 9/(10q). Nie zakończono jeszcze identyfikacji współczynników konkretnego iloczynu wykładników ani ogólnego dowodu znaków na ogonie.

**§4.1, dalsze siatki.** Lean sprawdził pasma 5–6 parametru 28 rzędu 28 oraz pierwszy parametr rzędu 29. Są to obliczenia siatkowe, jeszcze nie pełne dowody znaków na półosi.

**§4.1, dalsze siatki.** Sprawdzono parametr 22 rzędu 27 i parametr 18 rzędu 28. Nie rozszerza to jeszcze zakresu znaków dowiedzionych na całej półosi.

**Status kompilacji `fa41e0a`.** Sprawdzenia celowane przeszły. Pełne `lake build Nuttall` ponownie przekroczyło limit czasu w `SmallRankGridCertificates` (kod 137). [W przebiegu 47128281261](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/actions/runs/47128281261/job/144330624958) zapisano częściowy cache. Nie uznano tego za zaliczenie pełnej kompilacji. Kolejny pełny test powinien uwzględnić uprzednio sprawdzony podział lub zamianę tego modułu.

**Lemat ogonowy Φ, szereg na torusie.** Lean potwierdził zbieżność szeregu Taylora pojedynczego modu kątowego do wykładnika w normie supremum oraz sumowalność norm wyrazów. Pozostaje złożyć trzy szeregi i wydzielić właściwy współczynnik iloczynu.

**§4.1, rząd 28.** Lean sprawdził pasma 3–4 dla parametru 28. Wszystkie pasma tego parametru sprawdzono osobno; trwa złożenie certyfikatu. Nie jest to dowód znaku na całej półosi.

**Lemat ogonowy Φ, czynniki radialne.** Lean potwierdził, że każdy składnik wyróżnionego współczynnika ma te same potęgi promieni i że można je wynieść przed skończoną sumę. Nie jest to jeszcze oszacowanie ważonej sumy kwadratów.

**§4.1, rząd 30.** Lean potwierdził test całkowitoliczbowy dla pierwszego parametru. Pozostałe parametry i przejście od siatki do ścisłych znaków na półosi wymagają osobnego sprawdzenia.

**§4.1, dalsze siatki.** Lean potwierdził parametr 23 rzędu 27 i parametr 19 rzędu 28, a także złożył pięć pasm w jeden certyfikat dla parametru 28 rzędu 28. Nie wykazano jeszcze wszystkich ścisłych znaków na półosi dla tych rzędów.

**§4.1, dalsze siatki.** Lean potwierdził test całkowitoliczbowy dla parametru 24 rzędu 27.

**Lemat ogonowy Φ, zmiana współrzędnych.** Lean sprawdził całkowalność gaussowskich czynników po uzupełnieniu kwadratu, wartość nieujemnej całki dla pary współrzędnych, normalizację kątową względem miary Haara oraz formalną zamianę logarytmu i wykładnika. To kroki pośrednie; nie zamykają oszacowania ogona ani przeniesienia znaku na wrońskian.

**§4.1, rząd 27.** Lean potwierdził test całkowitoliczbowy dla parametru 25. Nie daje on samodzielnie ścisłych znaków na całej półosi.

**Lemat ogonowy Φ, iloczyn szeregów i całka sprzężona.** Lean potwierdził rozwinięcie iloczynu trzech wykładników jako zbieżny szereg trójindeksowy oraz wartość nieujemnej całki gaussowskiej po dwóch współrzędnych z członem mieszanym. Identyfikacja odpowiednich współczynników i przejście do pełnego oszacowania ogona pozostają osobnymi krokami.

**§5, ujemny wykładnik.** Lean potwierdził przedział zewnętrzny dla wykładnika ujemnego na siatce dyadycznej, w tym szybką gałąź z przedziałem o szerokości jednej jednostki. Do użycia w certyfikacie trzeba jeszcze wykazać hipotezy o wejściowych przedziałach i odpowiednio złożyć błędy.

**Lemat ogonowy Φ, wybór współczynnika.** Lean potwierdził skończony wzór trójkątny na każdy nieujemny współczynnik Fouriera iloczynu trzech wykładników. Pozostaje połączyć wzór z pełnym oszacowaniem ważonej sumy kwadratów.

**Lemat ogonowy Φ, masa na promieniu 9/(10q).** Lean potwierdził oszacowanie sprzężonej całki Gaussa na promieniu użytym w preprincie. Pozostaje powiązać tę całkę ze skończonymi sumami kwadratów przez rozkład na współrzędne biegunowe i nierówność Bessela.

**Lemat ogonowy Φ, Bessel i współrzędne biegunowe.** Lean potwierdził identyfikację unormowanego współczynnika Fouriera z wielomianem symetrycznym, ograniczenie skończonej energii kątowej oraz rozkład całki na dwa promienie i dwa kąty. Sprawdził też obie całki radialne dla skończonej sumy monomów. Pozostaje złożyć te wyniki w oszacowanie ważonej sumy dla konkretnego jądra.

**§4.1, od siatki do półosi.** Lean potwierdził wspólny lemat przejścia od niezależnych siatek poszczególnych rzędów macierzy do znaków na całej półosi. Sprawdził też szybsze dowody dla rzędów 9 i 10. Ich włączenie do kompilacji całej biblioteki jest jeszcze sprawdzane.

**Lemat ogonowy Φ, porównanie energii.** Lean potwierdził zgodność gęstości w zapisie prostokątnym i biegunowym oraz punktowe porównanie skończonej energii współczynników z całką kątową. Całkowanie tego porównania po promieniach to osobny krok.

**Lemat ogonowy Φ, normalizacja energii.** Lean potwierdził, że dwa czynniki silni z całek radialnych dokładnie przekształcają kwadrat zwykłego współczynnika Taylora w kwadrat współczynnika znormalizowanego.

**§4.1, rząd 19.** Lean potwierdził ścisłe znaki dla całej półosi, wszystkich rzędów macierzy od 1 do 19 i dokładnie 38 całkowań. Dowód używa tożsamości Andréiefa oraz sprawdzenia całkowitoliczbowego przez native_decide. Osobna deklaracja o minimalnej liczbie całkowań jest w trakcie sprawdzania.

**§4.1, rząd 27.** Lean potwierdził test całkowitoliczbowy parametru 26 i złożył komplet testów dla wszystkich 27 parametrów. Przejście do ścisłych znaków na całej półosi jest sprawdzane osobno.

**Lemat ogonowy Φ, masa a współczynniki.** Lean potwierdził całkowanie skończonego porównania energii kątowej po dwóch promieniach oraz jednorodność wielomianu symetrycznego przy skalowaniu obu zmiennych. Nadal osobno sprawdzane jest połączenie z unormowaną masą i zastosowanie do ścisłych znaków na ogonie.

**Lemat ogonowy Φ, unormowana energia.** Lean potwierdził skończone oszacowanie sumy kwadratów unormowanych współczynników przez sprzężoną masę Gaussa oraz dokładne wagi powstające przy skalowaniu obu zmiennych. Sprawdzane jest zastosowanie do konkretnego bloku macierzy w preprincie.

**§4.1, rząd 19.** Lean potwierdził również końcową deklarację `kernelIntegrationOrder_le_two_mul_rank_19_shared_grid`, czyli `m(19) ≤ 38`. Jej jawne zależności są takie same jak w dowodzie ścisłych znaków; nie ustala ona dokładnego minimum.

**Lemat ogonowy Φ, działanie macierzy.** Lean potwierdził, że przekształcenie macierzy z lewej i jej transpozycją z prawej powiększa normę Frobeniusa co najwyżej czterokrotnie. Zweryfikował też działanie skończonej macierzy jetów dla podstawienia logarytmu i mnożenia przez dodatni czynnik. Pozostaje połączyć to z konkretnymi jetami szeregu theta.

**§4.1, rząd 27.** Lean połączył komplet siatek z analitycznym przejściem do ścisłych znaków na całej półosi i potwierdził `m(27) ≤ 54`. Rzędy 20–26, 28–32 oraz 39–311 nie są przez ten wynik objęte.

**Lemat ogonowy Φ, blok Gaussa.** Lean potwierdził żądaną granicę normy Frobeniusa dla skończonego bloku unormowanych współczynników wykładnika. Powiązanie z rzeczywistą macierzą jetów funkcji Φ i sumowanie zaburzenia są osobnymi krokami.

**§5, wejścia na siatce.** Lean potwierdził, że z przedziałów wejściowych dla π i dwóch wartości wykładnika da się wyprowadzić przedziały dla wszystkich trzech wielkości na jednolitej siatce, przy jawnym warunku dla gałęzi Taylora. Nie jest to jeszcze certyfikat wpisów macierzy świadka.

**Lemat ogonowy Φ, zaburzenie.** Lean potwierdził oszacowanie dla rzeczywistej części bloku Gaussa oraz zbieżność bezwzględną i normę sumy zaburzeń poniżej jedności, przy jawnych hipotezach o macierzach wejściowych. Pozostaje utożsamić blok z konkretnymi współczynnikami szeregu theta.

**§4.1, rząd 24.** Lean potwierdził ścisłe znaki na całej półosi i `m(24) ≤ 48`. Pozostały rzędy 20–23, 25–26, 28–32 i 39–311.

**§4.1, rząd 25.** Lean potwierdził ścisłe znaki na całej półosi i `m(25) ≤ 50`, składając analityczne przejście z kompletem siatek.

**Lemat ogonowy Φ, identyfikacja bloku.** Lean potwierdził, że współczynniki otrzymane metodą Gaussa są dokładnie współczynnikami rzeczywistego bloku użytego w obliczeniu jetów. Składanie znaku wyznacznika i przejście do pełnego szeregu Φ są sprawdzane osobno.

**§4.1, rzędy 20 i 26.** Lean potwierdził ścisłe znaki na całej półosi i `m(26) ≤ 52`. Dla rzędu 20 przeszła wspólna kontrola całkowitoliczbowa wszystkich siatek, a przejście do półosi jest sprawdzane osobno.

**Lemat ogonowy Φ, wyznacznik bloku unormowanego.** Lean potwierdził dodatniość wyznacznika ze znakiem w normalizacji Gaussa przy ogólnym progu. Brakuje jeszcze utożsamienia tego bloku z pełną macierzą jetów funkcji Φ dla dowolnego rzędu.

**§4.1, rząd 20.** Lean połączył wspólny certyfikat siatkowy z argumentem analitycznym i potwierdził ścisłe znaki na całej półosi oraz `m(20) ≤ 40`.

**Lemat ogonowy Φ, formalne różniczkowanie.** Lean potwierdził równania różniczkowe formalnego szeregu współrzędnej i czynnika wykładniczego. To podstawa utożsamienia współczynników z jetami dowolnego rzędu, nie gotowa tożsamość dwóch zmiennych.

**Lemat ogonowy Φ, postać formalna pojedynczego składnika.** Lean potwierdził, że kombinacja pochodnej i wykładniczej wagi jest dokładnie iloczynem tej wagi i liniowego wielomianu w przekształconej współrzędnej. Pozostaje zmiana obu współrzędnych i odczyt mieszanych współczynników.

**Lemat ogonowy Φ, dwie zmienne.** Lean potwierdził tożsamość wykładnika sumy dwóch wolnych zmiennych współczynnik po współczynniku. Osobno sprawdzane jest przeniesienie jej przez podstawienie szeregów.

**Lemat ogonowy Φ, wykładnik po podstawieniu.** Lean potwierdził, że tożsamość dwóch wolnych zmiennych przenosi się na dowolne formalne szeregi o zerowym wyrazie stałym przez homomorfizm podstawienia.

**Lemat ogonowy Φ, podstawienie logarytmiczne.** Lean potwierdził, że podstawienie formalnego logarytmu przekształca wykładniczą współrzędną w funkcję afiniczną. Nie jest to jeszcze pełne podstawienie dwóch zmiennych ani dowód znaku oryginalnego wrońskianu.

**Lemat ogonowy Φ, odczyt współczynnika.** Lean potwierdził, że po podstawieniu monomu do formalnego wykładnika tylko jeden wyraz Taylora daje wskazany współczynnik na jego wielokrotnościach, a poza nimi współczynnik znika. Ten krok obsługuje czynnik mieszany w dwóch zmiennych.

**Lemat ogonowy Φ, jety i przeniesienie znaku.** Lean potwierdził tożsamość każdego współczynnika formalnego szeregu z odpowiednim wielomianem pochodnej. Sprawdził też przejście od lokalnej tożsamości macierzy pojedynczego składnika, przez zbieżny szereg i tożsamość wyznaczników, do znaku pełnego wrońskianu. Lokalna tożsamość macierzy pozostaje jawną hipotezą; nie jest to jeszcze dowód znaku oryginalnego wrońskianu.

**§4.1, rzędy 39–41.** Lean potwierdził ścisłe znaki i granicę `m(r) ≤ 2r` na całej półosi dla wszystkich trzech rzędów. W dowodzie połączono sprawdzenia parzystości, pasma testu Schura i warunki odcięcia. To nie ustala dokładnych minimów ani znaków dla dalszych rzędów.

**Lemat ogonowy Φ, mnożenie szeregów.** Lean potwierdził skończony splot z szeregiem wspartym na przekątnej oraz iloczyn współczynników dwóch niezależnych wykładników. Pozostaje złożyć te wyniki dla konkretnej funkcji Gaussa.

**Lemat ogonowy Φ, współczynniki mieszane.** Lean potwierdził z jednej strony zależność nieskalowanego współczynnika dwóch zmiennych od wielomianu pochodnej rzędu `i+j`, z drugiej zaś skończony wzór na współczynniki wykładnika Gaussa. Pozostaje połączyć obie formy przez podstawienie logarytmów i normalizację macierzy.

**Lemat ogonowy Φ, dwie współrzędne po podstawieniu.** Lean potwierdził, że wykładnik sumy dwóch formalnych kroków logarytmicznych daje iloczyn `(1+u)(1+v)`. Pozostaje złożyć tę tożsamość z czynnikami normalizującymi i przeniesieniem współczynników na rzeczywistą macierz.

**Lemat ogonowy Φ, skrócenie wykładnika.** Lean potwierdził, że oba czynniki normalizujące usuwają składniki logarytmiczne z wykładnika. Pozostaje złożyć tę tożsamość z formalnym szeregiem pojedynczego składnika i odczytać z niego macierz.

**Lemat ogonowy Φ, cztery przesunięcia.** Lean potwierdził wzór na współczynnik po pomnożeniu przez wielomianowy czynnik normalizacji. Obejmuje także zanik odpowiednich składników przy indeksie zerowym.

### 2026-12-03 20:03 UTC: independent formal axis coefficients

Lean checked arbitrary formal one-variable series embedded in separate variables: their mixed coefficient is the product of the individual coefficients, and embedding commutes with the gauge and every power. Only standard axioms are reported. This is an algebraic input to the all-rank single-term congruence, not yet that congruence or a new sign conclusion.

### 2026-12-03 20:12 UTC: exact bivariate gauged kernel

Lean verified the all-order bivariate logarithmic substitution with both exponential gauges, including its polynomial prefactor and mixed Gaussian exponent. The dependency audit reports only the three standard axioms. The finite triangular row congruence and the analytic sign transfer still need to be assembled against this identity.

### 2026-12-03 20:20 UTC: exact finite rectangular substitution

Lean checked that two independent gauged substitutions act on arbitrary formal bivariate coefficients through a finite rectangular convolution. Each gauge-times-power coefficient vanishes above its degree bound, and the proof uses a discrete formal-series expansion with no analytic sign assumption. Only standard axioms are reported. This supplies the triangular coefficient step; the exact jet congruence and actual theta sign transfer remain under verification.

### 2026-12-03 20:20 UTC: whole-half-line strict signs, rank 21

The native shared integer grid for rank 21 passed first. Lean subsequently checked the analytic bridge and exact declaration `signs_two_mul_rank21_shared_grid : signRegularWronskians (2*21) 21`, which covers knots, the intervals between them, and the unbounded tail. The trusted dependencies are the three standard axioms, the existing explicit Andréief identity, and the named exact shared-grid replay. The separate minimum-order bound declaration and exact public CI are still under verification.

### 2026-12-03 20:33 UTC: formal composition of the two log steps

Lean checked that each axis embedding carries the one-variable gauge to the corresponding bivariate gauge, and that independently substituting the two logarithmic steps into the mixed jet equals substitution at their sum. The axiom prints show only the three standard axioms. The finite row congruence and analytic sign conclusion are separate.

### 2026-12-03 20:36 UTC: exact rank 21 bound and scale

Lean checked the separate bound declaration `kernelIntegrationOrder_le_two_mul_rank_21_shared_grid`, hence `m(21) ≤ 42` with the same explicit dependencies as the strict whole-half-line signs. It also checked the actual theta-summand scalar normalization and positivity of the determinant of the diagonal-scaled all-order jet rows. The Gaussian term scaling theorem was also replayed; it does not yet establish the general jet congruence or a new sign conclusion.

### 2026-12-03 20:37 UTC: compact polynomial coefficient

Lean identified the prefactor-times-Gaussian coefficient with the compact polynomial after multiplication by the square-index parameter, without dividing by that parameter. The theorem includes the zero index and reports only standard axioms. The finite row congruence is now undergoing a separate exact replay.

### 2026-12-03 20:46 UTC: separate rank 42 last band

After the grouped replay for ranks 42–44 failed in the fourth quarter of active-knot band 14, Lean checked the single-rank certificate for rank 42 on band 14. This is a finite certificate, not the standalone whole-half-line theorem. Lean also checked transport of a verified full-quarter signed interpolation bound through a shorter Schur log window when an analytic upper cutoff is available. The conditional transport makes no positivity claim without the exact score premise.

### 2026-12-03 20:49 UTC: rank 28 grids through order 26

The exact shared-envelope checker passed orders 20 through 26, with the latest order 26 replay verified at 20:48:49. Orders 1–19 and the split arithmetic certificate for order 28 were checked earlier. The remaining exact order-27 computation and the analytic whole-axis closure are still pending. These finite checks do not assert signed positivity on the entire half-line.

### 2026-12-03 20:51 UTC: coverage lemma for refined exact score panels

Lean checked that adjacent closed panels with integer endpoints cover any real point between the first and last endpoints. This is a geometric input to splitting the fourth quarter of the last grouped Schur band; the arithmetic score checks and the whole-axis bound are separate.

### 2026-12-03 20:52 UTC: rank 43 final-band exact replay

Lean also checked the single-rank certificate for rank 43 on the final active-knot band. This exact finite arithmetic test uses the same split-rank remedy as rank 42. The conditional analytic assembly must still verify before any new global sign statement is asserted.

### 2026-12-03 20:53 UTC: all-rank formal row congruence and one-band transport

Lean checked the full compact polynomial identity for every finite rank by the rectangular formal coefficient action and the two factorial-scaled jet rows. It uses only standard axioms. The transport from this exact formula to the actual analytic Wronskian is under a separate check. Lean also checked that a single accepted grouped Schur band implies the analytic sign wherever the band hypothesis holds, so different rank groupings can be combined without replaying the other bands.

### 2026-12-03 21:01 UTC: verified grouped prefix and refined-window transport

Lean checked analytic assembly of all existing grouped bands up through index 13 for ranks 42–44, with band 14 up to the exact cutoff retained as an explicit premise. Lean separately checked that the whole-quarter interpolation certificate remains valid when narrowed log windows are used in the Schur inequalities. Neither conditional declaration replaces the final-band test.

### 2026-12-03 21:01 UTC: individual final bands for ranks 42–44

The exact split-rank computation also passed at rank 44. Every last-band certificate is now checked separately. The three full-axis Lean modules that apply the grouped-prefix theorem to the separate last-band witnesses are undergoing independent verification.

### Exact integer threshold diagnostic

Lean verifies that once the two unsigned Schur slacks are strictly positive, the final integer score is accepted exactly when the supplied signed Legendre lower bound is at least the computed integer threshold. The division term is the floor of a nonnegative squared coupling divided by the positive gap. This is a diagnostic for refining failed bands, not an assertion that any additional rank is positive on the whole half-axis.

### 2026-12-03 21:30 UTC: whole-axis signs for ranks 42–44

Lean checked each rank's full analytic assembly and the aggregate for ranks 39–44. In particular, it now proves strict signs over the whole half-axis for ranks 42, 43 and 44 and yields the bounds m(42) ≤ 84, m(43) ≤ 86 and m(44) ≤ 88, not their exact minima. The proof combines the previously verified prefix with independently checked final-band certificates. It depends on the existing Andréief identity and native exact certificate computations. The remaining §4.1 ranks are 22–23, 28–32 and 45–311; the unified statement and full build are still pending.

### 2026-12-03 21:46 UTC: actual analytic Φ tail and two arithmetic checkpoints

Lean verifies the actual signed Wronskian of Φ at each finite rank p when X ≥ 144 and X ≥ p+2. The proof uses exact termwise congruence with the normalized Gaussian matrix, whose signed determinant has already been checked, and only the standard Lean axioms. The simultaneous p≤r wrapper remains a separate build target.

The last previously unverified individual rank-28 leading-order replay also passed (q=27); the already split q=28 and earlier orders are exact arithmetic results. Whole-half-axis assembly for rank 28 still requires the separate coherent analytic bridge and exact checks.

The coarse integer replay succeeds for ranks 307–311. The generic analytic transport from such a coarse certificate is also verified, but a separate actual assembly checking the row cutoff and covering the whole half-axis in this specific block remains a target.

### 2026-12-03 21:59 UTC: whole-axis signs through the top of the gap

Lean checked the analytic assembly for every rank 307–311. The proof combines the coarse arithmetic certificate with the independently checked cutoff to give whole-half-axis signs and m(r) ≤ 2r. The existing Andréief identity and named exact computations remain the nonstandard dependencies. The preceding ranges are still separate proof targets.

### 2026-12-03 22:16 UTC: additional exact arithmetic coverage

Lean checked the full shared grid at rank 22, every grouped Schur band for ranks 45–47, and the coarse test through K=42 for ranks 304–306. Each result here is a finite exact computation. The separate analytic assemblies still need to pass before any of these ranks are added to the whole-axis status.

### 2026-12-03 22:31 UTC: analytic assembly for rank 22 and ranks 45–47

Lean verified actual strict whole-half-axis signs for rank 22 and for the three ranks 45–47, using the earlier exact checks and the analytic bridges. The numerical bound follows from strict sign regularity; these results do not identify exact minima. The separate rank-22 exported inequality is still a build target. The remaining whole-axis ranks are 23, 28–32, and 48–306.

The simultaneous Φ tail lemma is now also verified: at X ≥ max(144,r+2), every order p ≤ r has the strictly signed Wronskian of the original kernel. The theorem uses only standard Lean axioms.

### 2026-12-03 22:46 UTC: whole-axis signs for ranks 304–306

Lean checked the analytic assembly for every rank 304–306 using a coarse Schur certificate and exact cutoff. Together with the already verified ranks above, this covers every rank at least 304. It yields strict signs on the whole half-axis and m(r) ≤ 2r, not exact minima.

The coarse-prefix transport and the independent final-band computation for ranks 301–303 are also verified. They still require the separate full analytic assembly including the exact cutoff before any claim for ranks 301–303.

### 2026-12-03 23:01 UTC: whole-axis signs for ranks 296–300

Lean checked the complete analytic assembly for every rank 296–300, establishing strict signs on the whole half-axis and m(r) ≤ 2r using the coarse Schur certificate and exact cutoff. It also checked the exact coarse arithmetic for ranks 288–289 and the exact prefix and final-band arithmetic for ranks 290–295. The latter blocks are not yet whole-axis results.

### 2026-12-03 23:16 UTC: further whole-axis proofs

Lean checked the full analytic assemblies for ranks 288–289 and 301–303. Together with the preceding proofs, the entire range from rank 296 upward is covered; rank 22 also has a separately checked export m(22) ≤ 44. A generic theorem now verifies how to combine a coarse certificate outside a finite exception list with separate signed proofs on those exceptions. It does not by itself establish any further whole-axis ranks.

The separate exact analytic assembly for ranks 290–295 passed at 23:16 UTC, joining all verified upper blocks into complete coverage from rank 288 upward.

### 2026-12-03 23:31 UTC: coverage from rank 285 upward

Lean checked the exact coarse and exceptional-band arithmetic for ranks 285–287, then checked the full analytic assembly including the exact cutoff. These ranks now have strict whole-half-axis signs and m(r) ≤ 2r, not exact minima. Together with preceding results, every rank at least 285 is covered.

### 2026-12-03 23:46 UTC: whole-axis signs for 23, 28 and 48–53

The exact Lean builds checked strict signs on the whole half-axis for ranks 23, 28 and 48 through 53. They also checked m(23) ≤ 46 and m(28) ≤ 56. The rank-28 proof uses the split arithmetic certificate for its order-28 grid; the tested aggregate imports that split version. These results leave only ranks 29–32 and 54–284 in Theorem 4.1.

### 2026-12-04 00:01 UTC: verified through rank 279

Lean checked two independently certified exceptional bands and the coarse check on the remaining bands at ranks 279–284, then verified the complete analytic assembly. The proof gives strict whole-half-axis signs and m(r) ≤ 2r for these ranks. The verified upper coverage now starts at rank 279.

### 2026-12-04 00:16 UTC: signed coarse-exception closure for ranks 276–278

Lean verified the exact finite check and the actual whole-half-axis Wronskian
sign theorem for ranks 276–278 (at integration level 2r and all orders p ≤ r).
The coarse check excludes the K39 band, which is covered by independently
signed enclosures, and the proof includes the checked cutoff and analytic tail.
The whole-axis rank coverage is now 1–28, 33–53, and all ranks ≥276; gaps
remain at 29–32 and 54–275. Full-library CI has not yet been verified.

### 2026-12-04 00:31 UTC: whole-half-axis signs for ranks 54–56 and 273–275

The exact fine chunks and the actual sign closure for 54–56 passed in Lean.
The coarse-exception closure for 273–275 (with a separate K39 certificate)
also passed after its exact finite certificate. Both include the checked
analytic tail and yield the integration-order bound. Coverage now consists of
1–28, 33–56, and ≥273; gaps are 29–32 and 57–272. Full CI is still open.

### 2026-12-04 00:32 UTC: whole-half-axis signs for ranks 57–59

Lean verified all fine chunks and the actual sign closure for 57–59. This
covers all Wronskian orders and includes the tail; the integration-order
bound follows in the same module. Coverage is 1–28, 33–59 and ≥273; gaps are
29–32 and 60–272. Full CI has not yet been verified.

### 2026-12-04 01:17 UTC: whole-half-axis signs for ranks 60–62, 256–258 and 269–272

Lean verified actual signs for 256–258 using the signed K37 and K38 bands,
the coarse check elsewhere, and the analytic tail. This also establishes
the integration-order bound for those three ranks. The same proof scheme
covers ranks 269–272 with independently signed K38 and K39 bands. Coverage
is 1–28, 33–62, 256–258 and ≥269; gaps are 29–32, 63–255 and 259–268.
The full fine-chunk closure for ranks 60–62 also passed, establishing
strict signs and the integration-order bound across the entire half-axis. Full CI
has not yet been verified.

### 2026-12-04 01:31 UTC: whole-half-axis signs for ranks 253–255 and 266–268

Lean verified actual whole-half-axis signs for ranks 253–255 and 266–268,
with signed exceptions K36–38 and K38 respectively. Both proofs also
establish the integration-order bound. Coverage is 1–28, 33–62,
253–258 and ≥266; gaps are 29–32, 63–252 and 259–265. Full CI is open.

### 2026-12-04 01:46 UTC: shifted determinant wedge

Lean checked a conditional extension of the §6.2 wedge: at shift n ≥ r,
each order p ≤ r may use any verified order q ≥ p with
2q ≤ 2p+2(n−r)+1. Strict tail persistence supplies the contiguous minor
and the already-proved minor criterion selects the even rows and columns.
The theorem depends only on the standard Lean axioms. In particular no
strict sign of an unverified rank is asserted at the original 2p level.

### 2026-12-04 02:01 UTC: whole-half-axis signs for ranks 262–265

Lean verified actual whole-half-axis signs for ranks 262–265, using the
signed K37 and K38 bands, the coarse check elsewhere, and the analytic tail.
This also establishes the integration-order bound. Coverage is 1–28,
33–62, 253–258 and ≥262; gaps are 29–32, 63–252 and 259–261. Full CI
has not yet been verified.

### 2026-12-04 02:16 UTC: whole-half-axis signs for ranks 250–252

Lean verified actual whole-half-axis signs for ranks 250–252, using the
signed K36–K38 bands, the coarse check elsewhere, and the analytic tail.
This also establishes the integration-order bound. Coverage is 1–28,
33–62, 250–258 and ≥262; gaps are 29–32, 63–249 and 259–261. Full CI
has not yet been verified.

### 2026-12-04 02:32 UTC: whole-half-axis signs for ranks 63–65 and 259–261

Lean verified the exact fine chunks and whole-half-axis sign closure for
ranks 63–65, including the analytic tail, and the integration-order bound.
The coarse-exception closure for ranks 259–261 also passed: separate
K37 and K38 signed certificates cover the coarse exceptions. Coverage is
1–28, 33–65 and ≥250. Gaps are 29–32 and 66–249. Full CI remains open.

### 2026-12-04 02:46 UTC: whole-half-axis signs for ranks 247–249

Lean verified actual whole-half-axis signs for ranks 247–249, using the
signed K35–K37 bands, the coarse check elsewhere, and the analytic tail.
This also establishes the integration-order bound. Coverage is 1–28,
33–65 and ≥247; gaps are 29–32 and 66–246. Full CI
has not yet been verified.

### 2026-12-04 03:01 UTC: whole-half-axis signs for ranks 66–68

Lean verified the exact fine chunks and whole-half-axis sign closure for
ranks 66–68, including the analytic tail, and the integration-order bound.
Coverage is 1–28, 33–68 and ≥247; gaps are 29–32 and 69–246.
Full CI has not yet been verified.

### 2026-12-04 03:17 UTC: whole-half-axis signs for ranks 244–246

Lean verified actual whole-half-axis signs for ranks 244–246, using the
signed K35–K37 bands, the coarse check elsewhere, and the analytic tail.
This also establishes the integration-order bound. Coverage is 1–28,
33–68 and ≥244; gaps are 29–32 and 69–243. Full CI
has not yet been verified.

### 2026-12-04 04:02 UTC: whole-half-axis signs for ranks 241–243

Lean verified actual whole-half-axis signs for ranks 241–243, using the
signed K35–K37 bands, the coarse check elsewhere, and the analytic tail.
This also establishes the integration-order bound. Coverage is 1–28,
33–68 and ≥241; gaps are 29–32 and 69–240. Full CI
has not yet been verified.

### 2026-12-04 04:31 UTC: whole-half-axis signs for ranks 238–240

Lean verified actual whole-half-axis signs for ranks 238–240, using the
signed K34–K36 bands, the coarse check elsewhere, and the analytic tail.
This also establishes the integration-order bound. Coverage is 1–28,
33–68 and ≥238; gaps are 29–32 and 69–237. Full CI
has not yet been verified.

### 2026-12-04 04:45 UTC: whole-half-axis signs for ranks 69–71

Lean verified the exact fine chunks and whole-half-axis sign closure for
ranks 69–71, including the analytic tail, and the integration-order bound.
Coverage is 1–28, 33–71 and ≥238; gaps are 29–32 and 72–237.
Full CI has not yet been verified.

### 2026-12-04 05:02 UTC: whole-half-axis signs for ranks 72–74

Lean verified the exact fine chunks and whole-half-axis sign closure for
ranks 72–74, including the analytic tail, and the integration-order bound.
Coverage is 1–28, 33–74 and ≥238; gaps are 29–32 and 75–237.
Full CI has not yet been verified.

### 2026-12-04 05:02 UTC: literal oscillation liminf (Lemma 3.2)

Verified phi_derivative_sign_variation_liminf: the supremum count of strict,
finite sign-alternating samples of the derivatives of the actual Φ on
(0,∞), normalized by k log k, has liminf at least 2/π². All transitive
Lean source dependencies agree with the exact base commit.

Lean axiom trace: 'Nuttall.phi_derivative_sign_variation_liminf' depends on axioms: [propext, Classical.choice, Quot.sound]
The previously published inference to a lower bound on m(r) is separate and
retains its stated literature dependence. Full CI is still pending.

### 2026-12-04 05:16 UTC: whole-half-axis signs for ranks 235–237

Lean verified actual whole-half-axis signs for ranks 235–237, using the
signed K34–K36 bands, the coarse check elsewhere, and the analytic tail.
This also establishes the integration-order bound. Coverage is 1–28,
33–74 and ≥235; gaps are 29–32 and 75–234. Full CI
has not yet been verified.

### 2026-12-04 05:31 UTC: whole-half-axis signs for ranks 78–80

Lean verified actual signs on the whole half-axis for ranks 78–80, combining
the signed fine bands K14–K20, coarse replay on the remaining bands, and
the analytic tail. This also establishes the integration-order bound.
Full CI has not yet been verified.

### 2026-12-04 05:46 UTC: whole-half-axis signs for ranks 75–77

Lean verified the exact fine chunks and whole-half-axis sign closure for
ranks 75–77, including the analytic tail, and the integration-order bound.
Coverage is 1–28, 33–80 and ≥235; gaps are 29–32 and 81–234.
Full CI has not yet been verified.

### 2026-12-04 05:46 UTC: whole-half-axis signs for ranks 232–234

Lean verified actual whole-half-axis signs for ranks 232–234, using the
signed K34–K36 bands, the coarse check elsewhere, and the analytic tail.
This also establishes the integration-order bound. The upper proved range is now ≥232. Full CI
has not yet been verified.

### 2026-12-04 06:01 UTC: whole-half-axis signs for ranks 81–83

Lean verified actual signs on the whole half-axis for ranks 81–83, combining
the signed fine bands K14–K20, coarse replay on the remaining bands, and
the analytic tail. This also establishes the integration-order bound.
Full CI has not yet been verified.

### 2026-12-04 06:02 UTC: theta differential and boundary estimates for §6.2

Lean verified the second-derivative identity for the actual decaying weighted
theta half, including the factor 8 multiplying Φ, its derivative −1/2 at zero,
and a common exponential envelope for its value and first derivative on
the nonnegative half-line. The relevant axiom traces contain only propext,
Classical.choice and Quot.sound. These are prerequisites for identifying
the actual ξ coefficients; the Mellin identification and the sector
positivity claim are not yet established.

### 2026-12-04 06:17 UTC: conditional origin-witness and sector bridges

Lean verified the rank-142 origin transfer: bounds on the 196 positive
moment entries and the even derivative entries suffice for the exact signed
witness; parity handles odd derivative entries exactly. The bounds on the
actual moments and even derivatives are still missing.

Lean also checked that a positive normalized Toeplitz section transfers to
the preprint's actual moment determinant, using the existing canonical moment
definitions and only standard axioms. Identifying the normalized coefficients
of ξ and showing strict positivity of those sections remain separate.

### 2026-12-04 06:18 UTC: whole-half-axis signs for ranks 229–231

Lean verified actual whole-half-axis signs for ranks 229–231, using the
signed K33–K35 bands, the coarse check elsewhere, and the analytic tail.
This also establishes the integration-order bound. The upper proved range is now ≥229. Full CI
has not yet been verified.

### 2026-12-04 06:32 UTC: whole-half-axis signs for ranks 84–86

Lean verified actual signs on the whole half-axis for ranks 84–86, combining
the signed fine bands K14–K21, coarse replay on the remaining bands, and
the analytic tail. This also establishes the integration-order bound.
Full CI has not yet been verified.

### 2026-12-04 06:32 UTC: analytic reductions for §5 and §6.2

Lean verified two integrations by parts for the weighted theta transform
under explicit integrability and boundary hypotheses, and a separate
Gaussian and superexponential majorant. The synthesis of these estimates
and identification with the completed zeta transform remain separate.

Lean also verified positive-entry error transfer for the actual integrals
in both rank-142 and rank-500 witnesses, conditional on their mesh error
budgets. This is not a replay of the required mesh enclosures. The statements
above have only the standard Lean axioms in their recorded traces.


### 2026-12-04: whole-half-axis signs for ranks 141–143, 226–228

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–28, 33–86, 141–143, and ≥226. Open ranks: 29–32, 87–140 i 144–225. Full CI remains pending.

### 2026-12-04 07:02 UTC: integrability and boundary terms from a tail bound

Lean verified that an explicit superexponential envelope gives integrability
and vanishing boundary terms for the weighted theta integration by parts.
The remaining work is to instantiate the stated bounds for the actual
kernels and identify the resulting integral with the completed zeta
function. This is not a proof of coefficient positivity.


### 2026-12-04: whole-half-axis signs for ranks 87–89

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–28, 33–89, 141–143, and ≥226. Open ranks: 29–32, 90–140 i 144–225. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 138–140, 223–225

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–28, 33–89, 138–143, and ≥223. Open ranks: 29–32, 90–137 i 144–222. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 90–92

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–28, 33–92, 138–143, and ≥223. Open ranks: 29–32, 93–137 i 144–222. Full CI remains pending.

### 2026-12-04 07:46 UTC: actual weighted theta on the half-axis
- Lean verified `momentXiTheta_actual_integral` for every real frequency, including all three unconditional integrability and infinity boundary estimates for the actual kernel. The independent majorant `phi_le_witness_doubleExp` is part of this verification. Both proofs use only standard Lean axioms.
- This is the analytic integration-by-parts step of the §6.2 completed-zeta identification. The Mellin change of variables to Mathlib's completed zeta and the resulting Taylor coefficient identification are not yet verified.

### 2026-12-04 08:01 UTC: finite arithmetic plus rigorous theta remainder
- `witness_native_theta_dyadic_cut` verifies one grid unit of error from an explicit dyadic Gaussian stopping condition. `witnessNativeThetaState_total_containsReal` propagates this into a directed interval for the full infinite theta mass at one node. Lean reports only standard axioms for both.
- This is not a replay of the concrete rank-142 or rank-500 arrays. The parameter-specific mass, transform, and derivative enclosures for §5 remain open.


### 2026-12-04: whole-half-axis signs for ranks 93–95, 135–137, 220–222

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–28, 33–95, 135–143, and ≥220. Open ranks: 29–32, 96–134 i 144–219. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 132–134, 217–219

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–28, 33–95, 132–143, and ≥217. Open ranks: 29–32, 96–131 i 144–216. Full CI remains pending.

### 2026-12-04 08:46 UTC: match the two Mellin kernel conventions
- Lean verified `zeta_modified_mellin_kernel_exp_pos` and `zeta_modified_mellin_kernel_exp_neg`. For positive t, the actual half-axis kernel J matches the modified zeta Mellin kernel at exp(±4t), with their respective factors 2 exp(∓t). Both use only standard Lean axioms.
- This is pointwise identification; the logarithmic integrals and coefficient relation in §6.2 have not yet passed.


### 2026-12-04: whole-half-axis signs for ranks 29–29, 96–98

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–29, 33–98, 132–143, and ≥217. Open ranks: 30–32, 99–131 i 144–216. Full CI remains pending.

### 2026-12-04 09:01 UTC: split the completed-zeta Mellin integral
- Lean verified `completedRiemannZeta₀_eq_logarithmic_halves`, identifying Mathlib's completed zeta regularization on the real axis with two half-axis integrals of the actual weighted theta series. The logarithmic change of variables, reflection, and normalization are checked with standard axioms only.
- Combining into the cosh transform and connecting to the Taylor coefficients still require verified results.

### 2026-12-04 09:16 UTC: uniform mass mesh checker soundness
- Lean verified `witnessNativeMassMeshReplay_sound`. For any exact Boolean success and the stated input enclosures, every checked mass on the uniform mesh is within the stated dyadic error of its actual sampled kernel value. This includes the analytic tail at each node and uses only standard axioms.
- No concrete Lean replay of the rank-142 or rank-500 arrays is claimed by this generic result. Their positive Fourier and remaining even-derivative enclosures are still open.


### 2026-12-04: whole-half-axis signs for ranks 99–101, 129–131, 214–216

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–29, 33–101, 129–143, and ≥214. Open ranks: 30–32, 102–128 i 144–213. Full CI remains pending.

### 2026-12-04 09:46 UTC: directed rank-142 theta mesh inputs
- Lean verified the starting interval and the exp(6/32768) and π boxes at the actual rank-142 working precision. The fast checker is definitionally equivalent to the original sound checker, with the exponential grid materialized once rather than per sample.
- The concrete first eight arithmetic comparisons are running. No claim is made for all input masses, the Fourier moment enclosures, or the even negative-index jets.


### 2026-12-04: whole-half-axis signs for ranks 102–104, 126–128, 211–213

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–29, 33–104, 126–143, and ≥211. Open ranks: 30–32, 105–125 i 144–210. Full CI remains pending.

### 2026-12-04 10:01 UTC: actual theta transform equals regularized xi
- Lean verified `completedRiemannZeta₀_eq_momentXiTheta` and `momentXiPhi_eq_regularized_xi` for every real argument. The exact factors come from the earlier log substitution and two integrations by parts; only standard Lean axioms are used.
- The remaining coefficient-series formalization is a separate argument, as are the sector and determinant positivity results. The actual rank-142 first-eight positive mass comparisons also passed in a local fixture, not a full mass replay.


### 2026-12-04: whole-half-axis signs for ranks 105–107, 123–125, 208–210

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–29, 33–107, 123–143, and ≥208. Open ranks: 30–32, 108–122 i 144–207. Full CI remains pending.

### Real Xi series
Lean has checked the interchange of the half-axis Phi integral with the real
cosh Taylor series, using the established analytic superexponential majorant.
The resulting moment series is unconditional on the real axis; identification
with the convention for ξ coefficients and strict sector positivity are separate.


### 2026-12-04: whole-half-axis signs for ranks 30–30

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–107, 123–143, and ≥208. Open ranks: 31–32, 108–122 i 144–207. Full CI remains pending.

### Identification with Riemann ξ
Lean has checked the exact real Taylor series of the regularized ξ expression
centered at 1/2, with coefficients 8·4^j times the normalized even theta moments.
For complex s outside 0 and 1, the regularized expression agrees with the
classical completed-zeta formula. This does not yet prove the sector signs.


### 2026-12-04: whole-half-axis signs for ranks 108–110, 120–122

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–110, 120–143, and ≥208. Open ranks: 31–32, 111–119 i 144–207. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 205–207

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–110, 120–143, and ≥205. Open ranks: 31–32, 111–119 i 144–204. Full CI remains pending.

### Xi normalized minors and witness arithmetic
Lean checked that the genuine real-axis xi coefficients equal the canonical
normalized theta moments times the geometric factors. Positivity of the
shifted minor is equivalent under that scaling; sector positivity is a
separate obligation. Lean also checked that preparing fixed-point Taylor
coefficients once preserves the exact exponential interval computation.


### 2026-12-04: whole-half-axis signs for ranks 111–113, 202–204

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–113, 120–143, and ≥202. Open ranks: 31–32, 114–119 i 144–201. Full CI remains pending.

### Higher-precision witness machinery
Lean has checked the actual Cauchy bound and strict omission budget for the
negative-index origin theta jets, giving a rigorous conversion from the
infinite even derivative sum to a finite one. The retained finite sum still
requires exact interval replay. The prepared fixed-point mesh scan is now
proved equivalent to the original scan, but has not yet been replayed on the
entire witness mesh. The lower-endpoint certificate is not yet closed.


### 2026-12-04: whole-half-axis signs for ranks 144–146

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–113, 120–146, and ≥202. Open ranks: 31–32, 114–119 i 147–201. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 114–116, 147–149, 201–201

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–116, 120–149, and ≥201. Open ranks: 31–32, 117–119 i 150–200. Full CI remains pending.

### Retained even origin jets
Lean identified the integer polynomials with the actual even derivative
terms at the origin and proved that the directed fixed-point sum encloses the
retained terms. A separate exact test of the certificate-specific boxes and
assembly with the analytic tail is still needed.


### 2026-12-04: whole-half-axis signs for ranks 117–119, 150–152, 198–200

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–152, and ≥198. Open ranks: 31–32 i 153–197. Full CI remains pending.

### Origin jet enclosure
Lean connected a checked finite box with the analytic error for omitted
theta terms to bound the actual even derivative. Concrete certificate boxes
and the positive Fourier branch remain separate obligations.


### 2026-12-04: whole-half-axis signs for ranks 162–164, 195–197

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–152, 162–164, and ≥195. Open ranks: 31–32, 153–161 i 165–194. Full CI remains pending.

### Rank-142 mass transport and root enclosures
Lean specialized the exact scan soundness to the actual kernel values on
the 16,384-node grid. A local scan of the archived inputs passed; production
Fourier enclosure and the final witness assembly still remain. Directed
sine and cosine Taylor interval correctness has also been checked.


### 2026-12-04: whole-half-axis signs for ranks 153–155

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–155, 162–164, and ≥195. Open ranks: 31–32, 156–161 i 165–194. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 165–167

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–155, 162–167, and ≥195. Open ranks: 31–32, 156–161 i 168–194. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 156–158, 192–194

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–158, 162–167, and ≥192. Open ranks: 31–32, 159–161 i 168–191. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 159–161, 168–170, 189–191

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–30, 33–170, and ≥189. Open ranks: 31–32 i 171–188. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 31–31

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–31, 33–170, and ≥189. Open ranks: 32 i 171–188. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 186–188

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–31, 33–170, and ≥186. Open ranks: 32 i 171–185. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 171–173, 174–176

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–31, 33–176, and ≥186. Open ranks: 32 i 177–185. Full CI remains pending.


### 2026-12-04: Rank-142 even origin derivative enclosures

Lean replayed all 44 finite boxes and transported the bounds to actual even derivatives of the theta kernel at the origin, including the analytic theta-series tail. Odd jets are already handled by parity. The positive Fourier entries and final matrix certificate remain a separate task.


### 2026-12-04: whole-half-axis signs for ranks 177–179, 183–185

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–31, 33–179, and ≥183. Open ranks: 32 i 180–182. Full CI remains pending.


### 2026-12-04: whole-half-axis signs for ranks 180–182

Lean verified the exact replay and analytic transport on the whole half-axis.
Coverage: 1–31, and ≥33. Open ranks: 32. Full CI remains pending.


### 2026-12-04: Rank-142 witness reduced to positive moments

Lean composed the even-jet enclosure, the parity proof for the odd jets and the determinant witness transfer. The resulting conditional theorem needs only the 196 positive moment enclosures to prove the rank-142 lower bound.


### 2026-12-04: Rank-142 Fourier node weights

Lean checked the concrete grid roots and scaling factor, the radix-two propagation, and the difference between each rounded weight and the exact six-unit-period quadrature weight. It also checked the one-unit error for both floor and truncation-toward-zero in signed rational products. The final moment recurrences and their archive comparison are still open.
