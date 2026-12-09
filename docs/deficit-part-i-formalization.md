# Plan formalizacji deficytu — część I (wersja 2)

**Cel:** następny etap po granicy 2. Instrukcja wykonawcza dla agentów Lean, nie twierdzenie już sprawdzone. Stan początkowy: 10 grudnia 2026. Nie zakładamy RH ani poprawności manuskryptu bez dowodu.

## 0. Źródła i punkt startu

- Kanoniczne źródło: [Dowod_deficytu.tex, wersja 2 z 4 grudnia](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8a5e821aca448afb6df0efe987ed2c0c1dc8505/papers/deficit-asymptotics/Dowod_deficytu.tex) (blob 0d481f13b4b1986a67c89aa8430321993928d4aa), [PDF](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8a5e821aca448afb6df0efe987ed2c0c1dc8505/papers/deficit-asymptotics/Dowod_deficytu.pdf). Odnośniki §1–11 poniżej odnoszą się do TEGO tekstu. Źródło można odczytać przez git show z przypiętego commitu na main; nie trzeba mieszać gałęzi z publikacjami z gałęziami Lean.
- Punkt startu kodu: [9c2e89c](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/commit/9c2e89c39de7f9edc22bcac0a911c28c90be1b59), PR #234, work/preprint-theorem-4-1-first-complete-block. [LimitTwoLimit.lean](../Nuttall/LimitTwoLimit.lean) i [raport](limit-two-formalization.md): kompletna deklaracja granicy 2, udokumentowany celowany build lokalny; niezależny build tej rewizji do potwierdzenia. W tym drzewie są 224 pliki LimitTwo*.lean. Nie wolno ich odtwarzać od zera.
- Gałąź robocza tego etapu: work/deficit-part-i-formalization. Przed każdą sesją pobierz aktualny HEAD, sprawdź otwarte PR-y, statusy i zależności. Jeśli #234 zostanie scalony lub poprawiony, włącz sprawdzone poprawki świadomie; nie nadpisuj równoległej pracy ani nie rób force push.
- Lean i Mathlib zgodne z lean-toolchain oraz lakefile.toml z rewizji bazowej. Dotychczasowy [AGENTS.md](../AGENTS.md), [plan ogólny](formalization-plan.md) i [dokumentacja granicy 2](limit-two-formalization.md) pozostają źródłem reguł i gotowych lematów.

## 1. Dokładna specyfikacja i kolejność celów

m(r) = kernelIntegrationOrder r z ReverseSignRegularity.lean, tj. minimum dla słabego RR wszystkich minorów do r, na dodatnich węzłach dla rzeczywistego pełnego jądra psi. Używać tej definicji, nie minimum modelu dwumodowego, nie samych minorów w t=0 i nie nowej definicji zależnej od projektu deficytu. Skończoność minimum jest już w AnalyticUpperBound.lean. Przy r≥1 nie wolno utożsamiać ENat.toNat top z liczbą całkowań: zawsze użyć istniejącego dowodu skończoności.

Pierwszy cel (Tw. 1, §1): dla każdego ustalonego 0<k<1 istnieje Q takie, że dla wszystkich całkowitych q≥Q, wszystkich 1≤p≤q+kq/log q i wszystkich t≥0, podpisany Wronskian psi(2q) rzędu p jest ściśle dodatni. Znak (-1)^(p(p−1)/2). Rząd jest całkowity; naturalny próg q + floor(k*q/log q), a nie zaokrąglenie w górę.

Drugi cel (główny publiczny wniosek): dla każdego 0<c<2, ostatecznie
    c * r / log r ≤ 2*r - m(r)
w liczbach rzeczywistych, czyli liminf ((2r−m(r))*log r/r) ≥ 2. To **dolna granica deficytu = mocniejsze górne ograniczenie m(r)**. Nie jest to dolna granica m(r) z dowodu LimitTwo i nie jest to jeszcze równoważność asymptotyczna.

Trzeci cel (§10, Wniosek 2): dla każdego η>0, ostatecznie
    2*r - m(r) ≥ 2*r / (log r - log(log r) + 1 - log π + η).
Zachować stałą +1 i znak −log π. Dowieść dodatniości mianownika zanim użyje się dzielenia. To jedna strona asymptotyki; część II (Tempo.tex) odpowiada za drugą. Wniosek Δ_r/sqrt(r)→∞ jest krótką konsekwencją celu 2.

Proponowane publiczne deklaracje (nazwy i typy robocze, NIE istniejące dowody):
- Nuttall.DeficitI.eventually_signRegularWronskians_subcritical (k : ℝ) (hk : 0 < k) (hk1 : k < 1) : ∀ᶠ q : ℕ in atTop, signRegularWronskians (2*q) (q + ⌊k*(q:ℝ)/Real.log q⌋₊).
- Nuttall.eventually_kernelIntegrationOrder_deficit_lower (c : ℝ) (hc : 0 < c) (hc2 : c < 2) : ∀ᶠ r : ℕ in atTop, c*(r:ℝ)/Real.log r ≤ 2*(r:ℝ) - ((kernelIntegrationOrder r).toNat : ℝ).
- Nuttall.eventually_kernelIntegrationOrder_deficit_second_order (η : ℝ) (hη : 0 < η) : ∀ᶠ r : ℕ in atTop, 2*(r:ℝ)/(Real.log r - Real.log (Real.log r) + 1 - Real.log Real.pi + η) ≤ 2*(r:ℝ) - ((kernelIntegrationOrder r).toNat : ℝ).
- Nuttall.DeficitILower.lean: końcowy punkt wejścia, trzy powyższe deklaracje lub sprawdzone równoważniki z powyższymi kwantyfikatorami, #print axioms. Można oddzielić DeficitISecondOrder.lean, żeby nie blokować publikacji głównego wniosku.

## 2. Mapa zadań i ścieżka krytyczna

| ID | Sekcja / zadanie | Zależności | Stan początkowy / kryterium ukończenia |
|---|---|---|---|
| D0 | §1, §9–10: redukcja, liminf i zaokrąglenia | istniejące RR i m | Do wykonania; interfejs z jawnymi przesłankami, bez pozorowania końcowego dowodu |
| D1 | §2: dokładna reprezentacja całkowa + względny ogon | istniejące Shift*, Andréief | Do rozszerzenia poza p≤q; dowód dla p≤4q/3 |
| D2 | §2–3: dodatniość na kotwicy X≥A₀q i dla p≤q/2 na całej półosi | D1 | Do wykonania; dwie jednostajne deklaracje, t=0 w zakresie |
| D3 | §4: dokładna waga Mellina i normalizacja macierzy | istniejące Gamma/Mellin/Fourier | Do wykonania; niezerowanie wyznacznika równoważne dla faktycznego psi |
| D4 | §5: parametry W,R,h,u, dokładna faza i zapas a | D3 tylko dla podstawienia | Do wykonania; zapas c/log q, potem c/log² q, algebra fazy z gałęziami |
| D5 | §6–8: łuk, piony, karty końców, analityczność wagi, lens geometry | D4 | Do wykonania; jednolite oszacowania wraz z granicznym a=0, bez założenia regularności konturu |
| D6 | §7: homogeniczny problem skoku z osobliwej macierzy, macierz zewnętrzna | D3,D4,D5; interfejs Cauchy | Do wykonania; konkretny niezerowy wiersz, skoki i zanik, odwracalne przekształcenia |
| D7 | §8: model Airy'ego i dopasowanie końców | może startować niezależnie od D3–6 na ogólnych parametrach; potem D5,D6 | Do wykonania; wszystkie skoki, jednolity błąd, dolny koniec i przesunięcie promienia |
| D8 | §9: operator Cauchy'ego w L², kontur zmienny i kontrakcja | może startować niezależnie na ogólnych łukach; potem D5–7 | Do wykonania; norma O(ρ⁻²), brak niezerowego rozwiązania |
| D9 | §9: wykluczenie zera i przeniesienie znaku | D2,D3,D4,D5,D6,D7,D8 | Do wykonania; całe t≥0, każdy p w zadanym zakresie |
| D10 | §1 i §10: finalne wnioski, drugi rząd, kompilacja, audyt | D0,D9 oraz mocniejszy zapas D4 | Do wykonania; dokładne twierdzenia bez dodatkowych nieudowodnionych przesłanek |

Ścieżki równoległe: (D0, D1→D2), (D3→D4→D5→D6), (D7), (D8). D7/D8 są prawdopodobnie najdroższą nową infrastrukturą, uruchomić ich rekonesans i dowody ogólne od razu; nie czekać na D1–D6. D9/D10 integruje jeden agent. D0 nie wymaga granicy 2 ani wykonania skończonych certyfikatów 2r. Żaden etap nie powinien powielać kodu sprawdzonej granicy 2 tylko dlatego, że zmieniła się nazwa projektu.

## 3. Instrukcje matematyczne dla poszczególnych zadań

### D0 — interfejs końcowy najpierw

Moduł proponowany: DeficitIReduction.lean. Reuse: ReverseSignRegularity (signRegularWronskians.strictReverseSignRegular, kernelIntegrationOrder_le_of_reverseSignRegular, kernelIntegrationOrder_mono), AnalyticUpperBound (kernelIntegrationOrder_attained), LimitTwoReduction (wzorzec eventual i Nat.floor). Już teraz udowodnić warunkowy most od eventual signRegularWronskians z §1 do eventual dolnej granicy Δ. Dla c=2k' z k'<k<1 wybrać q=r-floor(k'r/log r), wykazać q/r→1, log q/log r→1 i eventual r≤q+kq/log q. Użyć stałego zapasu k−k' i uwzględnić błąd floor; dla granicy c wybrać k' STRICTLY pomiędzy c/2 a k, nie gubić floor. Osobno most §10 z ceil r/(log r−log log r+1−log π+η), zapasem δ<η i kontrolą D_q−D_r=o(1). Te mosty mają jawne hipotezy o znakach i nie są samodzielnymi dowodami deficytu. Łatwy pierwszy cel, sprawdzić w Lean przed ciężką analizą.

### D1–D2 — odzyskać jak najwięcej z rzeczywistej części

Źródło §2 (1): L=2q−p, R_j=sum n^(-1/2)[(u−a_n)^(j−1)/(j−1)! − (u−a_n)^j/j!], a_n=(log n)/2. Dla u uporządkowanych integrand det[R_{L+j}(u_i)] * Vandermonde(exp(4u)) * prod exp(5u_i−X exp(4u_i)), czynnik 2^(-p)(e^t X)^p(4X)^(p(p−1)/2)>0. W całym ortancie dochodzi 1/p!. Używać istniejących shiftedMoment (przesunięcie indeksu!), thetaScale, positiveOrthant, shiftedOrthantIntegrand zamiast tworzenia kopii.

- Sprawdzić TailIntegrationByParts.twice_pow_signed_wronskian_eq_separated_moments, ThetaAndreief, ShiftedThetaIntegral, ShiftedThetaOrthant, ThetaDeterminantTruncations, ShiftedOrthantConvergence. **Istotne:** obecny lemat separated_moments ma 2*p≤m. Nie zastosuje się do p>q przy m=2q. W §2 nowa reprezentacja wymaga tylko dostatecznego zapasu m−(p−1)≥2: najpierw zredukować i pochodnych w psi, zastosować całkowanie przez części, a następnie j razy różniczkować pod całką (również i+j≥m). Udowodnić poprawne rozszerzenie z istniejących jetów i zbieżności; sprawdzić założenia integracji szeregu i znak na p=1,2. Nie używać nieuzasadnionej arytmetyki Nat.sub.
- Reuse ShiftSliceFactorization, ShiftSliceRootBound, ShiftSliceLogDistance, ShiftSliceCentralLower, ShiftRelativeTailProof, ShiftedOrthantSliceBound, LimitTwoTailEnvelope, LimitTwoTailAvoidance, LimitTwoTailFactorBounds, LimitTwoTailSliceComparison. Ich zakresy mogą zakładać p≤q; rozszerzyć TYLKO potrzebne lematy do 3p≤4q, a stopień wielomianu ≤2q. Jeden względny ogon na przekroju, wspólne czynniki się skracają, także dla zerowego przekroju. Jednostajnie p*tailRatio=o(1); związek z całkowaniem po wszystkich współrzędnych. Stałe b0<b1<B*<a2 ustalić raz; wybrać A0,C* dopiero po uzyskaniu niezależnych od B stałych. Próg B*=const dla X≥A0q, B=(log(C*q*log q))/4 dla X≥π.
- Stały przedział: reuse LimitTwoGammaVandermondeIntegral.correctedVandermonde_det_gamma_factor, LimitTwoGammaPositivePart i istniejące całki momentów. Gamma(shape=2q) daje dodatnią masę Y≥q oraz wykładniczo małą część Y≤B*. Weryfikować 2q−p>0, dokładny normalizator i znak całej całki.
- Małe rzędy: reuse ShiftedMomentWronskianReduction, ShiftedMomentWronskianAtKnots, ShiftHankelBasis, ShiftHankelCongruence, ShiftCoreNorm.norm_shiftCore_le_pow, ShiftReflectionOrthogonality, ShiftTriangularDecay, ShiftCorrectionNorm, ShiftWeightSum. W §3 M=2q−p+j−2, g=M−2(j−1)=2q−p−j≥q przy j≤p≤q/2. U i C_b już mają odpowiedniki; dowód normy ma NIE zawierać dodatkowej rosnącej potęgi wymiaru. Zamknięcie: błąd O(B/q + (1+B/q)exp(B−qa2/B))→0, homotopia do podpisanej diagonali. Sprawdzić węzły theta, nie tylko otwarte komórki.
- Docelowe moduły: DeficitIOrthant.lean, DeficitIRelativeTail.lean, DeficitIRealRegions.lean. Zanim dodasz plik, sprawdź czy nie wystarczy uogólnienie istniejącej deklaracji. D2 ma eksportować dwie kompletne deklaracje o znakach dla (X≥A0q,3p≤4q) i (X≥π,2p≤q).

### D3 — faktyczna waga, bez przybliżania elementów macierzy

Źródło §4. Użyć konwencji e^(zt) z Re z>1, w LimitTwo często jest e^(−zt); konieczne dokładne podstawienie z↦−z i orientacja pionu. Reuse LimitTwoMellinGamma.mellin_mode_gamma_integral, mellin_tail_exp_multiplier, LimitTwoMellinOrdinaryDerivative, LimitTwoMellinContour, FourierWholeLineShift, LimitTwoGammaSectorStirling.Gamma_eq_sectorStirling oraz GammaSectorShift/Deriv. Nie przenosić automatycznie hipotez z dawnego sektora.
- Udowodnić transformatę pełnego jądra i I^(2q) z Z(z)=sum n^(-(1+z)/2), Fubini, całkowalność, inwersję, dowolne potrzebne pochodne; wszystkie n≥1, nie tylko n=1,2. Użyć faktycznego psi, ewentualnie wykazać jego równość z rozszerzeniem na całą R.
- W>0 rozwiązuje W exp W=e^(5/4) q/(4X), eps=1/W, d=4q eps, C=9/4−2log2, z=d w. V=2 log w−w−eps*w*(log w−C). Zachować pełny czynnik f (Z i dokładna reszta Gamma). Sprawdzić K_q z §4, Ψ^(j)=K_q(−d)^j μ_j. Dowód det=0 ↔ det momentów=0 przez odwracalne skalowania, nie przez małą perturbację wyznacznika.
- Moduły DeficitIMellinWeight, DeficitIMellinMoments. Gate: odtwarzalne równanie dla każdego j≥0 i c>1; w konwersji do Complex jawnie udowodnić injectivity cast/det.

### D4–D5 — faza i geometria z jednolitymi parametrami

Źródło §5–6, §7 i §8 geometria. Najpierw niezależna algebra, potem analiza. Wspólny rekord parametrów (q,p,X,λ,eps,R,h,u,a,b,A,d), z konstrukcją z rzeczywistego q,p,X, a nie postulowanym istnieniem. λ=p/q, h=λR/(2+eps R), u=R−h, 2/R=1+eps(log u+1−C); wykazać jednoznaczność i zwartość R,u,h,b, ograniczenie eps, min_X eps log q→1. Dla λ≤1+k/log q uzyskać a=u−h≥c/log q. Dla §10 uogólnić na a≥c/log² q i nie przebudowywać geometrii.
- T²=(w−a)²+b², T~w−a; v=(a−w+T)/(2u), druga gałąź −h/(uv). Zweryfikować wzór G, ℓ, e^(qG) bez wieloznaczności (qλ=p całkowite). Sprawdzić dokładne φ'=T M(w), gdzie M=2/(Rw)+eps ∫_0^1 ds/((1−s)(u+hs)+sw), jednostajnie w całym zadanym obszarze. Nie mieszać głównych logów z lokalnymi gałęziami.
- Z tej pochodnej wykazać monotoniczności, istnienie i jednoznaczność poziomicy Re φ=0 (K: x(y)>a), odbicie, separację od 0, regularność i jednostajne karty, także graniczny a=0. Punkt końcowy: ξ^(3/2), M(A)≠0, l=(-3φ/4)^(2/3) z kontrolą gałęzi i bilipschitz. Piony: Re φ≤−c eps min(τ^(3/2),τ). Zachować d Re w>1 na deformowanym konturze, bez przekroczenia biegunów. Podać faktyczną deformację i zanik poziomych łączników.
- Interfejs geometrii powinien eksportować skończony opis kawałków, orientacje, długości, separacje, kąty, lokalne parametry i błąd krzywizny; potrzebny D7/D8. Nie zakładać stałego konturu przy q→∞. Na początku ustalić z D8, jakie warunki wystarczają do jego oszacowania.
- Moduły DeficitIPhaseParameters, DeficitIPhaseIdentity, DeficitIPhaseContour, DeficitIEndpointChart, DeficitILensGeometry. Wyszukać istniejące narzędzia Mathlib do Complex.log/cpow, holomorficzności, całek po drogach i tw. funkcji uwikłanej, dopiero potem pisać brakujący kod.

### D6 — z osobliwości do jednorodnego równania skoku

§7. Nie formalizować ogólnej teorii wielomianów ortogonalnych ani istnienia rozwiązania niejednorodnego problemu Riemanna–Hilberta (byłoby ryzyko kołowości). Wystarcza wektor jądra nieodwracalnej macierzy → niezerowy wielomian P* stopnia <p. Konstruować wiersz Y=(P*, C(P*F)), znikające momenty, jawna reszta rozwinięcia Cauchy'ego, zanik i ślady. Następnie transformacje U i S, dokładna faktoryzacja L(v) i J_f w rozmiarze 2×2; orientacja plus po lewej. U=O(1/w), wszystkie transformacje odwracalne poza konturem.
- f oraz 1/f holomorficzne i ograniczone w otoczeniu K, log f spójny i pochodna ograniczona. Użyć Z−1 wykładniczo małego oraz rzeczywistego twierdzenia Stirlinga, sprawdzić dρ→∞ i ρ=o(a); osobno wzrost f na pionach.
- N0=Bγ^σ3 B⁻¹, γ=((w−A)/(w−conj A))^(1/4) z cięciem K; log D z całki §7. Dowieść D_+D_-=f, det N=1, N→I, normy N i N⁻¹ ≤Cρ^(−1/4), także blisko końców. Cauchy/Plemelj interfejs współdzielony z D8; gładkość i całkowalność śladów dowieść, nie zadeklarować.
- Moduły DeficitIHomogeneousRow, DeficitIJumpAlgebra, DeficitIOuterModel. Macierze 2×2: algebra skoków możliwa do sprawdzenia niezależnie od części analitycznej.

### D7 — model Airy'ego (§8), niezależny agent

Najpierw wyszukać dostępne twierdzenia w przypiętej Mathlib i istniejące moduły. Jeśli brakuje Airy, ustalić najmniejszy rzeczywiście potrzebny pakiet: funkcja całkowita Ai, ODE y''=z*y, rotacyjne rozwiązania i asymptotyki Ai,Ai' na zamkniętym sektorze |arg z|≤2π/3 z jednolitym względnym O(|z|^(-3/2)). Źródła: DLMF §9.2, §9.7 (9.7.5),(9.7.6) i Deaño–Huybrechs–Kuijlaars arXiv:1001.2219 §5. Nie formalizować wszystkich własności Airy'ego. Jeżeli użycie uznanego twierdzenia literaturowego przyspieszy pracę, udokumentować jego dokładny typ i źródło; do uzgodnienia z właścicielem, w międzyczasie jawna hipoteza w niezależnym interfejsie, żadnego nowego ukrytego aksjomatu.
- Zweryfikować tabelę czterech sektorów i skoki, det=1, model ograniczony przy 0, asymptotykę po obu stronach promieni. Używać skończonej algebry Matrix (Fin 2) i jednoznacznej lokalnej fazy. Ustalić gałęzie i brak niekontrolowanego czynnika exp przy sprzężeniu.
- P=E A(q^(2/3)l) exp(−qφσ3/2) f^(−σ3/2); usuwalność E, dopasowanie PN⁻¹=I+O(1/(qρ²)), normy na okręgach. Przesunięcie pomocniczego promienia na fizyczny pion, klin Re φ≤−c eps ρ^(3/2), dolny model przez conjugation z właściwą orientacją. Dowieść lokalnej geometrii wymaganej przez konstrukcję, nie zastępować jej rysunkiem.
- Moduły DeficitIAiryModel, DeficitIAiryJumps, DeficitIEndpointMatching. To osobny duży blok analizy zespolonej, którego nie zawiera sam fakt, że LimitTwo korzysta z punktów siodłowych Gaussa.

### D8 — granice brzegowe i norma Cauchy'ego (§9), niezależny agent

Najpierw zbudować ogólny lemat dla kawałków konkretnych krzywych (gładki łuk/dysk/pion) ze skalą ρ, nie bibliotekę dowolnych konturów RH.
- Plemelj na wnętrzach kawałków przez odjęcie gęstości i półkole, ślady w L², wzór Cauchy'ego z usuwalnymi końcami. Wymaga analityczności poza konturem i rzeczywistego zaniku H w nieskończoności.
- Norma pojedynczego bloku: na krótkiej gładkiej krzywej γ'(t)/(γ(t)−γ(s))=1/(t−s)+O(1) po skalowaniu; Hilbert transform L² przez Fourier/Plancherel, pół identyczności dla brzegu. Przy styku jądro C/(s+t) i test Schura z wagą s^(-1/2), dokładna całka π*s^(-1/2). Rozłączne bloki: Hilbert–Schmidt z separacją cρ; pion–krótki łuk kontrola całki kwadratu O(1/ρ). Sprawdzić też parę nieskończonych pionów (oddzielone pionowe półproste, rozdzielone końcami; nie pomijać tego bloku). Użyć Mathlib MeasureTheory/Lp, Fourier/Plancherel, norm operatorów i istniejącej algebry całek. Jeżeli brakuje klasycznego twierdzenia, reguła jawnej hipotezy/udokumentowanej literatury jak w D7.
- D5 ma dostarczyć weryfikowane dane o O(ρ⁻¹) kawałkach, wspólnych krzywiznach, separacji i kątach. Suma norm bloków daje ||C_-||≤Cρ⁻² (wystarcza to, nie optymalizować wykładnika). Bez milczącego przenoszenia stałych ze stałego konturu na zmienny.
- Osobny prosty lemat kontrakcji: H_-=C_-(H_- Δ), ||C_-||*||Δ||∞<1 ⇒ H_-=0; Cauchy representation ⇒ H=0. Nie konstruować niepotrzebnie rozwiązania problemu niejednorodnego, nie potrzebujemy szeregu Neumanna ani oszacowania odwrotności macierzy rosnącego wymiaru.
- Moduły DeficitICauchyTrace, DeficitICauchyBlockBounds, DeficitISmallNorm. Te etapy mogą mieć najpierw jawne hipotezy geometryczne; końcowy most D9 musi je wszystkie wyprowadzić z D5–7.

### D9–D10 — domknięcie i mocniejszy rząd

Dla przyjętej osobliwości macierzy z D3, D6–8 dają niezerowy wiersz z H_-=C_-(H_-Δ). Z §9:
    ||Δ||∞ ≤ C/(qρ²)+Cρ^(-1/2) exp(−cq eps ρ^(3/2))
    ||C_-||*||Δ||∞ ≤ C/(qρ^4)+Cρ^(-5/2) exp(−cq eps ρ^(3/2)).
Przy ρ=(log q)^(-2), eps≥c/log q, prawa strona ≤ C(log q)^8/q + C(log q)^5 exp(−c'q/(log q)^4) →0. Wszystkie stałe jednolite w p i X, dla ustalonego k,A0. Udowodnić sprzeczność, czyli niezerowanie *fizycznego* det na całym [π,A0q]. Po przeliczeniu t: ciągłość H_p i dodatnia kotwica z D2 ⇒ dodatniość, bez zakładania dodatniości sąsiednich rzędów. Połączyć rozłączne zakresy, również ich granice i rząd 1; RR i m z D0. 
§10: już przy D4–D8 wyodrębnić zależności od eps,a,ρ zamiast zapisywać na sztywno log^(-2). Dla D_q=log q−log log q−log π+δ, λ≤1+1/D_q, a≥cδ/log²q. Użyć dokładnego eps R/2=1/(W+log u+1−C), W_max=log q−log log q+5/4−log(4π)+o(1), kontroli granicznej parametrów, sprawdzić stałe. W §7–9 podstawić ρ=(log q)^(-3), d Re w≥c q/log³q, ρ=o(a); błąd C(log q)^12/q + C(log q)^(15/2) exp(−c'q/(log q)^(11/2))→0. Końcowy most ceil z D0. Nie powielać całego dowodu §1–9 dla §10. Wspólne lematy dla obu skal, ale najpierw zamknąć cel c<2, jeśli §10 opóźnia się.

## 4. Protokół agentów: szybkość, wiarygodność, CI

1. **Nie zaczynaj od generowania kolejnych plików.** Zrób git ls-files 'Nuttall/LimitTwo*.lean' 'Nuttall/Shift*.lean', git grep po nazwach i twierdzeniach; przejrzyj historyczne PR-y, dokumentację i Mathlib w .lake/packages/mathlib. Sprawdź sygnaturę i rzeczywiste założenia istniejącego lematu (#check / #print); jeśli pasuje, zaimportuj. Jeżeli jest blisko, dołóż mały lemat lub uogólnij z testem regresji. Nie kopiuj pełnych modułów.
2. Pracuj w osobnych worktree/gałęziach i na rozłącznych plikach. Jeden właściciel integracji koordynuje wspólny rekord parametrów, sygnatury D0/D5/D7/D8, agregator i tabelę. Nie modyfikuj wspólnego Nuttall.lean w każdej mikrosesji. Grupuj powiązane lematy, nie rozbijaj na dziesiątki PR-ów bez potrzeby. Docelowo udostępnij końcowy moduł przez Nuttall.lean po zweryfikowaniu zależności.
3. Najpierw targeted lake build Nuttall.<moduł>, ewentualnie bezpośredni lake env lean dla izolowanego pliku z gotowymi importami. Utrzymuj .lake/build i cache Mathlib, nie rób lake clean po każdej poprawce. Nie zmieniaj wersji toolchain w celu obejścia błędu. Po pozytywnym celowanym buildzie zgrupuj logiczny etap i zapisz commit. Pełny build i niezależny CI na punktach kontrolnych oraz finalnym SHA; sprawdź, czy workflow faktycznie buduje nowy moduł. Nie czekaj na CI, jeśli można pracować na niezależnym D-ID. Nie anuluj długiego kompilowania innych agentów. Nie używaj [skip ci] do twierdzeń wymagających potwierdzenia; ten commit dokumentacyjny nie jest dowodem.
4. Zero sorry/admit/sorryAx, zero postulowania nowych oszacowań projektu. Zachowaj istniejący Literature.andreief (dobrze znane twierdzenie z literatury; nie blokuje tej ścieżki), usuwanie go jest oddzielnym zadaniem. Preferuj istniejące dowody nad dodatkowymi aksjomatami. Jawna hipoteza warunkowego mostu jest dozwolona, o ile widnieje w statusie i zostanie rozładowana przed finalnym twierdzeniem. Ewentualne nowe klasyczne zależności literaturowe: najpierw wyszukanie gotowego Lean, potem dokładne źródło, wszystkie założenia, uzgodnienie z właścicielem i jawny audyt. Bez automatycznego zwiększania zaufanej bazy. Część I jest analityczna, numeryczne testy znaków/faz nie zastępują dowodów eventual.
5. Najpierw przetestuj ryzykowne interfejsy D7 i D8 na małym fragmencie (np. jeden sektor i jeden blok Hilberta) i sprawdź algebraiczne znaki; jeśli brak potrzebnej infrastruktury, podaj dokładną lukę i wybierz alternatywny argument matematyczny z tym samym wnioskiem. Nie generuj tysięcy linii wokół fałszywego lematu. Szczególne ryzyka: rozkład skoków/gałęzie, norma na zmiennym konturze, jednolitość przy a→0, rozszerzenie poza p≤q, ukryte założenie odwracalności. Jeśli argument manuskryptu zawiera błąd, zatrzymaj TYLKO zależną ścieżkę, zapisz kontrprzykład/brakującą implikację, kontynuuj niezależne moduły.
6. Statusy: OPEN / CONDITIONAL (wymień przesłanki) / LOCAL GREEN (podaj SHA, cel, log, listę aksjomatów) / CI GREEN (SHA+URL+job) / BLOCKED (konkretny problem). Samo utworzenie deklaracji, test Python, zielony niepowiązany workflow lub poprzedni commit nie liczą się jako zakończenie. W tym pliku aktualizować tabelę statusu oraz następny konkretny krok w tym samym commicie co dowód; po CI dopisać dowód weryfikacji. Przed przekazaniem: jedna deklaracja następna, plik, importy, komenda build, spodziewany wynik, blocker, commit. 
7. Kryterium końca: build finalnego modułu oraz bezpośredni import w osobnym pliku; #check dokładnych kwantyfikatorów i #print axioms dla wszystkich wyników finalnych; brak nowych nieudowodnionych projektowych przesłanek, brak sorryAx. Niezależny CI na przypiętej rewizji; jeżeli pełne lake build Nuttall jest jeszcze blokowane innym niezależnym PR-em, osobno opisać celowany zielony build i nie twierdzić, że cała biblioteka jest zweryfikowana. Utrwalić źródło, SHA, log i audyt. Nie ogłaszać części II/III/IV jako udowodnione przez część I.

## 5. Pierwsze zadania do objęcia (start bez czekania na CI granicy 2)

| Agent | Pierwsze zadanie | Oczekiwany artefakt / następny krok |
|---|---|---|
| A (redukcja i realny ogon) | D0: udowodnić most od znaku na q+floor(kq/log q) do eventual c*r/log r≤Δ; następnie D1 rozszerzenie separated_moments poza 2p≤m | DeficitIReduction.lean, targeted build; raport dokładnej sygnatury; potem DeficitIOrthant |
| B (Mellin i faza) | D3: wykorzystać istniejący Gamma integral z z↦−z i dokładnie zidentyfikować pełną wagę §4, potem D4 | DeficitIMellinWeight.lean z realnym psi; równolegle ustalić interfejs parametrów z integratorem |
| C (Airy) | D7: audyt gotowego Airy/Stirling, 2×2 skoki na 4 sektorach z jawnym interfejsem i brakami; następnie uniform matching | DeficitIAiryJumps.lean i raport minimalnej potrzebnej infrastruktury |
| D (Cauchy) | D8: udowodnić mały abstrakcyjny lemat kontrakcji oraz zapisać dokładne wymagania na bloki L²; potem jeden blok na styku | DeficitISmallNorm.lean, DeficitICauchyBlockBounds.lean; uzgodnić geometrię D5 |
| Integrator | D0/D5–D8 interfejs, przypięty build LimitTwo, przegląd PR i brak duplikacji | aktualna tabela i wspólne sygnatury; nie blokować A–D na oczekiwanie CI |

## 6. Dziennik (aktualizować w miejscu)

- 10 grudnia 2026: utworzono plan na bazie 9c2e89c i źródła wersji 2, sprawdzono wskazane sygnatury oraz listę modułów. **Nie dodano żadnego nowego dowodu Lean dla części I i nie uruchomiono builda.** Status D0–D10: OPEN, dostępne zależności do reużycia zgodnie z mapą. Kolejny krok D0 (most) + niezależny start D3/D7/D8. 
- Szablon kolejnego wpisu: data | D-ID | plik/deklaracja | SHA | rzeczywiste przesłanki i #print axioms | komenda oraz wynik/log | następna deklaracja | blocker.

Po ukończeniu tej części: osobny plan dla Tempo.tex (część II: górne ograniczenie deficytu), z ponownym użyciem parametrów, fazy, modeli i kontroli reszty. Nie włączać jej do ścieżki krytycznej części I. Części III–IV i silna hipoteza pozostają odrębnymi celami.
