# Formalizacja projektu dowodu granicy 2

Źródło: [Projekt dowodu granicy 2, tekst PL](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8a5e821aca448afb6df0efe987ed2c0c1dc8505/papers/limit-two/PL/main.tex)
i [mapa suplementów](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/b8a5e821aca448afb6df0efe987ed2c0c1dc8505/papers/limit-two/supplements/README.md).
Zakres to główny projekt, nie osobne oszacowanie rosnącego deficytu
ani porównanie minimów pełnego jądra i dwóch modów z dokładnością do jednego.

Punkt wejścia: [LimitTwoLimit.lean](../Nuttall/LimitTwoLimit.lean),
`Nuttall.kernelIntegrationOrder_tendsto_two`. Minimalna liczba całkowań
pełnego jądra `psi`, określona słabą regularnością znakową wszystkich
minorów do danego rzędu, jest skończona. Jej iloraz przez rząd dąży do 2.
Twierdzenie nie zakłada hipotezy Riemanna.

## Sprawdzone kroki

Poniższe punkty opisują kolejne moduły w kolejności prac. Luki wymieniane
przy wcześniejszych modułach odnoszą się do zakresu tamtych modułów;
podsumowanie na końcu rozróżnia to od wyniku kompletnego.

- **§2.** [LimitTwoJetBlocks](../Nuttall/LimitTwoJetBlocks.lean) daje
  iloraz wyznaczników dla macierzy po eliminacji trójkątnej z jedynkami
  na przekątnej oraz wersję z dopełnieniem Schura. Do (2.1) pozostaje
  utożsamienie nowych wierszy z kolejnymi pochodnymi operatora
  `L_q` i wykazanie ich znikania na starych kolumnach.
  [LimitTwoStrictPivot](../Nuttall/LimitTwoStrictPivot.lean) udowadnia
  dodatniość centralnego elementu dla symetrycznego jądra resztowego
  z analitycznym, nieujemnym i niezerowym identycznie przekrojem,
  jeżeli zachodzi wskazana nierówność dla minoru krzyżowego.
  Nie wyprowadza tych przesłanek ze słabego RR dla rzeczywistego jądra.
  [LimitTwoRolle](../Nuttall/LimitTwoRolle.lean) formalizuje zachowanie
  uporządkowanych zer przy dzieleniu, utratę co najwyżej jednego zera
  przy różniczkowaniu oraz sprzeczność z kolejnymi ścisłymi zmianami
  znaku, gdy końcowa funkcja w takim ciągu jest wszędzie niezerowa.
  Wystarczają różne zera, bez krotności. Pozostaje skonstruowanie tego
  ciągu dla rzeczywistych `g_j` w oparciu o ich wrońskiany.
- [LimitTwoRapidDecay](../Nuttall/LimitTwoRapidDecay.lean) daje dowolne
  wykładnicze tempo zaniku każdego dodatniego poziomu całkowania jądra,
  bez oszacowań pochodnych Φ.
  [LimitTwoODEComparison](../Nuttall/LimitTwoODEComparison.lean) dowodzi,
  że odwrócone oszacowanie Grönwalla wyklucza niezerową trajektorię
  zanikającą szybciej niż pozwala jej względne ograniczenie prędkości.
  [LimitTwoNoConstantODE](../Nuttall/LimitTwoNoConstantODE.lean) stosuje
  oba wyniki do rzeczywistego jądra: `psi m` nie spełnia na dodatniej
  półosi monicznego równania o stałych współczynnikach rzędu ≤ m.
  Przeniesienie lokalnej relacji do równania na całej półosi i wyprowadzenie
  tej relacji z zerowania reszty Schura pozostają odrębnymi krokami.
  [LimitTwoConfluenceParity](../Nuttall/LimitTwoConfluenceParity.lean)
  sprawdza rachunek wykładnika znaku dla normalizacji reszty Schura;
  nie przeprowadza analitycznej granicy przy zlewaniu węzłów.
- [LimitTwoMixedSchur](../Nuttall/LimitTwoMixedSchur.lean) sprawdza
  tożsamość dla czterech pojedynczych obramowań bloku i jednego podwójnego.
  [LimitTwoMixedMinors](../Nuttall/LimitTwoMixedMinors.lean) dowodzi, że
  dane nierówności znakowe dla minorów mieszanych wymuszają ścisły znak
  centralnego wyznacznika, jeśli obramowany przekrój jest analityczny
  i nie znika identycznie. Wystarczają dwa punkty po przeciwnych stronach
  zera; nie potrzeba przedłużać ilorazu resztowego przez obie osie.
  Pozostaje wyprowadzić te nierówności ze słabego RR przez granicę
  różnic skończonych i wykazać niezerowanie przekroju dla rzeczywistego
  jądra na podstawie zakazu równania o stałych współczynnikach.
- [LimitTwoForwardConfluence](../Nuttall/LimitTwoForwardConfluence.lean)
  sprawdza jednostronną zbieżność znormalizowanych różnic skończonych do
  pochodnych. Dla gładkiej funkcji n-ta różnica podzielona przez hⁿ
  jest n-tą pochodną w pewnym punkcie przedziału próbkowania. Dwie osie
  jądra addytywnego dają pochodną rzędu i+j. Pozostaje użyć tego wyniku
  w rzeczywistych macierzach obramowanych, z właściwą kolejnością węzłów
  i dodatnimi wyznacznikami przekształceń normalizujących.
- [LimitTwoPsiAnalytic](../Nuttall/LimitTwoPsiAnalytic.lean) daje
  rzeczywistą analityczność każdego poziomu ψ i wszystkich jego
  pochodnych. Przedłużenie lokalnej relacji przez zasadę identyczności
  wyklucza moniczne równanie o stałych współczynnikach także na dowolnym
  niepustym otwartym podzbiorze dodatniej półosi, dla rzędu N ≤ m.
- [LimitTwoForwardMatrix](../Nuttall/LimitTwoForwardMatrix.lean) buduje
  rzeczywistą macierz trójkątną operacji różnic skończonych z dodatnim
  wyznacznikiem. [LimitTwoDeterminantConfluence](../Nuttall/LimitTwoDeterminantConfluence.lean)
  przenosi słaby znak na granicę wyznaczników, a
  [LimitTwoHankelConfluence](../Nuttall/LimitTwoHankelConfluence.lean)
  stosuje to do czystego minoru Hankla dla zlewających się dodatnich
  węzłów. Nie jest to jeszcze granica obramowanych minorów mieszanych
  ani ścisły znak wymagany dalej w §2.
- [LimitTwoBorderConfluence](../Nuttall/LimitTwoBorderConfluence.lean)
  dopuszcza nieruchome wiersze i kolumny w prostokątnych blokach. W
  [LimitTwoMixedLimitSigns](../Nuttall/LimitTwoMixedLimitSigns.lean)
  słaby znak przechodzi na wszystkie trzy potrzebne graniczne minory
  mieszane, przy kolejności wierszy i kolumn wyznaczonej przez rosnące
  węzły. [LimitTwoRowInsertion](../Nuttall/LimitTwoRowInsertion.lean)
  sprawdza czynnik znaku przy przesunięciu pierwszego wiersza na dowolną
  pozycję. Pozostaje zidentyfikować te wyznaczniki z obramowaniami i
  resztą Schura oraz złożyć krok indukcji ścisłości.
- [LimitTwoMonicBorder](../Nuttall/LimitTwoMonicBorder.lean) identyfikuje
  obramowany wyznacznik z iloczynem wyznacznika bloku bazowego i reszty
  monicznego równania; lokalny zakaz równania dla ψ daje po jednym
  niezerowym świadku z obu stron. Moduły identyfikacji i
  [LimitTwoStrictHankel](../Nuttall/LimitTwoStrictHankel.lean) łączą te
  świadki z tożsamością Schura i indukcją. W
  [LimitTwoStrictRR](../Nuttall/LimitTwoStrictRR.lean) sprawdzono wprost:
  słabe RR rzędu r dla ψₘ implikuje ścisły znak jego wrońskianu Hₚ w
  każdym t > 0 dla p < r oraz p ≤ m+1. Nie wymaga to RH. To zamyka
  krok ścisłości niższych bloków z §2, nie cały §2.
- [LimitTwoOperatorIdentity](../Nuttall/LimitTwoOperatorIdentity.lean)
  dowodzi ilorazu wrońskianów przez powtarzane dzielenie przez pierwszą
  funkcję i różniczkowanie. [LimitTwoCriticalFamily](../Nuttall/LimitTwoCriticalFamily.lean)
  podstawia rodzinę krytyczną dla ψ i daje (2.1).
  [LimitTwoOperatorCoefficients](../Nuttall/LimitTwoOperatorCoefficients.lean)
  dodatkowo sprawdza moniczną postać operatora z rzeczywistymi
  współczynnikami, otrzymanymi z odwrotności macierzy Hankla.
- [LimitTwoCriticalZeros](../Nuttall/LimitTwoCriticalZeros.lean)
  wykorzystuje wyznacznik ewaluacji do (2.2) dla różnych dodatnich
  zer: gₐ nie ma a+1 uporządkowanych zer w warunkach §2. Nie liczy
  krotności. [LimitTwoCriticalWindow](../Nuttall/LimitTwoCriticalWindow.lean)
  podstawia dokładny próg i sprawdza a ≤ q od pewnego miejsca.
  [LimitTwoCriticalExclusion](../Nuttall/LimitTwoCriticalExclusion.lean)
  formalizuje wniosek: a+1 ścisłych zmian znaku na dodatnich
  węzłach wyklucza słabe RR w wybranym oknie. Samo wystąpienie tych
  zmian znaku pozostaje do wykazania w analizie Mellina.
- **§13.** [LimitTwoReduction](../Nuttall/LimitTwoReduction.lean) definiuje w Lean dokładny próg
  r_q = q + ⌊q/√log log q⌋ + 2 i dowodzi r_q/q → 1. Przenosi porażkę słabego RR
  przy 2q całkowaniach na m(r_q)>2q dzięki sprawdzonemu zachowaniu RR przez
  całkowanie. Monotoniczność wypełnia luki między wybranymi rzędami:
  z wykluczenia RR dla tych rzędów i górnego ograniczenia m(r)≤2r od pewnego
  miejsca wynika granica 2. Interpolacja nie wymaga osobnego dowodu
  r_{q+1}-r_q≤2; do dowodu konkretnego tempa z czynnikiem 3 potrzeba
  jednak precyzyjniejszej kontroli, której tu nie podajemy.
- [LimitTwoFromExclusion](../Nuttall/LimitTwoFromExclusion.lean) podstawia
  istniejące analityczne górne ograniczenie dla jądra. Jedyną pozostałą
  hipotezą deklaracji o granicy jest wykluczenie słabego RR w oknach r_q
  dla wszystkich dostatecznie dużych q.
- **§3.3, względny ogon jednej współrzędnej.**
  [LimitTwoTailEnvelope](../Nuttall/LimitTwoTailEnvelope.lean)
  dowodzi majoryzacji wykładniczej na półprostej i całkuje ją jawnie.
  [LimitTwoTailAvoidance](../Nuttall/LimitTwoTailAvoidance.lean)
  daje co najmniej połowę długości przedziału odniesienia po wycięciu
  otoczeń pierwiastków i zamrożonych węzłów oraz jednostajne dolne
  granice znormalizowanych czynników.
  [LimitTwoTailFactorBounds](../Nuttall/LimitTwoTailFactorBounds.lean)
  dowodzi odpowiadających górnych granic i sumy wag `≤ 2 exp u`.
  [LimitTwoTailSliceComparison](../Nuttall/LimitTwoTailSliceComparison.lean)
  łączy warunkowe granice punktowe w iloraz całek: wspólny czynnik
  zależny od pierwiastków i zamrożonych węzłów się skraca. Nie
  podstawiono jeszcze faktycznego integrandu wyznacznika i nie
  wykazano globalnego oszacowania po wszystkich współrzędnych.
- **§4, czynnik gamma w (4.1) i wspólna gęstość po odcięciu.**
  [LimitTwoGammaBorder](../Nuttall/LimitTwoGammaBorder.lean) zamienia
  poprawiony wyznacznik Vandermonde’a na większy wyznacznik
  z ostatnim wierszem momentów silniowych, przez jedną macierz
  trójkątną o wyznaczniku 1.
  [LimitTwoGammaVandermondeIntegral](../Nuttall/LimitTwoGammaVandermondeIntegral.lean)
  dowodzi dokładnej formuły z całką gamma i iloczynem `∏(Y−uᵢ)`,
  także przy powtarzających się węzłach.
  [LimitTwoModeCutoffMeasure](../Nuttall/LimitTwoModeCutoffMeasure.lean)
  konstruuje wspólną nieujemną miarę na `0<uᵢ<B<Y`, niezależną
  od poziomu całkowania. Gęstość jest punktowo dodatnia dla różnych
  węzłów. Zależność od poziomu w integrandzie jest dokładnie potęgą
  `(Y∏uᵢ)^n`; pod założeniami o całkowalności i dodatniości momentów
  Lean daje ekstrapolację z czynnikiem 27. To jeszcze nie jest
  identyfikacja całego wyznacznika jądra z całką wielokrotną z §3–4
  ani oszacowanie wyciętego ogona.
- **§4.3, liniowa poprawka gamma i odwrotny moment.**
  [LimitTwoGammaInverseMoment](../Nuttall/LimitTwoGammaInverseMoment.lean)
  dowodzi ścisłej tożsamości przez części z wyrazem brzegowym
  i nieujemnością pochodnej po zamrożeniu węzłów.
  [LimitTwoGammaSmallPart](../Nuttall/LimitTwoGammaSmallPart.lean)
  wydziela i ogranicza mały podpisany fragment oraz sprawdza jego
  transfer na pełny iloraz. [LimitTwoGammaPositivePart](../Nuttall/LimitTwoGammaPositivePart.lean)
  porównuje z dodatnim przedziałem `[T,2T]`, bez odwołania do
  koncentracji rozkładu gamma. Dla `L=n+1` i p zamrożonych węzłów,
  przy jawnym warunku `B ≤ (n+p+1)e⁻²/4`, Lean potwierdza
  `A,H>0`, `H/A ≤ 3/L` oraz `A(1−3B/L) ≤ A−uH ≤ A`
  dla `0≤u≤B`. Wspólny dodatni normalizator gamma nie zmienia
  tych nierówności. To nie jest jeszcze oszacowanie odwrotnych
  momentów po zmiennych u z (4.2).
- **§5, dyskretna wersja (5.4) dla dodatniej części.**
  [LimitTwoDiscreteWeightMoments](../Nuttall/LimitTwoDiscreteWeightMoments.lean)
  i [LimitTwoDiscreteTilt](../Nuttall/LimitTwoDiscreteTilt.lean) dowodzą
  nierówności kowariancji oraz dokładnej zmiany średniej po zmianie
  wag. [LimitTwoFirstModeWeights](../Nuttall/LimitTwoFirstModeWeights.lean)
  podstawia rzeczywiste wagi dwumianowo-silniowe, w tym przypadek
  `u=0`. [LimitTwoFirstModeFiniteDifferences](../Nuttall/LimitTwoFirstModeFiniteDifferences.lean)
  daje dla `L=n+1` i `0≤u≤L/2` granice `2u/L` na wartość
  bezwzględną pierwszej różnicy logarytmicznej oraz `[0,6u/L²]`
  na drugą różnicę. [LimitTwoFirstModePositiveIntegral](../Nuttall/LimitTwoFirstModePositiveIntegral.lean)
  identyfikuje te skończone wagi z dokładną całką gamma na `Y>u`.
  [LimitTwoFirstModeSignedPart](../Nuttall/LimitTwoFirstModeSignedPart.lean)
  ogranicza bezwzględny błąd odcinka `Y≤u` przez
  `u^(L+k)/(L Γ(L+k))`.
- **§5, dokładny iloraz (5.3) i transfer (5.4) na pełną całkę.**
  [LimitTwoGammaMomentContinuity](../Nuttall/LimitTwoGammaMomentContinuity.lean)
  dowodzi ciągłości całki gamma względem węzłów przez skończone rozwinięcie.
  [LimitTwoFamilyConfluence](../Nuttall/LimitTwoFamilyConfluence.lean)
  przeprowadza zlanie węzłów dla dowolnej gładkiej rodziny przez
  znormalizowane różnice skończone.
  [LimitTwoFirstModeWronskian](../Nuttall/LimitTwoFirstModeWronskian.lean)
  otrzymuje (5.3) bez dzielenia, również przy u=0, oraz wersję
  ilorazową na u>0 ze ścisłą dodatniością mianownika. Daje też
  ścisły znak poprawionego wrońskianu na dodatnim zakresie odcięcia.
  [LimitTwoFirstModeLogTransfer](../Nuttall/LimitTwoFirstModeLogTransfer.lean)
  podaje jawny błąd względny podpisanej części i przenosi pierwszą i
  drugą różnicę logarytmiczną na pełną całkę z tym błędem.
  Dla logarytmicznych okien błąd względny jest ostatecznie co
  najwyżej `exp(−N log N/2)` przy `N=L+k`. Dla drugiej różnicy
  pełnej całki dolna granica to minus jawny błąd, nie zero.
  Porównania wszystkich minorów oraz oszacowania (5.1)–(5.2)
  nadal wymagają osobnego dowodu.
- **§6, (6.2) bez logarytmów.** [LimitTwoMomentCondensation](../Nuttall/LimitTwoMomentCondensation.lean)
  dowodzi tożsamości Desnanota–Jacobiego dla bloku momentów, w tym dla
  pustego bloku wewnętrznego. [LimitTwoRRExtrapolation](../Nuttall/LimitTwoRRExtrapolation.lean)
  dostarcza obie ekstrapolacje dla pełnego jądra pod słabym RR:
  `P_(p,2p−1) P_(p,2p+1) ≤ P_(p,2p)²` i
  `P_(p,2p−2) P_(p,2p+1)² ≤ P_(p,2p)³`. Obliczenie w
  [LimitTwoDiscreteConcavity](../Nuttall/LimitTwoDiscreteConcavity.lean)
  nie dzieli przez niższe poziomy i nie wymaga analizy izolowanych zer.
- **§6, pierwszy mod i transfer (6.1).**
  [LimitTwoPositiveMoment](../Nuttall/LimitTwoPositiveMoment.lean) dowodzi
  logarytmicznej wypukłości momentów na wspólnej dodatniej mierze
  przez całkę kwadratu, bez brania logarytmów.
  [LimitTwoModeFactorial](../Nuttall/LimitTwoModeFactorial.lean) formalizuje
  dokładne skracanie ilorazów silni i czynniki 3 oraz 27.
  [LimitTwoFirstModeExtrapolation](../Nuttall/LimitTwoFirstModeExtrapolation.lean)
  łączy je w nierówności dla znormalizowanych momentów. Osobno
  dowodzi transferu z obciętych na pełne wielkości oraz końcowego
  porównania na niższym poziomie pod założeniem dwóch porównań
  na poziomach krytycznych. Trzeba jeszcze połączyć pełny wyznacznik
  z całką modelową i wykazać ilościową kontrolę względnego ogona.
- **§7, (7.2) i (7.3).** [LimitTwoGeronimus](../Nuttall/LimitTwoGeronimus.lean) dowodzi ortogonalności
  znormalizowanej poprawki i jej jednoznaczności. [LimitTwoGeronimusMatrix](../Nuttall/LimitTwoGeronimusMatrix.lean)
  podstawia faktyczne pierwsze kolumny odwrotności i wektor brzegowy
  przesuniętych macierzy momentów. Tożsamość jest współczynnikowa,
  dla dowolnego rzeczywistego ciągu momentów, pod warunkami niezerowych
  wyznaczników i niezerowego wyrazu stałego różnicy. Nie utożsamia wektora
  brzegowego z pierwszą kolumną. [LimitTwoGeronimusSigns](../Nuttall/LimitTwoGeronimusSigns.lean)
  sprawdza wzór kofaktorowy i niezerowanie różnicy przy przeciwnych
  znakach; [LimitTwoGeronimusScalar](../Nuttall/LimitTwoGeronimusScalar.lean)
  dowodzi algebraicznej części ilorazu wyznaczników dla współczynnika γ.
- **§7, faktyczne momenty theta, (7.1)–(7.3).** [LimitTwoMomentWronskian](../Nuttall/LimitTwoMomentWronskian.lean)
  utożsamia wyznacznik bloku momentów z odpowiednim wrońskianem,
  również dla pustego bloku. [LimitTwoThetaGeronimus](../Nuttall/LimitTwoThetaGeronimus.lean)
  podstawia cztery bloki, wykazuje wzór na znaki i moduły stałych
  pierwszych kolumn oraz pod słabym RR rozstrzyga niezerowanie mianowników.
  Daje dokładną tożsamość Geronimusa i podpisany iloraz dla γ.
  [LimitTwoCriticalCorrection](../Nuttall/LimitTwoCriticalCorrection.lean)
  wykazuje dla dowolnego a równość
  `g_a = D^a ψ₀ − ∑ⱼ cⱼ D^a ψⱼ₊₁` z rzeczywistym wektorem c,
  a także współczynniki symbolu monicznego. Współczynniki są brane
  w punkcie, a nie różniczkowane. Wymaga to niezerowego wyznacznika,
  który wynika ze słabego RR w rozważanym zakresie.
- **§7, transfer (7.4) pod jawnymi oszacowaniami wejściowymi.**
  [LimitTwoCoefficientTransfer](../Nuttall/LimitTwoCoefficientTransfer.lean)
  dowodzi, że wspólna obwiednia znormalizowanych kolumn przechodzi
  na znormalizowaną różnicę. Gdy ponadto `|γ| b_q ≤ M A K`, czysta
  algebra daje obwiednię `A(1+M A)(2K)^l/l!` dla rzeczywistego
  współczynnika poprawki. Osobny lemat pierwszego współczynnika
  ogranicza skalar modelu, jeśli ten ma właściwe znaki.
  [LimitTwoModeCofactorPolynomial](../Nuttall/LimitTwoModeCofactorPolynomial.lean)
  rozwija wyznacznik pierwszego modelu po dopisanym zmiennym wierszu.
  Znormalizowany wielomian to dokładnie
  `∏ᵢ(1−x/uᵢ)(1−x H/A)`. Stały i najwyższy współczynnik są
  sprawdzone osobno. [LimitTwoFirstModeCofactorRatio](../Nuttall/LimitTwoFirstModeCofactorRatio.lean)
  przywraca silnie fizycznych pomijanych kolumn i dowodzi rekurencji
  `Rⱼ + Rⱼ₋₁ = ((n+j)!/n!)·(eⱼ+(H/A)eⱼ₋₁)` dla `1≤j≤p`,
  gdzie `eⱼ=eⱼ(1/u)` i `R₀=1`. Na uporządkowanej dodatniej kostce
  bazowy minor jest ściśle dodatni, a `|Rⱼ|` ogranicza suma tych
  wyrazów od 0 do j po podstawieniu `H/A≤3/(n+1)`. Wynik
  dotyczy rzeczywistych punktowych minorów pierwszego modelu,
  ale nie jeszcze kolumny odwrotności po całkowaniu. Oba nowe cele
  `lake build` przeszły w zwykłym checkoutcie, z samymi standardowymi
  aksjomatami.
- **§5, całkowy budżet pierwszomodowych kofaktorów.**
  [LimitTwoModeCofactorMass](../Nuttall/LimitTwoModeCofactorMass.lean)
  utożsamia masę bazowego kofaktora z dodatnią stałą razy
  `inverseMomentCubeDensity` wykładnika `n+1`. Punktowa obwiednia
  obowiązuje na całej kostce, nie tylko dla uporządkowanych węzłów.
  [LimitTwoModeCofactorCube](../Nuttall/LimitTwoModeCofactorCube.lean)
  całkuje ją przez `inverseMoment_cube_elementary`: dla `κ`
  z oszacowania odwrotnego momentu, budżet zawiera jawne składniki
  `(n+l+1)!/n! · (binom(p,l+1) κ^(l+1) + 3/(n+1)·binom(p,l) κ^l)`.
  [LimitTwoModeCofactorTail](../Nuttall/LimitTwoModeCofactorTail.lean)
  niezależnie od ilorazów dowodzi bezwzględnego ogona wszystkich
  kofaktorów: `p!·p·J·U^(p−1)` przy `D=n+p+1+5+8p`, z jawnym
  dodatnim mianownikiem do oszacowania względnego względem tej samej
  masy bazowej kostki. Cele kostki i ogona sprawdzono w kopii
  z zawężonymi importami dwóch zależności W5, tylko standardowe aksjomaty.
  [LimitTwoModeCofactorAndreief](../Nuttall/LimitTwoModeCofactorAndreief.lean)
  identyfikuje rzeczywisty minor z podpisaną całką Andréiefa.
  Wspólny dodatni prefaktor przesunięcia węzłów i wspólny znak
  odwrócenia indeksów są jawne. Dla pierwszej kolumny odwrotności
  rozmiaru p+1 jest n=p, a dla wektora brzegowego rozmiaru p≥2
  jest n=p−2: pomija się rozszerzoną kolumnę j+1, uzyskując
  znak Cramera (−1)^j. Całka podpisana może być zerowa; przy
  nieosobliwej macierzy zero licznika jest równoważne zeru
  współrzędnej. W pierwszej kolumnie do znormalizowania
  potrzeba dodatkowo niezerowego kofaktora bazowego. Dla obu
  rozmiarów podpisana baza ma dodatnią część zwartą i
  `I₀ ≥ C₀−T₀`, natomiast `|Iⱼ| ≤ Cⱼ+Tⱼ`, gdzie C i T są
  masami bezwzględnymi badanymi powyżej. Z `T₀<C₀` wynika
  niezerowanie bazy i ograniczenie ilorazu pierwszej kolumny.
  Znak na całym obszarze nie jest zakładany. Sprawdzono cel
  modułu wraz z raportami aksjomatów; tożsamość korzysta z
  istniejącego `Literature.andreief`.
  [LimitTwoModeCofactorBudget](../Nuttall/LimitTwoModeCofactorBudget.lean)
  przekształca budżet kostki na rzeczywisty i składa go z ogonem
  w iloraz `(Hⱼ+ε)/(1−ε)`. Jedną listę jawnych warunków
  podstawia zarówno do kolumny `C_{q,j}/C_{q,0}`
  (P=q−1, n=q−1), jak i do brzegowego `d_j`
  (P=q, n=q−2, wykładnik budżetu j+1).
  Pełny budżet ma łatwiejszą obwiednię
  `[1+(1+αU)j]·K^j/j!`, gdzie `U=n+P`, `α=3/(n+1)`,
  `κ` to oszacowanie odwrotnego momentu, a `K=max(P,PUκ)`.
  Lokalny cel tego modułu przeszedł, a sam budżet i jego
  skrót używają wyłącznie aksjomatów standardowych.
  [LimitTwoModeCofactorBudgetAsymptotic](../Nuttall/LimitTwoModeCofactorBudgetAsymptotic.lean)
  sprawdza niezależne przestrzenne odcięcie `B=log Q` dla
  pierwszego modelu, jednostajnie po `X∈[1,M]`.
  Jawny logarytmiczny budżet ogona jest najwyżej
  `(120+M exp(8))Q³−3Q⁴/4`; dla dostatecznie dużego Q błąd
  względny jest najwyżej 1/2. Na każdym stałym `0≤t≤T`
  daje to obwiednie modułów (5.1) i (5.2) z prefaktorem
  `42Q` i skalą `C Q²/log Q` dla jawnego stałego C,
  przy nieosobliwości odpowiedniej macierzy. Potrzebne
  wykładniki to odpowiednio j i j+1. Sprawdzono cel modułu
  wraz z raportami aksjomatów.
  [LimitTwoModeCofactorSigns](../Nuttall/LimitTwoModeCofactorSigns.lean)
  dowodzi `I₁≥C₀−T₁>0` dla obu rodzin: na kostce
  `(n+1)(e₁+H/A)−1≥1` przez `e₁≥P/B`. Przy zerowych
  węzłach stosuje się tożsamość bez dzielenia przez minor.
  W szczególności wykazano `c₀^[1]>0` i ścisłą ujemność
  pierwszej niestałej współrzędnej znormalizowanej
  kolumny odwrotności. Podpisana baza certyfikuje także
  nieosobliwość macierzy modelu, więc jednostajne obwiednie
  modułów nie wymagają jej jako założenia.
  [LimitTwoFirstModeScalar](../Nuttall/LimitTwoFirstModeScalar.lean)
  dołącza autentyczny modelowy skalar Geronimusa: jego licznik
  jest Hanklem `ψ₁` rozmiaru Q+1 (n=Q−2), a mianownik Hanklem
  `ψ₃` rozmiaru Q (n=Q−1). Dla pierwszego sprawdzono także
  dodatkowy stały deficyt w hipotezach cutoffu. Podpisane
  determinanty dają przeciwne znaki stałych obu kolumn
  i `γ_Q^[1] C_Q^[1](0)<0`. Z dodatniego pierwszego
  współczynnika brzegowego i tożsamości Geronimusa wynika
  `|γ_Q^[1]| b_Q^[1] ≤ 336 C Q³/log Q` jednostajnie na
  zwartym zakresie t dla dostatecznie dużego Q. Sprawdzono cel
  modułu wraz z raportami aksjomatów.
  Nie wykazano jeszcze wszystkich znaków liczników w
  (5.1)–(5.2).
- **§§3, 6–7, rzeczywiste kofaktory pełnej theta.**
  [LimitTwoFullThetaCofactor](../Nuttall/LimitTwoFullThetaCofactor.lean)
  wykorzystuje istniejące `andreief_integral_eq_shifted` dla
  dowolnej listy kolumn i identyfikuje podpisane całki każdego
  kofaktora obu macierzy odwrotności. Pełny model i pierwszy
  składnik mają dokładnie ten sam prefaktor. W Hanklu licznika
  pełnego skalaru Geronimusa przy deficycie 1 sprawdzono
  rzeczywisty niezerowy wyraz dolnego końca; mianownik i
  licznik objęto tym samym formalnym wzorem. Sprawdzony cel
  modułu dziedziczy tylko istniejący aksjomat Andréiefa.
  [LimitTwoFullThetaSliceTail](../Nuttall/LimitTwoFullThetaSliceTail.lean)
  daje względny ogon każdego pominiętego kofaktora przy
  oryginalnym odcięciu §3, najwyżej 1/4 całkowitej masy
  bezwzględnej. Dopisanie zerowego współczynnika odzyskuje
  rodzinę sąsiednich stopni, po czym dopisanie węzła 0
  tylko w osłonie górnej korzysta z istniejącego lematu
  jednowymiarowego. Na ogonie dodatkowy czynnik jest ≥2
  i skraca koszt ×2 osłony. Dolna masa odniesienia używa
  oryginalnej sekcji, bez dodatkowego węzła.
  [LimitTwoModelSharedSliceTail](../Nuttall/LimitTwoModelSharedSliceTail.lean)
  dowodzi dla każdego fizycznego modelowego pominiętego
  kofaktora tej samej osłony ćwierci masy bezwzględnej
  na zewnątrz **tej samej** kostki, pod tymi samymi
  ograniczeniami stopnia i rozmiaru. Nie podstawia
  większego progu `log Q` używanego w oddzielnym
  dowodzie §5. Wspólna dolna masa korzysta wyłącznie
  z rdzenia `(0,1/3]`, na którym pełna składowa
  przesunięta i model są identycznymi wielomianami.
  Górną osłonę gamma i rozwój Laplace’a wydzielono
  parametrycznie; dotychczasowe sygnatury pozostały
  bez zmian. [LimitTwoSignedCubeTransfer](../Nuttall/LimitTwoSignedCubeTransfer.lean)
  wykazuje, że **jeśli** zorientowany integrand ma znak
  nieujemny na kostce i tamtejszą masę C, to przy
  względnym ogonie 1/4 pełna masa podpisana mieści się
  w [2C/3,4C/3]. Przy dwustronnym porównaniu zwartych
  mas z czynnikiem K daje to transfer ilorazów z
  czynnikiem `4K²`. Dolnej granicy zorientowanej
  masy nie wyciąga się z samego ogona. Oba nowe cele
  oraz dawne lematy osłon mają sprawdzone buildy;
  raporty nowych deklaracji zawierają standardowe aksjomaty.
  [LimitTwoShiftEntryMass](../Nuttall/LimitTwoShiftEntryMass.lean)
  daje rzeczywistą wersję (3.4) dla sumy modułów wpisów:
  przy `g=M−2(k−1)≥0` osłona ma czynnik
  `16 b⁻² exp(−bg/2)` razy
  `exp(−b√M/32)+2/(√(1−b²)b√M)`. Zachowano poprawkę
  dokładnie przez czynnik `1+u(1+√(π(M+1)))/(M+1)`,
  używając istniejącej gaussowskiej sumy po kolumnach.
  Osłona obejmuje wszystkie początkowe bloki odpowiedniej
  pełnej rodziny potrzebnej kofaktorom, nie samo dowolne
  pominięcie w macierzy ewaluacyjnej.
  [LimitTwoShiftLogdet](../Nuttall/LimitTwoShiftLogdet.lean)
  dowodzi `|log|det(A+E)|−log|det A||≤(1−ρ)⁻¹ Σ|Eᵢⱼ|`
  przy obu końcach w kuli operatorowej promienia ρ<1
  wokół J. Znak `det J=(−1)^(k(k−1)/2)` jest jawny.
  Wyznacznik podzielony przez `det J` jest dodatni na
  całym odcinku; stosuje się logarytm modułu, nie zakłada
  dodatniości niepodpisanego wyznacznika. W obu właściwych
  wrońskianach wspólny prefaktor bazowy dokładnie się skraca.
  [LimitTwoCanonicalAnchor](../Nuttall/LimitTwoCanonicalAnchor.lean)
  w osobnym kroku sprawdza pierwszą normalizację przy u=0:
  iloraz kolumny wyższego indeksu przez pierwszą ma prawą
  granicę 0 dla modelu i dla pełnej theta. Dla dowolnej
  *już znormalizowanej* rodziny z zanikaniem w punkcie
  kotwiczącym i z wymaganą bezwzględną ciągłością sprawdzono
  dopisanie jedynkowej kolumny i wiersza w kotwicy bez zmiany
  minoru. To ogólna tożsamość dla kroku z pominiętą kolumną
  bazową, nie twierdzenie o wyższych znormalizowanych
  ilorazach rzeczywistych funkcji ani pełna indukcja dla
  dowolnego zestawu pominięć.
  [LimitTwoShiftEntrySummation](../Nuttall/LimitTwoShiftEntrySummation.lean)
  sumuje rzeczywiste poprawione przesunięcia dla (K=mathrm{lastActiveTheta}(u)).
  Składnik pierwszy to dokładnie model, a dla (K=1) różnica znika.
  Dla (K≥2), po wyjęciu wspólnej poprawki z poprzedniego
  wzoru, część (2,…,K−1) ma osłonę z zanikiem
  `exp(−Dg/2)` dla (D=a₂/B); składnik (K) ma osobną
  osłonę `64 exp(−g/4)/√K`, bez dzielenia przez
  `√(1−d_K²)` przy końcowym przesunięciu. Dokładna osłona
  jest już podstawiona do lematu o logarytmie modułu
  wrońskianu początkowej rodziny, pod jawną hipotezą
  wspólnego marginesu operatorowego.
  [LimitTwoCanonicalLogBudget](../Nuttall/LimitTwoCanonicalLogBudget.lean)
  rozlicza sąsiednie wrońskiany w ilorazie wagi
  kanonicznej i dokładne krotności: ważona suma trzech
  przesuniętych błędów kosztuje czynnik 4, a
  `Σ(i+1)zⁱ≤(1−z)⁻²` dla (0≤z<1). Zostają
  reprezentacja dowolnych wybranych kolumn przez
  rzeczywiste wagi oraz podpisane porównanie mas.
  [LimitTwoShiftWeightedBudget](../Nuttall/LimitTwoShiftWeightedBudget.lean)
  domyka jednostajne oszacowanie ważone: dla dostatecznie
  dużego r, długości rodziny p≤r i indeksu bazowego L≥r
  istnieje wspólna nieujemna obwiednia Uᵢ błędów
  logarytmów wrońskianów prefiksów. Każde Uᵢ obowiązuje
  dla wszystkich 0<u≤B poza węzłami, niezależnie od
  tego, które u wybierze dana iterowana całka, a
  `Σᵢ(p−i)Uᵢ≤26000`. Zachowano oryginalny próg
  `B=log(8r log(384r))/4`, rzeczywiste marginesy
  operatorowe pełnej rodziny i modelu oraz zaniki
  geometryczne w (L-(i+1)). Składnik wcześniejszych
  przesunięć po zsumowaniu dąży do zera. Nie wnioskujemy
  jeszcze z tego o znaku ani ilorazie pominiętych minorów.
  [LimitTwoCanonicalAnchorIteration](../Nuttall/LimitTwoCanonicalAnchorIteration.lean)
  weryfikuje przy u=0 każdą skończoną głębokość rzeczywistej
  operacji iloraz/pochodna dla pełnej theta i modelu. Po
  podzieleniu przez kolumnę bazową dodatnio indeksowane
  ilorazy mają prawą granicę 0: czynnik u do potęgi
  danego indeksu jest mnożony przez analityczny czynnik o
  dodatniej wartości stałej. Nie zakłada się ciągłości
  najwyższych pochodnych w dodatnich węzłach.
  Kompilacja obu nowych celów: 3799 zadań; wyłącznie
  standardowe aksjomaty w raportach nowych deklaracji.
  [LimitTwoActualCanonicalWeights](../Nuttall/LimitTwoActualCanonicalWeights.lean)
  utożsamia rzeczywiste wagi tej operacji z ilorazami
  trzech wrońskianów. Wyprowadza dodatniość wag poza
  dodatnimi węzłami i jednorodny budżet
  `Σᵢ(p−i)Vᵢ≤104000` ich logarytmicznych różnic.
  Wrońskiany modelu są dodatnie także w węzłach, a
  właściwe pełne prefiksy pozostają tam dodatnie, gdy
  `k<L` i potrzebne pochodne są ciągłe.
  [LimitTwoCanonicalOneOmission](../Nuttall/LimitTwoCanonicalOneOmission.lean)
  dowodzi trzech dokładnych kroków całkowych dla
  rodziny z relacją pierwotnych. Gdy pominięty indeks
  jest dodatni, w mniejszej macierzy przechodzi on do
  poprzednika; gdy jest 0, po dołożeniu kotwicy
  pozostaje pełna rodzina, bez zmiany liczby zmiennych
  i bez dodatkowego znaku. Osobno sprawdzono krok
  bez pominięcia.
  [LimitTwoActualCanonicalPrimitives](../Nuttall/LimitTwoActualCanonicalPrimitives.lean)
  dowodzi wymaganej relacji pierwotnych rzeczywistych
  rodzin przez dodatnie węzły: właściwe mianowniki są
  dodatnie także w węźle, a znormalizowane ilorazy
  są lokalnie lipschitzowskie i przedłużone analitycznie
  przy zerze. Najwyższa pochodna pod całką może mieć
  skok; iloraz całkowany nie ma brakującego skoku.
  [LimitTwoActualCanonicalComparison](../Nuttall/LimitTwoActualCanonicalComparison.lean)
  składa oba przypadki jednej usuniętej kolumny oraz
  krok pełny. Daje oba kierunki porównania z czynnikiem
  `exp(104000)` i właściwe ścisłe znaki na regularnym
  uporządkowanym wektorze węzłów.
  [LimitTwoActualSignedCube](../Nuttall/LimitTwoActualSignedCube.lean)
  przenosi to na rzeczywiste podpisane gęstości i masy.
  Permutacja nadaje ten sam znak obu wyznacznikom;
  na przekątnej obie gęstości są dokładnie zerowe.
  Dodatnie węzły i ściany kostki są zerowej miary,
  a masa obu rodzin na kostce jest ściśle dodatnia.
  Po dodaniu obu ogonów otrzymano rzeczywisty transfer
  zorientowanych ilorazów kofaktorów z mnożnikiem
  `4*exp(104000)^2`, bez zastępowania mas podpisanych
  masami bezwzględnymi poza kostką. Dotyczy dokładnej
  skali odwracanej kolumny (m.in. `n+2=r=a+1`),
  nie jeszcze wszystkich wyrazów (7.4) ani skalaru.
  Wspólny build nowych i uogólnionych starych celów:
  3950 zadań, w raportach wyłącznie standardowe aksjomaty.
  [LimitTwoThetaInverseColumnBound](../Nuttall/LimitTwoThetaInverseColumnBound.lean)
  podstawia podpisane ilorazy do wzoru Cramera i
  zweryfikowanej obwiedni modelu. Pełna theta ma teraz
  rzeczywiste ilościowe oszacowanie obu kolumn
  we wzorze (7.4), osobno od skalaru Geronimusa:
  wspólne `A·K^j/j!` dla rozmiarów q i q+1, z
  `A=336 exp(104000)^2 q` i
  `K=4 modeCofactorShapeConst q²/log q`.
  Dla pojedynczej kolumny zakłada się tylko
  nieosobliwość macierzy; dla obu jednocześnie wynika
  ona, wraz z niezerowaniem pierwszych współczynników,
  z RR dla `ψ_(2q)` rzędu `r>q+1` przy `0<t≤T`.
  Weryfikacja: 3954 zadania; użyto istniejącej
  tożsamości `Literature.andreief`, bez nowego aksjomatu.
  [LimitTwoModelCutMoment](../Nuttall/LimitTwoModelCutMoment.lean)
  domyka rzeczywistą modelową ekstrapolację deficytu 1.
  Przy wspólnym modelowym odcięciu `B=log P` część z
  `Y>B` jest dokładnie dodatnim momentem tej samej
  miary o zmiennej `Y∏uᵢ`, po podzieleniu przez
  właściwy iloczyn silni, a mała podpisana część i
  stary niezależny modelowy ogon zachowują porównanie
  z pełną modelową całką z czynnikiem 4. W konsekwencji
  dla `n=P−3,P−2,P−1` rzeczywiste modelowe całki są
  dodatnie, a `I(P−2)^2≤768 I(P−3) I(P−1)` na każdym
  stałym przedziale t. To nie jest twierdzenie o
  modelowej masie na innej kostce pełnej theta.
  [LimitTwoModelConsecutiveTail](../Nuttall/LimitTwoModelConsecutiveTail.lean)
  daje osobno modelowy ogon dla pełnej **kolejnej** rodziny
  w krytycznym mianowniku przy `g=0`, na tej samej
  oryginalnej kostce z parametrem r. Faktycznej
  liczby kolumn nie zwiększono; dodatkowy element
  z rozwinięcia Laplace'a ma dokładnie zerowy współczynnik.
  Dla licznika deficytu 1 (`m=2P−1`) ostatni blok ma
  `g=m−P−k=−1` przy `k=P`, podczas gdy osłona przesunięć
  w (3.4) zakłada `g≥0`. Zamiast jej rozszerzać bez dowodu,
  wystarczy jednostronna ekstrapolacja §6:
  `H(P,2P−1) H(P,2P+1) ≤ H(P,2P)^2`.
  [LimitTwoRRExtrapolation](../Nuttall/LimitTwoRRExtrapolation.lean)
  stosuje dodatniość wewnętrznego minoru rozmiaru P−1 oraz
  nieujemność zewnętrznego rozmiaru P+1 pod RR. Nie używa
  dodatniości celu w 2P−1 do uzyskania tej nierówności;
  po podzieleniu przez dodatni minor w 2P+1 daje tylko
  górną osłonę. Znak pełnego licznika potrzebny do modułu
  ilorazu ma niezależnie wynikać z założonego RR.
  [LimitTwoThetaScalarDenominators](../Nuttall/LimitTwoThetaScalarDenominators.lean)
  domyka to zestawienie dla prawdziwych całek. Oba
  mianowniki (poziomy 2P i 2P+1) są dodatnie i
  dwustronnie porównywalne czynnikiem K = 2 exp(104000).
  Drugi jest dokładnie tym samym kofaktorem z inną
  numeracją kolumn, bez zmiany poziomu całkowania.
  W 2P−1 dostajemy jednostronne pełne/model ≤768 K³
  dla RR funkcji ψ_(2P−1) rzędu większego niż P oraz
  0<t≤T. Nie jest to porównanie dwustronne.
  [LimitTwoGeronimusHankelProduct](../Nuttall/LimitTwoGeronimusHankelProduct.lean)
  rozkłada moduł skalaru razy c₀ dokładnie na dwa
  ilorazy determinantów, a [LimitTwoFirstModeScalar](../Nuttall/LimitTwoFirstModeScalar.lean)
  dowodzi dla modelowego iloczynu granicy
  336 modeCofactorShapeConst q³/log q.
  Weryfikacja: 3966 zadań w kopii testowej, standardowe
  aksjomaty i istniejąca tożsamość Andréiefa.
  [LimitTwoThetaScalarBound](../Nuttall/LimitTwoThetaScalarBound.lean)
  składa dokładnie cztery fizyczne bloki: (q+1,2q+1),
  (q,2q+1), (q−1,2q) oraz (q,2q), gdzie drugi indeks
  to poziom całkowania. Znak niskiego licznika pochodzi
  osobno z RR. Moduł pełnego iloczynu jest najwyżej
  768 K⁶ razy modelowy. Po połączeniu z obiema prawdziwymi
  kolumnami Cramera Lean dowodzi (7.4) dla pełnej theta:
  E ≤ q³, skala 8 modeCofactorShapeConst q²/log q,
  dostatecznie duże q jednostajnie dla 0<t≤T, pod RR
  funkcji ψ_(2q) rzędu r>q+1. Nie założono modelowej
  obwiedni dla pełnej theta ani nie zmieniono poziomu.
- **§4.2, odwrotne momenty jednej współrzędnej na kostce.**
  [LimitTwoInverseMomentReference](../Nuttall/LimitTwoInverseMomentReference.lean)
  liczy dokładny koszt jednej obciętej osobliwości logarytmicznej.
  Styczna do funkcji wykładniczej daje dolną masę referencyjną
  z kosztem stałym na zamrożony węzeł, bez założenia o odstępach.
  Oba czynniki Vandermonde’a używają tej samej normalizacji w
  liczniku i mianowniku. Jeden wybór δ daje nierówność dla k-tego
  odwrotnego momentu, również po dołączeniu czynnika gamma przez
  (4.3). Dla `U=log(q/X)/4` otrzymujemy jawną granicę
  `4 · (δ log(q)/8)⁻ᵏ` pod warunkami rozmiaru z twierdzenia.
  To nierówność całek na przekroju, jednostajna w zamrożonych
  węzłach. [LimitTwoInverseMomentTonelli](../Nuttall/LimitTwoInverseMomentTonelli.lean)
  przenosi ją na pełną kostkę dla tej gęstości gamma: rozkłada
  oba wyznaczniki i czynnik gamma po dowolnej współrzędnej,
  nawet jeśli masa przekroju jest zerowa. Daje granicę dla
  sumy odwrotnych kwadratów (§8) i dla iloczynów po różnych
  indeksach z czynnikiem dwumianowym po zsumowaniu (§5).
  Lean potwierdza skończoność masy i nie zakłada całkowalności
  liczników z góry. Pozostaje połączenie z całką wyznacznika.
- **§8.2, czynnik gamma.** [LimitTwoGammaCurvature](../Nuttall/LimitTwoGammaCurvature.lean)
  identyfikuje znormalizowany czynnik G w (4.1) bez dzielenia przez
  wyznacznik Vandermonde’a. Pierwsze dwie pochodne wspólnego
  przesunięcia węzłów to sumy całek po usunięciu jednego albo dwóch
  czynników przy tym samym wykładniku. Na jawnym oknie odcięcia
  dostajemy `|D² log G| ≤ 12 p²/(L−B)²`, w szczególności ≤192 dla
  `m=2q`, `q≥3`, `p≤q+1` i pod podanymi warunkami na B.
  Nie jest to oszacowanie drugiej pochodnej logarytmu całej całki
  centralnej ani jej ogona.
- **§8, dokładna tożsamość Toda.**
  [LimitTwoTodaJetDerivatives](../Nuttall/LimitTwoTodaJetDerivatives.lean)
  oblicza dwie pochodne dokładnie: najpierw wymiana
  ostatniej kolumny, potem ostatniego wiersza, bo
  inne składniki znikają przez powtórzenie kolumny
  lub wiersza. [LimitTwoTodaJetCondensation](../Nuttall/LimitTwoTodaJetCondensation.lean)
  używa już zweryfikowanego Desnanota–Jacobiego.
  [LimitTwoSignedToda](../Nuttall/LimitTwoSignedToda.lean)
  daje λ=−(log P)″ z właściwą orientacją i wymaga
  dodatniego P przed przejściem do logarytmu. Dla
  pełnej theta w założonym zakresie ścisły znak i
  niezerowanie wynikają z RR na rzeczywistym poziomie m.
  Wykazano też gładkość wszystkich całek pierwszego modu.
  Build 3723 zadania, tylko standardowe aksjomaty.
  Nie jest to jeszcze ilościowa osłona (8.1).
  [LimitTwoTodaFullMassCurvature](../Nuttall/LimitTwoTodaFullMassCurvature.lean)
  wiąże dokładnie krzywiznę fizycznego podpisanego
  Wrońskianu pierwszego modu z jego pełną masą.
  Podstawienie wcześniejszej jawnej względnej osłony
  ogona ε = K/D₀ i ograniczenia M dla obu centralnych
  ilorazów pochodnych daje błąd krzywizny
  2ε(1+M)(2+3M), oraz dodatni pełny Wrońskian modelu,
  przy ε≤1/2. [LimitTwoTodaTailAsymptotic](../Nuttall/LimitTwoTodaTailAsymptotic.lean)
  dowodzi ε≤exp(−q⁴) przy B=log q. Wstawiono
  rzeczywiste hipotezy odcięcia: masa ogona i obie
  jej pochodne mają ten wspólny względny błąd
  względem dodatniej masy Z_c na 0<t≤T, przy 2q
  całkowaniach i wszystkich rozmiarach do q+1.
  W szczególności podpisany pełny Wrońskian modelu
  jest dodatni bez RR. Pozostaje jawna jednostajna
  osłona M oraz porównanie z całą theta. Build 3733;
  użyto wcześniejszej tożsamości Andréiefa.
- **§8.2, przeniesienie punktowej krzywizny na całkę.**
  [LimitTwoTodaCurvatureIntegral](../Nuttall/LimitTwoTodaCurvatureIntegral.lean)
  dowodzi dolnego oszacowania drugiej pochodnej logarytmu
  masy z użyciem dopełnienia kwadratu. Na poziomie gęstości
  stosuje F″ ≥ 2μF′ − μ²F − w F i wybiera μ = Z′/Z
  dopiero po całkowaniu. Obejmuje również węzły z F=F′=0
  i F″≥0 i nie wymaga osobnej całkowalności kwadratu F′/F.
  [LimitTwoTodaPointCurvature](../Nuttall/LimitTwoTodaPointCurvature.lean)
  rozdziela punktowo potęgi i współczynnik gamma; przy
  dodatnich przesuniętych węzłach uᵢ osłania ujemną
  krzywiznę przez n Σuᵢ⁻² + 192.
  [LimitTwoTodaCentralNodeCurvature](../Nuttall/LimitTwoTodaCentralNodeCurvature.lean)
  wyprowadza dokładną gęstość po całce gamma na
  fizycznych węzłach s, bez dzielenia przez
  Vandermonde i z zachowaniem właściwego znaku
  przesunięcia. [LimitTwoTodaInverseMomentReal](../Nuttall/LimitTwoTodaInverseMomentReal.lean)
  przenosi oszacowanie Tonellego z rozszerzonych
  liczb rzeczywistych do rzeczywistej całkowalnej
  gęstości, a [LimitTwoTodaCentralInverseMoment](../Nuttall/LimitTwoTodaCentralInverseMoment.lean)
  daje to samo ważone oszacowanie dla fizycznej
  masy Z_c, z tym samym dodatnim prefaktorem w obu
  całkach. Tu sprawdzono także dokładne zerowanie masy
  poza przesuniętym obszarem. Build 2889 zadań,
  tylko standardowe aksjomaty.
  [LimitTwoTodaCentralNodeJets](../Nuttall/LimitTwoTodaCentralNodeJets.lean)
  dowodzi istnienia i łącznej ciągłości dwóch pochodnych
  fizycznej gęstości także na jej ruchomych ścianach.
  [LimitTwoTodaCentralDerivatives](../Nuttall/LimitTwoTodaCentralDerivatives.lean)
  wykonuje dwukrotne różniczkowanie pod całką, po czym
  składa pełne centralne (8.2), kontrolując osobno
  zera prefaktora i węzły poza nośnikiem; ściany
  równości mają zerową miarę. [LimitTwoTodaCentralScale](../Nuttall/LimitTwoTodaCentralScale.lean)
  następnie ustala wspólne B=log q, niezależne od t,
  i daje −(log Z_c)″ ≤ C q²/log²q jednostajnie dla
  0<t≤T i wszystkich rozmiarów od 1 do q+1, bez RR.
  Build 2892 zadania, tylko standardowe aksjomaty.
  To oszacowanie dotyczy centralnej masy pierwszego
  modelu; pełna masa z ogonem i pełna theta osobno.
- **§8, ogon po przesunięciu współrzędnych.**
  [LimitTwoTodaTailDerivative](../Nuttall/LimitTwoTodaTailDerivative.lean)
  sprawdza pierwsze dwie pochodne czynnika
  `(sᵢ−t)₊^(L−1)(Y−sᵢ+t)`, również na ruchomej granicy. Daje jedną
  całkowalną obwiednię dla wartości i dwóch pochodnych gęstości wraz
  z jawnym oszacowaniem jej całki poza kostką. Granicę stosuje także
  bezpośrednio do całki ogonowej w ustalonych współrzędnych i jej
  dwóch pochodnych. Jest też oddzielny lemat przenoszący względne
  błędy masy i pochodnych na drugą pochodną logarytmu.
  [LimitTwoTodaCentralMass](../Nuttall/LimitTwoTodaCentralMass.lean)
  przekształca centralną całkę iterowaną przez przesunięcie
  `sᵢ=uᵢ+t` i całkowanie po Y w dokładnie tę samą masę kostki,
  co w (4.2), z jawnym czynnikiem wykładniczym i dzielnikiem
  `(n+p)!`. Pudełko o rozdzielonych współrzędnych daje
  `exp(-6-pXe^8) · (2p)^(-p²) / (2(n+p)!)` jako dodatnie
  dolne ograniczenie dla `p,n>0`, `t≥0`, `2≤B-t` i pod
  jawnym ograniczeniem odcięcia, gdzie `X=π exp(4t)`.
  Wartość ogona i jego dwie pochodne podzielone przez masę
  centralną mają wspólną, jawną granicę. Pozostają przejście
  od całek do faktycznego wyznacznika, podstawienie odcięcia
  z preprintu do oszacowania względnego i pełna krzywizna Toda.
  [LimitTwoTodaFullMass](../Nuttall/LimitTwoTodaFullMass.lean)
  sprawdza całkowalność na całej dziedzinie, stosuje Fubiniego
  i rozkłada tę samą całkę dokładnie na sprawdzoną część centralną
  i ogon. [LimitTwoTodaFirstIntegrand](../Nuttall/LimitTwoTodaFirstIntegrand.lean)
  utożsamia iloczyn dwóch wyznaczników rozdzielonego integrandu
  pierwszego modu z pełną masą po całkowaniu, z dodatnim
  czynnikiem `4^d π^(p+d) ∏ⱼ 1/(n+j)!` dla `d=∑ⱼ j`.
  Tożsamość działa również przy kolizjach węzłów.
  [LimitTwoTodaFirstAndreief](../Nuttall/LimitTwoTodaFirstAndreief.lean)
  sprawdza całkowalność wszystkich par i przenosi tę samą
  normalizację na wyznacznik rozdzielonych momentów pierwszego
  modu (z czynnikiem `p!` po stronie wyznacznika). Korzysta
  z istniejącej tożsamości `Literature.andreief`.
  [LimitTwoFirstModeJetParts](../Nuttall/LimitTwoFirstModeJetParts.lean)
  zachowuje niezerowy wyraz brzegowy wagi `R₀(u)=1−u`; dwa przypadki
  narożne dają dokładnie `2 I Φ₁` i `2 Φ₁`.
  [LimitTwoFirstModeTailMoment](../Nuttall/LimitTwoFirstModeTailMoment.lean)
  utożsamia wszystkie wpisy z faktycznymi iterowanymi całkami pierwszego modu.
  [LimitTwoFirstModeHankel](../Nuttall/LimitTwoFirstModeHankel.lean)
  daje (4.1) dla rzeczywistego wrońskianu modelu, pod technicznym
  warunkiem `m−p−1>2` i przy `m≥2(p−1)`, w tym dla potrzebnych
  stałych deficytów 1 i 2. Przenosi też jawne oszacowanie względnego
  ogona na faktyczny wrońskian przy warunkach odcięcia.
  Dowody wpisów mają tylko standardowe aksjomaty; przejście do całki
  wyznacznika dziedziczy wyłącznie istniejący `Literature.andreief`.
  Sprawdzono cel `lake build Nuttall.LimitTwoFirstModeHankel`
  w tej samej kopii z zawężonymi importami dwóch zależności W5.
  Nie jest to jeszcze porównanie kofaktorów pełnej theta ani (7.4).
- **§9.** [LimitTwoSpectralStrip](../Nuttall/LimitTwoSpectralStrip.lean) dowodzi pasa
  |Im ρ|≤2R z równania wektora własnego dla rzeczywistej przekątnej
  i co najwyżej dwóch wyrazów pozaprzekątniowych w każdym wierszu,
  o modułach ≤R. Nie zakłada normalności ani ograniczenia przekątnej.
  Nie jest to jeszcze identyfikacja wielomianu charakterystycznego
  ani oszacowanie normy euklidesowej resolwenty z (9.1).

- **§9, budżet Jensena przy jednym progu.**
  [LimitTwoJensenBudget](../Nuttall/LimitTwoJensenBudget.lean) stosuje
  wzór Jensena na dyskach o promieniach 1/x i 2/x, a następnie
  ogranicza sumę obciętych modułów przez `q*x/a + N(x)`.
  [LimitTwoReciprocalDivisor](../Nuttall/LimitTwoReciprocalDivisor.lean)
  utożsamia dywizor iloczynu odwrotnego z dokładną licznością N(x)
  z krotnościami, również na brzegu dysku, i eliminuje osobną
  hipotezę o liczności w zastosowaniu Jensena do tego iloczynu.
  Pozostaje podstawić wielomian z §7 wraz z jego oszacowaniem
  współczynników i wyprowadzić granicę asymptotyczną.

- **§10, skończone sumy wykładnicze.**
  [LimitTwoExpTails](../Nuttall/LimitTwoExpTails.lean) daje
  granicę `C E K^a/a! · exp(2√(K L))` dla części całkowej
  pod jawnymi oszacowaniami współczynników i iterowanych całek.
  Dla ogona szeregu od `J` daje `exp(J − J log(J/U))`
  przy `0 < U ≤ J`.
  [LimitTwoIntegratedThetaBound](../Nuttall/LimitTwoIntegratedThetaBound.lean)
  dowodzi `|ψ_k(t)| ≤ 64 (log q)^k/k!` dla `t ≥ 0`,
  `1 ≤ k ≤ q` i `log q ≥ 1`, a następnie podstawia tę granicę
  do skończonego oszacowania części całkowej.
  [LimitTwoActualIntegratedCorrection](../Nuttall/LimitTwoActualIntegratedCorrection.lean)
  identyfikuje rzeczywiste wyrazy całkowe przez k=l−a>0
  (l=a pozostaje po stronie pochodnych) i podstawia
  obwiednię (7.4) pod dokładnie tym samym RR funkcji
  ψ_(2q) rzędu r>q+1, dla 0<t≤T.
  [LimitTwoIntegratedScales](../Nuttall/LimitTwoIntegratedScales.lean)
  wraz z tym podstawieniem daje (10.1) w postaci
  jawnej osłony (A_a \exp(-q\sqrt{\log\log q}/8))
  dla sumy modułów wszystkich wyrazów całkowych,
  przy dokładnej podłodze a z rękopisu i dostatecznie
  dużym q. Stała 1/8 nie jest ostra i wystarcza do
  asymptotycznego pominięcia tej części. Sprawdzenie:
  4001 zadań, bez nowych aksjomatów.
  [LimitTwoAllModeCauchy](../Nuttall/LimitTwoAllModeCauchy.lean)
  na stałym wewnętrznym okręgu daje bezwzględną osłonę
  sumy po wszystkich modach, również dla pochodnej
  rzędu zero. [LimitTwoDifferentialTailBudget](../Nuttall/LimitTwoDifferentialTailBudget.lean)
  rozcina iloraz silni przy l=B+v: pierwsze B czynników
  daje potęgę, a pozostałe czynniki drugą silnię v!;
  osłona sumy wykorzystuje szereg kwadratów.
  [LimitTwoDifferentialTailScales](../Nuttall/LimitTwoDifferentialTailScales.lean)
  kontroluje obie dokładne podłogi i granice pozostałych czynników.
  [LimitTwoActualDifferentialTail](../Nuttall/LimitTwoActualDifferentialTail.lean)
  podstawia rzeczywiste współczynniki (7.4) i daje pełne
  oszacowanie potrzebne w (10.2) w jawnej, nieostrej postaci
  Aₐ exp(−q/16) dla sumy modułów wszystkich odrzuconych
  wyrazów B<l≤a, wliczając poszczególne bliskie mody.
  Zakres: stały przedział [t₀,T] z t₀>0 i RR dla ψ_(2q)
  rzędu r>q+1. To nie jest oszacowanie głównego wkładu
  bliskich modów z zachowanymi l≤B. Build 4000 zadań.

- **§10.3–10.4, sumowanie dalekich modów.**
  [LimitTwoFarModeSum](../Nuttall/LimitTwoFarModeSum.lean) stosuje
  istniejące sumowanie theta przy skali `X_j/h`: pod punktowymi
  hipotezami otrzymuje czynnik `h²√h` przy wspólnej majorancie.
  Sprawdza zachowanie dalekości z progiem δ/2 po zmianie rzędu
  oraz końcowe skończone oszacowanie wykładnicze.
  [LimitTwoFarModeCauchy](../Nuttall/LimitTwoFarModeCauchy.lean) wykorzystuje
  rzeczywiste oszacowania z dwóch okręgów do ograniczenia sumy
  modułów współczynników Cauchy'ego. Następnie
  [LimitTwoFarModeDerivatives](../Nuttall/LimitTwoFarModeDerivatives.lean)
  przelicza współczynniki na pochodne `W5.phiSummand`.
  Deklaracja `exists_far_theta_derivative_abs_tsum_le` dowodzi (10.3):
  dla każdego ustalonego rzeczywistego przedziału domkniętego i δ > 0
  istnieją stałe C, γ > 0, wspólne dla wszystkich t w przedziale
  i wszystkich h ≥ 1. Suma bezwzględnych pochodnych modów o
  `|log(Xⱼ/(h·2/π))| ≥ δ` jest zbieżna i nie przekracza
  `C h²√h · h! (π/8)⁻ʰ exp(−γh)`. Granice obejmują równość z δ.
  Weryfikacja: `lake build Nuttall.LimitTwoFarModeCauchy` na zwykłym
  checkoutcie; `lake build Nuttall.LimitTwoFarModeDerivatives` na kopii
  z zawężonymi importami mathlib w `W5.Statement` i
  `W5.SingleSummandCalculus` (bez zmian deklaracji). Oba nowe pliki były
  identyczne z wersją publikowaną. Nie uruchomiono pełnego `lake build Nuttall`.
  [LimitTwoFarModeWeighted](../Nuttall/LimitTwoFarModeWeighted.lean)
  przenosi maskę dalekich modów z a na h = a−l, kontroluje iloraz
  silni i sumuje współczynniki z obwiednią `E Kˡ/l!`. Dostaje jawny
  czynnik `exp(−γ(a−B) + 2 r₀ K/a)` przy
  `C E a²√a · a! r₀⁻ᵃ`. [LimitTwoFarModeScales](../Nuttall/LimitTwoFarModeScales.lean)
  weryfikuje progi dla dokładnych podłóg
  `a = ⌊q/√log log q⌋`, `B = ⌊a/√log log q⌋` i skal
  `E ≤ qᵉ`, `K ≤ k q²/log q`. Wynik
  `exists_eventually_far_theta_weighted_sum_le_exp_decay` daje już
  `C Aₐ exp(−ηa)` zarówno dla sumy modułów, jak i dla modułu
  rzeczywistej sumy ze znakami, jednostajnie w t i dopuszczalnych
  współczynnikach. [LimitTwoThetaActualFarModes](../Nuttall/LimitTwoThetaActualFarModes.lean)
  podstawia sprawdzoną obwiednię (7.4) dla dokładnych
  rzeczywistych współczynników pełnej theta. Wyraz l=0
  ma współczynnik 1, a dla l≥1 jest to (−1)^(l+1)c_(l−1).
  Maska dalekości pozostaje przy pierwotnym rzędzie a,
  także przy różniczkowaniu rzędu a−l. (10.4) obejmuje
  wszystkie zachowane l≤B, zarówno sumę modułów, jak
  i rzeczywistą sumę ze znakiem. Działa pod RR dla
  ψ_(2q) rzędu r>q+1, na dowolnym stałym [t₀,T] z t₀>0;
  nie rozstrzyga t=0 ani bliskich modów. Złożony build
  w kopii testowej: 3994 zadania, istniejąca tożsamość
  Andréiefa i standardowe aksjomaty, bez nowych aksjomatów.

- **§11, pionowe oszacowanie i czynnik gamma.**
  [LimitTwoMellinGamma](../Nuttall/LimitTwoMellinGamma.lean) dowodzi
  z całki Eulera i rekurencji granicy
  `|Im s|^N ‖Γ(s)‖ ≤ Γ(Re s + N)` dla `Re s > 0` i każdego
  ustalonego N. Sprawdza też mnożnik całkowania `−1/z` na
  półpłaszczyźnie `Re z < 0` oraz dokładny czynnik gamma po
  podstawieniu do całki pojedynczej składowej.
  [LimitTwoMellinMode](../Nuttall/LimitTwoMellinMode.lean) wykonuje
  podstawienie dla rzeczywistej `W5.phiSummand`, dowodzi zbieżności
  dla `Re z < 5` oraz daje inwersję pojedynczej składowej, gdy
  współczynnik jest bezwzględnie całkowalny na prostej pionowej.
  [LimitTwoMellinVertical](../Nuttall/LimitTwoMellinVertical.lean)
  dowodzi pionowej całkowalności na każdej ustalonej prostej
  `Re z = σ < 5` przez majorantę `C/(1+y²)`, domykając
  inwersję dla rzeczywistej pojedynczej składowej.
  Pozostają ważone oszacowania i przejście inwersji na operator
  z (11.1) oraz asymptotyka przy rosnącym rzędzie.

- **§11, siodło na dodatniej osi urojonej.**
  [LimitTwoSaddleAxis](../Nuttall/LimitTwoSaddleAxis.lean) rozdziela
  część rzeczywistą i urojoną znormalizowanej pochodnej fazy.
  Część urojona nie zależy od przesunięcia x. Przy przeciwnych
  znakach na końcach i dodatniej pochodnej skalarnej reszty
  istnieje dokładnie jedna para (y,x) spełniająca równanie siodła.
  Nadal trzeba sprawdzić hipotezy dla rzeczywistej poprawki Mellina,
  rodzinę siodeł poza osią, deformację konturu i jednostajny błąd.

- **§12, liczba zer przy względnej dominacji fazy.**
  [LimitTwoPhaseCounting](../Nuttall/LimitTwoPhaseCounting.lean)
  daje względną obwiednię kwadratową dla sąsiedniego modu pod
  jawnymi hipotezami Taylora, skończoną sumę geometryczną,
  ścisły znak na kolejnych wielokrotnościach π oraz różne zera
  między nimi. Utrata przez zaokrąglenia wynosi najwyżej dwa
  zera na okno; suma wag harmonicznych ≥15 i liczba okien <a/4
  dają więcej niż a uporządkowanych dodatnich zer.
  [LimitTwoPhaseWindowGeometry](../Nuttall/LimitTwoPhaseWindowGeometry.lean)
  dowodzi rozłączności okien logarytmicznych, dolnego przyrostu
  fazy z granic pochodnych i wykluczenia słabego RR po podstawieniu
  sprawdzonego limitu zer z §2. Oba warunki liczbowe są sprawdzone
  dla bloku od `⌈η e^(−20) √a⌉` do `⌊η √a⌋` pod trzema
  jawnymi progami na rozmiar a. Względne oszacowanie błędu
  rzeczywistej funkcji oraz pozostałe założenia siodłowe nadal
  trzeba wykazać w §§10–12.

- [LimitTwoTodaFirstModelBound](../Nuttall/LimitTwoTodaFirstModelBound.lean)
  zamyka rzeczywiste modelowe (8.1) po \(2q\) całkowaniach,
  jednostajnie dla \(1\le j\le q\) i \(0<t\le T\), bez hipotezy RR.
  Delecje jednego i dwóch czynników gamma dają względne granice
  odpowiednio 12 i 48. Cauchy–Schwarz sprowadza kwadrat sumy
  odwrotności do istniejącego ważonego momentu odwrotnych
  kwadratów. Obie względne pochodne centralne mają jedno
  oszacowanie \(Dq^4\); po uwzględnieniu ogona \(e^{-q^4}\)
  błąd pełnej krzywizny jest najwyżej 1. Dokładna Toda używa
  dodatnich podpisanych wyznaczników pierwszego modelu, także
  tego o rozmiarze \(q+1\). To nie jest porównanie pełnej theta.

- [LimitTwoTodaThetaBound](../Nuttall/LimitTwoTodaThetaBound.lean)
  zamyka pełne (8.1) przy przesłance RR na poziomie (2q)
  i rzędzie (r>q+1), jednostajnie dla (1\le j\le q) i
  (0<t\le T). Dla dodatnich rzędów do (q) obie rodziny
  mają tę samą podpisaną kostkę i osobno kontrolowane ogony;
  rząd zero jest dokładnie jeden. Dla licznika rzędu (q+1)
  użyto dwukrokowej wklęsłości (6.1) i wypukłości dodatnich
  momentów modelu na wspólnym obcięciu. Najniższy moment
  to (\Psi_0), a nie (\Psi_1): osobny most dla kolejnych
  kolumn uwzględnia to dokładnie przed odejmowaniem indeksów.
  Pełnego niskiego wyznacznika nie utożsamiano z kofaktorem
  z dodatnim poziomem minimalnym. Dodatniość przy deficycie 2
  wynika z jawnej przesłanki RR, nie z porównania z modelem.

- [LimitTwoNumericalRange](../Nuttall/LimitTwoNumericalRange.lean)
  i [LimitTwoThetaJacobi](../Nuttall/LimitTwoThetaJacobi.lean)
  dowodzą pasma oraz (9.1) dla rzeczywistej macierzy Jacobi
  z współczynnikami Toda. Norma euklidesowa części
  pozadiagonalnej nie przekracza \(2R\): w każdym wierszu
  i kolumnie są najwyżej dwa odpowiednie wpisy. Część
  urojona formy kwadratowej daje odwracalność oraz oszacowanie
  normy resolwenty bez założenia normalności. Przy RR na
  poziomie \(2q\) można wziąć \(R=Cq/\log q\).
  Tożsamość z właściwym symbolem podaje osobny argument poniżej.

- [LimitTwoMellinFrozenSymbol](../Nuttall/LimitTwoMellinFrozenSymbol.lean)
  daje dokładne (11.1) dla każdego dodatniego modu i ustalonej
  prostej pionowej o ujemnej części rzeczywistej. Zanik gamma
  daje bezwzględną całkowalność po wstawieniu dowolnej ustalonej
  potęgi. Rzeczywista pochodna odpowiada mnożnikowi \(z\),
  a całkowanie ogonowe mnożnikowi \(-1/z\), również po
  dowolnej ustalonej liczbie powtórzeń. Użyto rzeczywistych
  współczynników zadania; pełna suma to dokładnie symbol
  monicznego operatora Wrońskiego po podzieleniu przez \(z^q\).
  Maskę bliskich modów nakłada się dopiero w punkcie ewaluacji
  z oryginalnym indeksem \(a\), więc nie jest różniczkowana.
  To nie jest oszacowanie jednostajne ruchomego siodła ani dowód znaku.

- [LimitTwoJacobiSymbol](../Nuttall/LimitTwoJacobiSymbol.lean)
  łączy (9.1) z dokładnym symbolem występującym w (11.1).
  Moniczne wielomiany momentowe spełniają trójwyrazową
  rekurencję z ilorazem rzeczywistych podpisanych
  wyznaczników. Rozwinięcie Laplace'a daje tę samą rekurencję
  dla wielomianu charakterystycznego macierzy Jacobi, z plusem
  przy \(\lambda_j\). Ostatni współczynnik Cramera jest
  pochodną logarytmiczną właściwego wyznacznika. Zatem pas
  pierwiastków dotyczy rzeczywistej amplitudy Mellina, a nie
  tylko osobno zdefiniowanej macierzy.

- [LimitTwoJacobiMixedSlope](../Nuttall/LimitTwoJacobiMixedSlope.lean)
  domyka (9.5). Po różniczkowaniu rzeczywistego układu
  Wrońskiego pozostaje tylko ostatni wiersz; odpowiada on
  dokładnie dodatniemu podpisanemu czynnikowi Toda i
  monicznemu wielomianowi niższego rzędu. Kofaktor daje
  ostatni wpis resolwenty tej samej macierzy z poziomu
  \(2q\). Na kole Cauchy'ego w zmiennej skalowanej dowolna
  ustalona pochodna logarytmicznego nachylenia w czasie
  jest ograniczona przez \(D_k a/\log q\), jednostajnie na
  dowolnej ustalonej dodatniej odległości od osi rzeczywistej
  i dla \(0<t\le T\). Nie trzeba wybierać globalnej gałęzi
  logarytmu, bo nachylenie jest zapisane jako iloraz.

- [LimitTwoJacobiRootCount](../Nuttall/LimitTwoJacobiRootCount.lean)
  daje ilościowe liczenie pierwiastków z (9.2), z krotnościami,
  dla rzeczywistego symbolu przy RR na poziomie \(2q\).
  Na dodatniej osi urojonej iloczyn definiuje budżet
  \(\log|\psi(ix)|\). Dla \(x\ge8R\) każdy pierwiastek z pasa
  \(|\operatorname{Im}\rho|\le2R\) wnosi co najmniej \(-4R/x\),
  a \(|\rho|\ge x\) dodatkowo wnosi \(\log(3/2)/2\).
  Sumowanie zachowuje krotności i obejmuje także pierwiastki
  równe zeru. Górna osłona z (7.4) daje
  \(\tfrac12\log(3/2)N_q(x;t)\le3\log q+Dq^2/(x\log q)\).
- [LimitTwoJacobiRootMass](../Nuttall/LimitTwoJacobiRootMass.lean)
  domyka potrzebny wniosek \(M_q=o(a)\) z (9.2) przy tym samym RR.
  Używa jednego progu \(x=q/\sqrt{\log q}\) i
  \(M_q\le qx/a+N_q(x;t)\), bez całkowania funkcji liczącej.
  Wersja Lean nie potrzebuje ostrzejszej szybkości z tekstu.
- [LimitTwoJacobiLog](../Nuttall/LimitTwoJacobiLog.lean)
  domyka (9.3). Po każdej stronie pasa wybrano logarytm
  jako sumę różnic logarytmów głównych przesuniętego i
  bazowego argumentu. Jego eksponenta jest dokładnie
  rzeczywistym symbolem, także po przejściu fazy przez cięcie
  głównego logarytmu całego iloczynu. Każda ustalona dodatnia
  pochodna względem skalowanej zmiennej ma osłonę
  \(D_kM_q=o(a)\).
- [LimitTwoJacobiAxis](../Nuttall/LimitTwoJacobiAxis.lean)
  sprawdza obie osłony na dodatniej osi urojonej z (9.4).
  W fazie chodzi o część urojoną wybranej sumy logarytmów,
  bez redukcji modulo \(2\pi\); zachowuje osłonę \(D_vM_q\).
  Moduł ma dolną osłonę \(\exp(-4qR_q/(av))\)
  i górną \(E_q\exp(K_q/(av))\).
- [LimitTwoJacobiLogContinuity](../Nuttall/LimitTwoJacobiLogContinuity.lean)
  dowodzi ciągłości względem czasu tej samej kanonicznej gałęzi
  z (9.4). Jej wartość jest całką z radialnego ilorazu
  pochodnej i wielomianu z rzeczywistymi współczynnikami
  Cramera. Na zwartym promieniu i lokalnie zwartym przedziale
  czasu zachodzi wspólna dominacja; nie zakładamy etykiet
  pierwiastków ani ich prostoty.
- [LimitTwoJacobiCanonicalTime](../Nuttall/LimitTwoJacobiCanonicalTime.lean)
  identyfikuje iloraz z (9.5) z rzeczywistą pochodną w czasie
  wybranej gałęzi. Lokalnie różnica ciągłego logarytmu mieści
  się w pasie logarytmu głównego, więc nie ma skoku o okres.

- [LimitTwoMellinPhase](../Nuttall/LimitTwoMellinPhase.lean)
  sprawdza dokładną zgodność niezaburzonej fazy z §11,
  jej pochodne w obu zmiennych, siodło \(z_+=8i/\pi\),
  jawny niezerowy hesjan oraz ścisłe maksimum na dodatniej
  osi urojonej.
- [LimitTwoMellinActualSaddle](../Nuttall/LimitTwoMellinActualSaddle.lean)
  dowodzi pierwszego kroku (11.2) dla rzeczywistego pełnego
  symbolu: po małym zaburzeniu istnieje dokładnie jedno górne
  siodło we wspólnym dysku. Metoda kontrakcji daje osłonę
  przesunięcia \(D(|x|+M_q/a)\) jednostajnie dla \(0<t\le T\)
  przy RR na poziomie \(2q\). Nie wyprowadzono jeszcze
  własności maksimum w \(x\), jego pochodnej po \(t\),
  ani asymptotyki całki.

- [LimitTwoGammaSectorStirling](../Nuttall/LimitTwoGammaSectorStirling.lean)
  sprawdza zespolonego Stirlinga potrzebnego do (11.3).
  Dla \(w\ne0\), \(0<\eta\le1\) i
  \((2\eta-1)|w|\le \operatorname{Re}w\) dowodzi
  \(\Gamma(w)=\sqrt{2\pi}\exp((w-\tfrac12)\log w-w+E(w))\)
  z rzeczywistą osłoną \(|E(w)|\le(8\eta|w|)^{-1}\).
  Błąd wynika z dokładnej zespolonej tożsamości trapezowej,
  sumowanej po kolejnych odcinkach w iloczynie
  Gaussa; nie zakładano globalnego logarytmu funkcji Gamma.
- [LimitTwoGammaSectorDeriv](../Nuttall/LimitTwoGammaSectorDeriv.lean)
  dodaje osłony każdej ustalonej pochodnej względnego
  błędu Stirlinga: \(O_{\eta,k}(|w|^{-k-1})\), przez
  elementarną inkluzję dysku w szerszym sektorze i wzór
  Cauchy'ego.
- [LimitTwoMellinContourTail](../Nuttall/LimitTwoMellinContourTail.lean)
  przesuwa dokładną całkę (11.1) na oś urojoną z lewym
  prostokątnym obejściem zera. Wyprowadzono trzy tożsamości
  Cauchy'ego, zanik obu końcowych łączników oraz całkowalność
  obu półprostych. Ten sam wynik obowiązuje dla rzeczywistego
  bliskiego modu z niezmienioną maską i zamrożonymi
  współczynnikami. To przesunięcie dla ustalonych parametrów,
  nie jednostajna asymptotyka siodłowa (11.3).

- [LimitTwoMellinPhaseFactor](../Nuttall/LimitTwoMellinPhaseFactor.lean)
  rozkłada dokładny rzeczywisty integrand bliskiego modu
  na zamrożony symbol w bazowym siodle, zaburzoną fazę oraz
  jawną amplitudę. Przesunięty Stirling (offset \(5/4\)) ma
  kontrolowany błąd i zgodną gałąź logarytmu. Wykładnik
  potęgi \(a\) w całce jest policzony przed zamianą miary
  oraz przed całką Gaussa.
- [LimitTwoGaussianSaddle](../Nuttall/LimitTwoGaussianSaddle.lean)
  sprawdza ogólny lokalny limit Gaussa na pionowej
  prostej po skalowaniu \(u=\sqrt{a}\,y\). Wynik wymaga
  osłony rzeczywistej krzywizny, jednostajnego resztowego
  wyrazu sześciennego i kontroli amplitudy.
- [LimitTwoMellinLocalTaylor](../Nuttall/LimitTwoMellinLocalTaylor.lean)
  dostarcza fazowych przesłanek tego lokalnego limitu:
  dodatniego rzeczywistego hesjanu w zmiennej zespolonej,
  jednostajnego ograniczenia trzeciej pochodnej i
  ujemnej kwadratowej osłony na pionowym odcinku przez
  rzeczywisty punkt stacjonarny blisko górnego siodła.
  Sprawdzono też dokładne sprzężenie górnych i dolnych
  pionowych fragmentów fizycznej całki. Pozostają
  podłączenie amplitudy i osłona pozostałej części konturu.

- [LimitTwoMellinSymbolOffZero](../Nuttall/LimitTwoMellinSymbolOffZero.lean)
  dowodzi, że pełna amplituda symbolu jest z góry
  \(e^{o(a)}\) na całym przeskalowanym obszarze
  oddalonym od zera. W ustalonym punkcie dodatniej
  osi urojonej ma dolną osłonę \(e^{-o(a)}\).
- [LimitTwoMellinAxialGap](../Nuttall/LimitTwoMellinAxialGap.lean)
  sprawdza stały deficyt wykładnika bazowego na całej
  dodatniej półprostej urojonej poza otoczeniem siodła,
  bez odcinania dużych wysokości i niezależnie od \(x\).
  Nie zastępuje to osłony całki po tych częściach konturu.

- [LimitTwoMellinAmplitudeLimit](../Nuttall/LimitTwoMellinAmplitudeLimit.lean)
  podłącza rzeczywistą amplitudę: niezerowa granica przy
  (a	oinfty), (z	o z_+), (x\to0) i jednostajna
  lokalna osłona błędu przesuniętego Stirlinga.
- [LimitTwoMellinLocalGaussian](../Nuttall/LimitTwoMellinLocalGaussian.lean)
  dowodzi jawnej, niezerowej granicy lokalnej całki
  w rzeczywistym górnym punkcie stacjonarnym przy (x\to0).
  Przy fizycznym RR zbieżność hesjanu wynika z osłony masy
  pierwiastków; nie jest oddzielnym założeniem.
- [LimitTwoMellinAxialTail](../Nuttall/LimitTwoMellinAxialTail.lean)
  całkuje ogon na całej dodatniej osi urojonej z pominięciem
  ustalonego otoczenia siodła. Wielomianową osłonę amplitudy
  pochłania całkowalna waga wykładnicza. Ten wynik nie
  nakłada skończonej górnej granicy wysokości.
- [LimitTwoMellinDetourBound](../Nuttall/LimitTwoMellinDetourBound.lean)
  dowodzi ubytku wykładniczego na małym lewym obejściu kwadratowym.
  Oszacowanie dotyczy też całki po trzech odcinkach
  przeskalowanego konturu, nie tylko samej wartości podcałkowej.
- [LimitTwoMellinContour](../Nuttall/LimitTwoMellinContour.lean)
  sprawdza skończone przesunięcie prostokątne poza osią
  rzeczywistą bez ograniczenia jego części rzeczywistej;
  wyklucza bieguny Gamma przez niezerową część urojoną.

- [LimitTwoMellinSaddleError](../Nuttall/LimitTwoMellinSaddleError.lean)
  składa całą rzeczywistą zamrożoną całkę na prostej
  z dwóch sprzężonych pionowych fragmentów i reszty.
  Dla (x) i (z-z_+) w wystarczająco małym stałym
  otoczeniu reszta w przeskalowanej mierze spełnia
  (|E|le C e^{P+a(S_0-kappa)}), gdzie
  (P=(a+3/2)log a+t, S_0=Re S(z_+,0)).
  Obejmuje ruchomy dopełniający ogon osi, oba poziome
  łączniki i kwadratowe obejście; nie korzysta z ich kompensacji.
  Czynnik zmiany miary (a) i faza fragmentów są dokładne.
  To jeszcze nie jest względne (o(1)) rzeczywistego modu.

- [LimitTwoMellinModeAsymptotic](../Nuttall/LimitTwoMellinModeAsymptotic.lean)
  podłącza dokładnie rzeczywisty zamaskowany mod (11.1).
  Dla każdej rodziny z (q	oinfty, x_n(t)	o0),
  rzeczywistym górnym punktem stacjonarnym zbieżnym do (z_+)
  oraz z podanymi fizycznymi hipotezami RR, dostajemy
  znormalizowaną parę sprzężonych wyrazów z jawną niezerową
  stałą Gaussa i addytywnym (o(1)). Osłona błędu zachowuje
  sens, gdy sama para główna dokładnie się znosi; nie jest to
  względny błąd liczony względem cosinusa.
  To postać (11.3) na kurczących się oknach (x_n\to0),
  nie twierdzenie jednostajne na całym stałym zakresie (x).

- [LimitTwoMellinAxialStationary](../Nuttall/LimitTwoMellinAxialStationary.lean)
  dla fizycznego RR dowodzi istnienia i jednoznaczności
  rzeczywistej pary ((y,x)) z (z=iy) blisko (z_+)
  i dokładnym równaniem stacjonarnym. Zarówno (y-y_+),
  jak i (x) są jednostajnie małe dla rosnącego (q).
  Wykorzystano dolną osłonę pochodnej równania
  urojonego w (y), a równanie rzeczywiste rozwiązano
  dokładnie przez liniowy współczynnik (x/4).
  Kolejne trzy moduły identyfikują ten punkt z maksimum.

- [LimitTwoMellinMovingCenter](../Nuttall/LimitTwoMellinMovingCenter.lean)
  daje (O(1/log q)) jako stałą Lipschitza ruchu obu
  rzeczywistych współrzędnych środka w czasie. Osłona pochodzi
  z oszacowania Cauchy'ego zastosowanego do *różnicy czasowej*
  dokładnego logarytmu; nie wymaga zamiany niezweryfikowanych
  pochodnych mieszanych. To słabsza szybkość niż zapisana w
  rękopisie, ale maleje do zera i wystarcza do monotoniczności
  skorygowanej współrzędnej okien.
- [LimitTwoMellinLocalEnvelope](../Nuttall/LimitTwoMellinLocalEnvelope.lean)
  wyprowadza pochodne rzeczywistej obwiedni z lokalnej
  analitycznej odwrotności. Jawna krzywizna bazowa wynosi
  (-1/(1+(pi/2)^2)).
- [LimitTwoMellinActualEnvelope](../Nuttall/LimitTwoMellinActualEnvelope.lean)
  utożsamia lokalną analityczną odwrotność z faktyczną,
  jedyną górną gałęzią siodła i formalnie dowodzi ścisłej
  wklęsłości obwiedni. Na wspólnym małym otwartym przedziale
  (x) ruchomy punkt osiowy jest jedynym maksimum.
  Dwustronne stałe krzywizny podaje kolejny moduł.

- [LimitTwoMellinWindows](../Nuttall/LimitTwoMellinWindows.lean)
  formalizuje ścisłą rozłączność okien wszystkich różnych
  dodatnich indeksów i porównanie przyrostów skorygowanego
  czasu (4t-x_*(t)) z przyrostami zwykłego czasu.
- [LimitTwoMellinCurvature](../Nuttall/LimitTwoMellinCurvature.lean)
  daje rzeczywiste jednostajne dwustronne granice
  (3gamma/4le-H_q''le5gamma/4) dla małego, stałego
  zakresu (x), gdzie (gamma=1/(1+(pi/2)^2)).
- [LimitTwoMellinDominance](../Nuttall/LimitTwoMellinDominance.lean)
  dowodzi (12.1) dla bliskich modów: przy rzeczywistym
  środku (x_*(t)) i oknie głównego modu (n), obwiednia
  każdego innego bliskiego modu (m) traci co najmniej
  stałą razy (((m-n)/n)^2) względem tej obwiedni modu (n).
  To jest porównanie fazowych obwiedni, jeszcze nie kontrola
  sumy rzeczywistych modów ani ich znaków.

- [LimitTwoMellinOscillation](../Nuttall/LimitTwoMellinOscillation.lean)
  utożsamia odwinięty kąt z rzeczywistym cosinusem w
  znormalizowanej asymptotyce bliskiego modu. Kontrola fazy
  z (11.4) działa dla prawdziwego, poruszającego się siodła:
  po podzieleniu pochodnej kąta przez (a), różnica od
  (8/pi) jest najwyżej (arepsilon+C/log q) na
  odpowiednio małym stałym zakresie (x). W rachunku
  pochodnej wystarcza Lipschitzowska ścieżka siodła:
  jej wkład jest kwadratowy dzięki stacjonarności.
- [LimitTwoMellinUniformUpper](../Nuttall/LimitTwoMellinUniformUpper.lean)
  daje górną osłonę **lokalnego odcinka** Gaussa ze stałą
  niezależną od późniejszego wyboru przedziału czasu.
  Nie utożsamia jej jeszcze z osłoną całego modu.
- [LimitTwoMellinSignSamples](../Nuttall/LimitTwoMellinSignSamples.lean)
  formalizuje wydobycie uporządkowanych próbek o
  naprzemiennych znakach przy kolejnych wielokrotnościach
  (pi), pod warunkiem błędu nie większego niż połowa
  dodatniej amplitudy. To warunek do udowodnienia dla sumy
  modów; nie jest nowym założeniem w twierdzeniu granicznym.

- [LimitTwoMellinWholeModeBound](../Nuttall/LimitTwoMellinWholeModeBound.lean)
  rozszerza lokalną osłonę na **cały** rzeczywisty
  zamaskowany bliski mod, ze stałą niezależną od późniejszego
  wyboru (T). Obejmuje wykładniczo małą resztę pełnego
  konturu, przy dolnej osłonie amplitudy rzeczywistego siodła.
- [LimitTwoMellinNeighborSum](../Nuttall/LimitTwoMellinNeighborSum.lean)
  daje jawne ograniczenie (2e^{-mu}/(1-e^{-mu}))
  dla skończonej sumy obu stron ogona Gaussa, a następnie
  przelicza względną różnicę obwiedni na budżet modułów
  pozostałych bliskich modów względem jednego, rzeczywistego
  modu głównego. Obie stałe z poprzednich kroków można
  ustalić przed wyborem (T).
- [LimitTwoMellinWindowIntervals](../Nuttall/LimitTwoMellinWindowIntervals.lean)
  wybiera zamknięte przedziały wokół faktycznie poruszającego się środka,
  długości co najmniej \(1/(5n)\), we wspólnym zwartym dodatnim zakresie
  czasu dla wszystkich wybranych modów.
- [LimitTwoMellinCriticalModeSplit](../Nuttall/LimitTwoMellinCriticalModeSplit.lean)
  rozkłada dokładną funkcję na bliskie mody i kontrolowaną resztę. Następnie
  [LimitTwoMellinRelativeCriticalError](../Nuttall/LimitTwoMellinRelativeCriticalError.lean)
  używa (10.1), (10.2) i (10.4) wraz ze wspólną skalą
  [LimitTwoMellinRemainderScale](../Nuttall/LimitTwoMellinRemainderScale.lean),
  by tę resztę ograniczyć dowolnie małą częścią rzeczywistej amplitudy.
- [LimitTwoMellinNormalizedSign](../Nuttall/LimitTwoMellinNormalizedSign.lean)
  składa trzy osobne błędy: pojedynczego przybliżenia przez cosinus, sumy
  konkurujących bliskich modów i reszty fizycznej. Nie dzieli przez cosinus,
  więc oszacowanie działa także tam, gdzie cosinus jest zerem.
- [LimitTwoMellinExclusion](../Nuttall/LimitTwoMellinExclusion.lean)
  konstruuje rzeczywiste okna dla jednego i tego samego jądra.
  Zakładając RR na poziomie \(2q\) dla rzędu \(q+a+2\), dostaje w nich
  więcej niż \(a\) różnych dodatnich zer odpowiedniej funkcji, sprzecznie
  z (2.2). Tu \(a=\lfloor q/\sqrt{\log\log q}\rfloor\).
  [LimitTwoLimit](../Nuttall/LimitTwoLimit.lean) łączy to eventualne
  wykluczenie z istniejącym górnym ograniczeniem \(m(r)\le 2r\) i
  monotoniczną interpolacją pomiędzy wybranymi rzędami.

Kompilację punktu wejścia sprawdzono poleceniem `lake build Nuttall.LimitTwoLimit`
i przez bezpośredni import w osobnym pliku weryfikacyjnym, lokalnie z przypiętą
wersją Lean i Mathlib. To nie jest wynik pełnego `lake build Nuttall` ani
uruchomienia GitHub Actions. Raport `#print axioms` jest częścią modułu.

## Podsumowanie zakresu

1. **§2:** sprawdzono (2.1) i potrzebną dalej wersję (2.2) dla różnych
   dodatnich zer g_a. Nie formalizowano tu ogólniejszego twierdzenia
   o liczeniu zer z krotnościami dla wszystkich kombinacji.
2. **§§3–7:** sprawdzono konkretne krytyczne porównania niezbędne dla (7.4),
   w tym jednostronny niski licznik pod RR i oba prawdziwe mianowniki.
   Nie wyprowadzano tu silniejszej wersji porównania (6.1)
   dla dowolnych deficytów i dowolnych zestawów pominiętych kolumn.
3. **§§8–9:** dokładna tożsamość Toda i ilościowa krzywizna
   całego pierwszego modelu są sprawdzone wraz z oboma
   względnymi ilorazami pochodnych centralnych. Pełne (8.1),
   w tym przypadek brzegowy, jest sprawdzone przy RR.
   (9.1) i utożsamienie z rzeczywistym symbolem są sprawdzone.
   Ilościowe (9.5), liczenie pierwiastków i wniosek \(M_q=o(a)\) z (9.2)
   są sprawdzone. Pochodne i gałąź względem położenia z (9.3) są sprawdzone.
   Osłony osiowe i ciągłość wybranej gałęzi z (9.4) są sprawdzone;
   sprawdzono jej identyfikację z pochodną w (9.5).
4. **§§10–12:** (10.3) i rzeczywiste (10.4) sprawdzono
   w podanym zakresie. Sprawdzono też zanik części całkowej (10.1) i
   odrzucanych pochodnych (10.2) i dokładną inwersję (11.1)
   dla bliskiego modu na ustalonej prostej. Dla rzeczywistego
   symbolu sprawdzono też istnienie, jednoznaczność i jednostajne
   przesunięcie górnego siodła, jego lokalna całka Gaussa przy \(x\to0\)
   oraz wykładniczy ubytek na obejściu i osi poza otoczeniem siodła.
   Znormalizowana (11.3) działa na faktycznych modach o \(x_n\to0\).
   Ruchome maksimum i wolny ruch środka są sprawdzone (11.2).
   Faza (11.4) i porównanie obwiedni (12.1) są sprawdzone.
   Suma pozostałych bliskich modów i fizyczna reszta są oszacowane
   względem rzeczywistej amplitudy. Identyfikacja gałęzi siodła, przyrosty
   fazy, rozłączność okien i użycie mostu z §2 są sprawdzone; w końcu
   monotoniczna interpolacja z §13 daje granicę dla wszystkich rzędów.

**Status:** kompletne twierdzenie o granicy 2 dla pełnego jądra.
Raport zależności wymienia standardowe aksjomaty Lean `propext`,
`Classical.choice`, `Quot.sound` oraz wcześniej przyjętą w repozytorium
literaturową tożsamość `Nuttall.Literature.andreief`. Nie ma `sorryAx`,
nowego aksjomatu ani założenia RH.
