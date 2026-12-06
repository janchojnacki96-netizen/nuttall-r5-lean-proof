import Nuttall.CenteredRankSingleArithmetic
import Nuttall.CenteredRankScoreInterop
import Nuttall.CenteredRankGridGeometry
import Nuttall.SmallRankSingleOrderGrid
import Nuttall.CenteredSmallRankGridRoundedKernel
import Batteries.Tactic.OpenPrivate

namespace Nuttall.CenteredPure

open W5 BoxInterop
open scoped BigOperators

namespace Original
open private centeredCoeffBank centeredRawFromBank from Nuttall.CenteredSmallRankGridRoundedKernel
abbrev coeffBank' := centeredCoeffBank
abbrev rawFromBank' := centeredRawFromBank

open private weightedRows signedEntry summedRows marginBox from Nuttall.SmallShiftMatrixCertificate
abbrev weightedRows' := weightedRows
abbrev signedEntry' := signedEntry
abbrev summedRows' := summedRows
abbrev marginBox' := marginBox

open private boxIntMidpoint from Nuttall.CenteredShiftInterval
open private roundedRadius from Nuttall.CenteredShiftRoundedInterval
abbrev midpoint' := boxIntMidpoint
abbrev radius' := roundedRadius
end Original

open private scale point add neg sub rnd asQ qmul mul ratio sum absUnits weight
  roundedPower rows entry coeffBank rawFromBank makeRaw weightedRows score logUnits knot clipped shift
  checkCell checkTree from Nuttall.CenteredRankPureArithmetic
open private centeredRawFromBank from Nuttall.CenteredSmallRankGridRoundedKernel
open private summedRows marginBox signedEntry from Nuttall.SmallShiftMatrixCertificate

private abbrev mapRows := RawInterop.mapRows

private theorem mapRows_rows (k : ℕ) (f : ℕ → ℕ → Box) :
    mapRows (rows k f) = SmallShiftMatrix.rows k (fun i j => box (f i j)) :=
  RawInterop.mapRows_rows k f

private theorem mapRows_entry (A : Array (Array Box)) (i j : ℕ) :
    box (entry A i j) = SmallShiftMatrix.entry (mapRows A) i j :=
  RawInterop.mapRows_entry A i j

private theorem coeffBank_eq (M q : ℕ) : coeffBank M q = Original.coeffBank' M q := rfl

private theorem mapRows_rawFromBank (M q : ℕ) (A : Array (Array (Array ℤ))) (D : Box) :
    mapRows (rawFromBank M q A D) = Original.rawFromBank' M q A (box D) :=
  RawInterop.mapRows_rawFromBank M q A D

private theorem mapRows_makeRaw (r M q : ℕ) (D : Box) :
    mapRows (makeRaw r M q D) = (centeredShiftBackendRounded r).raw M q (box D) := by
  simp only [makeRaw,centeredShiftBackendRounded,coeffBank_eq]
  split <;> exact mapRows_rawFromBank _ _ _ _

private theorem score_eq_of_raw (B : SmallShiftMatrix.Backend)
    (raw : ℕ → ℕ → Box → Array (Array Box)) (M k K : ℕ) (u : Box) (d : ℕ → Box)
    (hraw : ∀ D, mapRows (raw M k D) = B.raw M k (box D))
    (hweight : B.weight = multiplyByWideReciprocalSqrt) :
    score raw M k K u d =
      SmallShiftMatrix.backendScore B M k K (box u) (fun n => box (d n)) := by
  rw [ScoreInterop.score_eq B.raw raw M k K u d hraw]
  cases B with
  | mk raw' weight' hRaw hWeight =>
    change weight' = multiplyByWideReciprocalSqrt at hweight
    subst weight'
    rfl

private theorem score_eq (r M k K : ℕ) (u : Box) (d : ℕ → Box) :
    score (makeRaw r) M k K u d =
      SmallShiftMatrix.backendScore (centeredShiftBackendRounded r) M k K (box u) (fun n => box (d n)) :=
  score_eq_of_raw _ _ _ _ _ _ _ (mapRows_makeRaw r M k) rfl

private theorem clipped_eq (H b K j : ℕ) : qbox (clipped H b K j) =
    SmallRankCentralGrid.clippedCell H b K j :=
  GridGeometry.clipped_eq H b K j

private theorem shift_eq (I : QBox) (n : ℕ) : box (shift I n) =
    SmallRankCentralGrid.gridShift true (qbox I) n :=
  GridGeometry.shift_eq I n

private theorem checkCell_eq (r b K H j : ℕ) :
    checkCell (makeRaw r) r b K H j =
      SmallRankCentralGrid.backendCheckCell (centeredShiftBackendRounded r) true r H b K j := by
  simp only [checkCell,SmallRankCentralGrid.backendCheckCell,score_eq,box_rnd,shift_eq,clipped_eq]
  rfl

private theorem checkTree_eq (r b K depth H j : ℕ) :
    checkTree (makeRaw r) r b K depth H j =
      SmallRankCentralGrid.checkTree (centeredShiftBackendRounded r) true r b K depth H j := by
  induction depth generalizing H j with
  | zero => exact checkCell_eq _ _ _ _ _
  | succ depth ih =>
    rw [checkTree,SmallRankCentralGrid.checkTree,checkCell_eq,ih,ih]

theorem checkChunk_eq (r b K j len : ℕ) :
    checkChunk r b K j len =
      (List.range' j len).all
        (SmallRankCentralGrid.checkTree (centeredShiftBackendRounded r) true r b K 4 128) := by
  simp only [checkChunk]
  apply List.all_congr rfl
  intro j
  exact checkTree_eq _ _ _ _ _ _

open private singleCell singleTree from Nuttall.CenteredRankSingleArithmetic

private def singleRaw (r q : ℕ) (_ _ : ℕ) (D : Box) :=
  rawFromBank (r+q-2) q (coeffBank (r+q-2) q) D

private theorem singleRaw_eq (r q : ℕ) (hq : q ≤ r) (D : Box) :
    mapRows (singleRaw r q (r+q-2) q D) =
      (centeredShiftBackendRounded r).raw (r+q-2) q (box D) := by
  have hql : q < r+1 := Nat.lt_succ_of_le hq
  rw [singleRaw,mapRows_rawFromBank,coeffBank_eq]
  simp only [centeredShiftBackendRounded, hql, true_and, ite_true,
    Array.getElem?_ofFn, dite_eq_left trivial, Option.getD_some]

private theorem singleCell_eq (r q b K H j : ℕ) (hq : q ≤ r) :
    singleCell (singleRaw r q) (r+q-2) q b K H j =
      SmallRankCentralGrid.backendCheckOrderCell (centeredShiftBackendRounded r) true r q H b K j := by
  simp only [singleCell,SmallRankCentralGrid.backendCheckOrderCell,
    score_eq_of_raw (centeredShiftBackendRounded r) (singleRaw r q) (r+q-2) q K _ _
      (singleRaw_eq r q hq) rfl,box_rnd,shift_eq,clipped_eq]
  rfl

private theorem singleTree_eq (r q b K depth H j : ℕ) (hq : q ≤ r) :
    singleTree (singleRaw r q) (r+q-2) q b K depth H j =
      SmallRankCentralGrid.checkOrderTree (centeredShiftBackendRounded r) true r q b K depth H j := by
  induction depth generalizing H j with
  | zero => exact singleCell_eq _ _ _ _ _ _ hq
  | succ depth ih =>
    rw [singleTree,SmallRankCentralGrid.checkOrderTree,singleCell_eq _ _ _ _ _ _ hq,ih,ih]

theorem checkSingleChunk_eq (r q b K j len : ℕ) (hq : q ≤ r) :
    checkSingleChunk r q b K j len =
      (List.range' j len).all
        (SmallRankCentralGrid.checkOrderTree (centeredShiftBackendRounded r) true r q b K 4 128) := by
  change (List.range' j len).all (singleTree (singleRaw r q) (r+q-2) q b K 4 128) = _
  apply List.all_congr rfl
  intro z
  exact singleTree_eq _ _ _ _ _ _ _ hq

#print axioms checkChunk_eq
#print axioms checkSingleChunk_eq

end Nuttall.CenteredPure
