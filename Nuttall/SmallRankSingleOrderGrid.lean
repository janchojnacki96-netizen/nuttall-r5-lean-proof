import Nuttall.SmallRankCentralGrid
import Batteries.Tactic.OpenPrivate

namespace Nuttall.SmallRankCentralGrid

open W5
open scoped Matrix.Norms.L2Operator
open SmallShiftInterval (Box Contains point round round_contains)

open private gridShift_sound clippedCell_sound cell_children gridCells_cover cell_sound
  from Nuttall.SmallRankCentralGrid

/-- Check only one value of the leading matrix order. Each value may use its
own dyadic subdivision, avoiding a shared refinement or repeated checks of
other orders. -/
def backendCheckOrderCell (B : SmallShiftMatrix.Backend) (cap : Bool)
    (r q H b K j : ℕ) : Bool :=
  let I := clippedCell H b K j
  decide (I.hi < I.lo) || (decide (0 < I.lo) &&
    decide (SmallShiftMatrix.backendScore B (r+q-2) q K (round I) (gridShift cap I) <
      SmallShiftInterval.scale^2))

def checkOrderTree (B : SmallShiftMatrix.Backend) (cap : Bool) (r q b K : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0,H,j => backendCheckOrderCell B cap r q H b K j
  | depth+1,H,j => backendCheckOrderCell B cap r q H b K j ||
    (checkOrderTree B cap r q b K depth (2*H) (2*j) &&
      checkOrderTree B cap r q b K depth (2*H) (2*j+1))

private theorem margin_of_orderCell (B : SmallShiftMatrix.Backend) (cap : Bool)
    {r q H b K j k : ℕ} {u : ℝ} (hM : K ≤ 12)
    (hc : backendCheckOrderCell B cap r q H b K j = true)
    (hkq : k ≤ q) (hqM : q ≤ r+q-2+1)
    (hu' : (clippedCell H b K j).ContainsReal u) (hK : K = lastActiveTheta u) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (r+q-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  simp only [backendCheckOrderCell, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with h | ⟨hpos, hs⟩
  · have h' : ((clippedCell H b K j).hi:ℝ) < ((clippedCell H b K j).lo:ℝ) := by exact_mod_cast h
    exact False.elim (h'.not_ge (hu'.1.trans hu'.2))
  · exact SmallShiftMatrix.backendScore_sound B hqM hkq hK (round_contains hu')
      (fun n hn => gridShift_sound cap hpos (Finset.mem_Icc.mp hn).1
        ((Finset.mem_Icc.mp hn).2.trans (hM.trans (by decide)))
        (hK ▸ (Finset.mem_Icc.mp hn).2) hu') hs

private theorem margin_of_orderTree (B : SmallShiftMatrix.Backend) (cap : Bool)
    {r q H b K j depth k : ℕ} {u : ℝ}
    (hH : 0 < H) (hL : 3 ≤ K) (hM : K ≤ 12) (hc : checkOrderTree B cap r q b K depth H j = true)
    (hkq : k ≤ q) (hqM : q ≤ r+q-2+1)
    (hub : u ≤ (b:ℝ)/100) (hu : (cell H j).ContainsReal u) (hK : K = lastActiveTheta u) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (r+q-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  induction depth generalizing H j with
  | zero => exact margin_of_orderCell B cap hM hc hkq hqM (clippedCell_sound hK hL hM hub hu) hK
  | succ depth ih =>
    simp only [checkOrderTree, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with h | ⟨hl, hr⟩
    · exact margin_of_orderCell B cap hM h hkq hqM (clippedCell_sound hK hL hM hub hu) hK
    · rcases cell_children hH hu with h | h
      · exact ih (by omega) hl h
      · exact ih (by omega) hr h

theorem signs_of_order_bands (B : SmallShiftMatrix.Backend) (cap : Bool)
    {r H Kmax depth : ℕ} (hlo : 9 ≤ r) (hhi : r ≤ 32)
    (hH : 0 < H) (hM : Kmax ≤ 12)
    (hK : checkScalarCutoffIndex (smallRankFiniteSliceCutoff r).cutoffHundredths Kmax = true)
    (hc : ∀ q ∈ List.range' 1 r, ∀ K ∈ List.range' 3 (Kmax-2),
      (gridCells H (smallRankFiniteSliceCutoff r).cutoffHundredths K).all
        (checkOrderTree B cap r q (smallRankFiniteSliceCutoff r).cutoffHundredths K depth H) = true) :
    signRegularWronskians (2*r) r := by
  let b := (smallRankFiniteSliceCutoff r).cutoffHundredths
  have HM {p k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hp : p ≤ r) {u : ℝ}
      (hu : 0<u) (hub : u ≤ (smallRankFiniteSliceCutoff r).cutoff)
      (hKl : 3 ≤ lastActiveTheta u) :
      ‖realMatrixSymmetricPart
        (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1 := by
    let K := lastActiveTheta u
    let q := r-p+k
    let j := ⌊(H:ℝ)*u⌋₊
    have hKu : K ≤ Kmax := lastActiveTheta_le_cutoff_index hub (scalarCutoffIndex_bounds hK).2
    have hqm : q ∈ List.range' 1 r := by rw [List.mem_range'_1]; dsimp [q]; omega
    have hKm : K ∈ List.range' 3 (Kmax-2) := by rw [List.mem_range'_1]; omega
    have hj : j ∈ gridCells H b K := gridCells_cover hub hKl (hKu.trans hM)
    have hscore := List.all_eq_true.mp (hc q hqm K hKm) j hj
    have he : r+q-2 = 2*r-p+k-2 := by dsimp [q]; omega
    rw [← he]
    exact margin_of_orderTree B cap hH hKl (hKu.trans hM) hscore (by dsimp [q]; omega)
      (by omega) hub (cell_sound hH hu.le) rfl
  apply signRegularWronskians_two_mul_of_smallRank_centralCells hlo hhi
  · intro p k hk hkp hp hL u hu hub hKn
    exact shiftedMomentWronskian_pos_at_knots_of_symmetric_margin hL (by omega) hu
      (HM hk hkp hp hu hub hKn)
  · intro p k hk hkp hp u hu hub hKn hne
    exact shiftedMomentWronskian_pos_of_symmetric_margin (by omega) hu hne
      (HM hk hkp hp hu hub hKn)

#print axioms signs_of_order_bands

end Nuttall.SmallRankCentralGrid
