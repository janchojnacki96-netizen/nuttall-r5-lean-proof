import Nuttall.DeficitIPhysicalGTipPair
import Nuttall.DeficitIPhysicalInverseWeightTip

/-! Common fixed-tip disk for all four sheet/log choices and the
actual physical log weight. Finite sector choices, not uniformity in q. -/
namespace Nuttall.DeficitI

open Complex Metric Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.PhysicalCutClearance
noncomputable section

def physicalTipSign (x : Bool) : ℂ := if x then 1 else -1

def physicalTipSheetG (a b u h R lam ε : ℝ) (χ : ℝ → ℝ)
    (s t : Bool) (w : ℂ) : ℂ :=
  orientedG u h R lam ε (physicalTipSign s) w
    (rootSheet a u w (physicalTipSign t*curvedRoot a b χ w))

theorem physicalTipSheetG_common_bound
    {a b u h R lam ε : ℝ} {χ : ℝ → ℝ} (hb : 0 < b) (hu : 0 < u) (top : Bool) :
    let A := cartPoint a (if top then b else -b)
    ∃ r > 0, ∃ K ≥ 0, ∀ s t : Bool, ∀ w ∈ ball A r,
      w ≠ cartPoint a b → w ≠ cartPoint a (-b) →
      ‖physicalTipSheetG a b u h R lam ε χ s t w‖ ≤ K := by
  intro A
  let C (s : Bool) := ‖orientedG u h R lam ε (physicalTipSign s) A
      (rootSheet a u A 0)‖+1
  have caps (s t : Bool) : ∃ r > 0, ∀ w ∈ ball A r,
      w ≠ cartPoint a b → w ≠ cartPoint a (-b) →
      ‖physicalTipSheetG a b u h R lam ε χ s t w‖ ≤ C s := by
    exact physicalOrientedG_curvedRoot_bounded_at_tip hb hu top
      (by cases s <;> simp [physicalTipSign]) (physicalTipSign t)
  obtain ⟨r₀₀,h₀₀,P₀₀⟩ := caps false false
  obtain ⟨r₀₁,h₀₁,P₀₁⟩ := caps false true
  obtain ⟨r₁₀,h₁₀,P₁₀⟩ := caps true false
  obtain ⟨r₁₁,h₁₁,P₁₁⟩ := caps true true
  let r := min (min r₀₀ r₀₁) (min r₁₀ r₁₁)
  refine ⟨r,lt_min (lt_min h₀₀ h₀₁) (lt_min h₁₀ h₁₁),
    max (C false) (C true),?_,?_⟩
  · exact (add_nonneg (norm_nonneg _) zero_le_one).trans (le_max_left _ _)
  intro s t w hw hPlus hMinus
  cases s <;> cases t
  · exact (P₀₀ w (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw)
      hPlus hMinus).trans (le_max_left _ _)
  · exact (P₀₁ w (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw)
      hPlus hMinus).trans (le_max_left _ _)
  · exact (P₁₀ w (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw)
      hPlus hMinus).trans (le_max_right _ _)
  · exact (P₁₁ w (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hw)
      hPlus hMinus).trans (le_max_right _ _)

theorem physicalTipWeightLog_cap_of_tube128
    {a δ Kmax d ρ M : ℝ} {K : Set ℂ} (hd : 0 < d)
    (H : PhysicalCutTubeClearance a δ Kmax d ρ M 128 K) (hM : 0 < M)
    {A : ℂ} (hA : A ∈ K) :
    ∃ r > 0, ∀ w ∈ ball A r, ‖weightLog d w‖ ≤ ‖weightLog d A‖+1 := by
  have hρ : 0 ≤ ρ := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hM.le hh.le)) H.tube_radius_pos
  have hW := H.tube_disk_pointwise A (H.cut_subset hA) A (mem_closedBall_self hρ)
  have h128 : 128 ≤ d*A.re := by simpa [Complex.mul_re] using hW.1.le
  have hL : ContinuousAt (weightLog d) A := (weightLog_hasDerivAt hd h128).continuousAt
  obtain ⟨r,hr,hNear⟩ := Metric.continuousAt_iff.mp hL 1 (by norm_num)
  refine ⟨r,hr,?_⟩
  intro w hw
  have hx := hNear (mem_ball.mp hw)
  rw [dist_eq_norm] at hx
  have ht := norm_add_le (weightLog d w-weightLog d A) (weightLog d A)
  rw [sub_add_cancel] at ht
  linarith only [hx,ht]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalTipSheetG_common_bound
#print axioms Nuttall.DeficitI.physicalTipWeightLog_cap_of_tube128
