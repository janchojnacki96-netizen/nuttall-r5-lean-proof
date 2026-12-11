import Nuttall.DeficitIOuterLog
import Nuttall.DeficitIPhysicalCutClearance

/-! The actual inverse lens weight is locally bounded at fixed q.
The logarithm is the published physical weightLog, not a freely
chosen logarithm of a product. -/
namespace Nuttall.DeficitI

open Complex Metric Set
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.PhysicalCutClearance
noncomputable section

theorem physicalInverseWeight_cap_of_tube128
    {a δ Kmax d ρ M : ℝ} {K : Set ℂ} (hd : 0 < d)
    (H : PhysicalCutTubeClearance a δ Kmax d ρ M 128 K) (hM : 0 < M)
    {A : ℂ} (hA : A ∈ K) :
    ∃ r > 0, ∀ w ∈ ball A r,
      ‖(Complex.exp (weightLog d w))⁻¹‖ ≤ ‖(Complex.exp (weightLog d A))⁻¹‖+1 := by
  have hρ : 0 ≤ ρ := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hM.le hh.le)) H.tube_radius_pos
  have hW := H.tube_disk_pointwise A (H.cut_subset hA) A (mem_closedBall_self hρ)
  have h128 : 128 ≤ d*A.re := by simpa [Complex.mul_re] using hW.1.le
  have hL : ContinuousAt (weightLog d) A := (weightLog_hasDerivAt hd h128).continuousAt
  let f := fun w => Complex.exp (-weightLog d w)
  have hF : ContinuousAt f A := by
    change ContinuousAt (Complex.exp ∘ fun w => -weightLog d w) A
    exact (Complex.hasDerivAt_exp _).continuousAt.comp hL.neg
  obtain ⟨r,hr,hNear⟩ := Metric.continuousAt_iff.mp hF 1 (by norm_num)
  refine ⟨r,hr,?_⟩
  intro w hw
  have hx := hNear (mem_ball.mp hw)
  rw [dist_eq_norm] at hx
  have ht := norm_add_le (f w-f A) (f A)
  rw [sub_add_cancel] at ht
  simp only [f,Complex.exp_neg] at hx ht
  linarith only [hx,ht]

/-- The bounded exact inverse weight and a cap for the actual phase
control both signs of the interior-lens scalar at each point. -/
theorem physicalLens_multiplier_norm_le
    {d : ℝ} (q : ℕ) {w φ : ℂ} {D₀ B : ℝ}
    (hF : ‖(Complex.exp (weightLog d w))⁻¹‖ ≤ D₀) (hφ : ‖φ‖ ≤ B) :
    ‖(Complex.exp (weightLog d w))⁻¹ * Complex.exp (-((q:ℂ)*φ))‖ ≤
      D₀ * Real.exp ((q:ℝ)*B) := by
  have h := Complex.re_le_norm (-((q:ℂ)*φ))
  have hN : ‖-((q:ℂ)*φ)‖ = (q:ℝ)*‖φ‖ := by
    rw [norm_neg,Complex.norm_mul,Complex.norm_natCast]
  have hRe : (-((q:ℂ)*φ)).re ≤ (q:ℝ)*B :=
    h.trans (hN.trans_le (mul_le_mul_of_nonneg_left hφ (by positivity)))
  rw [Complex.norm_mul,Complex.norm_exp]
  exact mul_le_mul hF (Real.exp_le_exp.mpr hRe) (Real.exp_pos _).le ((norm_nonneg _).trans hF)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalInverseWeight_cap_of_tube128
#print axioms Nuttall.DeficitI.physicalLens_multiplier_norm_le
