import Nuttall.DeficitIPhysicalMomentContour
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The literal upward three-piece density, split at two finite heights around
either endpoint of the physical cut. No part of either ray is discarded. -/
namespace Nuttall.DeficitI

open Complex Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
noncomputable section

theorem physicalMomentPoint_im (a b : ℝ) (χ : ℝ → ℝ) (y : ℝ) :
    (physicalMomentPoint a b χ y).im = y := by
  unfold physicalMomentPoint
  split <;> exact cartPoint_im _ _

/-- The zeroth equation of the *same* global moment package supplies L¹ of
the homogeneous density. This needs p>0, not an isolated ray cancellation. -/
theorem physicalMomentDensity_integrable_of_zero_moment {a b : ℝ}
    {χ χ' : ℝ → ℝ} {P : Polynomial ℂ} {ω : ℂ → ℂ} {p : ℕ} (hp : 0 < p)
    (hMom : ∀ j < p,
      Integrable (fun y => (physicalMomentPoint a b χ y)^j *
        physicalMomentDensity a b χ χ' P ω y) ∧
      (∫ y, (physicalMomentPoint a b χ y)^j *
        physicalMomentDensity a b χ χ' P ω y) = 0) :
    Integrable (physicalMomentDensity a b χ χ' P ω) := by
  simpa only [pow_zero,one_mul] using (hMom 0 hp).1

/-- Same denominator and normalization on both parts of the literal row.
The conclusion is uniform over positions approaching either bank: only
height clearance from the *complement of the finite interval* is used. -/
theorem physicalY2_split_at_tip_height
    {a b η : ℝ} {χ χ' : ℝ → ℝ} {P : Polynomial ℂ} {ω : ℂ → ℂ}
    {w : ℂ} (ε : Bool) (hη : 0 < η)
    (hw : |w.im - (if ε then b else -b)| ≤ η / 2)
    (hg : Integrable (physicalMomentDensity a b χ χ' P ω))
    (hRow : Integrable (fun y => physicalMomentDensity a b χ χ' P ω y /
      (physicalMomentPoint a b χ y - w))) :
    let c := if ε then b else -b
    let S := Ioc (c-η) (c+η)
    let g := physicalMomentDensity a b χ χ' P ω
    let f := fun y => g y / (physicalMomentPoint a b χ y - w)
    let k : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
    k * (∫ y, f y) = k * (∫ y in S, f y) + k * (∫ y in Sᶜ, f y) ∧
      ‖k * (∫ y in Sᶜ, f y)‖ ≤ (2/η)/(2*Real.pi) * (∫ y in Sᶜ, ‖g y‖) := by
  intro c S g f k
  have hS : MeasurableSet S := measurableSet_Ioc
  refine ⟨?_, ?_⟩
  · rw [← mul_add, integral_add_compl hS hRow]
  have hpw : - (η / 2) ≤ w.im - c ∧ w.im - c ≤ η / 2 := abs_le.mp hw
  have hgap (y : ℝ) (hy : y ∈ Sᶜ) : η/2 ≤ ‖physicalMomentPoint a b χ y - w‖ := by
    have him := Complex.abs_im_le_norm (physicalMomentPoint a b χ y - w)
    rw [Complex.sub_im,physicalMomentPoint_im] at him
    apply le_trans _ him
    simp only [S, mem_compl_iff,mem_Ioc,not_and_or,not_lt,not_le] at hy
    rcases hy with hy | hy
    · have hs : y - w.im ≤ 0 := by linarith [hpw.1]
      rw [abs_of_nonpos hs]
      linarith [hpw.1]
    · have hs : 0 ≤ y - w.im := by linarith [hpw.2]
      rw [abs_of_nonneg hs]
      linarith [hpw.2]
  have hDom : ∀ᵐ y ∂(volume.restrict Sᶜ), ‖f y‖ ≤ (2/η) * ‖g y‖ := by
    filter_upwards [ae_restrict_mem hS.compl] with y hy
    have he := hgap y hy
    have hpos : 0 < η / 2 := by positivity
    have hf : ‖f y‖ = ‖g y‖ / ‖physicalMomentPoint a b χ y - w‖ := norm_div _ _
    rw [hf]
    calc
      _ ≤ ‖g y‖ / (η / 2) := div_le_div_of_nonneg_left (norm_nonneg _) hpos he
      _ = _ := by ring
  have hgi : Integrable (fun y : ℝ => ‖g y‖) (volume.restrict Sᶜ) :=
    hg.norm.integrableOn
  have hH := norm_integral_le_of_norm_le (μ := volume.restrict Sᶜ)
    (f := f) (hgi.const_mul (2/η)) hDom
  rw [integral_const_mul] at hH
  have hk : ‖k‖ = (2 * Real.pi)⁻¹ := by
    simp [k, norm_mul, abs_of_pos Real.pi_pos]
  rw [norm_mul, hk, div_eq_mul_inv, mul_comm (2/η), mul_assoc]
  exact mul_le_mul_of_nonneg_left hH (by positivity)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalMomentPoint_im
#print axioms Nuttall.DeficitI.physicalMomentDensity_integrable_of_zero_moment
#print axioms Nuttall.DeficitI.physicalY2_split_at_tip_height
