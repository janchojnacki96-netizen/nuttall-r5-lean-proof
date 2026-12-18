import Nuttall.DeficitIOuterPhysicalPrefactor

/-! The first singular factor in the physical local inverse parametrix
is the actual inverse outer model, with the selected curved quarter root. -/
namespace Nuttall.DeficitI.OuterPhysicalPrefactor

open Complex Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterModel
open scoped Matrix.Norms.Operator
noncomputable section

theorem physicalOuterInv_near_tip_quarter
    {a b I₀ D₀ : ℝ} {χ : ℝ → ℝ} {w dinf d : ℂ} {upper : Bool}
    (hb : 0 < b)
    (hi : ‖dinf‖ ≤ I₀) (hii : ‖dinf⁻¹‖ ≤ I₀)
    (hd : ‖d‖ ≤ D₀) (hdi : ‖d⁻¹‖ ≤ D₀) :
    let tip := cartPoint a (if upper then b else -b)
    let r := ‖w-tip‖
    0 < r → r ≤ b →
    ‖outerModelInv dinf (curvedGamma a b χ w) d‖ ≤
      (2*I₀*D₀*Real.sqrt (Real.sqrt (3*b)))/r^(1/4:ℝ) := by
  intro tip r hr hrb
  let A := cartPoint a b
  let B := cartPoint a (-b)
  have hab : ‖A-B‖ = 2*b := endpoints_distance a b hb
  have hAaux := norm_sub_le (w-B) (w-A)
  have hBaux := norm_sub_le (w-A) (w-B)
  rw [sub_sub_sub_cancel_left] at hAaux hBaux
  rw [hab] at hAaux
  rw [norm_sub_rev B A,hab] at hBaux
  have hAsup := norm_sub_le (w-B) (A-B)
  have hBsup := norm_sub_le (w-A) (B-A)
  rw [sub_sub_sub_cancel_right,hab] at hAsup
  rw [sub_sub_sub_cancel_right,norm_sub_rev B A,hab] at hBsup
  have hbounds : r ≤ ‖w-A‖ ∧ r ≤ ‖w-B‖ ∧ ‖w-A‖ ≤ 3*b ∧ ‖w-B‖ ≤ 3*b := by
    cases upper
    · have he : r = ‖w-B‖ := rfl
      rw [he] at hrb ⊢
      exact ⟨by linarith only [hrb,hAaux],le_rfl,by linarith only [hrb,hAsup],by linarith⟩
    · have he : r = ‖w-A‖ := rfl
      rw [he] at hrb ⊢
      exact ⟨le_rfl,by linarith only [hrb,hBaux],by linarith,by linarith only [hrb,hBsup]⟩
  obtain ⟨hAlo,hBlo,hAhi,hBhi⟩ := hbounds
  have h3 : 0 < 3*b := by positivity
  obtain ⟨hγ,hγi⟩ := curvedGamma_and_inv_le_of_tip_distances
    (χ := χ) (w := w) (m := 1) (R := 3*b) (ρ := r) zero_lt_one h3 hr
    (by simpa only [one_mul] using hAlo) (by simpa only [one_mul] using hBlo) hAhi hBhi
  have h := (outerModel_norms_le hi hii hd hdi hγ hγi).2
  have hsqrt : Real.sqrt (Real.sqrt r) = r^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hr.le]
    norm_num
  rw [quarterLensBound_eq_ratio zero_lt_one h3,div_one,hsqrt] at h
  exact h.trans_eq (by ring)

end
end Nuttall.DeficitI.OuterPhysicalPrefactor

#print axioms Nuttall.DeficitI.OuterPhysicalPrefactor.physicalOuterInv_near_tip_quarter
