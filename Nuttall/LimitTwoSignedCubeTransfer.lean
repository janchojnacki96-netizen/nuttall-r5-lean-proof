import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Signed common-cube bookkeeping. The sign of the central
integrand must actually be proved; exterior control alone is not
a lower bound on a signed determinant. -/

namespace Nuttall.LimitTwo

open Set MeasureTheory

/-- An exterior mass bounded by a quarter of the total absolute mass
leaves between two thirds and four thirds of the positive signed core. -/
theorem signed_cube_integral_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Q : Set Ω} (hQ : MeasurableSet Q)
    {f : Ω → ℝ} (hf : Integrable f μ)
    (hs : ∀ᵐ x ∂μ.restrict Q, 0 ≤ f x)
    (ht : (∫ x in Qᶜ, |f x| ∂μ) ≤ (1/4:ℝ)*∫ x, |f x| ∂μ) :
    let C := ∫ x in Q, f x ∂μ
    0 ≤ C ∧ (2/3:ℝ)*C ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ (4/3:ℝ)*C := by
  intro C
  have hc : 0 ≤ C := integral_nonneg_of_ae hs
  have heq : (∫ x in Q, |f x| ∂μ) = C :=
    integral_congr_ae (hs.mono fun _ hx => abs_of_nonneg hx)
  let T := ∫ x in Qᶜ, |f x| ∂μ
  let e := ∫ x in Qᶜ, f x ∂μ
  have hAbs : |e| ≤ T := by
    simpa only [e, T, Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ.restrict Qᶜ) f)
  have he : C+e = ∫ x, f x ∂μ := integral_add_compl hQ hf
  have hte : C+T = ∫ x, |f x| ∂μ := by
    rw [← heq]
    exact integral_add_compl hQ hf.abs
  rw [← hte] at ht
  have hT : T ≤ C/3 := by linarith only [ht]
  exact ⟨hc, by linarith only [he, hT, (abs_le.mp hAbs).1],
    by linarith only [he, hT, (abs_le.mp hAbs).2]⟩

/-- Common-cube scalar transfer for two already-oriented families.
The compact comparison is genuinely two-sided and both exterior
controls are used. This does not assume signs of un-oriented minors. -/
theorem signed_relative_cube_ratios_le {A A₀ B B₀ C C₀ D D₀ K : ℝ} (hK : 0 < K)
    (hC₀ : 0 < C₀) (hD₀ : 0 < D₀)
    (hA_hi : A ≤ (4/3:ℝ)*C) (hA₀_lo : (2/3:ℝ)*C₀ ≤ A₀)
    (hB_lo : (2/3:ℝ)*D ≤ B) (hB₀_lo : (2/3:ℝ)*D₀ ≤ B₀)
    (hB₀_hi : B₀ ≤ (4/3:ℝ)*D₀) (hD : 0 ≤ D)
    (hC : C ≤ K*D) (hbase : D₀ ≤ K*C₀) :
    A/A₀ ≤ (4*K^2)*(B/B₀) := by
  have hA₀ : 0 < A₀ := (by positivity : 0 < (2/3:ℝ)*C₀).trans_le hA₀_lo
  have hB₀ : 0 < B₀ := (by positivity : 0 < (2/3:ℝ)*D₀).trans_le hB₀_lo
  have hB : 0 ≤ B := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2/3) hD).trans hB_lo
  have hn : A ≤ (2*K)*B := by
    calc
      _ ≤ (4/3:ℝ)*C := hA_hi
      _ ≤ (4/3:ℝ)*(K*D) := mul_le_mul_of_nonneg_left hC (by norm_num)
      _ = (2*K)*((2/3:ℝ)*D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB_lo (by positivity)
  have hd : B₀ ≤ (2*K)*A₀ := by
    calc
      _ ≤ (4/3:ℝ)*D₀ := hB₀_hi
      _ ≤ (4/3:ℝ)*(K*C₀) := mul_le_mul_of_nonneg_left hbase (by norm_num)
      _ = (2*K)*((2/3:ℝ)*C₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA₀_lo (by positivity)
  calc
    _ ≤ ((2*K)*B)/A₀ := div_le_div_of_nonneg_right hn hA₀.le
    _ = ((2*K)*B)/B₀*(B₀/A₀) := by field_simp [hB₀.ne']
    _ ≤ ((2*K)*B)/B₀*(2*K) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hA₀).mpr hd) (by positivity)
    _ = _ := by ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.signed_cube_integral_bounds
#print axioms Nuttall.LimitTwo.signed_relative_cube_ratios_le
