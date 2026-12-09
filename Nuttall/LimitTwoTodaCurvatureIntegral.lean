import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Variance lower estimate for the logarithmic curvature of a
positive mass, in a form that does not assume square-score integrability. -/

namespace Nuttall.LimitTwo

open MeasureTheory Filter
open scoped Topology

private theorem deriv_deriv_log_of_pos {Z : ℝ → ℝ} {t A B : ℝ}
    (ht : 0 < Z t) (h1 : HasDerivAt Z A t) (h2 : HasDerivAt (deriv Z) B t)
    (hnear : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ Z x) :
    deriv (deriv (fun x => Real.log (Z x))) t = B/Z t-(A/Z t)^2 := by
  have E : deriv (fun x => Real.log (Z x)) =ᶠ[𝓝 t] fun x => deriv Z x/Z x := by
    filter_upwards [hnear,h1.continuousAt.eventually_ne ht.ne'] with x hx hne
    exact (hx.hasDerivAt.log hne).deriv
  rw [E.deriv_eq, ← Pi.div_def, (h2.div h1 ht.ne').deriv, h1.deriv]
  field_simp

/-- Pointwise lower log-curvature implies a square-completed
inequality for ordinary derivatives. At actual zero-density nodes
only the vanishing of f and f' and nonnegativity of f'' is required. -/
theorem second_density_ge_completed_square {f f1 f2 w : ℝ}
    (H : (0 < f ∧ -w ≤ f2/f-(f1/f)^2) ∨ (f = 0 ∧ f1 = 0 ∧ 0 ≤ f2))
    (m : ℝ) :
    2*m*f1-m^2*f-w*f ≤ f2 := by
  rcases H with ⟨hf,h⟩|⟨rfl,rfl,h⟩
  · have h' := mul_le_mul_of_nonneg_right h hf.le
    have h'' : f2 - (f1/f)^2*f = (f2/f-(f1/f)^2)*f := by field_simp
    have hsq : 0 ≤ f*(m-f1/f)^2 := mul_nonneg hf.le (sq_nonneg _)
    have E : f*(m-f1/f)^2 = m^2*f -2*m*f1+(f1/f)^2*f := by field_simp; ring
    rw [← h''] at h'
    rw [E] at hsq
    linarith only [h',hsq]
  · simpa using h

/-- Second logarithmic derivative of the mass is bounded below by
minus the weighted pointwise curvature bound. Choose m after integrating
the square-completed inequality. No integrability of (f'/f)^2 is needed. -/
theorem log_mass_curvature_of_pointwise
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {Z : ℝ → ℝ} {t : ℝ} {f f1 f2 w : α → ℝ}
    (hf : Integrable f ν) (hf1 : Integrable f1 ν) (hf2 : Integrable f2 ν)
    (hwf : Integrable (fun x => w x*f x) ν)
    (hZ : Z t = ∫ x, f x ∂ν) (hpos : 0 < Z t)
    (h1 : HasDerivAt Z (∫ x, f1 x ∂ν) t)
    (h2 : HasDerivAt (deriv Z) (∫ x, f2 x ∂ν) t)
    (hnear : ∀ᶠ y in 𝓝 t, DifferentiableAt ℝ Z y)
    (H : ∀ᵐ x ∂ν, (0 < f x ∧ -w x ≤ f2 x/f x-(f1 x/f x)^2) ∨
      (f x=0 ∧ f1 x=0 ∧ 0 ≤ f2 x)) :
    -deriv (deriv (fun x => Real.log (Z x))) t ≤ (∫ x, w x*f x ∂ν)/Z t := by
  let m := (∫ x, f1 x ∂ν)/Z t
  have hf1' : Integrable (fun x => 2*m*f1 x) ν := hf1.const_mul _
  have hf' : Integrable (fun x => m^2*f x) ν := hf.const_mul _
  have ha : Integrable (fun x => 2*m*f1 x-m^2*f x) ν := hf1'.sub hf'
  have hLeft : Integrable (fun x => 2*m*f1 x-m^2*f x-w x*f x) ν := ha.sub hwf
  have hInt := integral_mono_ae hLeft hf2
    (H.mono fun _ hx => second_density_ge_completed_square hx m)
  change (∫ x, (2*m*f1 x-m^2*f x)-w x*f x ∂ν) ≤ (∫ x, f2 x ∂ν) at hInt
  rw [integral_sub ha hwf, integral_sub hf1' hf'] at hInt
  simp only [integral_const_mul] at hInt
  have hm : (∫ x, f1 x ∂ν) = m*Z t := by
    unfold m
    field_simp
  rw [← hZ,hm] at hInt
  rw [deriv_deriv_log_of_pos hpos h1 h2 hnear]
  change -((∫ x, f2 x ∂ν)/Z t-m^2) ≤ _
  apply (le_div_iff₀ hpos).mpr
  calc
    _ = m^2*Z t-(∫ x, f2 x ∂ν) := by
      rw [neg_sub,sub_mul,div_mul_cancel₀ _ hpos.ne']
    _ ≤ _ := by linarith only [hInt]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.log_mass_curvature_of_pointwise
