import Nuttall.MomentCauchyScalarBound
import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators

namespace Nuttall

open scoped BigOperators

/-- Turn an absolute Cauchy-tail bound into the relative bound used
by the manuscript. The premise is exactly the absolute tail estimate
from homogeneity and the absolute Cauchy identity; those are not
assumed silently or replaced by a determinant premise. -/
theorem cauchy_finite_relative_error_le {ι : Type*}
    (s : Finset ι) (z : ι → ℂ) {q M : ℝ} (hq₀ : 0≤q) (hq₁ : q<1)
    (hz : ∀ i∈s, ‖z i‖≤q) (hM : ∑ i ∈ s, ‖z i‖≤M)
    (l : ℕ) (A : ℂ)
    (habs : let v := 1+(1-q)/2
      ‖A-(∏ i ∈ s, (1-z i))⁻¹‖ ≤ (v^l)⁻¹*(∏ i ∈ s, (1-v*‖z i‖)⁻¹)) :
    let L := (∏ i ∈ s, (1-z i))⁻¹
    ‖A-L‖ ≤ ‖L‖*Real.exp (-(l:ℝ)*(1-q)/3+4*M/(1-q)) := by
  let v : ℝ := 1+(1-q)/2
  let P : ℂ := ∏ i ∈ s,(1-z i)
  let L : ℂ := P⁻¹
  have hv : 0<v := by dsimp [v]; linarith
  have hp (i : ι) (hi : i∈s) : 0<1-v*‖z i‖ := by
    have H := mul_le_mul_of_nonneg_left (hz i hi) hv.le
    have J : v*q<1 := by dsimp [v]; nlinarith only [hq₁,sq_pos_of_ne_zero (show 1-q≠0 by linarith)]
    linarith only [H,J]
  have hP : P≠0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro i hi h
    have H : z i=1 := (sub_eq_zero.mp h).symm
    have J := hz i hi
    rw [H,norm_one] at J
    linarith only [hq₁,J]
  have hnormP : ‖P‖≤∏ i ∈ s, (1+‖z i‖) := by
    change ‖∏ i ∈ s,(1-z i)‖≤_
    rw [Complex.norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    have H := norm_sub_le (1:ℂ) (z i)
    rwa [norm_one] at H
  have hconst : 0≤(v^l)⁻¹ * (∏ i ∈ s,(1-v*‖z i‖)⁻¹) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg (fun i hi => inv_nonneg.mpr (hp i hi).le))
  change ‖A-L‖≤(v^l)⁻¹*(∏ i ∈ s,(1-v*‖z i‖)⁻¹) at habs
  have H := mul_le_mul habs hnormP (norm_nonneg _) hconst
  have E : ((v^l)⁻¹*(∏ i ∈ s,(1-v*‖z i‖)⁻¹))*(∏ i ∈ s,(1+‖z i‖)) =
      (v^l)⁻¹*(∏ i ∈ s,(1+‖z i‖)/(1-v*‖z i‖)) := by
    rw [mul_assoc, mul_comm (∏ i ∈ s,(1-v*‖z i‖)⁻¹),
      ← Finset.prod_mul_distrib]
    simp only [div_eq_mul_inv]
  rw [E] at H
  have J := cauchy_finite_relative_majorant_le s (fun i => ‖z i‖) hq₀ hq₁
    (fun _ _ => norm_nonneg _) hz hM l
  have K := H.trans J
  have hnP : 0<‖P‖ := norm_pos_iff.mpr hP
  change ‖A-L‖≤‖L‖*_
  dsimp only [L]
  rw [norm_inv,← div_eq_inv_mul]
  exact (le_div_iff₀ hnP).mpr K

#print axioms cauchy_finite_relative_error_le

end Nuttall
