import Nuttall.MomentCauchyScalarBound
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Nuttall

open scoped BigOperators Topology

/-- Homogeneity converts an omitted-degree condition into an exponential
penalty. Although used for rectangular Schur terms, this bound needs only
the degree of each summand. -/
theorem cauchy_finite_omitted_degree_le {ι : Type*} (s : Finset ι)
    (degree : ι → ℕ) (z : ι → ℂ) (l : ℕ) {v : ℝ} (hv : 1 ≤ v)
    (hdeg : ∀ i ∈ s, l ≤ degree i) :
    ‖∑ i ∈ s, z i‖ ≤ (v^l)⁻¹*(∑ i ∈ s, v^(degree i)*‖z i‖) := by
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hp : 0 < v^l := pow_pos (zero_lt_one.trans_le hv) _
  have hm := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hv (hdeg i hi)) (norm_nonneg (z i))
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hp).2 (by simpa only [mul_comm] using hm)

/-- A positive comparison quantity survives relative error strictly below
one, including when the computed approximant is initially complex. -/
theorem realPart_pos_of_cauchy_error {S : ℂ} {C e : ℝ} (hC : 0 < C) (he : e < 1)
    (h : ‖S-(C:ℂ)‖ ≤ C*e) : 0 < S.re := by
  have hnorm := (Complex.abs_re_le_norm (S-(C:ℂ))).trans h
  have hsub : |S.re-C| ≤ C*e := by simpa only [Complex.sub_re,Complex.ofReal_re] using hnorm
  have hlow := (abs_le.mp hsub).1
  have hCe := mul_lt_mul_of_pos_left he hC
  linarith

/-- The uniform finite-truncation bound passes to the limit before a
strict positive margin is inferred. -/
theorem realPart_pos_of_cauchy_error_limit {α : Type*} {L : Filter α} [L.NeBot]
    {S : α → ℂ} {C : α → ℝ} {S₀ : ℂ} {C₀ e : ℝ}
    (hS : Filter.Tendsto S L (𝓝 S₀)) (hC : Filter.Tendsto C L (𝓝 C₀))
    (hpos : 0 < C₀) (he : e < 1)
    (h : ∀ᶠ a in L, ‖S a-(C a:ℂ)‖ ≤ C a*e) : 0 < S₀.re := by
  have hCc : Filter.Tendsto (fun a => (C a:ℂ)) L (𝓝 (C₀:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hC
  exact realPart_pos_of_cauchy_error hpos he
    (le_of_tendsto_of_tendsto (hS.sub hCc).norm (hC.mul_const e) h)

#print axioms cauchy_finite_omitted_degree_le
#print axioms realPart_pos_of_cauchy_error_limit

end Nuttall
