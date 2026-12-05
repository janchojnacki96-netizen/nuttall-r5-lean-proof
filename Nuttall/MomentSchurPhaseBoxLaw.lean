import Nuttall.MomentSchurPhaseTruncatedMoments
import Nuttall.MomentSchurPhaseProductBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

namespace Nuttall

open scoped BigOperators

noncomputable def phaseBoxGeometricNorm (q : ℝ) (K : ℕ) : ℝ :=
  ∑ i : Fin (K+1), q^i.val

noncomputable def phaseBoxGeometricLaw (q : ℝ) {K : ℕ} (i : Fin (K+1)) : ℝ :=
  q^i.val / phaseBoxGeometricNorm q K

theorem phaseBoxGeometricNorm_pos {q : ℝ} (hq : 0≤q) (K : ℕ) :
    0<phaseBoxGeometricNorm q K := by
  have H : (q^(0:Fin (K+1)).val)≤phaseBoxGeometricNorm q K :=
    Finset.single_le_sum (f:=fun i : Fin (K+1) => q^i.val)
      (fun i _ => pow_nonneg hq i.val) (Finset.mem_univ 0)
  simpa only [Fin.val_zero,pow_zero] using (show 0<(1:ℝ) by norm_num).trans_le
    (by simpa only [Fin.val_zero,pow_zero] using H)

theorem phaseBoxGeometricLaw_nonneg {q : ℝ} (hq : 0≤q) {K : ℕ} (i : Fin (K+1)) :
    0≤phaseBoxGeometricLaw q i :=
  div_nonneg (pow_nonneg hq _) (phaseBoxGeometricNorm_pos hq K).le

theorem phaseBoxGeometricLaw_total {q : ℝ} (hq : 0≤q) (K : ℕ) :
    (∑ i : Fin (K+1), phaseBoxGeometricLaw q i)=1 := by
  simp only [phaseBoxGeometricLaw,← Finset.sum_div]
  exact div_self (phaseBoxGeometricNorm_pos hq K).ne'

private theorem phaseBoxGeometricLaw_expectation_le {q M : ℝ} {K : ℕ}
    (hq : 0≤q) (hq' : q<1) (g : ℕ → ℝ)
    (h : (∑ i ∈ Finset.range (K+1), schurGeometricMass q i * g i) ≤
      (∑ i ∈ Finset.range (K+1), schurGeometricMass q i) * M) :
    (∑ i : Fin (K+1), phaseBoxGeometricLaw q i*g i.val) ≤ M := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => schurGeometricMass q i * g i),
    ← Fin.sum_univ_eq_sum_range (schurGeometricMass q)] at h
  simp only [schurGeometricMass,mul_assoc,← Finset.mul_sum] at h
  have H := le_of_mul_le_mul_left h (sub_pos.mpr hq')
  simp only [phaseBoxGeometricLaw,div_mul_eq_mul_div,← Finset.sum_div]
  exact (div_le_iff₀ (phaseBoxGeometricNorm_pos hq K)).mpr (by
    simpa only [phaseBoxGeometricNorm,mul_comm M] using H)

theorem phaseBoxGeometricLaw_moments {q : ℝ} (hq : 0≤q) (hq' : q<1) (K : ℕ) :
    (∑ i : Fin (K+1), phaseBoxGeometricLaw q i*(i.val:ℝ)) ≤ q/(1-q) ∧
    (∑ i : Fin (K+1), phaseBoxGeometricLaw q i*(i.val:ℝ)^2) ≤ (q/(1-q))^2+q/(1-q)^2 := by
  constructor
  · exact phaseBoxGeometricLaw_expectation_le hq hq' (fun i => (i:ℝ))
      (schurGeometricMass_partial_mean_le hq hq' K)
  · have H := phaseBoxGeometricLaw_expectation_le hq hq' (fun i => (i:ℝ)^2)
      (schurGeometricMass_partial_second_le hq hq' K)
    refine H.trans_eq ?_
    have hne := (sub_pos.mpr hq').ne'
    field_simp [hne]
    ring

#print axioms phaseBoxGeometricLaw_total
#print axioms phaseBoxGeometricLaw_moments

end Nuttall
