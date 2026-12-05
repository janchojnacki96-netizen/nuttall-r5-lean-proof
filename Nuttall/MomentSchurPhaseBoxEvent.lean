import Nuttall.MomentSchurPhaseBoxConditionalMoment
import Nuttall.MomentSchurPhaseBoxPositiveMass
import Mathlib.Algebra.BigOperators.Field

namespace Nuttall

open scoped BigOperators Classical

/-- A raw sum over conditioned matrices is the box sum with the
rectangle indicator. This preserves the matrix multiplicities. -/
theorem schurPhaseConditionedBox_sum_indicator {n m L r : ℕ} (hn : n≤L+1)
    (F : (Fin n × Fin m → Fin (r+1)) → ℝ) :
    let E (u : Fin n × Fin m → Fin (r+1)) :=
      if ∀ k, (schurGrowthTableauEquiv_rows hn (schurPhaseBoxMatrix u)).1.val k≤r
        then (1:ℝ) else 0
    (∑ u : SchurPhaseConditionedBox (m:=m) hn r, F u.val)=
      ∑ u, F u*E u := by
  dsimp only
  let P (u : Fin n × Fin m → Fin (r+1)) : Prop :=
    ∀ k, (schurGrowthTableauEquiv_rows hn (schurPhaseBoxMatrix u)).1.val k≤r
  change (∑ u : {u // P u}, F u.val) = ∑ u, F u*(if P u then 1 else 0)
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) F, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> simp

/-- Remove the unconditioned geometric normalizer from a comparison.
The remaining denominator is the positive mass of the conditioned
determinant, not the mass of the entire box. -/
theorem schurPhaseConditionedBox_normalized_le {n m L r : ℕ} (hn : n≤L+1)
    (q : Fin n × Fin m → ℝ) (hq₀ : ∀ i, 0≤q i)
    (F : (Fin n × Fin m → Fin (r+1)) → ℝ) {M : ℝ} :
    let E (u : Fin n × Fin m → Fin (r+1)) :=
      if ∀ k, (schurGrowthTableauEquiv_rows hn (schurPhaseBoxMatrix u)).1.val k≤r
        then (1:ℝ) else 0
    let p (i : Fin n × Fin m) := @phaseBoxGeometricLaw (q i) r
    let w (u : Fin n × Fin m → Fin (r+1)) := phaseProductWeight p u
    let μ (u : Fin n × Fin m → Fin (r+1)) := ∏ j, (q j)^(u j).val
    let Z := ∑ u : SchurPhaseConditionedBox (m:=m) hn r, μ u.val
    (∑ u, w u*(F u*E u)) ≤ (∑ u, w u*E u)*M →
    (∑ u : SchurPhaseConditionedBox (m:=m) hn r, μ u.val*F u.val)/Z≤M := by
  dsimp only
  intro h
  let μ (u : Fin n × Fin m → Fin (r+1)) := ∏ j, (q j)^(u j).val
  let ps := ∏ i : Fin n × Fin m, phaseBoxGeometricNorm (q i) r
  let Z := ∑ u : SchurPhaseConditionedBox (m:=m) hn r, μ u.val
  let E (u : Fin n × Fin m → Fin (r+1)) :=
    if ∀ k, (schurGrowthTableauEquiv_rows hn (schurPhaseBoxMatrix u)).1.val k≤r
      then (1:ℝ) else 0
  have hp : 0<ps :=
    Finset.prod_pos fun i _ => phaseBoxGeometricNorm_pos (hq₀ i) r
  have hz : 0<Z := lt_of_lt_of_le (by norm_num)
    (schurPhaseConditionedBox_absolute_total_ge_one hn r q hq₀)
  have he (u) : phaseProductWeight (fun i => @phaseBoxGeometricLaw (q i) r) u = μ u/ps :=
    phaseBoxGeometricLaw_product_eq q r u
  change (∑ u, phaseProductWeight (fun i => @phaseBoxGeometricLaw (q i) r) u*(F u*E u)) ≤
    (∑ u, phaseProductWeight (fun i => @phaseBoxGeometricLaw (q i) r) u*E u)*M at h
  simp_rw [he, div_mul_eq_mul_div, ← Finset.sum_div] at h
  have H := h
  rw [div_mul_eq_mul_div] at H
  have J := (div_le_div_iff_of_pos_right hp).mp H
  simp_rw [← mul_assoc] at J
  rw [← schurPhaseConditionedBox_sum_indicator hn (fun u => μ u*F u),
    ← schurPhaseConditionedBox_sum_indicator hn μ] at J
  exact (div_le_iff₀ hz).mpr (J.trans_eq (mul_comm _ _))

#print axioms schurPhaseConditionedBox_sum_indicator
#print axioms schurPhaseConditionedBox_normalized_le

end Nuttall
