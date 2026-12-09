import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Quantitative canonical-weight costs for §3, keeping the multiplicity
P−k+1 instead of multiplying an entire error by P. -/

namespace Nuttall.LimitTwo

open scoped BigOperators

/-- At each level ≥2 the canonical weight is the adjacent Wronskian
quotient. Three pointwise logarithmic errors suffice to compare it. -/
theorem canonicalWeight_log_diff_le {Wprev Wcenter Wnext Vprev Vcenter Vnext
    Eprev Ecenter Enext : ℝ}
    (hWp : 0 < Wprev) (hWc : 0 < Wcenter) (hWn : 0 < Wnext)
    (hVp : 0 < Vprev) (hVc : 0 < Vcenter) (hVn : 0 < Vnext)
    (hp : |Real.log Wprev-Real.log Vprev| ≤ Eprev)
    (hc : |Real.log Wcenter-Real.log Vcenter| ≤ Ecenter)
    (hn : |Real.log Wnext-Real.log Vnext| ≤ Enext) :
    |Real.log (Wnext*Wprev/Wcenter^2)-Real.log (Vnext*Vprev/Vcenter^2)| ≤
      Enext+Eprev+2*Ecenter := by
  rw [Real.log_div (mul_pos hWn hWp).ne' (pow_pos hWc _).ne',
    Real.log_div (mul_pos hVn hVp).ne' (pow_pos hVc _).ne',
    Real.log_mul hWn.ne' hWp.ne', Real.log_mul hVn.ne' hVp.ne',
    Real.log_pow, Real.log_pow]
  apply abs_le.mpr
  constructor <;> push_cast <;> linarith only [(abs_le.mp hp).1, (abs_le.mp hp).2,
    (abs_le.mp hc).1, (abs_le.mp hc).2, (abs_le.mp hn).1, (abs_le.mp hn).2]

/-- The factor 4 in the canonical-weight multiplicity budget. Initial
errors with nonpositive indices are zero, encoded here by shifted
sequences with a zero prefix. -/
theorem canonicalWeight_weighted_logBudget_le (p : ℕ) (E : ℕ → ℝ)
    (hE : ∀ i, 0 ≤ E i) :
    (∑ i ∈ Finset.range p, ((p-i:ℕ):ℝ) *
      (E i + (if 1 ≤ i then 2*E (i-1) else 0) +
        (if 2 ≤ i then E (i-2) else 0))) ≤
      4*∑ i ∈ Finset.range p, ((p-i:ℕ):ℝ)*E i := by
  let W (i : ℕ) : ℝ := ((p-i:ℕ):ℝ)
  let A (i : ℕ) := W i*E i
  have H (s : ℕ) :
      (∑ i ∈ Finset.range p, W i*(if s ≤ i then E (i-s) else 0)) ≤
        ∑ i ∈ Finset.range p, A i := by
    calc
      _ = ∑ i ∈ (Finset.range p).filter fun i => s ≤ i, W i*E (i-s) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_injOn (fun i : ℕ => i-s)
        · intro i hi j hj hij
          have hi' := (Finset.mem_filter.mp hi).2
          have hj' := (Finset.mem_filter.mp hj).2
          change i-s = j-s at hij
          omega
        · intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          apply Finset.mem_range.mpr
          change i-s < p
          have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          omega
        · intro i hi
          unfold A W
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show p-i ≤ p-(i-s) by omega)) (hE _)
        · intro j _ _
          unfold A W
          exact mul_nonneg (Nat.cast_nonneg _) (hE _)
  have he (i : ℕ) :
      W i*(E i+(if 1 ≤ i then 2*E (i-1) else 0)+(if 2 ≤ i then E (i-2) else 0)) =
        A i+2*(W i*(if 1 ≤ i then E (i-1) else 0))+(W i*(if 2 ≤ i then E (i-2) else 0)) := by
    unfold A
    split_ifs <;> ring
  change (∑ i ∈ Finset.range p, W i *
    (E i + (if 1 ≤ i then 2*E (i-1) else 0) +
      (if 2 ≤ i then E (i-2) else 0))) ≤ 4*∑ i ∈ Finset.range p, A i
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [H 1, H 2]

/-- The exact multiplicity in the canonical-weight comparison costs a
squared geometric denominator, not a factor proportional to the rank. -/
theorem canonicalWeight_weighted_geom_le (p : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1) :
    (∑ i ∈ Finset.range p, ((i:ℝ)+1)*z^i) ≤ (1/(1-z))^2 := by
  let S := 1/(1-z)
  have hS : 0 ≤ S := by unfold S; positivity
  have hgeo (m : ℕ) : (∑ i ∈ Finset.range m, z^i) ≤ S := by
    unfold S
    apply (le_div_iff₀ (sub_pos.mpr hz₁)).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hz _)
  have he : S+z*S^2 = S^2 := by unfold S; field_simp; ring
  induction p with
  | zero => simp [sq_nonneg]
  | succ p ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, pow_succ, Nat.cast_zero, zero_add, pow_zero, mul_one]
    have hsplit (i : ℕ) :
        ((i:ℝ)+1+1)*(z^i*z) = z*(((i:ℝ)+1)*z^i)+z*z^i := by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hih : z*(∑ i ∈ Finset.range p, ((i:ℝ)+1)*z^i) ≤ z*S^2 :=
      mul_le_mul_of_nonneg_left ih hz
    have hg : z*(∑ i ∈ Finset.range p, z^i)+1 ≤ S := by
      have hh := hgeo (p+1)
      rw [Finset.sum_range_succ'] at hh
      simp only [pow_succ, pow_zero, ← Finset.sum_mul] at hh
      simpa only [mul_comm] using hh
    linarith only [hih, hg, he]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.canonicalWeight_log_diff_le
#print axioms Nuttall.LimitTwo.canonicalWeight_weighted_logBudget_le
#print axioms Nuttall.LimitTwo.canonicalWeight_weighted_geom_le
