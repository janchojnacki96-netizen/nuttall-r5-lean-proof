import Nuttall.LimitTwoActualCanonicalPrimitives
import Nuttall.LimitTwoCanonicalOneOmissionComparison

/-! Compact pointwise comparison of the actual omitted-column
determinants, with sign and reciprocal control on the same cube. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped BigOperators Topology

private theorem leading_le_exp_of_log_diff {A B e : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : Real.log A-Real.log B ≤ e) : A ≤ Real.exp e * B := by
  have H := Real.exp_le_exp.mpr h
  rw [Real.exp_sub, Real.exp_log hA, Real.exp_log hB] at H
  exact (div_le_iff₀ hB).mp H

/-- Both directions of the pointwise compact comparison, for any
single omitted column. At regular strictly ordered nodes the
determinants have the positive canonical orientation. -/
theorem eventually_actualCanonicalOmission_compare :
    ∀ᶠ r : ℕ in atTop, ∀ n L : ℕ, n+1 ≤ r → r ≤ L →
      ∀ b : ℝ, 0 < b → b < shiftCriticalCutoff r → ∀ q : Fin (n+1),
        CanonicalEvalComparison 0 b (range thetaKnot) (Real.exp 104000)
          (fun j : Fin n => shiftedMoment (L-1+(q.succAbove j).val))
          (fun j : Fin n => tailMomentWeight (L-1+(q.succAbove j).val)) ∧
        CanonicalEvalComparison 0 b (range thetaKnot) (Real.exp 104000)
          (fun j : Fin n => tailMomentWeight (L-1+(q.succAbove j).val))
          (fun j : Fin n => shiftedMoment (L-1+(q.succAbove j).val)) := by
  filter_upwards [eventually_actualCanonicalWeights_budget, eventually_actualCanonicalPrimitiveData]
    with r hW hP n L hr hL b hb hbB q
  let f (d : ℕ) := canonicalReduce^[d] (fun j => shiftedMoment (L-1+j))
  let g (d : ℕ) := canonicalReduce^[d] (fun j => tailMomentWeight (L-1+j))
  let S := range thetaKnot
  obtain ⟨V, hV₀, hV, hVW⟩ := hW (n+1) L hr hL
  obtain ⟨hf, hg⟩ := hP (n+1) L hr hL b hb hbB
  have hFG : CanonicalLeadingComparison f g (n+1) 0 b S V := by
    intro i hi u hu huS
    obtain ⟨hF, hG, hDelta⟩ := hVW i hi u hu.1 (hu.2.trans_lt hbB).le
      (fun l _ hl => huS ⟨l,hl.symm⟩)
    exact ⟨hF, hG, leading_le_exp_of_log_diff hF hG (abs_le.mp hDelta).2⟩
  have hGF : CanonicalLeadingComparison g f (n+1) 0 b S V := by
    intro i hi u hu huS
    obtain ⟨hF, hG, hDelta⟩ := hVW i hi u hu.1 (hu.2.trans_lt hbB).le
      (fun l _ hl => huS ⟨l,hl.symm⟩)
    refine ⟨hG, hF, leading_le_exp_of_log_diff hG hF ?_⟩
    have H : -(V i) ≤ Real.log (f i 0 u)-Real.log (g i 0 u) := (abs_le.mp hDelta).1
    change Real.log (g i 0 u)-Real.log (f i 0 u) ≤ V i
    linarith only [H]
  have hK : Real.exp (canonicalPrimitiveBudget (n+1) V) ≤ Real.exp 104000 :=
    Real.exp_le_exp.mpr hV
  have FG := (canonical_compare_full_and_one_omission (countable_range thetaKnot) hb.le
    n f g V hV₀ hf hg hFG).2 q
  have GF := (canonical_compare_full_and_one_omission (countable_range thetaKnot) hb.le
    n g f V hV₀ hg hf hGF).2 q
  constructor
  · intro u hu huJ huS
    obtain ⟨hP₁, hP₂, hCompare⟩ := FG u hu huJ huS
    exact ⟨hP₁,hP₂,hCompare.trans (mul_le_mul_of_nonneg_right hK hP₂.le)⟩
  · intro u hu huJ huS
    obtain ⟨hP₁, hP₂, hCompare⟩ := GF u hu huJ huS
    exact ⟨hP₁,hP₂,hCompare.trans (mul_le_mul_of_nonneg_right hK hP₂.le)⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_actualCanonicalOmission_compare
