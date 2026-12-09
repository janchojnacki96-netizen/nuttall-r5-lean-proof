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

/-- On the common interval, the full and model genuine weights give
the same two-sided comparison for a consecutive family and for
any single omitted column, with positive canonical orientation. -/
theorem eventually_actualCanonicalFullAndOmission_compare :
    ∀ᶠ r : ℕ in atTop, ∀ n L : ℕ, n+1 ≤ r → r ≤ L →
      ∀ b : ℝ, 0 < b → b < shiftCriticalCutoff r →
        (CanonicalEvalComparison 0 b (range thetaKnot) (Real.exp 104000)
          (fun j : Fin (n+1) => shiftedMoment (L-1+j.val))
          (fun j : Fin (n+1) => tailMomentWeight (L-1+j.val)) ∧
        CanonicalEvalComparison 0 b (range thetaKnot) (Real.exp 104000)
          (fun j : Fin (n+1) => tailMomentWeight (L-1+j.val))
          (fun j : Fin (n+1) => shiftedMoment (L-1+j.val))) ∧
        ∀ q : Fin (n+1),
        CanonicalEvalComparison 0 b (range thetaKnot) (Real.exp 104000)
          (fun j : Fin n => shiftedMoment (L-1+(q.succAbove j).val))
          (fun j : Fin n => tailMomentWeight (L-1+(q.succAbove j).val)) ∧
        CanonicalEvalComparison 0 b (range thetaKnot) (Real.exp 104000)
          (fun j : Fin n => tailMomentWeight (L-1+(q.succAbove j).val))
          (fun j : Fin n => shiftedMoment (L-1+(q.succAbove j).val)) := by
  filter_upwards [eventually_actualCanonicalWeights_budget, eventually_actualCanonicalPrimitiveData]
    with r hW hP n L hr hL b hb hbB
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
  have FG := canonical_compare_full_and_one_omission (countable_range thetaKnot) hb.le
    n f g V hV₀ hf hg hFG
  have GF := canonical_compare_full_and_one_omission (countable_range thetaKnot) hb.le
    n g f V hV₀ hg hf hGF
  have hm {p : ℕ} (f' g' : Fin p → ℝ → ℝ) :
      CanonicalEvalComparison 0 b (range thetaKnot) (Real.exp (canonicalPrimitiveBudget (n+1) V)) f' g' →
      CanonicalEvalComparison 0 b (range thetaKnot) (Real.exp 104000) f' g' := by
    intro H u hu huJ huS
    obtain ⟨hP₁, hP₂, hCompare⟩ := H u hu huJ huS
    exact ⟨hP₁,hP₂,hCompare.trans (mul_le_mul_of_nonneg_right hK hP₂.le)⟩
  exact ⟨⟨hm _ _ FG.1, hm _ _ GF.1⟩, fun q => ⟨hm _ _ (FG.2 q), hm _ _ (GF.2 q)⟩⟩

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
          (fun j : Fin n => shiftedMoment (L-1+(q.succAbove j).val)) :=
  eventually_actualCanonicalFullAndOmission_compare.mono
    (fun _ H n L hr hL b hb hbB => (H n L hr hL b hb hbB).2)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_actualCanonicalOmission_compare

#print axioms Nuttall.LimitTwo.eventually_actualCanonicalFullAndOmission_compare
