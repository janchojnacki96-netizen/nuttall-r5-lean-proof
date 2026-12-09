import Nuttall.LimitTwoCanonicalOneOmission
import Mathlib.Tactic.GCongr

/-! Quantitative integration of the exact one-omission steps, with
no sign loss or cardinality inflation at the anchored step. -/

namespace Nuttall.LimitTwo

open Filter Set Matrix MeasureTheory
open scoped BigOperators

/-- Two sets of weights compared at all regular nodes in a common
interval, independently of the selected nodes in the determinant. -/
def CanonicalLeadingComparison (f g : ℕ → ℕ → ℝ → ℝ) (p : ℕ)
    (a b : ℝ) (S : Set ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ i < p, ∀ x ∈ Ioc a b, x ∉ S →
    0 < f i 0 x ∧ 0 < g i 0 x ∧ f i 0 x ≤ Real.exp (E i)*g i 0 x

private theorem adjacentCanonical_integrals_compare {n : ℕ} {a b C : ℝ} {S : Set ℝ}
    (hS : S.Countable) (v : Fin (n+1) → ℝ) (hv : StrictMono v)
    (hvJ : ∀ i, v i ∈ Icc a b) (f g : Fin n → ℝ → ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume a b)
    (hg : ∀ j, IntervalIntegrable (g j) volume a b)
    (hCmp : ∀ u : Fin n → ℝ, StrictMono u → (∀ i, u i ∈ Ioc a b) →
      (∀ i, u i ∉ S) →
      0 < canonicalEval f u ∧ 0 < canonicalEval g u ∧
        canonicalEval f u ≤ C*canonicalEval g u) :
    let μ := Measure.pi (fun i => volume.restrict (Ioc (v i.castSucc) (v i.succ)))
    0 < (∫ u, canonicalEval f u ∂μ) ∧
    0 < (∫ u, canonicalEval g u ∂μ) ∧
    (∫ u, canonicalEval f u ∂μ) ≤ C*(∫ u, canonicalEval g u ∂μ) := by
  intro μ
  have hFI : Integrable (canonicalEval f) μ := by
    apply integrable_evaluation_det
    intro i j
    apply (hf j).1.mono_set
    exact Ioc_subset_Ioc (hvJ i.castSucc).1 (hvJ i.succ).2
  have hGI : Integrable (canonicalEval g) μ := by
    apply integrable_evaluation_det
    intro i j
    apply (hg j).1.mono_set
    exact Ioc_subset_Ioc (hvJ i.castSucc).1 (hvJ i.succ).2
  have H (u : Fin n → ℝ)
      (hu : ∀ i, u i ∈ Ioc (v i.castSucc) (v i.succ) ∧ u i ∉ S) :=
    hCmp u (strictMono_of_adjacent_Ioc hv.monotone (fun i => (hu i).1))
      (fun i => ⟨(hvJ i.castSucc).1.trans_lt (hu i).1.1,
        (hu i).1.2.trans (hvJ i.succ).2⟩) (fun i => (hu i).2)
  refine ⟨integral_adjacent_Ioc_pos hv hS _ hFI (fun u hu => (H u hu).1),
    integral_adjacent_Ioc_pos hv hS _ hGI (fun u hu => (H u hu).2.1), ?_⟩
  rw [← integral_const_mul]
  apply integral_mono_ae hFI (hGI.const_mul C)
  have he : ∀ᵐ u ∂μ, ∀ i, u i ∈ Ioc (v i.castSucc) (v i.succ) ∧ u i ∉ S := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun i => volume.restrict (Ioc (v i.castSucc) (v i.succ))) (i := i)).eventually
        ((ae_restrict_mem measurableSet_Ioc).and (hS.ae_notMem _))
  exact he.mono (fun u hu => (H u hu).2.2)

private theorem canonical_product_row_weights {n : ℕ} (u : Fin n → ℝ)
    (f g : ℝ → ℝ) (E : ℝ)
    (h : ∀ i, 0 < f (u i) ∧ 0 < g (u i) ∧ f (u i) ≤ Real.exp E*g (u i)) :
    0 < (∏ i, f (u i)) ∧ 0 < (∏ i, g (u i)) ∧
      (∏ i, f (u i)) ≤ Real.exp ((n:ℝ)*E)*(∏ i, g (u i)) := by
  refine ⟨Finset.prod_pos (fun i _ => (h i).1), Finset.prod_pos (fun i _ => (h i).2.1), ?_⟩
  calc
    _ ≤ ∏ i : Fin n, Real.exp E*g (u i) :=
      Finset.prod_le_prod₀ (fun i _ => (h i).1.le) (fun i _ => (h i).2.2)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul]

private theorem canonical_product_with_integral {n p : ℕ} {A B C D E budget : ℝ}
    (hn : n ≤ p) (hE : 0 ≤ E) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hFG : A ≤ Real.exp ((n:ℝ)*E)*B)
    (hInner : C ≤ Real.exp budget*D) :
    0 < A*C ∧ 0 < B*D ∧ A*C ≤ Real.exp ((p:ℝ)*E+budget)*(B*D) := by
  refine ⟨mul_pos hA hC, mul_pos hB hD, ?_⟩
  calc
    _ ≤ (Real.exp ((n:ℝ)*E)*B)*(Real.exp budget*D) :=
      (mul_le_mul_of_nonneg_left hInner hA.le).trans (mul_le_mul_of_nonneg_right hFG (by positivity))
    _ = Real.exp ((n:ℝ)*E+budget)*(B*D) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hn' : (n:ℝ) ≤ p := by exact_mod_cast hn
      linarith only [mul_le_mul_of_nonneg_right hn' hE]

/-- Strict sign comparison for one family pair at all regular ordered nodes. -/
def CanonicalEvalComparison {n : ℕ} (a b : ℝ) (S : Set ℝ) (C : ℝ)
    (f g : Fin n → ℝ → ℝ) : Prop :=
  ∀ u : Fin n → ℝ, StrictMono u → (∀ i, u i ∈ Ioc a b) → (∀ i, u i ∉ S) →
    0 < canonicalEval f u ∧ 0 < canonicalEval g u ∧ canonicalEval f u ≤ C*canonicalEval g u

private theorem canonical_compare_lift {n m p : ℕ} {a b E budget : ℝ} {S : Set ℝ}
    (hS : S.Countable) (hm : m ≤ p) (hE : 0 ≤ E)
    (u : Fin m → ℝ) (v : Fin (n+1) → ℝ) (hv : StrictMono v)
    (hvJ : ∀ i, v i ∈ Icc a b) (w z : ℝ → ℝ)
    (hW : ∀ i, 0 < w (u i) ∧ 0 < z (u i) ∧ w (u i) ≤ Real.exp E*z (u i))
    (f g : Fin n → ℝ → ℝ)
    (hFI : ∀ j, IntervalIntegrable (f j) volume a b)
    (hGI : ∀ j, IntervalIntegrable (g j) volume a b)
    (hComp : CanonicalEvalComparison a b S (Real.exp budget) f g) :
    let μ := Measure.pi (fun i => volume.restrict (Ioc (v i.castSucc) (v i.succ)))
    let A := (∏ i, w (u i))*(∫ u, canonicalEval f u ∂μ)
    let B := (∏ i, z (u i))*(∫ u, canonicalEval g u ∂μ)
    0 < A ∧ 0 < B ∧ A ≤ Real.exp ((p:ℝ)*E+budget)*B := by
  intro μ A B
  obtain ⟨hA, hB, hWb⟩ := canonical_product_row_weights u w z E hW
  obtain ⟨hC, hD, hIn⟩ := adjacentCanonical_integrals_compare hS v hv hvJ f g hFI hGI hComp
  exact canonical_product_with_integral hm hE hA hB hC hD hWb hIn

/-- At each step either the leading column is present and the omission
moves down by one, or the anchor inserts it and leaves an unomitted
family of the same inner dimension. The ambient width drops in both
branches. Thus the product of successive comparison factors has the
exact triangular multiplicity cap, independent of the omitted index. -/
theorem canonical_compare_full_and_one_omission {a b : ℝ} {S : Set ℝ} (hS : S.Countable)
    (hab : a ≤ b) (p : ℕ) (f g : ℕ → ℕ → ℝ → ℝ) (E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i)
    (hf : CanonicalPrimitiveData f (p+1) a b)
    (hg : CanonicalPrimitiveData g (p+1) a b)
    (hW : CanonicalLeadingComparison f g (p+1) a b S E) :
    CanonicalEvalComparison a b S (Real.exp (canonicalPrimitiveBudget (p+1) E))
      (fun j : Fin (p+1) => f 0 j.val) (fun j : Fin (p+1) => g 0 j.val) ∧
    ∀ q : Fin (p+1),
      CanonicalEvalComparison a b S (Real.exp (canonicalPrimitiveBudget (p+1) E))
        (fun j : Fin p => f 0 (q.succAbove j).val) (fun j : Fin p => g 0 (q.succAbove j).val) := by
  induction p generalizing f g E with
  | zero =>
    constructor
    · intro u hu huJ huS
      have H := hW 0 (by omega) (u 0) (huJ 0) (huS 0)
      simpa [canonicalEval, canonicalPrimitiveBudget, Matrix.det_fin_one] using H
    · intro q u hu huJ huS
      have H := Real.one_le_exp (hE 0)
      simpa [canonicalEval, canonicalPrimitiveBudget] using H
  | succ p ih =>
    let f' (i : ℕ) := f (i+1)
    let g' (i : ℕ) := g (i+1)
    let E' (i : ℕ) := E (i+1)
    let T := canonicalPrimitiveBudget (p+1) E'
    have hF' : CanonicalPrimitiveData f' (p+1) a b := by
      intro i j hij
      exact hf (i+1) j (by omega)
    have hG' : CanonicalPrimitiveData g' (p+1) a b := by
      intro i j hij
      exact hg (i+1) j (by omega)
    have hW' : CanonicalLeadingComparison f' g' (p+1) a b S E' := by
      intro i hi x hx hSx
      exact hW (i+1) (by omega) x hx hSx
    obtain ⟨hNext, hNextOmit⟩ := ih f' g' E' (fun i => hE (i+1)) hF' hG' hW'
    have hI₁ (j : ℕ) (hj : j < p+1) := (hf 0 j (by omega)).1
    have hI₂ (j : ℕ) (hj : j < p+1) := (hg 0 j (by omega)).1
    have hP₁ (j : ℕ) (hj : j < p+1) := (hf 0 j (by omega)).2
    have hP₂ (j : ℕ) (hj : j < p+1) := (hg 0 j (by omega)).2
    have hWeight {m : ℕ} (u : Fin m → ℝ) (hu : ∀ i, u i ∈ Ioc a b) (hn : ∀ i, u i ∉ S) :
        ∀ i, 0 < f 0 0 (u i) ∧ 0 < g 0 0 (u i) ∧
          f 0 0 (u i) ≤ Real.exp (E 0)*g 0 0 (u i) :=
      fun i => hW 0 (by omega) (u i) (hu i) (hn i)
    have hBudget : canonicalPrimitiveBudget (p+1+1) E = ((p+1+1:ℕ):ℝ)*E 0+T := by
      simp only [canonicalPrimitiveBudget_succ, Nat.cast_add, Nat.cast_one, T, E']
    constructor
    · intro u hu huJ huS
      have hW₀ := hWeight u huJ huS
      rw [canonicalEval_full_succ (f 0) (f 1) u hu.monotone huJ (fun i => (hW₀ i).1.ne') hI₁ hP₁,
        canonicalEval_full_succ (g 0) (g 1) u hu.monotone huJ (fun i => (hW₀ i).2.1.ne') hI₂ hP₂, hBudget]
      exact canonical_compare_lift hS (le_refl _) (hE 0) u u hu
        (fun i => ⟨(huJ i).1.le,(huJ i).2⟩) (f 0 0) (g 0 0) hW₀
        (fun j => f 1 j.val) (fun j => g 1 j.val)
        (fun j => hI₁ _ j.isLt) (fun j => hI₂ _ j.isLt) hNext
    · intro q u hu huJ huS
      have hW₀ := hWeight u huJ huS
      refine Fin.cases ?_ (fun q' => ?_) q
      · let v : Fin (p+1+1) → ℝ := Fin.cons a u
        have hv : StrictMono v := Fin.strictMono_cons.mpr ⟨fun i => (huJ i).1,hu⟩
        have hvJ (i : Fin (p+1+1)) : v i ∈ Icc a b := by
          refine Fin.cases (by simpa [v] using hab) (fun j => ?_) i
          exact ⟨(huJ j).1.le,(huJ j).2⟩
        rw [canonicalEval_drop_zero (f 0) (fun j => f 1 j.val) u hv.monotone huJ
          (fun j => hI₁ _ j.isLt) (fun j => hP₁ _ j.isLt),
          canonicalEval_drop_zero (g 0) (fun j => g 1 j.val) u hv.monotone huJ
          (fun j => hI₂ _ j.isLt) (fun j => hP₂ _ j.isLt), hBudget]
        exact canonical_compare_lift hS (show p+1 ≤ p+1+1 by omega) (hE 0) u v hv hvJ
          (f 0 0) (g 0 0) hW₀ (fun j => f 1 j.val) (fun j => g 1 j.val)
          (fun j => hI₁ _ j.isLt) (fun j => hI₂ _ j.isLt) hNext
      · rw [canonicalEval_drop_succ (f 0) (f 1) q' u hu.monotone huJ
          (fun i => (hW₀ i).1.ne') hI₁ hP₁,
          canonicalEval_drop_succ (g 0) (g 1) q' u hu.monotone huJ
          (fun i => (hW₀ i).2.1.ne') hI₂ hP₂, hBudget]
        exact canonical_compare_lift hS (show p+1 ≤ p+1+1 by omega) (hE 0) u u hu
          (fun i => ⟨(huJ i).1.le,(huJ i).2⟩) (f 0 0) (g 0 0) hW₀
          (fun j => f 1 (q'.succAbove j).val) (fun j => g 1 (q'.succAbove j).val)
          (fun j => hI₁ _ (q'.succAbove j).isLt) (fun j => hI₂ _ (q'.succAbove j).isLt)
          (hNextOmit q')

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.canonical_compare_full_and_one_omission
