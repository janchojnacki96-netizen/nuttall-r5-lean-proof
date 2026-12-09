import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Distinct-zero propagation for the successive divisions and derivatives
used in §2 of the limit-two manuscript. -/

namespace Nuttall.LimitTwo

open Set

/-- Distinct, ordered zeros on a set. No multiplicity convention is needed. -/
def HasOrderedZeros (S : Set ℝ) (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ j, x j ∈ S) ∧ (∀ j, f (x j) = 0)

/-- Dividing by a nonzero continuous weight preserves the initial zeros;
Rolle gives distinct derivative zeros in the disjoint intervening intervals. -/
theorem orderedZeros_rolle_div {S : Set ℝ} (hS : OrdConnected S)
    {f w : ℝ → ℝ} (hf : ContinuousOn f S) (hw : ContinuousOn w S)
    (hnz : ∀ t ∈ S, w t ≠ 0) {n : ℕ} (h : HasOrderedZeros S f (n + 1)) :
    HasOrderedZeros S (deriv (fun t => f t / w t)) n := by
  obtain ⟨x, hx, hxS, hx0⟩ := h
  have hc : ContinuousOn (fun t => f t / w t) S := hf.div hw hnz
  have hex (i : Fin n) : ∃ c ∈ Ioo (x i.castSucc) (x i.succ),
      deriv (fun t => f t / w t) c = 0 := by
    refine exists_deriv_eq_zero (hx Fin.castSucc_lt_succ)
      (hc.mono (hS.out (hxS _) (hxS _))) ?_
    simp only [hx0, zero_div]
  choose c hcI hc0 using hex
  refine ⟨c, ?_, ?_, hc0⟩
  · intro i j hij
    have hij' : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt hij
    exact (hcI i).2.trans_le (hx.monotone hij') |>.trans (hcI j).1
  · intro i
    exact hS.out (hxS _) (hxS _) ⟨(hcI i).1.le, (hcI i).2.le⟩

/-- If the n-th weighted derivative never vanishes, the initial function cannot
have n+1 distinct zeros. The hypotheses here are just those for the abstract
ladder, not an assertion that the manuscript's Wronskians already supply it. -/
theorem not_orderedZeros_of_weighted_derivatives {S : Set ℝ} (hS : OrdConnected S)
    (n : ℕ) (f w : ℕ → ℝ → ℝ)
    (hfc : ∀ j < n, ContinuousOn (f j) S)
    (hwc : ∀ j < n, ContinuousOn (w j) S)
    (hw0 : ∀ j < n, ∀ t ∈ S, w j t ≠ 0)
    (hstep : ∀ j < n, ∀ t ∈ S, f (j + 1) t = deriv (fun s => f j s / w j s) t)
    (hfn : ∀ t ∈ S, f n t ≠ 0) :
    ¬ HasOrderedZeros S (f 0) (n + 1) := by
  induction n generalizing f w with
  | zero =>
      rintro ⟨x, _, hxS, hx0⟩
      exact hfn (x 0) (hxS 0) (hx0 0)
  | succ n ih =>
      intro h
      obtain ⟨x, hx, hxS, hx0⟩ :=
        orderedZeros_rolle_div hS (hfc 0 (Nat.zero_lt_succ n)) (hwc 0 (Nat.zero_lt_succ n))
          (hw0 0 (Nat.zero_lt_succ n)) h
      refine ih (fun j => f (j + 1)) (fun j => w (j + 1))
        (fun j hj => hfc _ (by omega)) (fun j hj => hwc _ (by omega))
        (fun j hj => hw0 _ (by omega)) (fun j hj => hstep _ (by omega)) hfn ?_
      exact ⟨x, hx, hxS, fun i => (hstep 0 (Nat.zero_lt_succ n) (x i) (hxS i)).trans (hx0 i)⟩

/-- Alternating strict signs produce one distinct interior zero in each gap. -/
theorem orderedZeros_of_alternating_signs {S : Set ℝ} (hS : OrdConnected S)
    {f : ℝ → ℝ} (hf : ContinuousOn f S) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hxS : ∀ i, x i ∈ S)
    (hsgn : ∀ i : Fin n, f (x i.castSucc) * f (x i.succ) < 0) :
    HasOrderedZeros S f n := by
  have hex (i : Fin n) : ∃ c ∈ Ioo (x i.castSucc) (x i.succ), f c = 0 := by
    have hab := (hx (Fin.castSucc_lt_succ (i := i))).le
    have hc := hf.mono (hS.out (hxS i.castSucc) (hxS i.succ))
    rcases mul_neg_iff.mp (hsgn i) with h | h
    · exact intermediate_value_Ioo' hab hc ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo hab hc ⟨h.1, h.2⟩
  choose c hcI hc0 using hex
  refine ⟨c, ?_, ?_, hc0⟩
  · intro i j hij
    have hij' : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hij
    exact (hcI i).2.trans_le (hx.monotone hij') |>.trans (hcI j).1
  · intro i
    exact hS.out (hxS _) (hxS _) ⟨(hcI i).1.le, (hcI i).2.le⟩

/-- The two sides of the intended §2/§12 contradiction, in a form that only
requires strict alternating signs and no accounting of zero multiplicities. -/
theorem not_alternating_signs_of_weighted_derivatives {S : Set ℝ} (hS : OrdConnected S)
    (n : ℕ) (f w : ℕ → ℝ → ℝ) (hf0 : ContinuousOn (f 0) S)
    (hfc : ∀ j < n, ContinuousOn (f j) S)
    (hwc : ∀ j < n, ContinuousOn (w j) S)
    (hw0 : ∀ j < n, ∀ t ∈ S, w j t ≠ 0)
    (hstep : ∀ j < n, ∀ t ∈ S, f (j + 1) t = deriv (fun s => f j s / w j s) t)
    (hfn : ∀ t ∈ S, f n t ≠ 0)
    (x : Fin (n + 1 + 1) → ℝ) (hx : StrictMono x) (hxS : ∀ i, x i ∈ S) :
    ¬ (∀ i : Fin (n + 1), f 0 (x i.castSucc) * f 0 (x i.succ) < 0) := by
  intro hsgn
  exact not_orderedZeros_of_weighted_derivatives hS n f w hfc hwc hw0 hstep hfn
    (orderedZeros_of_alternating_signs hS hf0 x hx hxS hsgn)

#print axioms orderedZeros_rolle_div
#print axioms orderedZeros_of_alternating_signs
#print axioms not_orderedZeros_of_weighted_derivatives
#print axioms not_alternating_signs_of_weighted_derivatives

end Nuttall.LimitTwo
