import Nuttall.LimitTwoCanonicalAnchorIteration
import Nuttall.LimitTwoCanonicalLogBudget
import Nuttall.WronskianReduction

/-! Identification of the weights at every canonical reduction depth,
using only the existing normalized Wronskian identity. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped ContDiff

/-- Prefix Wronskian of a family indexed by nonnegative integers. -/
noncomputable def canonicalPrefix (f : ℕ → ℝ → ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  familyWronskian (fun j : Fin k => f j.val) u

@[simp] theorem canonicalPrefix_zero (f : ℕ → ℝ → ℝ) (u : ℝ) :
    canonicalPrefix f 0 u = 1 := by simp [canonicalPrefix, familyWronskian]

@[simp] theorem canonicalPrefix_one (f : ℕ → ℝ → ℝ) (u : ℝ) :
    canonicalPrefix f 1 u = f 0 u := by simp [canonicalPrefix, familyWronskian, Matrix.det_fin_one]

theorem canonicalPrefix_eq_pow_mul_reduce (f : ℕ → ℝ → ℝ) (k : ℕ) (u : ℝ)
    (hf : ∀ j ≤ k, ContDiffAt ℝ k (f j) u) (hf₀ : f 0 u ≠ 0) :
    canonicalPrefix f (k+1) u = f 0 u^(k+1)*canonicalPrefix (canonicalReduce f) k u := by
  let F (j : Fin (k+1)) := f j.val
  have H := familyWronskian_eq_pow_mul_reduced F u
    (fun j => hf j.val (by omega)) hf₀
  change familyWronskian F u = _
  rw [H]
  rfl

/-- The leading weight at reduction depth d is the quotient of
three adjacent original prefix Wronskians (or just W_1 at depth 0).
Strictly positive original prefixes ensure nonzero denominators. -/
theorem canonicalLeading_eq_prefix_quotient_of_finiteJet (d n : ℕ) (f : ℕ → ℝ → ℝ) (u : ℝ)
    (hdn : d < n)
    (hf : ∀ j < n, ContDiffAt ℝ ((n-1:ℕ):ℕ∞ω) (f j) u)
    (hW : ∀ k ≤ n, 0 < canonicalPrefix f k u) :
    (canonicalReduce^[d] f) 0 u =
      if d = 0 then canonicalPrefix f 1 u else
        canonicalPrefix f (d+1) u * canonicalPrefix f (d-1) u / (canonicalPrefix f d u)^2 := by
  induction d generalizing n f with
  | zero => simp
  | succ d ih =>
    let g := canonicalReduce f
    have hF : 0 < f 0 u := by simpa using hW 1 (by omega)
    have hrec (k : ℕ) (hk : k < n) :
        canonicalPrefix f (k+1) u = f 0 u^(k+1)*canonicalPrefix g k u :=
      canonicalPrefix_eq_pow_mul_reduce f k u
        (fun j hj => (hf j (by omega)).of_le (by exact_mod_cast (show k ≤ n-1 by omega))) hF.ne'
    have hG (j : ℕ) (hj : j < n-1) :
        ContDiffAt ℝ ((n-1-1:ℕ):ℕ∞ω) (g j) u := by
      unfold g canonicalReduce
      exact ((hf _ (by omega)).div (hf _ (by omega)) hF.ne').derivWithin (by
        exact_mod_cast (show (n-1-1)+1 ≤ n-1 by omega))
    have hV (k : ℕ) (hk : k ≤ n-1) : 0 < canonicalPrefix g k u := by
      have hh := hW (k+1) (by omega)
      rw [hrec k (by omega)] at hh
      exact pos_of_mul_pos_right hh (pow_nonneg hF.le _)
    have hq (k : ℕ) (hk : k < n) :
        canonicalPrefix g k u = canonicalPrefix f (k+1) u / (f 0 u)^(k+1) := by
      rw [hrec k hk, mul_div_cancel_left₀ _ (pow_ne_zero _ hF.ne')]
    rw [Function.iterate_succ_apply, if_neg (by omega)]
    change (canonicalReduce^[d] g) 0 u = _
    rw [ih (n-1) g (by omega) hG hV]
    by_cases hd : d = 0
    · subst d
      simp only [if_true, Nat.zero_add, Nat.sub_self, canonicalPrefix_zero,
        mul_one, canonicalPrefix_one]
      simpa only [canonicalPrefix_one, Nat.reduceAdd] using hq 1 (by omega)
    · rw [if_neg hd, hq (d+1) (by omega), hq (d-1) (by omega), hq d (by omega)]
      rw [show d-1+1 = d by omega, show d+1-1 = d by omega]
      have hF' := hF.ne'
      have hD := (hW (d+1) (by omega)).ne'
      rw [pow_succ (f 0 u) (d+1), pow_succ (f 0 u) d]
      field_simp [hF', hD, pow_ne_zero]
      <;> ring

/-- The smooth case is the special case used away from knots. -/
theorem canonicalLeading_eq_prefix_quotient (d n : ℕ) (f : ℕ → ℝ → ℝ) (u : ℝ)
    (hdn : d < n)
    (hf : ∀ j < n, ContDiffAt ℝ ∞ (f j) u)
    (hW : ∀ k ≤ n, 0 < canonicalPrefix f k u) :
    (canonicalReduce^[d] f) 0 u =
      if d = 0 then canonicalPrefix f 1 u else
        canonicalPrefix f (d+1) u * canonicalPrefix f (d-1) u / (canonicalPrefix f d u)^2 :=
  canonicalLeading_eq_prefix_quotient_of_finiteJet d n f u hdn
    (fun j hj => (hf j hj).of_le (by simp)) hW

/-- Pointwise log errors for genuine leading weights, with precisely
the same shifted-error convention as the total multiplicity lemma. -/
theorem canonicalLeading_log_diff_le_of_prefix {n d : ℕ}
    (f g : ℕ → ℝ → ℝ) (u : ℝ) (hd : d < n)
    (hf : ∀ j < n, ContDiffAt ℝ ∞ (f j) u)
    (hg : ∀ j < n, ContDiffAt ℝ ∞ (g j) u)
    (hF : ∀ k ≤ n, 0 < canonicalPrefix f k u)
    (hG : ∀ k ≤ n, 0 < canonicalPrefix g k u)
    (E : ℕ → ℝ) (he : ∀ i < n,
      |Real.log (canonicalPrefix f (i+1) u)-Real.log (canonicalPrefix g (i+1) u)| ≤ E i) :
    |Real.log ((canonicalReduce^[d] f) 0 u)-Real.log ((canonicalReduce^[d] g) 0 u)| ≤
      E d + (if 1 ≤ d then 2*E (d-1) else 0) + (if 2 ≤ d then E (d-2) else 0) := by
  rw [canonicalLeading_eq_prefix_quotient d n f u hd hf hF,
    canonicalLeading_eq_prefix_quotient d n g u hd hg hG]
  cases d with
  | zero => simpa using he 0 hd
  | succ d =>
    have HC := he d (by omega)
    have HN := he (d+1) hd
    have LC := canonicalWeight_log_diff_le
      (hF (d+1-1) (by omega)) (hF (d+1) (by omega)) (hF (d+1+1) (by omega))
      (hG (d+1-1) (by omega)) (hG (d+1) (by omega)) (hG (d+1+1) (by omega))
      (Eprev := if 1 ≤ d then E (d-1) else 0)
      (by
        split_ifs with h
        · have h' := he (d-1) (by omega)
          simpa only [show d-1+1=d by omega, show d+1-1=d by omega] using h'
        · have h' : d = 0 := by omega
          simp [h']) HC HN
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    by_cases hc : 1 ≤ d
    · rw [if_pos (show 2 ≤ d+1 by omega)]
      simpa [hc, show d+1-2=d-1 by omega, add_left_comm, add_comm, add_assoc] using LC
    · rw [if_neg (show ¬2 ≤ d+1 by omega)]
      simpa [hc, add_left_comm, add_comm, add_assoc] using LC

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.canonicalLeading_eq_prefix_quotient
#print axioms Nuttall.LimitTwo.canonicalLeading_log_diff_le_of_prefix

#print axioms Nuttall.LimitTwo.canonicalLeading_eq_prefix_quotient_of_finiteJet
