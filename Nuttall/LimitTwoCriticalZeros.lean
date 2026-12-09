import Nuttall.LimitTwoCriticalFamily
import Nuttall.CentralEvaluationPositivity

/-! The distinct-zero bound (2.2), using the existing evaluation theorem. -/
namespace Nuttall.LimitTwo

open Set Matrix
open scoped BigOperators

private theorem product_criticalSigns (q k : ℕ) :
    (∏ j : Fin k, (-1 : ℝ)^(q+j.val)) = triangularSign (q+k) * triangularSign q := by
  induction k with
  | zero => simp [triangularSign_mul_self]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    change (∏ j : Fin k, (-1 : ℝ)^(q+j.val)) * (-1 : ℝ)^(q+k) = _
    rw [ih, show q+(k+1) = (q+k)+1 by omega, triangularSign_succ]
    ac_rfl

private theorem prefixWronskian_scale (G : ℕ → ℝ → ℝ) (s : ℕ → ℝ) (k : ℕ) (t : ℝ)
    (hG : ∀ j, AnalyticAt ℝ (G j) t) :
    prefixWronskian (fun j x => s j * G j x) k t =
      (∏ j : Fin k, s j.val) * prefixWronskian G k t := by
  unfold prefixWronskian familyWronskian
  rw [← Matrix.det_mul_row (fun j : Fin k => s j.val)]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  exact iteratedDeriv_const_mul _ (hG j.val).contDiffAt

noncomputable def signedCriticalFamily (m q j : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ)^(q+j) * criticalFamily m q j t

theorem prefixWronskian_signedCritical_pos {m q r k : ℕ}
    (hRR : reverseSignRegular (psi m) r) (hkm : q+k ≤ m+1) (hkr : q+k < r)
    {t : ℝ} (ht : 0 < t) :
    0 < prefixWronskian (signedCriticalFamily m q) k t := by
  have hqm : q ≤ m+1 := by omega
  have hqr : q < r := by omega
  unfold signedCriticalFamily
  rw [prefixWronskian_scale _ _ _ _ (fun j => analyticAt_criticalFamily hRR hqm hqr j ht),
    product_criticalSigns, criticalFamily_wronskian hRR hqm hqr k ht]
  have h1 := signed_wronskian_psi_of_reverseSignRegular hRR hkm hkr ht
  have h0 := signed_wronskian_psi_of_reverseSignRegular hRR hqm hqr ht
  rw [← triangularSign_eq_kernelMinorSign] at h1 h0
  have hd := right_ne_zero_of_mul (ne_of_gt h0)
  have he : triangularSign (q+k) * triangularSign q *
      (wronskian (psi m) (q+k) t / wronskian (psi m) q t) =
      (triangularSign (q+k) * wronskian (psi m) (q+k) t) /
        (triangularSign q * wronskian (psi m) q t) := by
    field_simp [hd, triangularSign_ne_zero]
    rw [pow_two, triangularSign_mul_self, one_mul]
  rw [he]
  exact div_pos h1 h0

theorem det_eval_signedCritical_pos {m q r n : ℕ} (hRR : reverseSignRegular (psi m) r)
    (hnm : q+(n+1) ≤ m+1) (hnr : q+(n+1) < r)
    (u : Fin (n+1) → ℝ) (hu : StrictMono u) (hu0 : ∀ i, 0 < u i) :
    0 < (Matrix.of fun i j : Fin (n+1) => signedCriticalFamily m q j.val (u i)).det := by
  let B := u (Fin.last n) + 1
  let g (j : Fin (n+1)) := signedCriticalFamily m q j.val
  have huB (i : Fin (n+1)) : u i ∈ Ioo (0:ℝ) B :=
    ⟨hu0 i, (hu.monotone (Fin.le_last i)).trans_lt (by dsimp [B]; linarith)⟩
  have han (j : Fin (n+1)) (t : ℝ) (ht : 0 < t) : AnalyticAt ℝ (g j) t :=
    analyticAt_const.mul (analyticAt_criticalFamily hRR (by omega) (by omega) j.val ht)
  refine det_eval_pos_of_familyWronskians (S := ∅) countable_empty g ?_ ?_ ?_ ?_ u hu huB (by simp)
  · intro j k _ x hx
    exact (han j x hx.1).contDiffAt.contDiffWithinAt
  · intro j k _
    refine (show ContDiffOn ℝ 1 (iteratedDeriv k (g j)) (Ioo 0 B) from ?_).locallyLipschitzOn
      (convex_Ioo _ _)
    intro x hx
    have hh : AnalyticAt ℝ (iteratedDeriv k (g j)) x := by
      rw [iteratedDeriv_eq_iterate]
      exact (han j x hx.1).iterated_deriv k
    exact hh.contDiffAt.contDiffWithinAt
  · intro j x hx _
    exact (han j x hx.1).contDiffAt
  · intro k hk x hx _
    exact prefixWronskian_signedCritical_pos hRR (by omega) (by omega) hx.1

/-- No n+1 distinct positive zeros of the last critical function. -/
theorem criticalFamily_not_n_succ_ordered_zeros {m q r n : ℕ}
    (hRR : reverseSignRegular (psi m) r)
    (hnm : q+(n+1) ≤ m+1) (hnr : q+(n+1) < r)
    (u : Fin (n+1) → ℝ) (hu : StrictMono u) (hu0 : ∀ i, 0 < u i) :
    ¬ ∀ i, criticalFamily m q n (u i) = 0 := by
  intro hz
  have hd := det_eval_signedCritical_pos hRR hnm hnr u hu hu0
  have hzero : (Matrix.of fun i j : Fin (n+1) => signedCriticalFamily m q j.val (u i)).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last n) fun i => by
      simp [signedCriticalFamily, hz i]
  exact (ne_of_gt hd) hzero

#print axioms criticalFamily_not_n_succ_ordered_zeros

end Nuttall.LimitTwo
