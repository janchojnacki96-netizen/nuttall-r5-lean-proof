import Nuttall.LimitTwoOperatorIdentity
import Nuttall.LimitTwoStrictRR

/-! Specialization of (2.1) to the theta-kernel critical family. -/
namespace Nuttall.LimitTwo

open Set Matrix Function

noncomputable def criticalFamily (m q j : ℕ) : ℝ → ℝ :=
  jetOp (fun i => iteratedDeriv i (psi m)) q (iteratedDeriv (q+j) (psi m))

theorem prefixWronskian_iteratedDeriv (f : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    prefixWronskian (fun i => iteratedDeriv i f) k t = wronskian f k t := by
  unfold prefixWronskian familyWronskian wronskian
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

private theorem splice_consecutive (f : ℝ → ℝ) (q : ℕ) :
    splice (fun j => iteratedDeriv j f) q (fun j => iteratedDeriv (q+j) f) =
     (fun j => iteratedDeriv j f) := by
  funext j
  by_cases hj : j < q
  · simp [splice, hj]
  · have hh : q+(j-q) = j := by omega
    simp [splice, hj, hh]

theorem criticalFamily_wronskian {m q r : ℕ} (hRR : reverseSignRegular (psi m) r)
    (hqm : q ≤ m+1) (hqr : q < r) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    prefixWronskian (criticalFamily m q) k t =
      wronskian (psi m) (q+k) t / wronskian (psi m) q t := by
  have hn (p : ℕ) (hp : p ≤ q) (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      prefixWronskian (fun i => iteratedDeriv i (psi m)) p x ≠ 0 := by
    rw [prefixWronskian_iteratedDeriv]
    exact right_ne_zero_of_mul (ne_of_gt (signed_wronskian_psi_of_reverseSignRegular hRR
      (hp.trans hqm) (hp.trans_lt hqr) hx))
  have h := prefixWronskian_jetOp q k (fun j => iteratedDeriv j (psi m))
    (fun j => iteratedDeriv (q+j) (psi m)) isOpen_Ioi
    (fun j t _ => analyticAt_iteratedDeriv_psi m j t)
    (fun j t _ => analyticAt_iteratedDeriv_psi m (q+j) t)
    hn (t := t) (show t ∈ Ioi (0 : ℝ) from ht)
  unfold criticalFamily
  simpa only [criticalFamily, splice_consecutive, prefixWronskian_iteratedDeriv] using h

theorem analyticAt_criticalFamily {m q r : ℕ} (hRR : reverseSignRegular (psi m) r)
    (hqm : q ≤ m+1) (hqr : q < r) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (criticalFamily m q j) t := by
  apply analyticAt_jetOp _ _ _ _
    (fun i => analyticAt_iteratedDeriv_psi m i t)
    (analyticAt_iteratedDeriv_psi m (q+j) t)
  rw [prefixWronskian_iteratedDeriv]
  exact right_ne_zero_of_mul
    (ne_of_gt (signed_wronskian_psi_of_reverseSignRegular hRR hqm hqr ht))

#print axioms criticalFamily_wronskian
#print axioms analyticAt_criticalFamily

end Nuttall.LimitTwo
