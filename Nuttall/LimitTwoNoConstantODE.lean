import Nuttall.LimitTwoRapidDecay
import Nuttall.LimitTwoODEComparison
import Nuttall.PsiDerivatives

/-! No constant-coefficient monic differential equation on the positive
half-line in the range of orders required by the strictness argument in §2. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped Topology BigOperators

theorem psi_no_monic_constantODE {m N : ℕ} (hm : N ≤ m) (b : Fin N → ℝ) :
    ¬ (∀ t > (0:ℝ), iteratedDeriv N (psi m) t =
      ∑ i : Fin N, b i * iteratedDeriv i.val (psi m) t) := by
  intro hODE
  cases N with
  | zero =>
    have h := hODE 1 (by norm_num)
    simp at h
    exact (psi_pos m 1 (by norm_num)).ne' h
  | succ N =>
    let v : ℝ → Fin (N+1) → ℝ := fun t i => iteratedDeriv i.val (psi m) t
    let dv : ℝ → Fin (N+1) → ℝ := fun t i => iteratedDeriv (i.val+1) (psi m) t
    let K : ℝ := 1 + ∑ i, ‖b i‖
    have hK : 1 ≤ K := by
      dsimp [K]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg (b i))
    have hder (t : ℝ) : HasDerivAt v (dv t) t := by
      have hh (i : Fin (N+1)) :
          HasDerivAt (fun s => v s i) (dv t i) t := by
        have hi : i.val + 1 ≤ m := (Nat.succ_le_of_lt i.isLt).trans hm
        have he : (fun s => v s i) =
            fun s => (-1:ℝ)^i.val * psi (m-(i.val+1)+1) s := by
          funext s
          dsimp [v]
          rw [iteratedDeriv_psi (by omega), show m-i.val = m-(i.val+1)+1 by omega]
        change HasDerivAt (fun s => v s i) (iteratedDeriv (i.val+1) (psi m) t) t
        rw [he, iteratedDeriv_psi hi, pow_succ]
        convert (psi_succ_hasDerivAt (m-(i.val+1)) t).const_mul ((-1:ℝ)^i.val) using 1
        ring
      have h := (hasFDerivAt_pi.mpr fun i => (hh i).hasFDerivAt).hasDerivAt
      simpa using h
    have hspeed (t : ℝ) (ht : 0 < t) : ‖dv t‖ ≤ K * ‖v t‖ := by
      refine (pi_norm_le_iff_of_nonempty (dv t)).2 ?_
      refine Fin.lastCases ?_ (fun i => ?_)
      · have hb : dv t (Fin.last N) = ∑ i : Fin (N+1), b i * v t i := hODE t ht
        rw [hb]
        calc
          ‖∑ i : Fin (N+1), b i * v t i‖ ≤ ∑ i : Fin (N+1), ‖b i * v t i‖ :=
            norm_sum_le _ _
          _ ≤ ∑ i : Fin (N+1), ‖b i‖ * ‖v t‖ := by
            exact Finset.sum_le_sum (fun i _ => (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left (norm_le_pi_norm (v t) i) (norm_nonneg _)))
          _ ≤ K * ‖v t‖ := by rw [← Finset.sum_mul]; dsimp [K]; gcongr; linarith
      · change ‖v t i.succ‖ ≤ _
        exact (norm_le_pi_norm (v t) i.succ).trans (le_mul_of_one_le_left (norm_nonneg _) hK)
    let B := K+1
    have hB : 0 < B := by dsimp [B]; linarith
    have hlevels (i : Fin (N+1)) : 0 < m-i.val := by have hi := i.isLt; omega
    have hchoice (i : Fin (N+1)) :
        ∃ T C : ℝ, 0 ≤ T ∧ 0 ≤ C ∧ ∀ t ≥ T, psi (m-i.val) t ≤ C * Real.exp ((-B)*t) := by
      simpa only [show m-i.val-1+1=m-i.val by have := hlevels i; omega] using
        (psi_succ_le_arbitrary_exp (m-i.val-1) hB)
    choose T C hT hC hb using hchoice
    have hev : ∀ᶠ t : ℝ in atTop, ∀ i, T i ≤ t := eventually_all.2 fun i =>
      eventually_ge_atTop (T i)
    obtain ⟨U, hU⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop (1:ℝ)))
    have hdcy : ∀ t ≥ U, ‖v t‖ ≤ (∑ i, C i) * Real.exp ((-B)*t) := by
      intro t ht
      refine (pi_norm_le_iff_of_nonempty (v t)).2 fun i => ?_
      have hti := (hU t ht).1 i
      have ht0 := (hT i).trans hti
      have hi : i.val ≤ m := by have := i.isLt; omega
      change ‖iteratedDeriv i.val (psi m) t‖ ≤ _
      rw [iteratedDeriv_psi hi, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (psi_pos _ _ ht0).le]
      exact (hb i t hti).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) (Real.exp_pos _).le)
    have hzero := eq_zero_of_faster_decay (T := U) (by dsimp [B]; linarith : K < B)
      v dv (fun t _ => hder t) (fun t ht => hspeed t (by linarith [(hU t ht).2])) hdcy
    have hz0 := congrFun hzero (0 : Fin (N+1))
    have hpsi : psi m U = 0 := by simpa [v] using hz0
    exact (psi_pos m U (by linarith [(hU U le_rfl).2])).ne' hpsi

#print axioms psi_no_monic_constantODE

end Nuttall.LimitTwo
