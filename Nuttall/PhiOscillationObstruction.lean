import Nuttall.KernelDerivativeVariation
import Nuttall.KernelTailPersistence
import Nuttall.PsiDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace Nuttall

open SignType
open scoped ContDiff

private theorem iteratedDeriv_psi_add (m k : ℕ) (t : ℝ) :
    iteratedDeriv (m+k) (psi m) t = (-1 : ℝ)^m * iteratedDeriv k W5.Phi t := by
  have hderiv : iteratedDeriv m (psi m) = fun s => (-1 : ℝ)^m * W5.Phi s :=
    funext (fun s => by simpa [psi] using iteratedDeriv_psi (m := m) (k := m) le_rfl s)
  have hcomp : iteratedDeriv (m+k) (psi m) t =
      iteratedDeriv k (iteratedDeriv m (psi m)) t := by
    simp only [iteratedDeriv_eq_iterate]
    rw [add_comm m k, Function.iterate_add_apply]
  rw [hcomp, hderiv]
  exact iteratedDeriv_const_mul _ ((contDiff_phi.of_le (by simp)).contDiffAt)

private theorem signVariations_ofFn_const_mul {n : ℕ} (v : Fin n → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    (List.ofFn (fun i => c * v i)).signVariations = (List.ofFn v).signVariations := by
  rw [List.ofFn_comp']
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · apply List.signVariations_map_of_sign_eq_neg
    intro x
    rw [sign_mul, sign_eq_neg_one_iff.2 hneg, neg_one_mul]
  · apply List.signVariations_map
    intro x
    rw [sign_mul, sign_eq_one_iff.2 hpos, one_mul]

/-- A finite list witnessing too many sign changes of the k-th derivative
of Φ excludes a level m whenever m+k is less than the requested rank. -/
theorem kernelIntegrationOrder_succ_le_of_phi_oscillation {m k r n : ℕ}
    (horder : m+k < r) (ts : Fin n → ℝ) (ht : StrictMono ts)
    (ht₀ : ∀ i, 0 < ts i) (hnz : ∀ i, iteratedDeriv k W5.Phi (ts i) ≠ 0)
    (hchanges : m+k < (List.ofFn (fun i => iteratedDeriv k W5.Phi (ts i))).signVariations) :
    ((m+1 : ℕ):ℕ∞) ≤ kernelIntegrationOrder r := by
  have hfail : ¬ reverseSignRegular (psi m) r := by
    intro hRR
    have hc : (-1 : ℝ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hbound := hRR.derivative_signVariations_le horder
      ((contDiff_psi m).of_le (by simp)) ts ht ht₀
      (fun i => by rw [iteratedDeriv_psi_add]; exact mul_ne_zero hc (hnz i))
    simp only [iteratedDeriv_psi_add] at hbound
    rw [signVariations_ofFn_const_mul _ hc] at hbound
    exact hchanges.not_ge hbound
  apply le_iInf
  intro l
  have hml : m < l.val := lt_of_not_ge
    (fun hle => hfail (reverseSignRegular.psi_of_le hle l.property))
  exact_mod_cast Nat.succ_le_of_lt hml

#print axioms kernelIntegrationOrder_succ_le_of_phi_oscillation

end Nuttall
