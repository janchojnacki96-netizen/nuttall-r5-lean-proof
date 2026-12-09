import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith

namespace Nuttall

/-- An odd derivative of an even function vanishes at the origin;
this uses Mathlib's global derivative convention. -/
theorem iteratedDeriv_even_origin_eq_zero_of_odd {f : ℝ → ℝ} (hf : Function.Even f)
    {k : ℕ} (hk : Odd k) : iteratedDeriv k f 0 = 0 := by
  have he : (fun t : ℝ => f (-t)) = f := funext hf
  have H := iteratedDeriv_comp_neg k f 0
  rw [he,neg_zero,smul_eq_mul,hk.neg_one_pow,neg_one_mul] at H
  linarith only [H]

/-- Every even-order derivative of an even function is even. -/
theorem even_iteratedDeriv_of_even {f : ℝ → ℝ} (hf : Function.Even f)
    {k : ℕ} (hk : Even k) : Function.Even (iteratedDeriv k f) := by
  have he : (fun t : ℝ => f (-t)) = f := funext hf
  intro t
  have H := iteratedDeriv_comp_neg k f t
  rw [he,smul_eq_mul,hk.neg_one_pow,one_mul] at H
  exact H.symm

/-- The weighted theta differentiation identity transfers parity
to the kernel without differentiating the theta modular transform
twice at the level of its defining series. -/
theorem kernel_even_of_weighted_auxiliary {H A Φ : ℝ → ℝ}
    (hH : Function.Even H) (hA : Differentiable ℝ A)
    (hHd : ∀ t, HasDerivAt H (H t-8*A t) t)
    (hΦ : ∀ t, 2*Φ t=-(deriv A t+A t)) : Function.Even Φ := by
  have hD (t : ℝ) : deriv H t = H t-8*A t := (hHd t).deriv
  have hHdiff : Differentiable ℝ H := fun t => (hHd t).differentiableAt
  have hDdiff : Differentiable ℝ (deriv H) := by
    have H' : deriv H = fun t => H t-8*A t := funext hD
    rw [H']
    exact hHdiff.sub (hA.const_mul 8)
  have heq : (fun t => (H t-deriv H t)/8) = A := by
    funext t
    linarith only [hD t]
  have hA' (t : ℝ) : deriv A t = (deriv H t-deriv (deriv H) t)/8 := by
    have h := (((hHdiff t).hasDerivAt.sub (hDdiff t).hasDerivAt).div_const 8)
    change HasDerivAt (fun x => (H x-deriv H x)/8) ((deriv H t-deriv (deriv H) t)/8) t at h
    rw [heq] at h
    exact h.deriv
  have hf (t : ℝ) : Φ t = (iteratedDeriv 2 H t-H t)/16 := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
    linarith only [hΦ t,hA' t,hD t]
  have H2 := even_iteratedDeriv_of_even hH (by decide : Even (2:ℕ))
  intro t
  rw [hf (-t),hf t,H2 t,hH t]

#print axioms iteratedDeriv_even_origin_eq_zero_of_odd
#print axioms kernel_even_of_weighted_auxiliary

end Nuttall
