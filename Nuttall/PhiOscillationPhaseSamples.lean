import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Floor.Ring

namespace Nuttall

open Set
open scoped Int

/-- A decreasing continuous phase whose range spans at least N+1 lattice
spacings supplies N+1 ordered samples at consecutive lattice values. -/
theorem phiOscillation_phase_samples {f : ℝ → ℝ} {l u d : ℝ} {N : ℕ}
    (hlu : l ≤ u) (hd : 0 < d)
    (hf : ContinuousOn f (Icc l u)) (hm : StrictAntiOn f (Icc l u))
    (hspan : ((N:ℝ)+1)*d ≤ f l-f u) :
    ∃ (m : ℤ) (x : Fin (N+1) → ℝ), StrictMono x ∧
      ∀ i, x i ∈ Icc l u ∧ f (x i) = ((m:ℝ)-(i.val:ℝ))*d := by
  let p : ℤ := ⌈f u/d⌉
  let m := p+(N:ℤ)
  have hp : f u/d ≤ (p:ℝ) := Int.le_ceil _
  have hp' : (p:ℝ) < f u/d+1 := Int.ceil_lt_add_one _
  have hl (i : Fin (N+1)) : f u ≤ ((m:ℝ)-(i.val:ℝ))*d := by
    apply (div_le_iff₀ hd).mp
    have hi : (i.val:ℝ) ≤ (N:ℝ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    push_cast [m]
    linarith only [hp,hi]
  have hu (i : Fin (N+1)) : ((m:ℝ)-(i.val:ℝ))*d ≤ f l := by
    have hp'' := (lt_div_iff₀ hd).mp (show (p:ℝ)-1 < f u/d by linarith only [hp'])
    have hi : 0 ≤ (i.val:ℝ) := by positivity
    have hn := mul_nonneg hi hd.le
    push_cast [m]
    nlinarith only [hp'',hspan,hn]
  have hex (i : Fin (N+1)) :
      ∃ x ∈ Icc l u, f x = ((m:ℝ)-(i.val:ℝ))*d :=
    intermediate_value_Icc' hlu hf ⟨hl i,hu i⟩
  choose x hx hfx using hex
  refine ⟨m,x,?_,fun i => ⟨hx i,hfx i⟩⟩
  intro i j hij
  have hij' : (i.val:ℝ) < (j.val:ℝ) := by exact_mod_cast (show i.val < j.val from hij)
  have hfj : f (x j) < f (x i) := by
    rw [hfx,hfx]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_left hij' _) hd
  by_contra! hle
  rcases hle.lt_or_eq with hlt | he
  · exact (not_lt_of_ge (hm (hx j) (hx i) hlt).le) hfj
  · exact (lt_irrefl (f (x i))) (he ▸ hfj)

#print axioms phiOscillation_phase_samples

end Nuttall
