import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall

open Set

/-- Uniform second-derivative majorants turn endpoint lower bounds into
a lower bound on the entire cell, with the sharp factor 1/8. -/
theorem affine_cell_lower_of_secondDeriv_le {f f' f'' : ℝ → ℝ} {a b C K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hCont : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ interior (Icc a b), HasDerivAt f (f' x) x)
    (hff : ∀ x ∈ interior (Icc a b), HasDerivAt f' (f'' x) x)
    (hD : ∀ x ∈ interior (Icc a b), f'' x ≤ K)
    (haC : C ≤ f a) (hbC : C ≤ f b) :
    ∀ x ∈ Icc a b, C - K*(b-a)^2/8 ≤ f x := by
  let g (x : ℝ) := f x-K/2*x^2
  let g' (x : ℝ) := f' x-K*x
  have gCont : ContinuousOn g (Icc a b) := by
    exact hCont.sub ((continuous_const.mul (continuous_id.pow 2)).continuousOn)
  have hg (x : ℝ) (hx : x ∈ interior (Icc a b)) : HasDerivAt g (g' x) x := by
    have H := (hf x hx).sub (((hasDerivAt_id x).pow 2).const_mul (K/2))
    convert H using 1
    · funext y
      rfl
    · dsimp [g']
      ring
  have hg' (x : ℝ) (hx : x ∈ interior (Icc a b)) :
      HasDerivAt g' (f'' x-K) x := by
    have H := (hff x hx).sub ((hasDerivAt_id x).const_mul K)
    convert H using 1
    · funext y
      rfl
    · simp
  have hconc := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b) gCont
    (fun x hx => (hg x hx).hasDerivWithinAt) (fun x hx => (hg' x hx).hasDerivWithinAt)
    (fun x hx => sub_nonpos.mpr (hD x hx))
  intro x hx
  by_cases h : a = b
  · have H : x = a := le_antisymm (by simpa only [h] using hx.2) hx.1
    subst x
    subst b
    simpa using haC
  have hlen : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne hab h)
  let t := (x-a)/(b-a)
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hlen.le
  have ht₁ : t ≤ 1 := (div_le_one hlen).2 (by linarith [hx.2])
  have ht : (1-t)*a+t*b=x := by
    dsimp [t]
    field_simp [hlen.ne'] <;> ring
  have H := hconc.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    (show 0 ≤ 1-t by linarith) ht₀ (show 1-t+t=1 by ring)
  simp only [smul_eq_mul] at H
  rw [ht] at H
  have Hmin : C ≤ (1-t)*f a+t*f b := by
    nlinarith only [mul_le_mul_of_nonneg_left haC (sub_nonneg.mpr ht₁),
      mul_le_mul_of_nonneg_left hbC ht₀]
  have Hsq : K/2*((1-t)*a^2+t*b^2-x^2) ≤ K*(b-a)^2/8 := by
    rw [← ht]
    have H : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
    have HK : 0 ≤ K/2*(b-a)^2 := by positivity
    calc
      _ = (K/2*(b-a)^2)*(t*(1-t)) := by ring
      _ ≤ (K/2*(b-a)^2)*(1/4) := mul_le_mul_of_nonneg_left H HK
      _ = _ := by ring
  dsimp [g] at H
  linarith only [H,Hmin,Hsq]

/-- Recover a global range from sample extrema when the cell error is
at most ε times the true range. -/
theorem sample_min_of_range_feedback {a b mn mx ε : ℝ}
    (hε : 2*ε < 1) (hε₀ : 0 ≤ ε)
    (hlo : a-ε*(mx-mn) ≤ mn) (hhi : mx ≤ b+ε*(mx-mn)) :
    a-ε*(b-a)/(1-2*ε) ≤ mn := by
  have hW : mx-mn ≤ (b-a)/(1-2*ε) := by
    apply (le_div_iff₀ (by linarith)).2
    nlinarith only [hlo,hhi]
  have HE := mul_le_mul_of_nonneg_left hW hε₀
  rw [← mul_div_assoc] at HE
  linarith only [hlo,HE]

#print axioms affine_cell_lower_of_secondDeriv_le
#print axioms sample_min_of_range_feedback

end Nuttall
