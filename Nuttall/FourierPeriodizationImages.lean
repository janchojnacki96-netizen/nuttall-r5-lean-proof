import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

/-- On the integration half-period, both exterior families of real
shifts have a geometric norm budget. The tail envelope for the original
integrand (on both sides) is a separate premise. -/
theorem periodization_exterior_images_bound
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℝ → E) {T x C : ℝ}
    (hT : 0 < T) (hx : 0 ≤ x) (hx' : x ≤ T/2) (hC : 0 ≤ C)
    (hf : ∀ u : ℝ, T/2 ≤ |u| → ‖f u‖ ≤ C*Real.exp (-|u|)) :
    Summable (fun n : ℕ => f (x+((n:ℝ)+1)*T)) ∧
    Summable (fun n : ℕ => f (x-((n:ℝ)+1)*T)) ∧
    ‖(∑' n : ℕ, f (x+((n:ℝ)+1)*T)) + (∑' n : ℕ, f (x-((n:ℝ)+1)*T))‖ ≤
      2*(C*Real.exp (-T/2))/(1-Real.exp (-T)) := by
  let q := Real.exp (-T)
  let A := C*Real.exp (-T/2)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hql : q < 1 := by
    dsimp [q]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hS : HasSum (fun n : ℕ => A*q^n) (A*(1-q)⁻¹) := by
    rw [← tsum_geometric_of_lt_one hq hql]
    exact (summable_geometric_of_lt_one hq hql).hasSum.mul_left A
  have htail (u : ℝ) (n : ℕ) (hu : T/2+(n:ℝ)*T ≤ |u|) :
      ‖f u‖ ≤ A*q^n := by
    have H : 0 ≤ (n:ℝ)*T := mul_nonneg (Nat.cast_nonneg _) hT.le
    have hu' : T/2 ≤ |u| := by linarith
    calc
      _ ≤ C*Real.exp (-|u|) := hf u hu'
      _ ≤ C*Real.exp (-(T/2+(n:ℝ)*T)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
      _ = A*q^n := by
        dsimp [A,q]
        rw [show -(T/2+(n:ℝ)*T) = -T/2+(n:ℝ)*(-T) by ring,Real.exp_add,
          Real.exp_nat_mul,mul_assoc]
  have hp (n : ℕ) : ‖f (x+((n:ℝ)+1)*T)‖ ≤ A*q^n := by
    apply htail
    exact (by nlinarith only [hx,hT] : T/2+(n:ℝ)*T ≤ x+((n:ℝ)+1)*T).trans (le_abs_self _)
  have hm (n : ℕ) : ‖f (x-((n:ℝ)+1)*T)‖ ≤ A*q^n := by
    apply htail
    exact (by nlinarith only [hx'] : T/2+(n:ℝ)*T ≤ -(x-((n:ℝ)+1)*T)).trans (neg_le_abs _)
  refine ⟨hS.summable.of_norm_bounded hp,hS.summable.of_norm_bounded hm,?_⟩
  calc
    _ ≤ ‖∑' n : ℕ, f (x+((n:ℝ)+1)*T)‖ + ‖∑' n : ℕ, f (x-((n:ℝ)+1)*T)‖ := norm_add_le _ _
    _ ≤ A*(1-q)⁻¹ + A*(1-q)⁻¹ := add_le_add (tsum_of_norm_bounded hS hp) (tsum_of_norm_bounded hS hm)
    _ = _ := by dsimp [A,q]; rw [div_eq_mul_inv]; ring

#print axioms periodization_exterior_images_bound

end Nuttall
