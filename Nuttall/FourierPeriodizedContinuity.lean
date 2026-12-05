import Nuttall.FourierGeometricAliasTail
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.Real.Lemmas

namespace Nuttall

open Set
open scoped Topology

/-- An exponential bound at infinity gives local uniform convergence
of a real periodization over all lattice shifts. -/
theorem continuous_periodization_of_exp (f : ℝ → ℂ) (hf : Continuous f)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hExp : ∀ x : ℝ, ‖f x‖ ≤ C*Real.exp (-|x|)) :
    Continuous (fun x : ℝ => ∑' n : ℤ, f (x+(n:ℝ)*T)) := by
  let q := Real.exp (-T)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hql : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
  have hs : Summable (fun m : ℤ => q^m.natAbs) :=
    summable_of_sum_le (fun m => pow_nonneg hq m.natAbs)
      (fun F => finite_geometric_tail_int F hq hql 0 (fun _ _ => Nat.zero_le _))
  apply continuous_iff_continuousAt.mpr
  intro x
  let B := |x|+1
  let U := Ioo (x-1) (x+1)
  have hU : U ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩
  have hb (v : ℝ) (hv : v ∈ U) : |v| ≤ B := by
    change x-1 < v ∧ v < x+1 at hv
    exact abs_le.mpr ⟨by dsimp [B]; linarith only [hv.1,neg_abs_le x],
      by dsimp [B]; linarith only [hv.2,le_abs_self x]⟩
  have hmajor (n : ℤ) (v : ℝ) (hv : v ∈ U) :
      ‖f (v+(n:ℝ)*T)‖ ≤ (C*Real.exp B)*q^n.natAbs := by
    have H := abs_add_le (v+(n:ℝ)*T) (-v)
    have hNat : (n.natAbs:ℝ) = |(n:ℝ)| := by
      simpa only [Int.cast_abs,Int.cast_natCast] using
        congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs n)
    rw [show v+(n:ℝ)*T+-v = (n:ℝ)*T by ring,abs_neg,abs_mul,
      abs_of_nonneg hT.le,← hNat] at H
    have h₀ : -|v+(n:ℝ)*T| ≤ B+(n.natAbs:ℝ)*(-T) := by
      linarith only [H,hb v hv]
    calc
      _ ≤ C*Real.exp (-|v+(n:ℝ)*T|) := hExp _
      _ ≤ C*Real.exp (B+(n.natAbs:ℝ)*(-T)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₀) hC
      _ = _ := by dsimp [q]; rw [Real.exp_add,Real.exp_nat_mul,mul_assoc]
  have hCo : ContinuousOn (fun v : ℝ => ∑' n : ℤ, f (v+(n:ℝ)*T)) U :=
    continuousOn_tsum (fun n => (hf.comp (continuous_id.add continuous_const)).continuousOn)
      (hs.mul_left (C*Real.exp B)) hmajor
  exact hCo.continuousAt hU

/-- Reindexing by n↦n+1 gives the exact period, independent of how the
series convergence was established. -/
theorem periodic_periodization (f : ℝ → ℂ) (T : ℝ) :
    Function.Periodic (fun x : ℝ => ∑' n : ℤ, f (x+(n:ℝ)*T)) T := by
  intro x
  calc
    _ = ∑' n : ℤ, f (x+(((n+1:ℤ):ℝ))*T) := by
      apply tsum_congr
      intro n
      congr 1
      push_cast
      ring
    _ = _ := (Equiv.addRight (1:ℤ)).tsum_eq (fun n : ℤ => f (x+(n:ℝ)*T))

#print axioms continuous_periodization_of_exp
#print axioms periodic_periodization

end Nuttall
