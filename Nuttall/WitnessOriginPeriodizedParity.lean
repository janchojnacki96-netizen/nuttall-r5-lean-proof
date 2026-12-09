import Nuttall.FourierPeriodizedContinuity
import Mathlib.Topology.Algebra.InfiniteSum.Group

namespace Nuttall

/-- A periodization preserves even or odd reflection, by reindexing all
translations through negation. -/
theorem witnessPeriodization_reflect (f : ℝ → ℂ) (T : ℝ) (s : ℕ)
    (hf : ∀ u, f (-u) = if s%2=0 then f u else -f u) (x : ℝ) :
    (∑' n : ℤ, f ((T-x)+(n:ℝ)*T)) =
      if s%2=0 then (∑' n : ℤ, f (x+(n:ℝ)*T))
      else -(∑' n : ℤ, f (x+(n:ℝ)*T)) := by
  let g (u : ℝ) := ∑' n : ℤ, f (u+(n:ℝ)*T)
  have hp : g (T-x) = g (-x) := by
    simpa only [sub_eq_add_neg, add_comm T (-x)] using periodic_periodization f T (-x)
  change g (T-x) = _
  rw [hp]
  have hsum : g (-x) = ∑' n : ℤ, f (-(x+(n:ℝ)*T)) := by
    calc
      _ = ∑' n : ℤ, f (-x+(((-n):ℤ):ℝ)*T) :=
        ((Equiv.neg ℤ).tsum_eq (fun n : ℤ => f (-x+(n:ℝ)*T))).symm
      _ = _ := by
        apply tsum_congr
        intro n
        congr 1
        push_cast
        ring
  rw [hsum]
  simp_rw [hf]
  by_cases hs : s%2=0
  · simp [hs]
  · simp [hs,tsum_neg]

#print axioms witnessPeriodization_reflect

end Nuttall
