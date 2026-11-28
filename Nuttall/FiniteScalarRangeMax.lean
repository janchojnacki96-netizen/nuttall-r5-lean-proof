import Mathlib.Algebra.Order.Group.Nat
import Lean.Elab.Tactic.Omega

namespace Nuttall

/-- The entries of a sparse range-maximum table. Level e covers a
half-open window of length 2^e starting at the given index. -/
def scalarRangeMax (values : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, start => values start
  | e+1, start => max (scalarRangeMax values e start)
      (scalarRangeMax values e (start+2^e))

theorem scalarRangeMax_of_mem {values : ℕ → ℕ} {e start j : ℕ}
    (hlo : start ≤ j) (hhi : j < start+2^e) :
    values j ≤ scalarRangeMax values e start := by
  induction e generalizing start with
  | zero =>
    have he : j = start := by rw [pow_zero] at hhi; omega
    exact he ▸ le_rfl
  | succ e ih =>
    rw [scalarRangeMax]
    by_cases h : j < start+2^e
    · exact (ih hlo h).trans (le_max_left _ _)
    · have hj : j < start+2^e+2^e := by rw [pow_succ] at hhi; omega
      exact (ih (Nat.le_of_not_lt h) hj).trans (le_max_right _ _)

/-- Every index in a closed range is covered by one of the two windows
used by the certificate's range-maximum lookup. -/
theorem scalarRangeMax_lookup {values : ℕ → ℕ} {e lo hi j : ℕ}
    (hlo : lo ≤ j) (hhi : j ≤ hi)
    (hwidth : hi+1 ≤ lo+2*2^e) :
    values j ≤ max (scalarRangeMax values e lo)
      (scalarRangeMax values e (hi+1-2^e)) := by
  by_cases h : j < lo+2^e
  · exact (scalarRangeMax_of_mem hlo h).trans (le_max_left _ _)
  · have hstart : hi+1-2^e ≤ j := by omega
    have hend : j < hi+1-2^e+2^e := by omega
    exact (scalarRangeMax_of_mem hstart hend).trans (le_max_right _ _)

#print axioms scalarRangeMax_lookup

end Nuttall
