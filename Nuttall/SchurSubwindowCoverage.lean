import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Nuttall

/-- A finite train of closed integer windows covers every real point
between the first left endpoint and the last right endpoint. -/
theorem schur_integer_windows_cover {a step n : ℕ} (hn : 0 < n) {x : ℝ}
    (hlo : (a:ℝ) ≤ x) (hhi : x ≤ ((a+n*step:ℕ):ℝ)) :
    ∃ j < n, ((a+j*step:ℕ):ℝ) ≤ x ∧ x ≤ ((a+(j+1)*step:ℕ):ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 0 < n
    · by_cases h : x ≤ ((a+n*step:ℕ):ℝ)
      · obtain ⟨j,hj,hjl,hjr⟩ := ih hn' h
        exact ⟨j,by omega,hjl,hjr⟩
      · exact ⟨n,by omega,le_of_lt (lt_of_not_ge h),hhi⟩
    · have h0 : n = 0 := by omega
      subst n
      exact ⟨0,by omega,by simpa using hlo,hhi⟩

#print axioms schur_integer_windows_cover

end Nuttall
