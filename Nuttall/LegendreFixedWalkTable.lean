import Nuttall.LegendreFixedReplay

namespace Nuttall

/-- All recurrence states in one pass. A common angular grid can therefore
certify multiple degrees without rerunning the whole recurrence. -/
def legendreFixedWalkTable (Q x : ℤ) : ℕ → Array ((ℤ × ℤ) × Bool)
  | 0 => #[legendreFixedWalkChecked Q x 0]
  | j+1 =>
      let A := legendreFixedWalkTable Q x j
      let S := (A[j]?).getD ((Q,x),false)
      let w := legendreFixedNext Q x S.1.1 S.1.2 j
      A.push ((S.1.2,w),S.2 && decide (w.natAbs ≤ (2*Q).natAbs))

theorem legendreFixedWalkTable_size (Q x : ℤ) (n : ℕ) :
    (legendreFixedWalkTable Q x n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [legendreFixedWalkTable,Array.size_push,ih]

theorem legendreFixedWalkTable_get (Q x : ℤ) {n j : ℕ} (hj : j ≤ n) :
    (legendreFixedWalkTable Q x n)[j]? = some (legendreFixedWalkChecked Q x j) := by
  induction n generalizing j with
  | zero =>
    have h : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j ≤ n
    · have hlt : j < (legendreFixedWalkTable Q x n).size := by
        rw [legendreFixedWalkTable_size]
        omega
      rw [legendreFixedWalkTable,Array.getElem?_push_lt hlt]
      simpa only [Array.getElem?_eq_getElem hlt] using ih h
    · have h' : j=n+1 := by omega
      subst j
      simp only [legendreFixedWalkTable,Array.getElem?_push,legendreFixedWalkTable_size,
        ite_true,ih le_rfl,Option.getD_some,legendreFixedWalkChecked]

#print axioms legendreFixedWalkTable_get

end Nuttall
