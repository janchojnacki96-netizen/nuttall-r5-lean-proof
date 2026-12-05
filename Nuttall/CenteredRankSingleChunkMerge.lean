import Nuttall.CenteredRankSingleArithmetic

namespace Nuttall.CenteredPure

/-- Concatenating contiguous cell blocks does not recompute the numeric
checks or require a new native decision. -/
theorem checkSingleChunk_append (r q b K j n m : ℕ) :
    checkSingleChunk r q b K j (n+m) =
      (checkSingleChunk r q b K j n && checkSingleChunk r q b K (j+n) m) := by
  simp only [checkSingleChunk, ← List.range'_append_1, List.all_append]

theorem checkSingleChunk_of_append {r q b K j n m : ℕ}
    (h₁ : checkSingleChunk r q b K j n = true)
    (h₂ : checkSingleChunk r q b K (j+n) m = true) :
    checkSingleChunk r q b K j (n+m) = true := by
  rw [checkSingleChunk_append,h₁,h₂]
  rfl

#print axioms checkSingleChunk_of_append

end Nuttall.CenteredPure
