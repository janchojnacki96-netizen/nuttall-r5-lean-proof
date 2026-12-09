import Nuttall.PointWitnessDyadicRowsTrim

namespace Nuttall.PointWitnessArithmeticData

/-- Concatenating two consecutive row blocks preserves exactly their
Boolean conjunction, irrespective of how either block was audited. -/
theorem dyadicRowsChunk_append (d : PointWitnessArithmeticData) (b q j n m : ℕ) :
    d.dyadicRowsChunk b q j (n+m) =
      (d.dyadicRowsChunk b q j n && d.dyadicRowsChunk b q (j+n) m) := by
  simp only [dyadicRowsChunk,← List.range'_append_1,List.all_append]

theorem dyadicRowsChunk_of_append (d : PointWitnessArithmeticData) {b q j n m : ℕ}
    (h₁ : d.dyadicRowsChunk b q j n = true)
    (h₂ : d.dyadicRowsChunk b q (j+n) m = true) :
    d.dyadicRowsChunk b q j (n+m) = true := by
  rw [dyadicRowsChunk_append,h₁,h₂]
  rfl

/-- A single composed block covering all rows is enough for the
arithmetic residual test, with no extra native decision. -/
theorem check_of_dyadicRowsFull (d : PointWitnessArithmeticData) {b V q : ℕ}
    (hg : d.dyadicRowsGuard b V = true)
    (h : d.dyadicRowsChunk b q 0 d.dimension = true) :
    d.check q = true := by
  refine d.check_of_dyadicRowsChunks hg [(0,d.dimension)] ?_ ?_
  · intro i
    exact ⟨(0,d.dimension),by simp,Nat.zero_le _,by simpa using i.isLt⟩
  · intro p hp
    have H : p = (0,d.dimension) := List.mem_singleton.mp hp
    subst p
    exact h

#print axioms dyadicRowsChunk_of_append
#print axioms check_of_dyadicRowsFull

end Nuttall.PointWitnessArithmeticData
