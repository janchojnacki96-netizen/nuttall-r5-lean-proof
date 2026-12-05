import Nuttall.MiddleParityRowData

namespace Nuttall

/-- Each expensive numeric replay covers at most four table rows. The
blocks can be compiled independently, with no arithmetic repeated on assembly. -/
def middleParityReplayChunk (k : ℕ) : List MiddleParityRow :=
  (middleParityRows.drop (4*k)).take 4

def middleParityReplayChunks : List (List MiddleParityRow) :=
  (List.range 22).map middleParityReplayChunk

theorem middleParityReplayChunks_flatten :
    middleParityReplayChunks.flatten = middleParityRows := by
  decide +kernel

theorem middleParityRows_checked_of_chunks
    (h : ∀ k ∈ List.range 22, (middleParityReplayChunk k).all MiddleParityRow.check = true) :
    middleParityRows.all MiddleParityRow.check = true := by
  rw [← middleParityReplayChunks_flatten]
  simp only [middleParityReplayChunks,List.all_flatten,List.all_map]
  exact List.all_eq_true.mpr h

#print axioms middleParityRows_checked_of_chunks

end Nuttall
