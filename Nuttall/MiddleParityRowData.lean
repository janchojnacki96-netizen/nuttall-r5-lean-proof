import Nuttall.ShiftParityWindowScore
import Nuttall.MiddlePreciseSliceCutoffs

namespace Nuttall

structure MiddleParityRow where
  firstRank : ℕ
  lastRank : ℕ
  cutoffHundredths : ℕ
  lastIndex : ℕ
  baseDeficit : ℕ
  deriving DecidableEq

def MiddleParityRow.check (row : MiddleParityRow) : Bool :=
  checkScalarCutoffIndex row.cutoffHundredths row.lastIndex &&
    parityWindowCoverCheck row.firstRank row.baseDeficit row.cutoffHundredths row.lastIndex

def MiddleParityRow.Covers (row : MiddleParityRow) (r b : ℕ) : Prop :=
  row.firstRank ≤ r ∧ r ≤ row.lastRank ∧ b ≤ row.cutoffHundredths

instance (row : MiddleParityRow) (r b : ℕ) : Decidable (row.Covers r b) := by
  unfold MiddleParityRow.Covers
  infer_instance

/-- Candidate certificate blocks transcribed from the exact parity replay. -/
def middleParityRows : List MiddleParityRow := [
  ⟨33, 34, 129, 13, 1⟩,
  ⟨35, 36, 130, 13, 1⟩,
  ⟨37, 38, 131, 13, 1⟩,
  ⟨39, 40, 133, 14, 1⟩,
  ⟨41, 42, 134, 14, 1⟩,
  ⟨43, 44, 135, 14, 1⟩,
  ⟨45, 46, 136, 15, 1⟩,
  ⟨47, 48, 138, 15, 1⟩,
  ⟨49, 50, 139, 16, 1⟩,
  ⟨51, 53, 140, 16, 1⟩,
  ⟨54, 56, 142, 17, 1⟩,
  ⟨57, 59, 143, 17, 1⟩,
  ⟨60, 62, 144, 17, 1⟩,
  ⟨63, 65, 146, 18, 1⟩,
  ⟨66, 68, 147, 18, 1⟩,
  ⟨69, 71, 148, 19, 1⟩,
  ⟨72, 74, 149, 19, 1⟩,
  ⟨75, 78, 150, 20, 1⟩,
  ⟨79, 82, 152, 20, 1⟩,
  ⟨83, 86, 153, 21, 1⟩,
  ⟨87, 90, 154, 21, 1⟩,
  ⟨91, 94, 155, 22, 1⟩,
  ⟨95, 98, 157, 23, 1⟩,
  ⟨99, 102, 158, 23, 1⟩,
  ⟨103, 107, 159, 24, 1⟩,
  ⟨108, 112, 160, 24, 1⟩,
  ⟨113, 117, 161, 25, 1⟩,
  ⟨118, 122, 162, 25, 1⟩,
  ⟨123, 127, 163, 26, 1⟩,
  ⟨128, 133, 165, 27, 1⟩,
  ⟨134, 139, 166, 27, 1⟩,
  ⟨140, 145, 167, 28, 1⟩,
  ⟨146, 151, 168, 28, 1⟩,
  ⟨152, 158, 169, 29, 1⟩,
  ⟨159, 165, 170, 29, 1⟩,
  ⟨166, 172, 172, 31, 1⟩,
  ⟨173, 179, 173, 31, 1⟩,
  ⟨180, 187, 174, 32, 1⟩,
  ⟨188, 195, 175, 33, 1⟩,
  ⟨196, 203, 176, 33, 1⟩,
  ⟨204, 212, 177, 34, 1⟩,
  ⟨213, 221, 178, 35, 1⟩,
  ⟨222, 230, 179, 35, 1⟩,
  ⟨231, 240, 180, 36, 1⟩,
  ⟨241, 250, 182, 38, 1⟩,
  ⟨251, 261, 183, 38, 1⟩,
  ⟨262, 272, 184, 39, 1⟩,
  ⟨273, 283, 185, 40, 1⟩,
  ⟨284, 295, 186, 41, 1⟩,
  ⟨296, 307, 187, 42, 1⟩,
  ⟨308, 320, 188, 42, 1⟩,
  ⟨321, 333, 189, 43, 1⟩,
  ⟨334, 347, 190, 44, 1⟩,
  ⟨348, 361, 191, 45, 1⟩,
  ⟨362, 376, 192, 46, 1⟩,
  ⟨377, 392, 194, 48, 1⟩,
  ⟨393, 408, 195, 49, 1⟩,
  ⟨409, 425, 196, 50, 1⟩,
  ⟨426, 443, 197, 51, 1⟩,
  ⟨444, 461, 198, 52, 1⟩,
  ⟨462, 480, 199, 53, 1⟩,
  ⟨481, 500, 200, 54, 1⟩,
  ⟨501, 521, 201, 55, 1⟩,
  ⟨522, 542, 202, 56, 1⟩,
  ⟨543, 564, 203, 57, 1⟩,
  ⟨565, 587, 204, 59, 1⟩,
  ⟨588, 611, 205, 60, 1⟩,
  ⟨612, 636, 207, 62, 1⟩,
  ⟨637, 649, 207, 62, 1⟩,
  ⟨650, 676, 208, 64, 0⟩,
  ⟨677, 704, 209, 65, 0⟩,
  ⟨705, 733, 210, 66, 0⟩,
  ⟨734, 763, 211, 68, 0⟩,
  ⟨764, 794, 212, 69, 0⟩,
  ⟨795, 826, 214, 72, 0⟩,
  ⟨827, 860, 215, 73, 0⟩,
  ⟨861, 895, 216, 75, 0⟩,
  ⟨896, 931, 217, 76, 0⟩,
  ⟨932, 969, 218, 78, 0⟩,
  ⟨970, 1008, 219, 79, 0⟩,
  ⟨1009, 1049, 220, 81, 0⟩,
  ⟨1050, 1092, 221, 83, 0⟩,
  ⟨1093, 1136, 222, 84, 0⟩,
  ⟨1137, 1182, 223, 86, 0⟩,
  ⟨1183, 1230, 224, 88, 0⟩,
  ⟨1231, 1280, 225, 90, 0⟩,
  ⟨1281, 1311, 226, 91, 0⟩,
]

/-- Independent finite rank coverage, including agreement with the
outward tail cutoff and the switch to deficit zero at rank 650. -/
private theorem middleParityRows_cover_checked :
    middlePreciseSliceCutoffs.all (fun tail =>
      (List.range' tail.1.firstRank (tail.1.lastRank+1-tail.1.firstRank)).all (fun r =>
        middleParityRows.any fun row =>
          decide (row.Covers r tail.1.cutoffHundredths ∧ 0 < row.firstRank ∧
            row.lastIndex ≤ 12835 ∧ row.baseDeficit = (if r < 650 then 1 else 0)))) = true := by
  native_decide

theorem exists_middleParityRow {r : ℕ} {tail : FiniteSliceCutoff × ℕ}
    (ht : tail ∈ middlePreciseSliceCutoffs) (h₁ : tail.1.firstRank ≤ r) (h₂ : r ≤ tail.1.lastRank) :
    ∃ row ∈ middleParityRows, row.Covers r tail.1.cutoffHundredths ∧ 0 < row.firstRank ∧
      row.lastIndex ≤ 12835 ∧ row.baseDeficit = (if r < 650 then 1 else 0) := by
  have H := List.all_eq_true.mp middleParityRows_cover_checked tail ht
  have H' := List.all_eq_true.mp H r (by rw [List.mem_range'_1]; omega)
  obtain ⟨row,hrow,h⟩ := List.any_eq_true.mp H'
  exact ⟨row,hrow,of_decide_eq_true h⟩

#print axioms exists_middleParityRow

end Nuttall
