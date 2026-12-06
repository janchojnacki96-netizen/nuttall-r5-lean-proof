import Nuttall.SchurCoarseReplay

namespace Nuttall

structure MiddleSchurCoarseRow where
  firstRank : ℕ
  lastRank : ℕ
  cutoffHundredths : ℕ
  lastIndex : ℕ
  deriving DecidableEq

def MiddleSchurCoarseRow.check (r : MiddleSchurCoarseRow) : Bool :=
  schurCoarseRangeCheck r.firstRank r.lastRank r.lastIndex

def middleSchurCoarseMedium0 : List MiddleSchurCoarseRow := [
  ⟨312, 323, 188, 42⟩,
  ⟨324, 336, 189, 43⟩,
  ⟨337, 348, 190, 44⟩,
  ⟨349, 362, 191, 45⟩
]

def middleSchurCoarseMedium1 : List MiddleSchurCoarseRow := [
  ⟨363, 376, 192, 46⟩,
  ⟨377, 390, 193, 47⟩,
  ⟨391, 405, 194, 48⟩,
  ⟨406, 420, 195, 49⟩
]

def middleSchurCoarseMedium2 : List MiddleSchurCoarseRow := [
  ⟨421, 436, 196, 50⟩,
  ⟨437, 453, 197, 51⟩,
  ⟨454, 470, 198, 52⟩,
  ⟨471, 488, 199, 53⟩
]

def middleSchurCoarseMedium3 : List MiddleSchurCoarseRow := [
  ⟨489, 507, 200, 54⟩,
  ⟨508, 526, 201, 55⟩,
  ⟨527, 546, 202, 56⟩,
  ⟨547, 567, 203, 57⟩
]

end Nuttall
