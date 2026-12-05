import Nuttall.SmallShiftMatrixCertificate

namespace Nuttall

open W5
open SmallShiftInterval (Box Contains point round)

namespace SmallRankCentralGrid

/- The exact finite checker is separate from the analytic Wronskian bridge. -/
def logScale : ℕ := 2^32

def logUnits (n : ℕ) : ℕ :=
  (#[0, 0, 2977044471, 4718503850, 5954088943, 6912483198, 7695548322,
    8357620451, 8931133415, 9437007701, 9889527670, 10298881775,
    10672592794, 11016373606][n]?).getD 0

def cell (H j : ℕ) : QInterval :=
  ⟨(j:ℚ)/H, ((j:ℚ)+1)/H⟩

def knotInterval (n : ℕ) : QInterval :=
  ⟨(logUnits n:ℚ)/(2*logScale), ((logUnits n:ℚ)+1)/(2*logScale)⟩

def clippedCell (H b K j : ℕ) : QInterval :=
  let I := cell H j
  ⟨max I.lo (knotInterval K).lo, min I.hi (min (knotInterval (K+1)).hi ((b:ℚ)/100))⟩

def cellShift (I : QInterval) (n : ℕ) : Box :=
  if n=1 then point 0 else round ((knotInterval n).mul I.inversePositive)

def firstCell (H K : ℕ) : ℕ := H*logUnits K/(2*logScale)
def lastCell (H b K : ℕ) : ℕ :=
  min (H*b/100) (H*(logUnits (K+1)+1)/(2*logScale))

def gridCells (H b K : ℕ) : List ℕ :=
  List.range' (firstCell H K) (lastCell H b K+1-firstCell H K)

/-- The box can be intersected with d ≤ 1: a theta term is evaluated
only at a shift from an active knot. -/
def gridShift (cap : Bool) (I : QInterval) (n : ℕ) : Box :=
  let D := cellShift I n
  if cap then ⟨D.lo, min D.hi (SmallShiftInterval.scale:ℤ)⟩ else D

def backendCheckCell (B : SmallShiftMatrix.Backend) (cap : Bool) (r H b K j : ℕ) : Bool :=
  let I := clippedCell H b K j
  decide (I.hi < I.lo) || (decide (0 < I.lo) && (List.range' 1 r).reverse.all (fun k =>
    decide (SmallShiftMatrix.backendScore B (r+k-2) k K (round I) (gridShift cap I) < SmallShiftInterval.scale^2)))

/-- Stop subdividing as soon as the enclosing matrix has a strict margin. -/
def checkTree (B : SmallShiftMatrix.Backend) (cap : Bool) (r b K : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, H, j => backendCheckCell B cap r H b K j
  | depth+1, H, j => backendCheckCell B cap r H b K j ||
      (checkTree B cap r b K depth (2*H) (2*j) && checkTree B cap r b K depth (2*H) (2*j+1))

/-- Check the initial grid with at most depth dyadic subdivisions per cell. -/
def backendCheck (B : SmallShiftMatrix.Backend) (cap : Bool) (r H b Kmax depth : ℕ) : Bool :=
  (List.range' 3 (Kmax-2)).all (fun K => (gridCells H b K).all (checkTree B cap r b K depth H))

end SmallRankCentralGrid

end Nuttall
