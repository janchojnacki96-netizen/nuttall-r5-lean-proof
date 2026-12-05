import Nuttall.CenteredRankBoxInterop
import Nuttall.CenteredRankOrderReplay

namespace Nuttall.CenteredPure.GridGeometry

open W5 BoxInterop
open private clipped shift from Nuttall.CenteredRankPureArithmetic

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

def cellShift (I : QInterval) (n : ℕ) : SmallShiftInterval.Box :=
  if n=1 then SmallShiftInterval.point 0 else SmallShiftInterval.round ((knotInterval n).mul I.inversePositive)

def firstCell (H K : ℕ) : ℕ := H*logUnits K/(2*logScale)
def lastCell (H b K : ℕ) : ℕ :=
  min (H*b/100) (H*(logUnits (K+1)+1)/(2*logScale))

def gridCells (H b K : ℕ) : List ℕ :=
  List.range' (firstCell H K) (lastCell H b K+1-firstCell H K)

/-- The box can be intersected with d ≤ 1: a theta term is evaluated
only at a shift from an active knot. -/
def gridShift (cap : Bool) (I : QInterval) (n : ℕ) : SmallShiftInterval.Box :=
  let D := cellShift I n
  if cap then ⟨D.lo, min D.hi (SmallShiftInterval.scale:ℤ)⟩ else D

/-- The arithmetic grid and the rational interval grid coincide at
each clipped cell, before any analytic test is used. -/
theorem clipped_eq (H b K j : ℕ) : qbox (clipped H b K j) = clippedCell H b K j := rfl

theorem shift_eq (I : QBox) (n : ℕ) : box (shift I n) = gridShift true (qbox I) n := by
  by_cases hn : n=1 <;> simp [shift,gridShift,cellShift,hn,box] <;> (constructor <;> rfl)

theorem orderBand_cells_eq (b K : ℕ) :
    List.range' (orderBandFirst K) (orderBandCount b K) = gridCells 128 b K := rfl

#print axioms shift_eq

end Nuttall.CenteredPure.GridGeometry
