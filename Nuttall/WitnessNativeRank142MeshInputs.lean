import Nuttall.WitnessNativeMassMeshReplayFast
import Nuttall.WitnessPiInterval
import Mathlib.Data.Nat.Sqrt

namespace Nuttall

open W5

def rank142MeshPrecision : ℕ := 5128

def rank142MeshScale : ℤ := (2:ℤ)^rank142MeshPrecision

def rank142MeshStep : ℚ := 3/16384

def rank142MeshPi : FixedIntInterval :=
  witnessFixedRound rank142MeshScale (witnessPiInterval rank142MeshScale 1300)

def rank142MeshInit : FixedIntInterval :=
  witnessFixedRound rank142MeshScale ⟨1,1⟩

def rank142MeshDelta : FixedIntInterval :=
  witnessFixedRound rank142MeshScale
    (witnessExpIntervalLight rank142MeshScale 800 0 rank142MeshStep rank142MeshStep)

theorem rank142MeshScale_pos : 0 < rank142MeshScale := by
  unfold rank142MeshScale
  positivity

theorem rank142MeshPi_contains :
    (rank142MeshPi.asQInterval rank142MeshScale).ContainsReal Real.pi :=
  witnessFixedRound_containsReal rank142MeshScale_pos
    (witnessPiInterval_containsReal rank142MeshScale_pos 1300)

theorem rank142MeshInit_contains :
    (rank142MeshInit.asQInterval rank142MeshScale).ContainsReal (Real.exp 0) := by
  unfold rank142MeshInit
  apply witnessFixedRound_containsReal rank142MeshScale_pos
  norm_num [QInterval.ContainsReal]

theorem rank142MeshDelta_contains :
    (rank142MeshDelta.asQInterval rank142MeshScale).ContainsReal (Real.exp (6/32768)) := by
  unfold rank142MeshDelta
  apply witnessFixedRound_containsReal rank142MeshScale_pos
  apply witnessExpIntervalLight_containsReal rank142MeshScale_pos
  all_goals norm_num [rank142MeshStep, abs_of_nonneg]

/-- Suggest per-node term counts using integer square root of the
logarithmic cutoff ratio. The checker verifies each suggestion. -/
def witnessNativeMeshSuggestedTerms (p N : ℕ) (πI init δ : FixedIntInterval) : Array ℕ :=
  let D : ℤ := (2:ℤ)^p
  let grid := witnessUniformExpGrid D init δ N
  grid.map fun eu =>
    let x := witnessNativeMeshThetaX D πI eu
    let num : ℤ := 6931471808*((2*p+40:ℕ):ℤ)*D
    let den : ℤ := 10000000000*x.lo
    Nat.sqrt (Int.toNat ((num+den-1)/den))

#print axioms rank142MeshPi_contains
#print axioms rank142MeshDelta_contains

end Nuttall
