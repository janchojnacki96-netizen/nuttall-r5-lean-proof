import Nuttall.FiniteScalarFirstNormData
import Nuttall.FiniteScalarSparseTable

namespace Nuttall

open FirstScalarNormData

/-- The first block only looks up bins 619 through 4095. A single
materialized table serves every lookup in its integer certificate. -/
private def firstScalarNormBase : Array ℕ :=
  Array.ofFn fun i : Fin 3477 => firstScalarNormTable (619+i.val)

private def firstScalarNormLevels : Array (Array ℕ) :=
  scalarSparseLevels firstScalarNormBase 12

def firstScalarRangeNormBound (lo hi : ℕ) : ℕ :=
  scalarSparseCachedQuery firstScalarNormLevels (lo-619) (hi-619)

private theorem getD_ofFn {n i : ℕ} (f : Fin n → ℕ) (hi : i < n) :
    (Array.ofFn f)[i]?.getD 0 = f ⟨i, hi⟩ := by
  rw [Array.getElem?_ofFn, dite_eq_left hi]
  rfl

attribute [local irreducible] firstScalarNormBase firstScalarNormTable scalarSparseLevels

/-- The archived interval of possible norm bins is bounded by the
maximum returned by the checked sparse range query. -/
theorem firstScalarNormTable_le_rangeNormBound {lo hi j : ℕ} (hl : 619 ≤ lo)
    (hlo : lo ≤ j) (hhi : j ≤ hi) (hh : hi < 4096) :
    firstScalarNormTable j ≤ firstScalarRangeNormBound lo hi := by
  let w := hi-619+1-(lo-619)
  have hw : w ≠ 0 := by dsimp [w]; omega
  have hmax : w < 2^13 := by norm_num; dsimp [w]; omega
  have hdepth : w.log2 ≤ 12 := Nat.le_of_lt_succ ((Nat.log2_lt hw).2 hmax)
  have hj : j-619 < 3477 := by omega
  have hlookup : firstScalarNormBase[j-619]?.getD 0 = firstScalarNormTable j := by
    have he : 619+(j-619) = j := by omega
    rw [firstScalarNormBase, getD_ofFn _ hj]
    exact congrArg firstScalarNormTable he
  have hbound := scalarSparseQuery_sound (base := firstScalarNormBase)
    (Nat.sub_le_sub_right hlo 619) (Nat.sub_le_sub_right hhi 619)
  unfold firstScalarRangeNormBound firstScalarNormLevels
  rw [scalarSparseCachedQuery_eq (base := firstScalarNormBase) hdepth]
  rwa [hlookup] at hbound

#print axioms firstScalarNormTable_le_rangeNormBound

end Nuttall
