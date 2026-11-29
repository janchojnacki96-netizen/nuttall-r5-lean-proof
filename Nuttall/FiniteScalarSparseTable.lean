import Nuttall.FiniteScalarRangeMax
import Init.Data.Array.Lemmas

namespace Nuttall

/-- Materialize one level of the sparse table. An index past the end
reads as zero, so the final windows can be padded on the right. -/
def scalarSparseStep (previous : Array ℕ) (half : ℕ) : Array ℕ :=
  Array.ofFn fun j : Fin previous.size =>
    max previous[j.val] (previous[j.val+half]?.getD 0)

private theorem scalarSparseStep_getD (previous : Array ℕ) (half j : ℕ) :
    (scalarSparseStep previous half)[j]?.getD 0 =
      max (previous[j]?.getD 0) (previous[j+half]?.getD 0) := by
  by_cases hj : j < previous.size
  · simp [scalarSparseStep, getElem?_pos, hj]
  · have hright : ¬ j+half < previous.size := by omega
    simp [scalarSparseStep, getElem?_neg, hj, hright]

/-- Materialize all starts for a single power-of-two width. Each step
uses only the previous level. Queries at a fixed width reuse this array. -/
def scalarSparseLevel (base : Array ℕ) : ℕ → Array ℕ
  | 0 => base
  | e+1 => scalarSparseStep (scalarSparseLevel base e) (2^e)

theorem scalarSparseLevel_getD (base : Array ℕ) (e j : ℕ) :
    (scalarSparseLevel base e)[j]?.getD 0 = scalarRangeMax (fun i => base[i]?.getD 0) e j := by
  induction e generalizing j with
  | zero => rfl
  | succ e ih =>
    simp only [scalarSparseLevel, scalarSparseStep_getD, scalarRangeMax, ih]

/-- The materialized two-window lookup covers every index in the range. -/
theorem scalarSparseLevel_lookup {base : Array ℕ} {e lo hi j : ℕ}
    (hlo : lo ≤ j) (hhi : j ≤ hi) (hwidth : hi+1 ≤ lo+2*2^e) :
    base[j]?.getD 0 ≤ max ((scalarSparseLevel base e)[lo]?.getD 0)
      ((scalarSparseLevel base e)[hi+1-2^e]?.getD 0) := by
  rw [scalarSparseLevel_getD, scalarSparseLevel_getD]
  exact scalarRangeMax_lookup (values := fun i => base[i]?.getD 0) hlo hhi hwidth

/-- Choose the level by the integer logarithm of the inclusive width,
as in the scalar verifier. -/
def scalarSparseQuery (base : Array ℕ) (lo hi : ℕ) : ℕ :=
  let e := (hi+1-lo).log2
  let level := scalarSparseLevel base e
  max (level[lo]?.getD 0) (level[hi+1-2^e]?.getD 0)

theorem scalarSparseQuery_sound {base : Array ℕ} {lo hi j : ℕ}
    (hlo : lo ≤ j) (hhi : j ≤ hi) :
    base[j]?.getD 0 ≤ scalarSparseQuery base lo hi := by
  apply scalarSparseLevel_lookup hlo hhi
  have h := Nat.lt_log2_self (n := hi+1-lo)
  rw [pow_succ] at h
  omega

/-- Store every level up to the requested width. Group scores can
share an array of levels across their lookups. -/
def scalarSparseLevels (base : Array ℕ) (depth : ℕ) : Array (Array ℕ) :=
  Array.ofFn fun e : Fin (depth+1) => scalarSparseLevel base e.val

def scalarSparseCachedQuery (levels : Array (Array ℕ)) (lo hi : ℕ) : ℕ :=
  let e := (hi+1-lo).log2
  let level := levels[e]?.getD #[]
  max (level[lo]?.getD 0) (level[hi+1-2^e]?.getD 0)

theorem scalarSparseCachedQuery_eq {base : Array ℕ} {depth lo hi : ℕ}
    (hdepth : (hi+1-lo).log2 ≤ depth) :
    scalarSparseCachedQuery (scalarSparseLevels base depth) lo hi =
      scalarSparseQuery base lo hi := by
  have hl : (hi+1-lo).log2 < depth+1 := Nat.lt_succ_of_le hdepth
  simp [scalarSparseCachedQuery, scalarSparseQuery, scalarSparseLevels, hl]

#print axioms scalarSparseCachedQuery_eq
#print axioms scalarSparseQuery_sound
#print axioms scalarSparseLevel_lookup

end Nuttall
