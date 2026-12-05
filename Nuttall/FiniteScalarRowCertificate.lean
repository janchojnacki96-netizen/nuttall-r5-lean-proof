import Nuttall.FiniteScalarRowParameters
import Nuttall.FiniteScalarSparseTable

namespace Nuttall

namespace ScalarRankBlock

open ScalarNormParameters (D H)

def logScale : ℕ := 2^32

private def logWorkScale : ℕ := 2^96

/-- Propose a fixed-point logarithm using the power series for 2 atanh.
The rational exponential test below checks the resulting bin. -/
private def proposeLogRatio (a b : ℕ) : ℕ :=
  let z := logWorkScale*(a-b)/(a+b)
  let z₂ := z*z/logWorkScale
  let (total, _) := (List.range 24).foldl
    (fun (sum, term) i => (sum+term/(2*i+1), term*z₂/logWorkScale)) (0, z)
  2*total

private def proposeLog (n : ℕ) : ℕ :=
  let e := n.log2
  (e*proposeLogRatio 2 1+proposeLogRatio n (2^e))/(logWorkScale/logScale)

def scalarLogBins : Array ℕ :=
  Array.ofFn fun n : Fin 12837 => proposeLog n.val

def scalarLogBin (n : ℕ) : ℕ := scalarLogBins[n]?.getD 0

private def checkScalarLog (n : ℕ) : Bool :=
  let L := scalarLogBin n
  decide (0 < L) && checkScalarLogBin logScale n L

private theorem scalarLogBinList_checked :
    (List.range' 2 12835).all checkScalarLog = true := by
  native_decide

attribute [local irreducible] scalarLogBin scalarLogBins

theorem scalarLogBins_checked (n : ℕ) (hn : n ∈ Finset.Icc 2 12836) :
    0 < scalarLogBin n ∧ checkScalarLogBin logScale n (scalarLogBin n) = true := by
  have hm : n ∈ List.range' 2 12835 := by
    rw [List.mem_range'_1]
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    omega
  have h := List.all_eq_true.mp scalarLogBinList_checked n hm
  simpa only [checkScalarLog, Bool.and_eq_true, decide_eq_true_eq] using h

def weightUnits (n : ℕ) : ℕ := Nat.sqrt ((D^2-1)/n)+1

theorem weightUnits_bound {n : ℕ} (hn : 0 < n) :
    1/Real.sqrt (n:ℝ) ≤ (weightUnits n:ℝ)/(D:ℝ) := by
  apply scalarWeight_sound (by decide) hn
  have h := (Nat.div_lt_iff_lt_mul hn).1 (Nat.lt_succ_sqrt' ((D^2-1)/n))
  change D^2-1 < (weightUnits n)^2*n at h
  rw [mul_comm] at h
  have hD : 0 < D^2 := by decide
  omega

def groupWidth (row : ScalarRankBlock) : ℕ := max 1 (Nat.sqrt row.firstIndex/18)

def groupStart (row : ScalarRankBlock) (g : ℕ) : ℕ := row.firstIndex+g*row.groupWidth

def groupEnd (row : ScalarRankBlock) (g : ℕ) : ℕ :=
  min row.cutoffIndex (row.groupStart g+row.groupWidth-1)

def groupIndices (row : ScalarRankBlock) : List ℕ :=
  List.range ((row.cutoffIndex-row.firstIndex)/row.groupWidth+1)

theorem groupIndices_cover (row : ScalarRankBlock) {K : ℕ}
    (hlo : row.firstIndex ≤ K) (hhi : K ≤ row.cutoffIndex) :
    ∃ g ∈ row.groupIndices, row.groupStart g ≤ K ∧ K ≤ row.groupEnd g := by
  let d := row.groupWidth
  let g := (K-row.firstIndex)/d
  have hd : 0 < d := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hg := Nat.div_le_div_right (c := d) (Nat.sub_le_sub_right hhi row.firstIndex)
  have hm := Nat.div_mul_le_self (K-row.firstIndex) d
  have hnext := (Nat.div_lt_iff_lt_mul hd).1 (show (K-row.firstIndex)/d < g+1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hnext
  change g*d ≤ K-row.firstIndex at hm
  change K-row.firstIndex < g*d+d at hnext
  refine ⟨g, List.mem_range.2 (Nat.lt_succ_of_le hg), ?_, le_min hhi ?_⟩
  · change row.firstIndex+g*d ≤ K
    omega
  · change K ≤ row.firstIndex+g*d+d-1
    omega

def binBounds (row : ScalarRankBlock) (g n : ℕ) : ℕ × ℕ :=
  let L := scalarLogBin n
  (H*L/(scalarLogBin (row.groupEnd g+1)+1),
    min (H-1) (H*(L+1)/scalarLogBin (row.groupStart g)))

def normBase (row : ScalarRankBlock) : Array ℕ :=
  Array.ofFn fun i : Fin H => row.normParameters.normTable i.val

def normLevels (row : ScalarRankBlock) : Array (Array ℕ) :=
  scalarSparseLevels row.normBase 12

def groupNormBound (row : ScalarRankBlock) (g : ℕ) (levels : Array (Array ℕ)) (n : ℕ) : ℕ :=
  let bins := row.binBounds g n
  scalarSparseCachedQuery levels bins.1 bins.2

private def checkGroup (row : ScalarRankBlock) (levels : Array (Array ℕ)) (g : ℕ) : Bool :=
  (List.range' 2 (row.groupEnd g-1)).all (fun n => decide (0 < (row.binBounds g n).1)) &&
    decide (scalarNormScore D row.firstTermUnits (row.groupEnd g) weightUnits
      (row.groupNormBound g levels) < D)

/-- The score includes all indices through the end of the group. Each
active shift for a value of u in the group has its bin in the lookup range. -/
def checkCertificate (row : ScalarRankBlock) : Bool :=
  let levels := row.normLevels
  decide (2 ≤ row.firstIndex ∧ row.cutoffIndex ≤ 12835 ∧ 1 ≤ row.firstRank) &&
    row.groupIndices.all (row.checkGroup levels)

private theorem getD_ofFn {n i : ℕ} (f : Fin n → ℕ) (hi : i < n) :
    (Array.ofFn f)[i]?.getD 0 = f ⟨i, hi⟩ := by
  rw [Array.getElem?_ofFn, dite_eq_left hi]
  rfl

attribute [local irreducible] normBase normLevels ScalarNormParameters.normTable groupNormBound
  checkCertificate checkGroup

theorem checkCertificate_sound (row : ScalarRankBlock) (h : row.checkCertificate = true) :
    (2 ≤ row.firstIndex ∧ row.cutoffIndex ≤ 12835 ∧ 1 ≤ row.firstRank) ∧
    ∀ g ∈ row.groupIndices,
      (∀ n ∈ Finset.Icc 2 (row.groupEnd g), 0 < (row.binBounds g n).1) ∧
      scalarNormScore D row.firstTermUnits (row.groupEnd g) weightUnits
        (row.groupNormBound g row.normLevels) < D := by
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro g hg
  have hscore := List.all_eq_true.mp h.2 g hg
  simp only [checkGroup, Bool.and_eq_true, decide_eq_true_eq] at hscore
  refine ⟨?_, hscore.2⟩
  intro n hn
  obtain ⟨hn₂, hnE⟩ := Finset.mem_Icc.mp hn
  have hm : n ∈ List.range' 2 (row.groupEnd g-1) := by
    rw [List.mem_range'_1]
    omega
  exact of_decide_eq_true (List.all_eq_true.mp hscore.1 n hm)

theorem normTable_le_groupNormBound (row : ScalarRankBlock) {g n j : ℕ}
    (hlo : (row.binBounds g n).1 ≤ j) (hhi : j ≤ (row.binBounds g n).2) :
    row.normParameters.normTable j ≤ row.groupNormBound g row.normLevels n := by
  let lo := (row.binBounds g n).1
  let hi := (row.binBounds g n).2
  have hmax : hi < H :=
    (min_le_left _ _).trans_lt (by decide : H-1 < H)
  have hj : j < H := hhi.trans_lt hmax
  have hw : hi+1-lo ≠ 0 := by omega
  change hi < 4096 at hmax
  have hwidth : hi+1-lo < 2^13 := by omega
  have hd : (hi+1-lo).log2 ≤ 12 := Nat.le_of_lt_succ ((Nat.log2_lt hw).2 hwidth)
  have hlookup : row.normBase[j]?.getD 0 = row.normParameters.normTable j := by
    unfold normBase
    exact getD_ofFn _ hj
  have h := scalarSparseQuery_sound (base := row.normBase) hlo hhi
  rw [hlookup] at h
  unfold groupNormBound
  change row.normParameters.normTable j ≤ scalarSparseCachedQuery row.normLevels lo hi
  rw [normLevels, scalarSparseCachedQuery_eq hd]
  exact h

end ScalarRankBlock

end Nuttall
