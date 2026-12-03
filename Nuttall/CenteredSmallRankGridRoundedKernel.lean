import Nuttall.CenteredShiftRoundedInterval
import Nuttall.SmallRankCentralGridKernel
import Nuttall.ShiftCentralEntry

namespace Nuttall

open SmallShiftInterval (Box Contains)

private abbrev RawCoeffs := Array (Array (Array ℤ))

/-- The real coefficient matrix is symmetric. Keep only the entries with
j ≤ i in the exact-integer polynomial cache. -/
private def centeredCoeffBank (M q : ℕ) : RawCoeffs :=
  Array.ofFn fun i : Fin q => Array.ofFn fun j : Fin (i.val+1) =>
    scaledShiftCoeffArray M i.val j.val

private def centeredRawFromBank (M q : ℕ) (bank : RawCoeffs) (D : Box) : SmallShiftMatrix.Rows :=
  let T := cachedCenteredBoxTranslation M D
  let raw := Array.ofFn fun i : Fin q => Array.ofFn fun j : Fin (i.val+1) =>
    let A := (bank[i.val]?.getD #[])[j.val]?.getD #[]
    centeredRawShiftRounded M D T (fun a => A[a]?.getD 0)
  SmallShiftMatrix.rows q fun i j =>
    ((raw[max i j]?.getD #[])[min i j]?).getD (SmallShiftInterval.point 0)

private theorem centeredRawFromBank_sound {M q i j : ℕ} (hq : q ≤ M+1)
    (hi : i < q) (hj : j < q) {D : Box} {d : ℝ} (hd : Contains D d) :
    Contains (SmallShiftMatrix.entry (centeredRawFromBank M q (centeredCoeffBank M q) D) i j)
      (bilinearCoeff M (1-d) d d (-(1+d)) i j) := by
  let a := max i j
  let b := min i j
  have ha : a < q := max_lt_iff.mpr ⟨hi,hj⟩
  have hb : b < a+1 := Nat.lt_succ_of_le ((min_le_left i j).trans (le_max_left i j))
  rw [centeredRawFromBank, SmallShiftMatrix.entry_rows hi hj]
  have hmax : max i j < q := ha
  have hmin : min i j < max i j+1 := hb
  simp only [Array.getElem?_ofFn,dite_eq_left hmax,Option.getD_some,dite_eq_left hmin]
  rw [centeredRawShiftRounded_eq,centeredRawShiftBoxWithTranslation_eq]
  change Contains (centeredRawShiftBoxFromCoeffs M
    (fun x => ((((centeredCoeffBank M q)[a]?.getD #[])[b]?.getD #[])[x]?).getD 0) D) _
  simp only [centeredCoeffBank,Array.getElem?_ofFn,dite_eq_left ha,Option.getD_some,
    dite_eq_left hb]
  have H := centeredRawShiftBox_contains (M:=M) (i:=a) (j:=b) (by omega) hd
  have heq : bilinearCoeff M (1-d) d d (-(1+d)) a b =
      bilinearCoeff M (1-d) d d (-(1+d)) i j := by
    rcases le_total j i with h | h
    · simp [a,b,max_eq_left h,min_eq_right h]
    · simpa only [a,b,max_eq_right h,min_eq_left h] using
        bilinearCoeff_symm M (1-d) d (-(1+d)) j i
  rw [heq] at H
  exact H

/-- Cache the exact polynomials outside the cell loop. The fallback covers
the generic backend interface, but the grid at rank r uses only cached degrees. -/
def centeredShiftBackendRounded (r : ℕ) : SmallShiftMatrix.Backend :=
  let cache : Array RawCoeffs := Array.ofFn fun q : Fin (r+1) =>
    centeredCoeffBank (r+q.val-2) q.val
  { raw := fun M q D =>
      if q < r+1 ∧ M = r+q-2 then centeredRawFromBank M q (cache[q]?.getD #[]) D
      else centeredRawFromBank M q (centeredCoeffBank M q) D
    weight := multiplyByWideReciprocalSqrt
    raw_sound := by
      intro M q i j hk hi hj D d hd
      split
      · rename_i h
        obtain ⟨hq, rfl⟩ := h
        simp only [cache,Array.getElem?_ofFn,dite_eq_left hq,Option.getD_some]
        exact centeredRawFromBank_sound hk hi hj hd
      · exact centeredRawFromBank_sound hk hi hj hd
    weight_sound := multiplyByWideReciprocalSqrt_contains }

def centeredSmallRankCheckRounded (r : ℕ) :=
  SmallRankCentralGrid.backendCheck (centeredShiftBackendRounded r) true r

end Nuttall
