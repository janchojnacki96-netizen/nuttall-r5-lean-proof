import Nuttall.PointWitnessArithmeticDecode
import Nuttall.WitnessNativePositiveVector
import Nuttall.FourierRoundedSineWeights

namespace Nuttall

/-- Parse the exact integers proposed for the transform root inputs and
the final multiplicative factor. The indexed order is verified. -/
def witnessReadNativeRoots (raw : String) : Option (Array FourierGridPair × ℤ) := do
  let lines := (raw.splitOn "\n").filter (! ·.isEmpty)
  let last ← lines.getLast?
  let ["multiplier",s] := last.splitOn " " | none
  let multiplier ← witnessArithmeticHexInteger s
  let roots ← lines.dropLast.foldlM (fun (roots : Array FourierGridPair) line => do
    let [label,re,im] := line.splitOn " " | none
    let l ← label.toNat?
    if l ≠ roots.size then none else
    let r ← witnessArithmeticHexInteger re
    let i ← witnessArithmeticHexInteger im
    some (roots.push ⟨r,i⟩)) #[]
  some (roots,multiplier)

/-- Check the header and every nonempty data line of the native mass
proposal. Parsing and integer replay do not assert analytic validity. -/
def witnessReadNativeMasses (N count bits : ℕ) (raw : String) : Option (Array ℤ) := do
  let header :: lines := (raw.splitOn "\n").filter (! ·.isEmpty) | none
  if header ≠ s!"{N} {count} {bits}" then none else
  let data ← lines.mapM witnessArithmeticHexInteger
  if data.length ≠ count then none else some data.toArray

/-- The arithmetic sign certificate numbers its centers in reverse
moment order, while the verified accumulation code uses forward order. -/
def witnessNativeReplayMatches (count : ℕ) (out reverseArchive : Array ℤ) : Bool :=
  decide (out.size=count ∧ reverseArchive.size=count) &&
    (List.range count).all (fun j =>
      decide (out[j]?.getD 0 = reverseArchive[count-1-j]?.getD 0))

theorem witnessNativeReplayMatches_get {count j : ℕ} {out reverseArchive : Array ℤ}
    (hj : j<count) (h : witnessNativeReplayMatches count out reverseArchive = true) :
    out[j]?.getD 0 = reverseArchive[count-1-j]?.getD 0 := by
  simp only [witnessNativeReplayMatches,Bool.and_eq_true,decide_eq_true_eq] at h
  have H := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  simpa only [decide_eq_true_eq] using H

#print axioms witnessNativeReplayMatches_get

end Nuttall
