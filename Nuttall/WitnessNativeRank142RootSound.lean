import Nuttall.WitnessNativeRank142RootReplay

namespace Nuttall

open W5

theorem rank142RootArgument_contains (l : ℕ) :
    (rank142RootArgument l).ContainsReal (2*Real.pi/(2:ℝ)^l) := by
  let r : ℚ := 2/(2:ℚ)^l
  have hr : (⟨r,r⟩ : QInterval).ContainsReal (2/(2:ℝ)^l) := by
    simp [QInterval.ContainsReal, r]
  have H := QInterval.mul_containsReal rank142MeshPi_contains hr
  rw [show Real.pi * (2/(2:ℝ)^l) = 2*Real.pi/(2:ℝ)^l from by ring] at H
  exact H

private theorem rank142RootsChecks :
    let B := rank142MeshPi.asQInterval rank142MeshScale
    (decide (0 < B.lo) && witnessGridIntervalCheck ((2:ℤ)^5000)
      rank142FourierMultiplier 1 (witnessPiMultiplierInterval B)) = true ∧
    ((List.range 13).all fun j => witnessFourierRootCheck rank142MeshScale ((2:ℤ)^5000)
      800 (rank142RootArgument (j+3)) (rank142FourierRoots[j+3]?.getD ⟨0,0⟩)) = true := by
  have H := rank142RootReplay_checked
  unfold rank142RootReplay at H
  simpa only [Bool.and_eq_true, witnessPiMultiplierInterval] using H

/-- Every nontrivial radix root lies within two fixed-point units
of the proposal used at that level of the independent replay. -/
theorem rank142FourierRoot_error {l : ℕ} (hlo : 3 ≤ l) (hhi : l ≤ 15) :
    ‖(rank142FourierRoots[l]?.getD ⟨0,0⟩).decode ((2:ℤ)^5000)
      - witnessDFTRoot (2^l)‖ ≤ 2/(2:ℝ)^5000 := by
  let j := l-3
  have hj : j < 13 := by dsimp [j]; omega
  have hl : j+3 = l := by dsimp [j]; omega
  have H := List.all_eq_true.mp rank142RootsChecks.2 j (List.mem_range.mpr hj)
  rw [hl] at H
  simpa only [Int.cast_pow, Int.cast_ofNat] using norm_witnessFourierRootCheck
    rank142MeshScale_pos (by positivity : 0 < (2:ℤ)^5000) (by decide)
    hlo (rank142RootArgument_contains l) _ H

/-- The factor 2/π lies within one fixed-point unit of the
proposal independent of the recurrence and its archived centers. -/
theorem rank142FourierMultiplier_error :
    |(rank142FourierMultiplier:ℝ)/(2:ℝ)^5000 - 2/Real.pi| ≤ 1/(2:ℝ)^5000 := by
  have H := rank142RootsChecks.1
  simp only [Bool.and_eq_true] at H
  obtain ⟨hpos, hc⟩ := H
  have hp := of_decide_eq_true hpos
  simpa only [Int.cast_pow, Int.cast_ofNat, Int.cast_one] using abs_witnessGridIntervalCheck
    (by positivity : 0 < (2:ℤ)^5000)
    (witnessPiMultiplierInterval_containsReal hp rank142MeshPi_contains) hc

#print axioms rank142FourierRoot_error
#print axioms rank142FourierMultiplier_error

end Nuttall
