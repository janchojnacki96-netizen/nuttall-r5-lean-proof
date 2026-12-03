import Nuttall.MiddleSchurFineGroupFastClosure
import Nuttall.MiddleSchurFineGroup42To44FastChunkK2To3
import Nuttall.MiddleSchurFineGroup42To44FastChunkK4To5
import Nuttall.MiddleSchurFineGroup42To44FastChunkK6To7
import Nuttall.MiddleSchurFineGroup42To44FastChunkK8To9
import Nuttall.MiddleSchurFineGroup42To44FastChunkK10To11
import Nuttall.MiddleSchurFineGroup42To44FastChunkK12To13
import Nuttall.MiddleSchurFastBandSound

namespace Nuttall

theorem fineGroup42To44FastChunk_prefix {K : ℕ} (hlo : 2 ≤ K) (hhi : K ≤ 13) :
    fineGroup42To44FastChunk.fastBand K = true := by
  by_cases q4 : K < 4
  · exact List.all_eq_true.mp fineGroup42To44FastChunkK2To3_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q6 : K < 6
  · exact List.all_eq_true.mp fineGroup42To44FastChunkK4To5_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q8 : K < 8
  · exact List.all_eq_true.mp fineGroup42To44FastChunkK6To7_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q10 : K < 10
  · exact List.all_eq_true.mp fineGroup42To44FastChunkK8To9_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q12 : K < 12
  · exact List.all_eq_true.mp fineGroup42To44FastChunkK10To11_checked K (by
        rw [List.mem_range'_1]
        omega)
  exact List.all_eq_true.mp fineGroup42To44FastChunkK12To13_checked K (by
    rw [List.mem_range'_1]
    omega)

private theorem fineGroup42To44FastChunk_cutoff_checked :
    ∀ row ∈ middlePreciseSliceCutoffs, 42 ≤ row.1.lastRank →
      row.1.firstRank ≤ 44 → row.1.cutoffHundredths ≤ 135 := by
  native_decide

/-- All grouped bands through index 13 are certified. The only analytic
obligation exposed here is band 14 up to the actual bound 135/100. -/
theorem signs_two_mul_42_to_44_of_last_band {r : ℕ}
    (hr : 42 ≤ r) (hr' : r ≤ 44)
    (last : ∀ u : ℝ, 0 < u → u ≤ (135:ℝ)/100 → lastActiveTheta u = 14 →
      (∀ n : ℕ, 0 < n → u ≠ thetaKnot n) → 0 < shiftedMomentWronskian r r u) :
    signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_lowerMiddleSchur (by omega) (by omega)
    middleParityRows_all_checked
  intro row hrow h₁ h₂ u hu hub hno
  have hb : u ≤ (135:ℝ)/100 := hub.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast fineGroup42To44FastChunk_cutoff_checked row hrow (hr.trans h₂) (h₁.trans hr'))
    (by norm_num))
  let K := lastActiveTheta u
  have hK : K ≤ 14 :=
    lastActiveTheta_le_cutoff_index hb (scalarCutoffIndex_bounds (by native_decide :
      checkScalarCutoffIndex 135 14 = true)).2
  by_cases hk : K < 2
  · have H := symmetric_margin_of_middle_initial (p:=r) (k:=r) (by omega : 16 ≤ r)
      (by omega) le_rfl le_rfl hu hk
    exact shiftedMomentWronskian_pos_of_symmetric_margin le_rfl hu hno
      (by simpa only [show 2*r-r+r-2=r+r-2 by omega] using H)
  · by_cases hsmall : K ≤ 13
    · exact fineGroup42To44FastChunk.soundFastBand (by decide) hr hr' (by omega)
        (by omega) hu rfl hno (fineGroup42To44FastChunk_prefix (by omega) hsmall)
    · exact last u hu hb (by change K = 14; omega) hno

#print axioms signs_two_mul_42_to_44_of_last_band

end Nuttall
