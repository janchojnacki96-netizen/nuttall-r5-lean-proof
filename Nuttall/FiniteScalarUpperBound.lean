import Nuttall.FiniteScalarRowReplay
import Nuttall.FiniteScalarRankCertificates
import Nuttall.FiniteScalarInitialCells
import Nuttall.FiniteSliceUpperBound
import Nuttall.ReverseSignRegularity

namespace Nuttall

private theorem preprintScalarRankBlocks_cutoffs :
    preprintScalarRankBlocks.map (fun row => (row.firstRank, row.lastRank, row.cutoffHundredths)) =
      (preprintFiniteSliceCutoffs.take 99).map
        (fun row => (row.firstRank, row.lastRank, row.cutoffHundredths)) := by decide +kernel

def CentralWronskians (r : ℕ) (u : ℝ) : Prop :=
  (∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r → k < 2*r-p →
    0 < shiftedMomentWronskian (2*r-p) k u) ∧
  (∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r →
    (∀ n : ℕ, 0 < n → u ≠ thetaKnot n) → 0 < shiftedMomentWronskian (2*r-p) k u)

private theorem scalarRankBlock_coverage_of_checks {rows : List ScalarRankBlock} {first past r : ℕ}
    (hmin : 256 ≤ first) (hcover : checkScalarBlockCover first past 2 rows = true)
    (hcert : rows.all ScalarRankBlock.checkCertificate = true)
    (hlo : first ≤ r) (hhi : r < past) :
    ∃ row ∈ rows, row.firstRank ≤ r ∧ r ≤ row.lastRank ∧
      ∀ u > 0, u ≤ row.cutoff → ∀ s ≥ r, CentralWronskians s u := by
  refine scalarBlockCover_of_check (P := fun r u => ∀ s ≥ r, CentralWronskians s u)
    hcover ?_ ?_ hlo hhi
  · intro r' hr' u hu hK s hs
    refine ⟨?_, ?_⟩
    · intro p k hk hkp hpr hL
      exact shiftedMomentWronskian_pos_at_knots_of_lastActiveTheta_le_two
        (by omega) hk hkp hpr hL hu (by omega)
    · intro p k hk hkp hpr hoff
      exact shiftedMomentWronskian_pos_of_lastActiveTheta_le_two
        (by omega) hk hkp hpr hu (by omega) hoff
  · intro row hrow r' hr' u hu hub hKlo hKhi s hs
    have hcheck := List.all_eq_true.mp hcert row hrow
    have hmargin {p k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ s) :=
      row.symmetric_margin_of_check hcheck (hr'.trans hs) hk hkp hpr hu hub hKlo hKhi
    refine ⟨?_, ?_⟩
    · intro p k hk hkp hpr hL
      exact shiftedMomentWronskian_pos_at_knots_of_symmetric_margin hL (by omega) hu
        (hmargin hk hkp hpr)
    · intro p k hk hkp hpr hoff
      exact shiftedMomentWronskian_pos_of_symmetric_margin (by omega) hu hoff
        (hmargin hk hkp hpr)

private theorem lastScalarRankBlock_cutoff :
    ∀ row ∈ preprintScalarRankBlocks, 16405452 ≤ row.lastRank → row.cutoffHundredths = 473 := by
  decide +kernel

/-- The scalar prefix applies above its last rank as well. All scalar
estimates use only the lower rank endpoint in the central interval. -/
theorem preprintScalarRankBlock_completedPrefix {r : ℕ} {u : ℝ}
    (hr : 16405453 ≤ r) (hu : 0 < u) (hK : lastActiveTheta u < 12835) :
    CentralWronskians r u := by
  obtain ⟨row, hrow, _, hrS, hcentral⟩ :=
    scalarRankBlock_coverage_of_checks (r := 16405452) (by decide)
      preprintScalarRankBlocks_checked preprintScalarRankCertificates_checked (by decide) (by decide)
  have hcut := (scalarCutoffIndex_bounds (b := 473) (K := 12835) (by decide +kernel)).1
  have huB : u ≤ row.cutoff := by
    unfold ScalarRankBlock.cutoff
    rw [lastScalarRankBlock_cutoff row hrow hrS]
    exact le_cutoff_of_lastActiveTheta_lt hK hcut
  exact hcentral u hu huB r (by omega)

/-- Match each covered scalar block with its checked relative-tail cutoff. -/
theorem signRegularWronskians_two_mul_of_checkedScalarBlocks
    {rows : List ScalarRankBlock} {tails : List FiniteSliceCutoff} {first past r : ℕ}
    (hmin : 256 ≤ first) (hcover : checkScalarBlockCover first past 2 rows = true)
    (hcert : rows.all ScalarRankBlock.checkCertificate = true)
    (hkeys : rows.map (fun row => (row.firstRank, row.lastRank, row.cutoffHundredths)) =
      tails.map (fun row => (row.firstRank, row.lastRank, row.cutoffHundredths)))
    (htails : ∀ row ∈ tails, checkFiniteSliceCutoff row = true)
    (hlo : first ≤ r) (hhi : r < past) : signRegularWronskians (2*r) r := by
  obtain ⟨row, hrow, hr, hrS, hcentral⟩ := scalarRankBlock_coverage_of_checks hmin hcover hcert hlo hhi
  have hkey : (row.firstRank, row.lastRank, row.cutoffHundredths) ∈
      tails.map (fun candidate => (candidate.firstRank, candidate.lastRank, candidate.cutoffHundredths)) := by
    rw [← hkeys]
    exact List.mem_map_of_mem hrow
  obtain ⟨tail, htail, heq⟩ := List.mem_map.mp hkey
  have hB : tail.cutoff = row.cutoff := by
    simp only [FiniteSliceCutoff.cutoff, ScalarRankBlock.cutoff]
    have hb : tail.cutoffHundredths = row.cutoffHundredths :=
      congrArg (fun (p : ℕ × ℕ × ℕ) => p.2.2) heq
    rw [hb]
  have hS : tail.lastRank = row.lastRank :=
    congrArg (fun (p : ℕ × ℕ × ℕ) => p.2.1) heq
  have hchecked := htails tail htail
  refine signRegularWronskians_two_mul_of_finiteSlice tail hchecked (by omega)
    (hS ▸ hrS) ?_ ?_
  · intro p k hk hkp hpr hL u hu hub
    exact (hcentral u hu (hB ▸ hub) r le_rfl).1 p k hk hkp hpr hL
  · intro p k hk hkp hpr u hu hub hoff
    exact (hcentral u hu (hB ▸ hub) r le_rfl).2 p k hk hkp hpr hoff

/-- Theorem 4.1 on the 99 scalar blocks of the preprint. -/
theorem signRegularWronskians_two_mul_of_scalarRankBlocks {r : ℕ}
    (hlo : 1450 ≤ r) (hhi : r < 16405453) : signRegularWronskians (2*r) r :=
  signRegularWronskians_two_mul_of_checkedScalarBlocks (by decide) preprintScalarRankBlocks_checked
    preprintScalarRankCertificates_checked preprintScalarRankBlocks_cutoffs
    (fun _ h => preprintFiniteSliceCutoff_checked (List.mem_of_mem_take h)) hlo hhi

theorem kernelIntegrationOrder_le_two_mul_of_scalarRankBlocks {r : ℕ}
    (hlo : 1450 ≤ r) (hhi : r < 16405453) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_scalarRankBlocks hlo hhi).strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_of_scalarRankBlocks
#print axioms kernelIntegrationOrder_le_two_mul_of_scalarRankBlocks

end Nuttall
