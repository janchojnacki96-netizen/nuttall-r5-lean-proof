import Nuttall.FiniteScalarBlockCover
import Nuttall.FiniteScalarFirstBlockLookup
import Nuttall.FiniteScalarFirstEnvelope
import Nuttall.FiniteScalarFirstWronskian
import Nuttall.FiniteScalarInitialCells

namespace Nuttall

open scoped Matrix.Norms.L2Operator
open FirstScalarNormData

private def firstScalarEnvelopeNormBound (K n : ℕ) : ℕ :=
  let bounds := scalarFirstBlockBins K n
  max (firstScalarEnvelope bounds.1) (firstScalarEnvelope bounds.2)

private def firstScalarBlockScoreCondition (K : ℕ) : Prop :=
  scalarNormScore (2^20) 57542 K firstScalarWeight (firstScalarEnvelopeNormBound K) < 2^20

private instance : DecidablePred firstScalarBlockScoreCondition := fun K =>
  inferInstanceAs (Decidable
    (scalarNormScore (2^20) 57542 K firstScalarWeight (firstScalarEnvelopeNormBound K) < 2^20))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem firstBlockScores0 : scalarCheckedInterval firstScalarBlockScoreCondition 3 7 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores1 : scalarCheckedInterval firstScalarBlockScoreCondition 7 11 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores2 : scalarCheckedInterval firstScalarBlockScoreCondition 11 15 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores3 : scalarCheckedInterval firstScalarBlockScoreCondition 15 19 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores4 : scalarCheckedInterval firstScalarBlockScoreCondition 19 23 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores5 : scalarCheckedInterval firstScalarBlockScoreCondition 23 27 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores6 : scalarCheckedInterval firstScalarBlockScoreCondition 27 31 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores7 : scalarCheckedInterval firstScalarBlockScoreCondition 31 35 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores8 : scalarCheckedInterval firstScalarBlockScoreCondition 35 39 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores9 : scalarCheckedInterval firstScalarBlockScoreCondition 39 43 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores10 : scalarCheckedInterval firstScalarBlockScoreCondition 43 47 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores11 : scalarCheckedInterval firstScalarBlockScoreCondition 47 51 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores12 : scalarCheckedInterval firstScalarBlockScoreCondition 51 55 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores13 : scalarCheckedInterval firstScalarBlockScoreCondition 55 59 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores14 : scalarCheckedInterval firstScalarBlockScoreCondition 59 63 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores15 : scalarCheckedInterval firstScalarBlockScoreCondition 63 67 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores16 : scalarCheckedInterval firstScalarBlockScoreCondition 67 71 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores17 : scalarCheckedInterval firstScalarBlockScoreCondition 71 75 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores18 : scalarCheckedInterval firstScalarBlockScoreCondition 75 79 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores19 : scalarCheckedInterval firstScalarBlockScoreCondition 79 83 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores20 : scalarCheckedInterval firstScalarBlockScoreCondition 83 87 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores21 : scalarCheckedInterval firstScalarBlockScoreCondition 87 91 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores22 : scalarCheckedInterval firstScalarBlockScoreCondition 91 95 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores23 : scalarCheckedInterval firstScalarBlockScoreCondition 95 97 := by
  apply scalarCheckedInterval_of_check
  decide +kernel

private theorem firstBlockScores : scalarCheckedInterval firstScalarBlockScoreCondition 3 97 :=
  scalarCheckedInterval_append (scalarCheckedInterval_append (scalarCheckedInterval_append (scalarCheckedInterval_append firstBlockScores0 (scalarCheckedInterval_append firstBlockScores1 firstBlockScores2)) (scalarCheckedInterval_append firstBlockScores3 (scalarCheckedInterval_append firstBlockScores4 firstBlockScores5))) (scalarCheckedInterval_append (scalarCheckedInterval_append firstBlockScores6 (scalarCheckedInterval_append firstBlockScores7 firstBlockScores8)) (scalarCheckedInterval_append firstBlockScores9 (scalarCheckedInterval_append firstBlockScores10 firstBlockScores11)))) (scalarCheckedInterval_append (scalarCheckedInterval_append (scalarCheckedInterval_append firstBlockScores12 (scalarCheckedInterval_append firstBlockScores13 firstBlockScores14)) (scalarCheckedInterval_append firstBlockScores15 (scalarCheckedInterval_append firstBlockScores16 firstBlockScores17))) (scalarCheckedInterval_append (scalarCheckedInterval_append firstBlockScores18 (scalarCheckedInterval_append firstBlockScores19 firstBlockScores20)) (scalarCheckedInterval_append firstBlockScores21 (scalarCheckedInterval_append firstBlockScores22 firstBlockScores23))))

private theorem firstScalarEnvelope_termwise_norm {r p k K n : ℕ} {u : ℝ}
    (hr : 1450 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hu : 0 < u) (hub : u ≤ 229/100) (hK : lastActiveTheta u = K)
    (hK' : K ∈ Finset.Icc 2 97) (hn : n ∈ Finset.Icc 2 K) :
    let M := 2*r-p+k-2
    ‖realMatrixSymmetricPart (correctedShiftCore M k u (thetaKnot n/u) * shiftSignMatrix k)‖ ≤
      (firstScalarEnvelopeNormBound K n:ℝ)/(2^20:ℝ) := by
  let M := 2*r-p+k-2
  let d := thetaKnot n/u
  let j := ⌊(H:ℝ)*d⌋₊
  have hlo := scalarFirstBlockBins_lower hK' hn
  obtain ⟨hjl, hjh⟩ := scalarFirstBlock_lookup hu hK hK' hn
  obtain ⟨hn₂, hnK⟩ := Finset.mem_Icc.mp hn
  have hhi : (scalarFirstBlockBins K n).2 < 4096 :=
    (min_le_left _ _).trans_lt (by decide)
  have hj : 0 < j := (by omega : 0 < (scalarFirstBlockBins K n).1).trans_le hjl
  have hjH : j < H := hjh.trans_lt hhi
  have hd : 0 ≤ d := by
    unfold d thetaKnot
    exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
      (by norm_num)) hu.le
  have hd₁ : d < 1 := (div_lt_one hu).2 ((thetaKnot_lt_iff n (by omega) u).2
    ((le_lastActiveTheta_iff (show 0 < n by omega) u).mp (hK ▸ hnK)))
  have hH : 0 < (H:ℝ) := by norm_num [H]
  have hfloor := Nat.floor_le (mul_nonneg hH.le hd)
  have hceil := Nat.lt_floor_add_one ((H:ℝ)*d)
  have hjl' : (j:ℝ)/(H:ℝ) ≤ d :=
    (div_le_iff₀ hH).2 (by simpa only [mul_comm] using hfloor)
  have hjh' : d ≤ ((j:ℝ)+1)/(H:ℝ) :=
    (le_div_iff₀ hH).2 (by simpa only [mul_comm] using hceil.le)
  have hdim := scalarRankBlock_dimensions (R := 1450) (by decide) hr hk hkp hpr
  have hM : M-2*(k-1) < R/20 → M₀ ≤ M := by
    intro h
    apply hdim.2.2.2.1
    change M-2*(k-1) < 1450/20 at h
    have hdif : M-2*(k-1) = 2*r-p-k := by dsimp [M]; omega
    simpa only [hdif] using h
  refine (firstScalarTable_sound (j := j) (M := M) hj hjH hjl' hjh' hd₁ hu.le hub
    hdim.2.1 hdim.1 hM).trans ?_
  rw [show (2^20:ℝ) = (D:ℝ) by simp only [D, Nat.cast_pow, Nat.cast_ofNat]]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr ((firstScalarNormTable_le_envelope (hlo.trans hjl) hjH).trans
    (firstScalarEnvelope_le_max hjl hjh hhi))

/-- A strict margin for every interior cell of the first scalar block,
valid uniformly for ranks at least 1450 up to its cutoff. -/
theorem firstScalarBlock_symmetric_margin {r p k : ℕ} {u : ℝ} (hr : 1450 ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) (hu : 0 < u) (hub : u ≤ 229/100)
    (hKlo : 3 ≤ lastActiveTheta u) (hKhi : lastActiveTheta u < 97) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  let K := lastActiveTheta u
  have hK : K ∈ Finset.Icc 2 97 := Finset.mem_Icc.mpr ⟨by omega, hKhi.le⟩
  have hdim := scalarRankBlock_dimensions (R := 1450) (by decide) hr hk hkp hpr
  rw [summedCorrectedShiftCore, activeThetaIndices_eq_Icc]
  apply summedShiftCore_symmetric_margin_of_score (K := K) (by omega)
  refine scalarNormScore_lt_one (D := 2^20) (E := 57542) (last := K)
    (weights := firstScalarWeight) (norms := firstScalarEnvelopeNormBound K)
    (by decide) le_rfl ?_ ?_ ?_ (firstBlockScores K (Finset.mem_Ico.mpr ⟨hKlo,hKhi⟩))
  · dsimp only
    simp only [thetaKnot, Nat.cast_one, Real.log_one, zero_div]
    exact (norm_firstScalarCorrected_term_le hdim.2.1
      (by norm_num) (by exact_mod_cast hdim.1) hu.le hub).trans firstScalarCell_firstTerm_bound
  · intro n hn
    obtain ⟨hn₂, hnK⟩ := Finset.mem_Icc.mp hn
    exact ⟨by positivity, firstScalarWeight_bound hn₂ (hnK.trans hKhi.le)⟩
  · intro n hn
    exact ⟨norm_nonneg _, firstScalarEnvelope_termwise_norm hr hk hkp hpr hu hub rfl hK hn⟩

private theorem firstScalarBlock_active_le {u : ℝ} (hub : u ≤ 229/100) :
    lastActiveTheta u ≤ 97 := by
  have hcut := scalarCutoffIndex_bounds (b := 229) (K := 97) (by decide +kernel)
  apply lastActiveTheta_le_cutoff_index (b := (229:ℝ)/100) hub
  norm_num at hcut ⊢
  exact hcut.2

/-- The complete central interval of the first scalar block has positive
shifted-moment Wronskians outside the knots. -/
theorem shiftedMomentWronskian_pos_of_firstScalarBlock {r p k : ℕ} {u : ℝ}
    (hr : 1450 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hu : 0 < u) (hub : u ≤ 229/100)
    (hoff : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
    0 < shiftedMomentWronskian (2*r-p) k u := by
  have hK := firstScalarBlock_active_le hub
  by_cases hlow : lastActiveTheta u ≤ 2
  · exact shiftedMomentWronskian_pos_of_lastActiveTheta_le_two (by omega) hk hkp hpr hu hlow hoff
  by_cases hhigh : lastActiveTheta u = 97
  · exact shiftedMomentWronskian_pos_of_firstScalarCell hr hk hkp hpr hu hub hhigh
  have hL : k ≤ 2*r-p := by omega
  exact shiftedMomentWronskian_pos_of_symmetric_margin hL hu hoff
    (firstScalarBlock_symmetric_margin hr hk hkp hpr hu hub (by omega) (by omega))

/-- The same central interval covers knots whenever the required moment
indices are positive. -/
theorem shiftedMomentWronskian_pos_at_knots_of_firstScalarBlock {r p k : ℕ} {u : ℝ}
    (hr : 1450 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) (hL : k < 2*r-p)
    (hu : 0 < u) (hub : u ≤ 229/100) :
    0 < shiftedMomentWronskian (2*r-p) k u := by
  have hK := firstScalarBlock_active_le hub
  by_cases hlow : lastActiveTheta u ≤ 2
  · exact shiftedMomentWronskian_pos_at_knots_of_lastActiveTheta_le_two (by omega) hk hkp hpr hL hu hlow
  by_cases hhigh : lastActiveTheta u = 97
  · exact shiftedMomentWronskian_pos_of_firstScalarCell hr hk hkp hpr hu hub hhigh
  exact shiftedMomentWronskian_pos_at_knots_of_symmetric_margin hL (by omega) hu
    (firstScalarBlock_symmetric_margin hr hk hkp hpr hu hub (by omega) (by omega))

#print axioms shiftedMomentWronskian_pos_of_firstScalarBlock
#print axioms shiftedMomentWronskian_pos_at_knots_of_firstScalarBlock

end Nuttall
