import Nuttall.FiniteScalarRowCertificate
import Nuttall.FiniteScalarFirstNormTable
import Nuttall.FiniteScalarFirstWronskian

namespace Nuttall

namespace ScalarRankBlock

open scoped Matrix.Norms.L2Operator
open ScalarNormParameters (D H)

attribute [local irreducible] checkCertificate normBase normLevels ScalarNormParameters.normTable
  groupNormBound scalarLogBin firstTermUnits

private theorem binBounds_sound (row : ScalarRankBlock) {g K n : ℕ} {u : ℝ}
    (hu : 0 < u) (hK : lastActiveTheta u = K)
    (hfirst : 2 ≤ row.groupStart g) (hgl : row.groupStart g ≤ K)
    (hgh : K ≤ row.groupEnd g) (hcap : row.groupEnd g ≤ 12835)
    (hn : n ∈ Finset.Icc 2 K) :
    let j := ⌊(H:ℝ)*(thetaKnot n/u)⌋₊
    (row.binBounds g n).1 ≤ j ∧ j ≤ (row.binBounds g n).2 := by
  obtain ⟨hn₂, hnK⟩ := Finset.mem_Icc.mp hn
  have hnLog := scalarLogBins_checked n (Finset.mem_Icc.mpr ⟨hn₂, by omega⟩)
  have hfLog := scalarLogBins_checked (row.groupStart g) (Finset.mem_Icc.mpr ⟨hfirst, by omega⟩)
  have heLog := scalarLogBins_checked (row.groupEnd g+1)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hnBounds := scalarLogBin_bounds hnLog.2
  have hfBounds := scalarLogBin_bounds hfLog.2
  have heBounds := scalarLogBin_bounds heLog.2
  rw [Nat.cast_add, Nat.cast_one] at heBounds
  obtain ⟨hlo, hhi⟩ := scalarLookupBin_bounds (H := H) (first := row.groupStart g) (last := row.groupEnd g)
    (n := n) (by decide) (by decide : 0 < logScale)
    hu (by omega) (by omega) (by omega) (by omega) (by omega) hfLog.1
    hnBounds.1 hnBounds.2 hfBounds.1 heBounds.2
  refine ⟨hlo, ?_⟩
  let d := thetaKnot n/u
  have hd : 0 ≤ d := by
    unfold d thetaKnot
    exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
      (by norm_num)) hu.le
  have hd₁ : d < 1 := (div_lt_one hu).2 ((thetaKnot_lt_iff n (by omega) u).2
    ((le_lastActiveTheta_iff (show 0 < n by omega) u).mp (by omega)))
  have hH : 0 < (H:ℝ) := by norm_num [H]
  have hjH : ⌊(H:ℝ)*d⌋₊ < H :=
    (Nat.floor_lt (mul_nonneg hH.le hd)).2
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hd₁ hH)
  exact le_min (Nat.le_pred_of_lt hjH) (hhi.trans (min_le_right _ _))

private theorem termwise_norm (row : ScalarRankBlock) {r p k K g n : ℕ} {u : ℝ}
    (hR : 1 ≤ row.firstRank) (hr : row.firstRank ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p)
    (hpr : p ≤ r) (hu : 0 < u) (hub : u ≤ row.cutoff)
    (hK : lastActiveTheta u = K)
    (hfirst : 2 ≤ row.groupStart g) (hgl : row.groupStart g ≤ K)
    (hgh : K ≤ row.groupEnd g) (hcap : row.groupEnd g ≤ 12835)
    (hbin : 0 < (row.binBounds g n).1) (hn : n ∈ Finset.Icc 2 K) :
    let M := 2*r-p+k-2
    ‖realMatrixSymmetricPart (correctedShiftCore M k u (thetaKnot n/u) * shiftSignMatrix k)‖ ≤
      (row.groupNormBound g row.normLevels n:ℝ)/(D:ℝ) := by
  let M := 2*r-p+k-2
  let d := thetaKnot n/u
  let j := ⌊(H:ℝ)*d⌋₊
  obtain ⟨hjl, hjh⟩ := row.binBounds_sound hu hK hfirst hgl hgh hcap hn
  obtain ⟨hn₂, hnK⟩ := Finset.mem_Icc.mp hn
  have hj : 0 < j := hbin.trans_le hjl
  have hd : 0 ≤ d := by
    unfold d thetaKnot
    exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
      (by norm_num)) hu.le
  have hd₁ : d < 1 := (div_lt_one hu).2 ((thetaKnot_lt_iff n (by omega) u).2
    ((le_lastActiveTheta_iff (show 0 < n by omega) u).mp (hK ▸ hnK)))
  have hH : 0 < (H:ℝ) := by norm_num [H]
  have hfloor := Nat.floor_le (mul_nonneg hH.le hd)
  have hceil := Nat.lt_floor_add_one ((H:ℝ)*d)
  have hjH : j < H :=
    (Nat.floor_lt (mul_nonneg hH.le hd)).2
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hd₁ hH)
  have hjl' : (j:ℝ)/(H:ℝ) ≤ d :=
    (div_le_iff₀ hH).2 (by simpa only [mul_comm] using hfloor)
  have hjh' : d ≤ ((j:ℝ)+1)/(H:ℝ) :=
    (le_div_iff₀ hH).2 (by simpa only [mul_comm] using hceil.le)
  have hdim := scalarRankBlock_dimensions hR hr hk hkp hpr
  have hM : M-2*(k-1) < row.normParameters.rank/20 → row.normParameters.minimumDimension ≤ M := by
    intro h
    apply hdim.2.2.2.1
    change M-2*(k-1) < row.firstRank/20 at h
    have hdif : M-2*(k-1) = 2*r-p-k := by dsimp [M]; omega
    simpa only [hdif] using h
  refine (ScalarNormParameters.normTable_sound (T := row.normParameters) (j := j) (M := M)
    hj hjH hjl' hjh' hd₁ hu.le (hub.trans row.cutoffUnits_bound) hdim.2.1
    row.normParameters_valid (row.coarse_bound hR hdim.1 hu.le hub) hM).trans ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (row.normTable_le_groupNormBound hjl hjh))
    (by positivity)

theorem symmetric_margin_of_check (row : ScalarRankBlock) (hcheck : row.checkCertificate = true)
    {r p k : ℕ} {u : ℝ} (hr : row.firstRank ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) (hu : 0 < u) (hub : u ≤ row.cutoff)
    (hKlo : row.firstIndex ≤ lastActiveTheta u) (hKhi : lastActiveTheta u ≤ row.cutoffIndex) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  obtain ⟨⟨hfirst, hcap, hR⟩, hscore⟩ := row.checkCertificate_sound hcheck
  let K := lastActiveTheta u
  obtain ⟨g, hg, hgl, hgh⟩ := row.groupIndices_cover hKlo hKhi
  have hdim := scalarRankBlock_dimensions hR hr hk hkp hpr
  have hstart : 2 ≤ row.groupStart g := hfirst.trans (Nat.le_add_right _ _)
  have hcap' : row.groupEnd g ≤ 12835 := (min_le_left _ _).trans hcap
  rw [summedCorrectedShiftCore, activeThetaIndices_eq_Icc]
  apply summedShiftCore_symmetric_margin_of_score (K := K) (by omega)
  refine scalarNormScore_lt_one (D := D) (E := row.firstTermUnits)
    (weights := weightUnits) (norms := row.groupNormBound g row.normLevels)
    (by decide) hgh ?_ ?_ ?_ (hscore g hg).2
  · dsimp only
    simp only [thetaKnot, Nat.cast_one, Real.log_one, zero_div]
    exact (norm_firstScalarCorrected_term_le (r := (row.firstRank:ℝ)) hdim.2.1
      (by exact_mod_cast hR) (by exact_mod_cast hdim.1) hu.le hub).trans
      (row.firstTermUnits_bound hR)
  · intro n hn
    obtain ⟨hn₂, _⟩ := Finset.mem_Icc.mp hn
    exact ⟨by positivity, weightUnits_bound (by omega)⟩
  · intro n hn
    obtain ⟨hn₂, hnK⟩ := Finset.mem_Icc.mp hn
    exact ⟨norm_nonneg _, row.termwise_norm hR hr hk hkp hpr hu hub rfl hstart hgl hgh hcap'
      ((hscore g hg).1 n (Finset.mem_Icc.mpr ⟨hn₂, hnK.trans hgh⟩)) hn⟩

end ScalarRankBlock

end Nuttall
