import Nuttall.ShiftParityBinEnvelope
import Nuttall.ShiftParityLogWindows
import Nuttall.FiniteScalarFirstNormTable
import Nuttall.FiniteScalarRowCertificate

namespace Nuttall

open scoped Matrix.Norms.L2Operator
open ScalarNormParameters (D H)
open ScalarRankBlock (scalarLogBin logScale weightUnits)

private def parityWindowBinLo (K part n : ℕ) : ℕ :=
  H*scalarLogBin n/parityWindowHi (scalarLogBin K) (scalarLogBin (K+1)) part

private def parityWindowBinHi (K part n : ℕ) : ℕ :=
  min (H-1) (H*(scalarLogBin n+1)/parityWindowLo (scalarLogBin K) (scalarLogBin (K+1)) part)

private def parityWindowNorm (levels : ℕ → ℕ) (K part n : ℕ) : ℕ :=
  (Finset.Icc (parityWindowBinLo K part n) (parityWindowBinHi K part n)).sup levels

private def parityWindowCellCheck (L b K part : ℕ) (levels : ℕ → ℕ) : Bool :=
  (decide (0 < parityWindowLo (scalarLogBin K) (scalarLogBin (K+1)) part) &&
    (List.range' 2 (K-1)).all (fun n => decide (0 < parityWindowBinLo K part n))) &&
  decide (scalarNormScore D (parityFirstTermUnits L b) K weightUnits (parityWindowNorm levels K part) < D)

/-- The cache is returned as an array, not as a partial application.
The executable caller constructs it before creating the lookup closure. -/
private def parityCachedLevel (R base b mode : ℕ) : Array ℕ :=
  Array.ofFn fun j : Fin H => parityBucketBinUnits R base b mode j.val

private theorem parityCachedLevel_eq {R base b mode j : ℕ} (hj : j < H) :
    (parityCachedLevel R base b mode)[j]?.getD 0 = parityBucketBinUnits R base b mode j := by
  simp [parityCachedLevel,hj]

def parityWindowCoverCheck (R base b Kmax : ℕ) : Bool :=
  (List.range 5).all fun mode =>
    let L := parityBucketDimension R base mode
    let table := parityCachedLevel R base b mode
    (List.range' 2 (Kmax-1)).all fun K =>
      (List.range 4).all fun part =>
        parityWindowCellCheck L b K part (fun j => table[j]?.getD 0)

attribute [local irreducible] scalarLogBin ScalarRankBlock.scalarLogBins weightUnits

/-- All active shifts in a checked logarithmic quarter have a uniform
strict symmetric margin for the chosen deficit class. -/
theorem symmetric_margin_of_parityWindowCover {R r p k base b Kmax : ℕ} {u : ℝ}
    (hR : 0 < R) (hRr : R ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hbase : base ≤ 2*r-p-k)
    (hu : 0 < u) (hub : u ≤ (b:ℝ)/100)
    (hK : 2 ≤ lastActiveTheta u) (hK₁ : lastActiveTheta u ≤ Kmax)
    (hLast : Kmax ≤ 12835)
    (hcheck : parityWindowCoverCheck R base b Kmax = true) :
    ‖realMatrixSymmetricPart
      ((∑ n ∈ Finset.Icc (1:ℕ) (lastActiveTheta u),
        (Real.sqrt (n:ℝ))⁻¹ • correctedShiftCore (2*r-p+k-2) k u (thetaKnot n/u)) *
        shiftSignMatrix k)-1‖ < 1 := by
  let K := lastActiveTheta u
  let M := 2*r-p+k-2
  obtain ⟨mode,hm,hc⟩ := exists_parityBucketContains hbase
  let L := parityBucketDimension R base mode
  let table := parityCachedLevel R base b mode
  let P : ℕ → ℕ := fun j => table[j]?.getD 0
  have hcM := List.all_eq_true.mp hcheck mode (List.mem_range.mpr hm)
  have hcK := List.all_eq_true.mp hcM K (by rw [List.mem_range'_1]; omega)
  have hL := (parityBucketDimension_sound hR hRr hk hkp hpr hc).1
  obtain ⟨hM,_,_,_⟩ := parityDeficit_dimensionalBounds hR hRr hk hkp hpr
  have hlg₀ := scalarLogBin_bounds
    (ScalarRankBlock.scalarLogBins_checked K (Finset.mem_Icc.mpr ⟨hK,by omega⟩)).2
  have hlg₁ := scalarLogBin_bounds
    (ScalarRankBlock.scalarLogBins_checked (K+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).2
  rw [Nat.cast_add,Nat.cast_one] at hlg₁
  obtain ⟨part,hpart,hvL,hvU⟩ := exists_parityWindow_of_active_index
    (J:=logScale) (K:=K) (by omega) rfl hlg₀.1 hlg₀.2 hlg₁.1 hlg₁.2
  have hcell := List.all_eq_true.mp hcK part (List.mem_range.mpr hpart)
  change parityWindowCellCheck L b K part P = true at hcell
  simp only [parityWindowCellCheck,Bool.and_eq_true,decide_eq_true_eq] at hcell
  obtain ⟨⟨hv₀,hbins⟩,hscore⟩ := hcell
  apply summedShiftCore_symmetric_margin_of_score (K:=K) (by omega)
  refine scalarNormScore_lt_one (D:=D) (E:=parityFirstTermUnits L b)
    (weights:=weightUnits) (norms:=parityWindowNorm P K part)
    (by decide) le_rfl ?_ ?_ ?_ hscore
  · simp only [thetaKnot,Nat.cast_one,Real.log_one,zero_div]
    exact norm_firstParityTerm_le_units hM hL hu.le hub
  · intro n hn
    exact ⟨by positivity,ScalarRankBlock.weightUnits_bound (by have := (Finset.mem_Icc.mp hn).1; omega)⟩
  · intro n hn
    let d := thetaKnot n/u
    let j := ⌊(H:ℝ)*d⌋₊
    obtain ⟨hn₀,hnK⟩ := Finset.mem_Icc.mp hn
    have Hn := scalarLogBin_bounds
      (ScalarRankBlock.scalarLogBins_checked n (Finset.mem_Icc.mpr ⟨hn₀,by omega⟩)).2
    have hbounds := parityWindow_lookup_bounds (H:=H) (J:=logScale) (n:=n)
      (by decide) (by decide) hv₀ hu (by omega) hnK Hn.1 Hn.2 hvL hvU
    have hB : j ∈ Finset.Icc (parityWindowBinLo K part n) (parityWindowBinHi K part n) :=
      Finset.mem_Icc.mpr hbounds
    have hj₀ := of_decide_eq_true (List.all_eq_true.mp hbins n (by rw [List.mem_range'_1]; omega))
    have hj : 0 < j := hj₀.trans_le hbounds.1
    have hjH : j < H := ((hbounds.2.trans (min_le_left _ _))).trans_lt (by decide)
    have hd : 0 ≤ d := by
      unfold d thetaKnot
      exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
        (by norm_num)) hu.le
    have hd₁ : d < 1 := (div_lt_one hu).mpr
      ((thetaKnot_lt_iff n (by omega) u).mpr ((le_lastActiveTheta_iff (by omega : 0 < n) u).mp hnK))
    have hHr : 0 < (H:ℝ) := by norm_num [H]
    have hjl : (j:ℝ)/H ≤ d := (div_le_iff₀ hHr).2 (by
      simpa only [mul_comm] using Nat.floor_le (mul_nonneg hHr.le hd))
    have hjh : d ≤ ((j:ℝ)+1)/H := (le_div_iff₀ hHr).2 (by
      simpa only [mul_comm] using (Nat.lt_floor_add_one ((H:ℝ)*d)).le)
    refine ⟨norm_nonneg _, (norm_correctedShiftCore_le_parityBucketBin hR hRr hk hkp hpr hc
      hu.le hub hj hjH hjl hjh hd₁).trans ?_⟩
    have hp : P j = parityBucketBinUnits R base b mode j := parityCachedLevel_eq hjH
    rw [← hp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Finset.le_sup (f:=P) hB)

#print axioms symmetric_margin_of_parityWindowCover

end Nuttall
