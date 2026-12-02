import Nuttall.ShiftParityCellCost
import Nuttall.ShiftParityDeficitGeometry

namespace Nuttall

open scoped Matrix.Norms.L2Operator
open ScalarNormParameters (D H)

/-- The first three classes are exact deficits. The fourth is a short
bucket. The fifth uses the coarse tail bound only. -/
def parityBucketStart (base mode : ℕ) : ℕ :=
  if mode < 4 then base+mode else base+12

def parityBucketDimension (R base mode : ℕ) : ℕ :=
  if mode < 3 then parityBucketMinimumDimension R (base+mode+1)
  else if mode = 3 then parityBucketMinimumDimension R (base+12)
  else R-1

def parityBucketContains (base mode h : ℕ) : Prop :=
  (mode < 3 ∧ h = base+mode) ∨ (mode = 3 ∧ base+3 ≤ h ∧ h < base+12) ∨
    (mode = 4 ∧ base+12 ≤ h)

theorem exists_parityBucketContains {base h : ℕ} (hh : base ≤ h) :
    ∃ mode < 5, parityBucketContains base mode h := by
  rcases parityDeficit_bucket_cover hh with h | h | h | h | h
  · exact ⟨0,by decide,Or.inl ⟨by decide,by omega⟩⟩
  · exact ⟨1,by decide,Or.inl ⟨by decide,h⟩⟩
  · exact ⟨2,by decide,Or.inl ⟨by decide,h⟩⟩
  · exact ⟨3,by decide,Or.inr (Or.inl ⟨rfl,h⟩)⟩
  · exact ⟨4,by decide,Or.inr (Or.inr ⟨rfl,h⟩)⟩

private def parityFourStarts (L j h : ℕ) : ℕ :=
  (Finset.range 4).sup (fun x => parityLayerNormUnits D H j L (h+x) 24)

private theorem parityFourStarts_bound {L j h q : ℕ} (h₀ : h ≤ q) (h₁ : q < h+4) :
    parityLayerNormUnits D H j L q 24 ≤ parityFourStarts L j h := by
  have Hq : h+(q-h) = q := by omega
  rw [← Hq]
  unfold parityFourStarts
  exact Finset.le_sup (f := fun x => parityLayerNormUnits D H j L (h+x) 24)
    (Finset.mem_range.mpr (by omega))

def parityBucketCoreUnits (L j h mode : ℕ) : ℕ :=
  if mode < 3 then max (parityLayerNormUnits D H j L h 24)
    (parityLayerNormUnits D H j L (h+2) 24)
  else parityFourStarts L j h

def parityBucketBinUnits (R base b mode j : ℕ) : ℕ :=
  let L := parityBucketDimension R base mode
  let h := parityBucketStart base mode
  let scale := parityEdgeNormUnits D H j h
  let coarse := parityMulUnits (parityCoarseTermUnits R b) scale
  let corr := scalarNormCorrection D L (parityCutoffUnits b) (parityCorrectionRoot D H j)
  if mode < 4 then min coarse (parityBucketCoreUnits L j h mode+parityMulUnits corr scale)
  else coarse

theorem parityBucketDimension_sound {R r p k base mode : ℕ} (hR : 0 < R) (hRr : R ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hc : parityBucketContains base mode (2*r-p-k)) :
    parityBucketDimension R base mode ≤ 2*r-p+k-2 ∧ parityBucketStart base mode ≤ 2*r-p-k := by
  have H := parityDeficit_dimensionalBounds hR hRr hk hkp hpr
  rcases hc with ⟨hm,heq⟩ | ⟨rfl,h₁,h₂⟩ | ⟨rfl,h₁⟩
  · have hm' : mode < 4 := by omega
    simp only [parityBucketDimension,parityBucketStart,ite_eq_left hm,ite_eq_left hm']
    exact ⟨parityBucketMinimumDimension_le hR hRr hk hkp hpr (by omega),heq.ge⟩
  · norm_num [parityBucketDimension,parityBucketStart]
    exact ⟨parityBucketMinimumDimension_le hR hRr hk hkp hpr (by omega),h₁⟩
  · norm_num [parityBucketDimension,parityBucketStart]
    exact ⟨by omega,h₁⟩

theorem norm_correctedShiftCore_le_parityBucketBin {R r p k base mode b j : ℕ} {u d : ℝ}
    (hR : 0 < R) (hRr : R ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hc : parityBucketContains base mode (2*r-p-k))
    (hu : 0 ≤ u) (hub : u ≤ (b:ℝ)/100)
    (hj : 0 < j) (hjH : j < H)
    (hlo : (j:ℝ)/H ≤ d) (hhi : d ≤ ((j:ℝ)+1)/H) (hd₁ : d < 1) :
    ‖realMatrixSymmetricPart (correctedShiftCore (2*r-p+k-2) k u d * shiftSignMatrix k)‖ ≤
      (parityBucketBinUnits R base b mode j:ℝ)/D := by
  let M := 2*r-p+k-2
  let L := parityBucketDimension R base mode
  let h := parityBucketStart base mode
  have hd : 0 < d := (div_pos (Nat.cast_pos.mpr hj) (by norm_num [H])).trans_le hlo
  obtain ⟨hM,heq,hN,_⟩ := parityDeficit_dimensionalBounds hR hRr hk hkp hpr
  obtain ⟨hL,hh⟩ := parityBucketDimension_sound hR hRr hk hkp hpr hc
  rw [← heq] at hh
  have hco := norm_correctedShiftCore_le_parityCoarseUnits hR hN hM hu hub hd.le hd₁ hj hjH hlo hh
  unfold parityBucketBinUnits
  split_ifs with hm
  · have hD : 0 < (D:ℝ) := by norm_num [D]
    apply (le_div_iff₀ hD).2
    rw [Nat.cast_min]
    apply le_min
    · exact (le_div_iff₀ hD).1 hco
    · apply (le_div_iff₀ hD).1
      refine norm_correctedShiftCore_le_parityFineUnits hM hL hh hu hub hj hjH hlo hd₁ ?_
      unfold parityBucketCoreUnits
      rcases hc with ⟨hm',hs⟩ | ⟨rfl,h₁,h₂⟩ | ⟨rfl,h₁⟩
      · rw [ite_eq_left hm']
        have hE : M-2*(k-1) = h := by
          change (2*r-p+k-2)-2*(k-1) = parityBucketStart base mode
          rw [heq,parityBucketStart,ite_eq_left hm]
          exact hs
        exact norm_signedShiftCore_le_of_exactLayerTable (D:=D) (L:=L) (m:=24)
          (by decide) hj hjH hlo hhi hd hd₁ hM hL hE
      · rw [if_neg (by decide : ¬ 3 < 3)]
        apply norm_signedShiftCore_le_of_layerBucketTable (D:=D) (L:=L) (m:=24) (lower:=h)
          (by decide) hj hjH hlo hhi hd hd₁ (by omega) hM hL hh (by positivity)
        intro q hq hq'
        exact div_le_div_of_nonneg_right (by exact_mod_cast parityFourStarts_bound (L:=L) (j:=j) hq hq') (by positivity)
      · omega
  · exact hco

#print axioms parityBucketDimension_sound
#print axioms norm_correctedShiftCore_le_parityBucketBin

end Nuttall
