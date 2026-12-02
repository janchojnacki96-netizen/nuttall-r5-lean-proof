import Nuttall.ShiftParityGaussianReplay
import Nuttall.ShiftGaussianTaylorReplay
import Nuttall.ShiftParityFastScore
import Nuttall.ShiftParityIntegerScore
import Nuttall.ShiftParityLayerBucket

namespace Nuttall

open scoped BigOperators Matrix.Norms.L2Operator

/-- Exact rational upper bound for the squared decay in a bin. -/
def parityLayerBinScale (H j : ℕ) : ℚ := ((H-j:ℕ):ℚ)/((H+j:ℕ):ℚ)

theorem shiftScale_sq_le_parityLayerBinScale {H j : ℕ} {d : ℝ}
    (hj₀ : 0 < j) (hj : j < H) (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hd₁ : d ≤ 1) :
    shiftScale d^2 ≤ parityLayerBinScale H j := by
  have H' : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hd : 0 ≤ d := (by positivity : 0 ≤ (j:ℝ)/(H:ℝ)).trans hlo
  rw [scalarScale_sq_eq hd hd₁, parityLayerBinScale]
  push_cast [Nat.cast_sub hj.le]
  apply (div_le_div_iff₀ (by linarith) (by positivity)).2
  have hh := (div_le_iff₀ H').1 hlo
  nlinarith only [hh]

theorem parityLayerBinScale_lt_one {H j : ℕ} (hj₀ : 0 < j) (hj : j < H) :
    (parityLayerBinScale H j:ℝ) < 1 := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj₀
  unfold parityLayerBinScale
  push_cast [Nat.cast_sub hj.le]
  apply (div_lt_one (by positivity)).2
  linarith only [hj']

/-- Use the checked literal values for the expensive Taylor branch. -/
private def cachedParityGaussianBinUnits (i : ℕ) : ℕ :=
  parityGaussianCachedUnit i

private theorem cachedParityGaussianBinUnits_eq (i : ℕ) :
    cachedParityGaussianBinUnits i = parityGaussianBinUnits i :=
  parityGaussianCachedUnit_eq i

/-- Gaussian factor for the a-th layer of a candidate parity block. -/
def parityLayerBinFactor (H j L start a : ℕ) : ℚ :=
  (cachedParityGaussianBinUnits (parityLayerBinIndex H j L (start+4*a)):ℚ)/parityGaussianScale

/-- Squared norm score using a rational envelope on both the decay
and the Gaussian factor. No intermediate square-root rounding is needed. -/
def parityLayerSquaredNormScore (H j L start m : ℕ) : ℚ :=
  let v := parityLayerBinScale H j
  v^start *
    (if 0 < j ∧ j < H then
      parityLayerIntegerScore ((H-j)^2) ((H+j)^2) parityGaussianScale m
        (fun i => cachedParityGaussianBinUnits (parityLayerBinIndex H j L (start+4*i)))
    else parityLayerRatScoreFast m (v^2) (parityLayerBinFactor H j L start))

private theorem parityLayerSquaredNormScore_eq (H j L start m : ℕ) :
    parityLayerSquaredNormScore H j L start m =
      (parityLayerBinScale H j)^start *
        parityLayerRatScore m ((parityLayerBinScale H j)^2) (parityLayerBinFactor H j L start) := by
  dsimp only [parityLayerSquaredNormScore]
  split
  · rename_i hj
    have hab : (H-j)^2 < (H+j)^2 :=
      Nat.pow_lt_pow_left (by omega) (by decide)
    have hQ : parityGaussianScale ≠ 0 := by decide
    congr 1
    have HA := parityLayerIntegerScore_eq ((H-j)^2) ((H+j)^2) parityGaussianScale m
      (fun i => cachedParityGaussianBinUnits (parityLayerBinIndex H j L (start+4*i))) hab hQ
    simpa only [parityLayerRatScore,parityLayerBinScale,parityLayerBinFactor,Nat.cast_pow,div_pow] using HA
  · rw [parityLayerRatScoreFast_eq]

/-- Soundness of a single rational bin score for one actual parity block. -/
theorem norm_sq_shiftLayerParity_le_binScore {H j L M k p m : ℕ} {d : ℝ}
    (hj₀ : 0 < j) (hj : j < H) (hlo : (j:ℝ)/(H:ℝ) ≤ d)
    (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ))
    (hd : 0 < d) (hd₁ : d < 1) (hk : 2*(k-1) ≤ M) (hL : L ≤ M) :
    ‖shiftLayerParity M k p d‖^2 ≤
      (parityLayerSquaredNormScore H j L (M-2*(k-1)+2*p) m:ℝ) := by
  let h := M-2*(k-1)
  let start := h+2*p
  let F (a : ℕ) : ℝ := parityLayerBinFactor H j L start a
  let v : ℝ := parityLayerBinScale H j
  let s := shiftScale d
  have nonnegF (a : ℕ) : 0 ≤ F a := by
    simp only [F, parityLayerBinFactor, Rat.cast_div, Rat.cast_natCast]
    positivity
  have hH : 0 < H := by omega
  have hcheck (a : ℕ) :
      shiftAngularGaussianMean (parityLayerGaussianParameter M h p a d) ≤ F a := by
    refine (parityLayerGaussianBin_sound hH hj hlo hhi hd.le hd₁.le hL
      (show h+2*p+4*a ≤ start+4*a from le_rfl)).trans ?_
    simpa only [F, parityLayerBinFactor, cachedParityGaussianBinUnits_eq, Rat.cast_div, Rat.cast_natCast] using
      parityGaussianBinUpper_le_units (parityLayerBinIndex H j L (start+4*a))
  have hb : s^2 ≤ v := shiftScale_sq_le_parityLayerBinScale hj₀ hj hlo hd₁.le
  have hv : v < 1 := parityLayerBinScale_lt_one hj₀ hj
  have hv₀ := (sq_nonneg s).trans hb
  have hx : s^4 ≤ v^2 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg s) hb _
  have hx₁ : v^2 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hv hv₀ (by decide : (2:ℕ) ≠ 0)
  have H := norm_shiftLayerParity_le_gaussianTable (m := m) hd hd₁ hk F nonnegF
    (fun a _ => hcheck a)
  change ‖shiftLayerParity M k p d‖ ≤ s^start * Real.sqrt (parityLayerRealScore m (s^4) F) at H
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsco : 0 ≤ parityLayerRealScore m (s^4) F := by
    unfold parityLayerRealScore
    positivity
  have hvpow : (s^start)^2 ≤ v^start := by
    -- Write the square explicitly to keep the powers in the intended association.
    rw [← pow_mul]
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg s) hb _
  have Hscore := parityLayerRealScore_mono (m := m) (x := s^4) (y := v^2)
    (F := F) (G := F) (pow_nonneg hs _) hx hx₁ (fun a _ => nonnegF a) (fun _ _ => le_rfl)
  calc
    _ ≤ (s^start * Real.sqrt (parityLayerRealScore m (s^4) F))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) H 2
    _ = (s^start)^2 * parityLayerRealScore m (s^4) F := by
      rw [mul_pow, Real.sq_sqrt hsco]
    _ ≤ v^start * parityLayerRealScore m (v^2) F :=
      mul_le_mul hvpow Hscore hsco (pow_nonneg hv₀ _)
    _ = _ := by
      rw [parityLayerSquaredNormScore_eq,Rat.cast_mul,Rat.cast_pow,parityLayerRatScore_cast,Rat.cast_pow]

/-- The conservative integer norm bound at scale D. A single square-root
rounding is performed after the exact rational square score. -/
def parityLayerNormUnits (D H j L start m : ℕ) : ℕ :=
  (⌈(D:ℚ)^2*parityLayerSquaredNormScore H j L start m⌉₊ : ℕ).sqrt+1

private theorem parityScore_cast_le_roundedSquare (D : ℕ) (R : ℚ) (hD : 0 < D) :
    (R:ℝ) ≤ ((((⌈(D:ℚ)^2*R⌉₊ : ℕ).sqrt+1:ℕ):ℝ)/D)^2 := by
  let z : ℕ := ⌈(D:ℚ)^2*R⌉₊
  let N := z.sqrt+1
  change (R:ℝ) ≤ ((N:ℝ)/D)^2
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hz : (D:ℝ)^2*(R:ℝ) ≤ (z:ℝ) := by
    have hr : Rat.cast ((D:ℚ)^2*R) ≤ (z:ℝ) :=
      (Rat.cast_le_natCast (K:=ℝ)).2 (Nat.le_ceil ((D:ℚ)^2*R))
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using hr
  have hzN : (z:ℝ) ≤ (N:ℝ)^2 := by
    have ht : z ≤ N^2 := (Nat.lt_succ_sqrt' z).le
    simpa only [Nat.cast_pow] using (Nat.cast_le (α:=ℝ)).2 ht
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hD' _)).2
  rw [mul_comm]
  exact hz.trans hzN

theorem norm_shiftLayerParity_le_binUnits {D H j L M k p m : ℕ} {d : ℝ}
    (hD : 0 < D) (hj₀ : 0 < j) (hj : j < H)
    (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ))
    (hd : 0 < d) (hd₁ : d < 1) (hk : 2*(k-1) ≤ M) (hL : L ≤ M) :
    ‖shiftLayerParity M k p d‖ ≤
      (parityLayerNormUnits D H j L (M-2*(k-1)+2*p) m:ℝ)/D := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have HS := norm_sq_shiftLayerParity_le_binScore (p := p) (m := m) hj₀ hj hlo hhi hd hd₁ hk hL
  exact HS.trans (parityScore_cast_le_roundedSquare D _ hD)

/-- All parity blocks in a deficit bucket are controlled by four table
entries, regardless of the actual dimensions within the bucket. -/
theorem norm_signedShiftCore_le_of_layerBucketTable {D H j L M k m lower : ℕ} {d : ℝ}
    (hD : 0 < D) (hj₀ : 0 < j) (hj : j < H)
    (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ))
    (hd : 0 < d) (hd₁ : d < 1) (hk : 0 < k) (hM : 2*(k-1) ≤ M)
    (hL : L ≤ M) (hlower : lower ≤ M-2*(k-1)) {C : ℝ} (hC : 0 ≤ C)
    (hcheck : ∀ r : ℕ, lower ≤ r → r < lower+4 →
      (parityLayerNormUnits D H j L r m:ℝ)/D ≤ C) :
    ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤ C := by
  apply norm_signedShiftCore_le_of_layerParity hC
  intro p hp
  obtain ⟨k',p',_,hk',_,hl,hh,Hcomp⟩ :=
    exists_shiftLayerParity_bucket_compression (lower := lower) hk hM hp (by omega) d
  exact Hcomp.trans ((norm_shiftLayerParity_le_binUnits (m := m) hD hj₀ hj hlo hhi hd hd₁ hk' hL).trans
    (hcheck _ hl hh))

/-- If the deficit is fixed, only the two actual parities are tested. -/
theorem norm_signedShiftCore_le_of_exactLayerTable {D H j L M k m h : ℕ} {d : ℝ}
    (hD : 0 < D) (hj₀ : 0 < j) (hj : j < H)
    (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ))
    (hd : 0 < d) (hd₁ : d < 1) (hM : 2*(k-1) ≤ M)
    (hL : L ≤ M) (heq : M-2*(k-1) = h) :
    ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤
      ((max (parityLayerNormUnits D H j L h m) (parityLayerNormUnits D H j L (h+2) m):ℕ):ℝ)/D := by
  apply norm_signedShiftCore_le_of_layerParity (by positivity)
  intro p hp
  have Hnorm := norm_shiftLayerParity_le_binUnits (p := p) (L := L) (m := m)
    hD hj₀ hj hlo hhi hd hd₁ hM hL
  rw [heq] at Hnorm
  apply Hnorm.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · simp only [mul_zero,add_zero]
    exact_mod_cast le_max_left (parityLayerNormUnits D H j L h m)
      (parityLayerNormUnits D H j L (h+2) m)
  · simp only [mul_one]
    exact_mod_cast le_max_right (parityLayerNormUnits D H j L h m)
      (parityLayerNormUnits D H j L (h+2) m)

#print axioms norm_sq_shiftLayerParity_le_binScore
#print axioms norm_shiftLayerParity_le_binUnits
#print axioms norm_signedShiftCore_le_of_layerBucketTable

end Nuttall
