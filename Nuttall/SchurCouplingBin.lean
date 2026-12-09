import Nuttall.SchurCouplingLayers
import Nuttall.ShiftParityNormTable

namespace Nuttall

open scoped BigOperators

/-- Rational squared coupling estimate for one non-first theta mode. -/
def schurCouplingBinScore (H j L m : ℕ) : ℚ :=
  let v := (parityLayerBinScale H j)^2
  (∑ a ∈ Finset.range m, if a=0 then 0 else v^a*(parityLayerBinFactor H j L 0 a)^2)+
    v^m/(1-v)

theorem sum_sq_shiftCoreSchurColumn_le_binScore {H j L l m : ℕ} {d : ℝ}
    (hj₀ : 0 < j) (hj : j < H)
    (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ))
    (hd : 0 < d) (hd₁ : d < 1) (hL : L ≤ 2*l) (hm : 0 < m) :
    (∑ i : Fin l, (shiftCoreSchurColumn l d i)^2) ≤ (schurCouplingBinScore H j L m:ℝ) := by
  let F (a : ℕ) : ℝ := parityLayerBinFactor H j L 0 a
  let x := shiftScale d^4
  let v := (parityLayerBinScale H j:ℝ)^2
  have hf (a : ℕ) : 0 ≤ F a := by
    simp only [F,parityLayerBinFactor,Rat.cast_div,Rat.cast_natCast]
    positivity
  have hcheck (a : ℕ) (ha : 0 < a) (ha' : a < m) :
      shiftAngularGaussianMean (parityLayerGaussianParameter (2*l) 0 0 a d) ≤ F a := by
    refine (parityLayerGaussianBin_sound (T:=4*a) (by omega : 0 < H) hj hlo hhi
      hd.le hd₁.le hL (by omega)).trans ?_
    simp only [F,parityLayerBinFactor,zero_add]
    change _ ≤ (((parityGaussianCachedUnit (parityLayerBinIndex H j L (4*a)):ℚ)/
      parityGaussianScale : ℚ):ℝ)
    rw [parityGaussianCachedUnit_eq,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    exact parityGaussianBinUpper_le_units _
  have hvb := shiftScale_sq_le_parityLayerBinScale hj₀ hj hlo hd₁.le
  have hv₀ := (sq_nonneg _).trans hvb
  have hxv : x ≤ v := by
    dsimp [x,v]
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hvb _
  have hx₀ : 0 ≤ x := pow_nonneg (Real.sqrt_nonneg _) _
  have hv₁ : v < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀
      (parityLayerBinScale_lt_one hj₀ hj) hv₀ (by decide : (2:ℕ) ≠ 0)
  have hn := sum_sq_shiftCoreSchurColumn_le_gaussianTable hd hd₁ hm F hf hcheck
  change _ ≤ (∑ a ∈ Finset.range m, if a=0 then 0 else x^a*(F a)^2)+x^m/(1-x) at hn
  calc
    _ ≤ _ := hn
    _ ≤ (∑ a ∈ Finset.range m, if a=0 then 0 else v^a*(F a)^2)+v^m/(1-v) := by
      apply add_le_add
      · apply Finset.sum_le_sum
        intro a _
        split_ifs
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx₀ hxv _) (sq_nonneg _)
      · exact div_le_div₀ (pow_nonneg (hx₀.trans hxv) _) (pow_le_pow_left₀ hx₀ hxv _)
          (sub_pos.mpr hv₁) (sub_le_sub_left hxv _)
    _ = _ := by
      simp only [schurCouplingBinScore,Rat.cast_add,Rat.cast_sum,Rat.cast_div,Rat.cast_pow,
        Rat.cast_sub,Rat.cast_one,F,v]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp only [Rat.cast_zero,Rat.cast_mul,Rat.cast_pow]

/-- The non-first mode coupling radius rounded up in units of 1/D. -/
def schurCouplingBinUnits (D H j L m : ℕ) : ℕ :=
  (⌈(D:ℚ)^2*schurCouplingBinScore H j L m⌉₊ : ℕ).sqrt+1

theorem sum_sq_shiftCoreSchurColumn_le_binUnits {D H j L l m : ℕ} {d : ℝ}
    (hD : 0 < D) (hj₀ : 0 < j) (hj : j < H)
    (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ))
    (hd : 0 < d) (hd₁ : d < 1) (hL : L ≤ 2*l) (hm : 0 < m) :
    (∑ i : Fin l, (shiftCoreSchurColumn l d i)^2) ≤ ((schurCouplingBinUnits D H j L m:ℝ)/D)^2 := by
  apply (sum_sq_shiftCoreSchurColumn_le_binScore hj₀ hj hlo hhi hd hd₁ hL hm).trans
  let R := schurCouplingBinScore H j L m
  let z : ℕ := ⌈(D:ℚ)^2*R⌉₊
  let U := z.sqrt+1
  change (R:ℝ) ≤ ((U:ℝ)/D)^2
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hz : (D:ℝ)^2*(R:ℝ) ≤ (z:ℝ) := by
    have hr : Rat.cast ((D:ℚ)^2*R) ≤ (z:ℝ) :=
      (Rat.cast_le_natCast (K:=ℝ)).2 (Nat.le_ceil ((D:ℚ)^2*R))
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using hr
  have hU : (z:ℝ) ≤ (U:ℝ)^2 := by
    simpa only [Nat.cast_pow] using (Nat.cast_le (α:=ℝ)).2 (Nat.lt_succ_sqrt' z).le
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hD' _)).2
  rw [mul_comm]
  exact hz.trans hU

#print axioms sum_sq_shiftCoreSchurColumn_le_binScore
#print axioms sum_sq_shiftCoreSchurColumn_le_binUnits

end Nuttall
