import Nuttall.ShiftParityNormTable
import Nuttall.FiniteScalarNormReplay

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- Rational upper square for the decay factor, then round the root upward. -/
def parityEdgeNormUnits (D H j start : ℕ) : ℕ :=
  (⌈(D:ℚ)^2*(parityLayerBinScale H j)^start⌉₊ : ℕ).sqrt+1

set_option maxHeartbeats 600000 in
theorem shiftScale_pow_le_parityEdgeNormUnits {D H j start : ℕ} {d : ℝ}
    (hD : 0 < D) (hj₀ : 0 < j) (hj : j < H)
    (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hd₁ : d ≤ 1) :
    shiftScale d^start ≤ (parityEdgeNormUnits D H j start:ℝ)/D := by
  let R : ℚ := (parityLayerBinScale H j)^start
  let n : ℕ := ⌈(D:ℚ)^2*R⌉₊
  let u := n.sqrt+1
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hR : (D:ℝ)^2 * (R:ℝ) ≤ (n:ℝ) := by
    have hr : Rat.cast ((D:ℚ)^2*R) ≤ (n:ℝ) :=
      (Rat.cast_le_natCast (K:=ℝ)).2 (Nat.le_ceil ((D:ℚ)^2*R))
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using hr
  have hn : (n:ℝ) ≤ (u:ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have hs : 0 ≤ shiftScale d := Real.sqrt_nonneg _
  change shiftScale d^start ≤ (u:ℝ)/D
  apply (sq_le_sq₀ (pow_nonneg hs _) (by positivity)).mp
  calc
    _ = (shiftScale d^2)^start := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (R:ℝ) := by
      rw [show (R:ℝ) = (parityLayerBinScale H j:ℝ)^start from Rat.cast_pow _ _]
      exact pow_le_pow_left₀ (sq_nonneg _) (shiftScale_sq_le_parityLayerBinScale hj₀ hj hlo hd₁) _
    _ ≤ ((u:ℝ)/D)^2 := by
      rw [div_pow]
      apply (le_div_iff₀ (pow_pos hD' _)).2
      rw [mul_comm]
      exact hR.trans hn

/-- The diagonal-retaining correction square has a rational upper bound
with this nonzero denominator for all proper interior bins. -/
def parityCorrectionNumerator (H j : ℕ) : ℕ :=
  (H-j)^2*j*(H+j)+2*H^2*(H-j)*(H+j)

def parityCorrectionDenominator (H j : ℕ) : ℕ := 8*H^2*j^2

def parityCorrectionRoot (D H j : ℕ) : ℕ :=
  ((parityCorrectionNumerator H j*D^2) ⌈/⌉ parityCorrectionDenominator H j).sqrt+1

theorem parityCorrectionRoot_checked {D H j : ℕ} (hH : 0 < H) (hj : 0 < j) :
    ((H-j)^2*j*(H+j)+2*H^2*(H-j)*(H+j))*D^2 ≤
      (parityCorrectionRoot D H j)^2*(8*H^2*j^2) := by
  let den := parityCorrectionDenominator H j
  let num := parityCorrectionNumerator H j*D^2
  have hd : 0 < den := by unfold den parityCorrectionDenominator; positivity
  change num ≤ (((num ⌈/⌉ den).sqrt+1)^2)*den
  calc
    num ≤ den * (num ⌈/⌉ den) := (ceilDiv_le_iff_le_mul hd).mp le_rfl
    _ ≤ den * ((num ⌈/⌉ den).sqrt+1)^2 :=
      Nat.mul_le_mul_left den (Nat.lt_succ_sqrt' (num ⌈/⌉ den)).le
    _ = _ := Nat.mul_comm _ _

/-- The diagonal-retaining correction bound, before the residual decay
factor is applied. -/
theorem scalarNormBin_unscaled_correction_of_check {D H j M L ub root : ℕ}
    {u d : ℝ} (hD : 0 < D) (hH : 0 < H) (hj : 0 < j) (hjH : j < H)
    (hlo : (j:ℝ)/H ≤ d) (hd₁ : d < 1) (hu : 0 ≤ u) (hub : u ≤ (ub:ℝ)/D)
    (hL : L ≤ M)
    (hc : ((H-j)^2*j*(H+j)+2*H^2*(H-j)*(H+j))*D^2 ≤
      root^2*(8*H^2*j^2)) :
    let s := shiftScale d
    (2*u/((M:ℝ)+1))*Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) ≤
      (scalarNormCorrection D L ub root:ℝ)/D := by
  let s := shiftScale d
  let w := Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2)
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hw : w ≤ (root:ℝ)/D :=
    scalarNormBin_correction_of_check hD hH hj hjH hlo hd₁.le hc
  have hM : (L:ℝ)+1 ≤ (M:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hL 1
  have hU : 2*u/((M:ℝ)+1) ≤ 2*((ub:ℝ)/D)/((L:ℝ)+1) := by gcongr
  change (2*u/((M:ℝ)+1))*w ≤ _
  calc
    _ ≤ (2*((ub:ℝ)/D)/((L:ℝ)+1))*((root:ℝ)/D) :=
      mul_le_mul hU hw (Real.sqrt_nonneg _) (by positivity)
    _ = ((2*ub*root:ℕ):ℝ)/((((L+1)*D:ℕ):ℝ)*(D:ℝ)) := by
      push_cast
      field_simp
    _ ≤ _ := by
      have hh : 0 < (L+1)*D := by positivity
      have hh' : 0 < (((L+1)*D:ℕ):ℝ) := by exact_mod_cast hh
      unfold scalarNormCorrection
      rw [← div_div]
      apply div_le_div_of_nonneg_right _ hD'.le
      apply (div_le_iff₀ hh').2
      have hn : 2*ub*root ≤ ((2*ub*root) ⌈/⌉ ((L+1)*D))*((L+1)*D) := by
        rw [mul_comm _ ((L+1)*D)]
        exact (ceilDiv_le_iff_le_mul hh).mp le_rfl
      exact_mod_cast hn

/-- The corrected norm is bounded by the layer bound plus the rounded
correction with its residual decay still present. -/
theorem norm_correctedShiftCore_le_of_parityBase {D H j M L k ub root lower : ℕ}
    {u d B : ℝ} (hD : 0 < D) (hH : 0 < H) (hj : 0 < j) (hjH : j < H)
    (hlo : (j:ℝ)/H ≤ d) (hd₁ : d < 1) (hu : 0 ≤ u) (hub : u ≤ (ub:ℝ)/D)
    (hL : L ≤ M) (hk : 2*(k-1) ≤ M) (hh : lower ≤ M-2*(k-1))
    (hc : ((H-j)^2*j*(H+j)+2*H^2*(H-j)*(H+j))*D^2 ≤
      root^2*(8*H^2*j^2))
    (hB : ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤ B) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      B+((scalarNormCorrection D L ub root:ℝ)/D)*((parityEdgeNormUnits D H j lower:ℝ)/D) := by
  have hd : 0 < d := (by positivity : 0 < (j:ℝ)/H).trans_le hlo
  let s := shiftScale d
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 := by
    change Real.sqrt ((1-d)/(1+d)) ≤ 1
    exact Real.sqrt_le_one.mpr ((div_le_one (by linarith)).2 (by linarith))
  have hdecay := (pow_le_pow_of_le_one hs hs₁ hh).trans
    (shiftScale_pow_le_parityEdgeNormUnits (start := lower) hD hj hjH hlo hd₁.le)
  have hcost := scalarNormBin_unscaled_correction_of_check hD hH hj hjH hlo hd₁ hu hub hL hc
  apply (norm_scalarCorrected_of_base_le hk hu hd hd₁ hB).trans
  refine add_le_add le_rfl ?_
  calc
    _ = ((2*u/((M:ℝ)+1))*Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2)) *
        s^(M-2*(k-1)) := by ring
    _ ≤ _ := mul_le_mul hcost hdecay (pow_nonneg hs _) (by positivity)

#print axioms shiftScale_pow_le_parityEdgeNormUnits
#print axioms scalarNormBin_unscaled_correction_of_check
#print axioms norm_correctedShiftCore_le_of_parityBase

end Nuttall
