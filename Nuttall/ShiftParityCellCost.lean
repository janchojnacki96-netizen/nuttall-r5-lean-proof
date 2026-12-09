import Nuttall.ShiftParityCorrectedTable
import Nuttall.FiniteScalarRowParameters

namespace Nuttall

open scoped Matrix.Norms.L2Operator
open ScalarNormParameters (D H)

private def parityAuxRow (R b : ℕ) : ScalarRankBlock := ⟨R,R,b,2,2⟩

/-- Integer envelopes reacquire the sharper first-term dimension without
requiring a new bound on pi. -/
def parityFirstTermUnits (L b : ℕ) : ℕ := (parityAuxRow (L+1) b).firstTermUnits

def parityCoarseTermUnits (R b : ℕ) : ℕ := (parityAuxRow R b).normParameters.coarse

def parityCutoffUnits (b : ℕ) : ℕ := (b*D) ⌈/⌉ 100

private theorem parity_ceilDiv_bound (n : ℕ) {m : ℕ} (hm : 0 < m) :
    (n:ℝ)/(m:ℝ) ≤ ((n ⌈/⌉ m : ℕ):ℝ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).2
  rw [mul_comm]
  exact_mod_cast (ceilDiv_le_iff_le_mul hm).mp (le_rfl : n ⌈/⌉ m ≤ n ⌈/⌉ m)

theorem parityCutoffUnits_bound (b : ℕ) :
    (b:ℝ)/100 ≤ (parityCutoffUnits b:ℝ)/D := by
  apply (le_div_iff₀ (by norm_num [D] : 0 < (D:ℝ))).2
  rw [div_mul_eq_mul_div]
  exact_mod_cast parity_ceilDiv_bound (b*D) (by decide : 0 < 100)

/-- Decay-times-amplitude with a single outward integer rounding. -/
def parityMulUnits (a b : ℕ) : ℕ := (a*b) ⌈/⌉ D

theorem parityMulUnits_bound (a b : ℕ) :
    ((a:ℝ)/D)*((b:ℝ)/D) ≤ (parityMulUnits a b:ℝ)/D := by
  apply (le_div_iff₀ (by norm_num [D] : 0 < (D:ℝ))).2
  calc
    _ = ((a*b:ℕ):ℝ)/D := by push_cast; field_simp [show (D:ℝ) ≠ 0 by norm_num [D]]
    _ ≤ _ := parity_ceilDiv_bound (a*b) (by decide)

theorem norm_firstParityTerm_le_units {M k L b : ℕ} {u : ℝ} (hk : 2*(k-1) ≤ M)
    (hL : L ≤ M) (hu : 0 ≤ u) (hub : u ≤ (b:ℝ)/100) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u 0 * shiftSignMatrix k)-1‖ ≤
      (parityFirstTermUnits L b:ℝ)/D := by
  have H := (parityAuxRow (L+1) b).firstTermUnits_bound (by
    simp [parityAuxRow])
  exact (norm_firstScalarCorrected_term_le (r := ((L+1:ℕ):ℝ)) hk
    (by positivity) (by exact_mod_cast Nat.add_le_add_right hL 1) hu hub).trans H

/-- The coarse path is valid in every interior bin, independently of
whether the Gaussian-layer score can be used there. -/
theorem norm_correctedShiftCore_le_parityCoarseUnits {R j M k b h : ℕ}
    {u d : ℝ} (hR : 0 < R) (hRM : R ≤ M+1) (hk : 2*(k-1) ≤ M)
    (hu : 0 ≤ u) (hub : u ≤ (b:ℝ)/100)
    (hd : 0 ≤ d) (hd₁ : d < 1)
    (hj : 0 < j) (hjH : j < H) (hlo : (j:ℝ)/H ≤ d)
    (hh : h ≤ M-2*(k-1)) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      (parityMulUnits (parityCoarseTermUnits R b) (parityEdgeNormUnits D H j h):ℝ)/D := by
  have hs : 0 ≤ shiftScale d := Real.sqrt_nonneg _
  have hs₁ : shiftScale d ≤ 1 := by
    change Real.sqrt ((1-d)/(1+d)) ≤ 1
    exact Real.sqrt_le_one.mpr ((div_le_one (by linarith)).2 (by linarith))
  have hdecay := (pow_le_pow_of_le_one hs hs₁ hh).trans
    (shiftScale_pow_le_parityEdgeNormUnits (start := h) (by decide : 0 < D) hj hjH hlo hd₁.le)
  have hc := (parityAuxRow R b).coarse_bound hR hRM hu hub
  exact (norm_scalarCorrected_coarse_le hk hu hd hd₁).trans
    ((mul_le_mul hc hdecay (pow_nonneg hs _) (by positivity)).trans (parityMulUnits_bound _ _))

/-- The fine path improves the contraction bound with the layer estimate,
and applies the residual scale to the correction before rounding. -/
theorem norm_correctedShiftCore_le_parityFineUnits {M k L j b h W : ℕ}
    {u d : ℝ} (hk : 2*(k-1) ≤ M) (hL : L ≤ M) (hh : h ≤ M-2*(k-1))
    (hu : 0 ≤ u) (hub : u ≤ (b:ℝ)/100) (hj : 0 < j) (hjH : j < H)
    (hlo : (j:ℝ)/H ≤ d) (hd₁ : d < 1)
    (hbase : ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤ (W:ℝ)/D) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      ((W+parityMulUnits
        (scalarNormCorrection D L (parityCutoffUnits b) (parityCorrectionRoot D H j))
        (parityEdgeNormUnits D H j h):ℕ):ℝ)/D := by
  have hH : 0 < H := by decide
  apply (norm_correctedShiftCore_le_of_parityBase (D:=D) (L:=L) (lower:=h)
    (by decide) hH hj hjH hlo hd₁ hu (hub.trans (parityCutoffUnits_bound b))
    hL hk hh (parityCorrectionRoot_checked hH hj) hbase).trans
  rw [Nat.cast_add, add_div]
  exact add_le_add le_rfl (parityMulUnits_bound _ _)

#print axioms norm_firstParityTerm_le_units
#print axioms norm_correctedShiftCore_le_parityCoarseUnits
#print axioms norm_correctedShiftCore_le_parityFineUnits

end Nuttall
