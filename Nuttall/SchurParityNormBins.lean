import Nuttall.SchurParityCoreBounds
import Nuttall.ShiftParityNormTable

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- Opposite parity is offset one from the last index: this is
start 2 in the squared-decay normalization used by the checker. -/
theorem norm_schurOppositeCore_le_binUnits {D H j L l : ℕ} {d : ℝ}
    (hD : 0 < D) (hj₀ : 0 < j) (hj : j < H)
    (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ))
    (hd : 0 < d) (hd₁ : d < 1) (hL : L ≤ 2*l) :
    ‖(realMatrixSymmetricPart (shiftCore (2*l) (l+1) d * shiftSignMatrix (l+1))).submatrix
      (fun i : SchurOpposite l => i.val) (fun i : SchurOpposite l => i.val)‖ ≤
      (parityLayerNormUnits D H j L 2 24:ℝ)/D := by
  apply (norm_schurOppositeCore_le (2*l) l d).trans
  have H := norm_shiftLayerParity_le_binUnits (p:=1) (m:=24) hD hj₀ hj hlo hhi hd hd₁
    (M:=2*l) (k:=l+1) (by omega) hL
  simpa only [show 2*l-2*(l+1-1)+2*1 = 2 by omega] using H

/-- The same parity with the center removed becomes the offset-one
block of the smaller leading square; the extra deficit makes start 4. -/
theorem norm_schurSameWithoutCenterCore_le_binUnits {D H j L l : ℕ} {d : ℝ}
    (hl : 0 < l) (hD : 0 < D) (hj₀ : 0 < j) (hj : j < H)
    (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ))
    (hd : 0 < d) (hd₁ : d < 1) (hL : L ≤ 2*l) :
    ‖(realMatrixSymmetricPart (shiftCore (2*l) (l+1) d * shiftSignMatrix (l+1))).submatrix
      (fun i : SchurSameOther l => i.val) (fun i : SchurSameOther l => i.val)‖ ≤
      (parityLayerNormUnits D H j L 4 24:ℝ)/D := by
  apply (norm_schurSameWithoutCenterCore_le (2*l) l d).trans
  have H := norm_shiftLayerParity_le_binUnits (p:=1) (m:=24) hD hj₀ hj hlo hhi hd hd₁
    (M:=2*l) (k:=l) (by omega) hL
  simpa only [show 2*l-2*(l-1)+2*1 = 4 by omega] using H

#print axioms norm_schurOppositeCore_le_binUnits
#print axioms norm_schurSameWithoutCenterCore_le_binUnits

end Nuttall
