import Nuttall.WitnessNativeNodeAccumulator
import Mathlib.Tactic.Ring

namespace Nuttall

/-- After decoding, each exact integer factorial update differs from
the corresponding real update by at most one unit of the fixed grid. -/
theorem witnessNativePropagate_step_error {D num den seed : ℤ}
    (hD : 0 < D) (hden : 0 < den) (odd k : ℕ) :
    |(witnessNativePropagate num den seed odd (k+1):ℝ)/(D:ℝ) -
      ((num:ℝ)/(den:ℝ))^2 /
        ((2*(k:ℝ)+(odd:ℝ)+1)*(2*(k:ℝ)+(odd:ℝ)+2)) *
        ((witnessNativePropagate num den seed odd k:ℝ)/(D:ℝ))| ≤ 1/(D:ℝ) := by
  let v := witnessNativePropagate num den seed odd k
  let p : ℤ := den^2 * (2*(k:ℤ)+(odd:ℤ)+1) * (2*(k:ℤ)+(odd:ℤ)+2)
  have hp : 0 < p := by dsimp [p]; positivity
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hden' : 0 < (den:ℝ) := by exact_mod_cast hden
  change |((v*num^2/p:ℤ):ℝ)/(D:ℝ) -
      ((num:ℝ)/(den:ℝ))^2 /
        ((2*(k:ℝ)+(odd:ℝ)+1)*(2*(k:ℝ)+(odd:ℝ)+2)) *
        ((v:ℝ)/(D:ℝ))| ≤ _
  have hx : ((v*num^2:ℤ):ℝ)/(p:ℝ)/(D:ℝ) =
      ((num:ℝ)/(den:ℝ))^2 /
        ((2*(k:ℝ)+(odd:ℝ)+1)*(2*(k:ℝ)+(odd:ℝ)+2)) *
        ((v:ℝ)/(D:ℝ)) := by
    dsimp [p]
    push_cast
    have H₁ : 0 < (2*(k:ℝ)+(odd:ℝ)+1) := by positivity
    have H₂ : 0 < (2*(k:ℝ)+(odd:ℝ)+2) := by positivity
    field_simp [hD'.ne',hden'.ne',H₁.ne',H₂.ne'] <;> ring
  rw [← hx,← sub_div,abs_div,abs_of_pos hD']
  exact div_le_div_of_nonneg_right (witness_native_floor_error (v*num^2) p hp) hD'.le

#print axioms witnessNativePropagate_step_error

end Nuttall
