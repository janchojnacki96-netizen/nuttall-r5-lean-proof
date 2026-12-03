import Nuttall.MomentSectorConstant
import Nuttall.MomentSectorEnvelopeMonotonic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Nuttall

/-- Elementary angular bound once the symmetric zero-free inequalities
are supplied. It asserts no theorem about the actual zeta zeros. -/
theorem momentSector_arctan_le_envelope {c β γ : ℝ} (hγ : 0<γ)
    (hlo : 1/(c*Real.log γ)≤β) (hhi : β≤1-1/(c*Real.log γ)) :
    2*|Real.arctan ((β-1/2)/γ)| ≤ momentSectorEnvelope c γ := by
  have H : |β-1/2|≤1/2-1/(c*Real.log γ) := by
    exact abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩
  calc
    _ ≤ 2*|((β-1/2)/γ)| := mul_le_mul_of_nonneg_left Real.abs_arctan_le_abs (by norm_num)
    _ = 2*|β-1/2|/γ := by rw [abs_div,abs_of_pos hγ,mul_div_assoc]
    _ ≤ (2*(1/2-1/(c*Real.log γ)))/γ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num)) hγ.le
    _ = _ := by unfold momentSectorEnvelope; ring

private theorem log_sector_cutoff_ge_one : 1≤Real.log 3000175332800 := by
  have H := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
  have H4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  exact (show 1≤Real.log 4 by rw [H4]; linarith only [H]).trans
    (Real.log_le_log (by norm_num) (by norm_num))

/-- The arithmetic endpoint applies at every allowed height, conditional
on the displayed zero-free inequalities for its real part. -/
theorem momentSector_angle_reduction (r : ℕ) (hr : r≤9561277002984) {β γ : ℝ}
    (hγ : 3000175332800≤γ)
    (hlo : 1/(((612:ℝ)/125)*Real.log γ)≤β)
    (hhi : β≤1-1/(((612:ℝ)/125)*Real.log γ)) :
    ((r:ℝ)+1)*(2*|Real.arctan ((β-1/2)/γ)|) < Real.pi := by
  let c : ℝ := 612/125
  have hγ' : 0<γ := lt_of_lt_of_le (by norm_num) hγ
  have H₁ := momentSector_arctan_le_envelope hγ' hlo hhi
  have H₂ := momentSectorEnvelope_antitone (c:=c) (by norm_num [c])
    (by norm_num : (0:ℝ)<3000175332800) log_sector_cutoff_ge_one hγ
  have H₃ : ((r:ℝ)+1)*momentSectorEnvelope c 3000175332800 < Real.pi :=
    momentSector_angle_endpoint r hr
  exact (mul_le_mul_of_nonneg_left (H₁.trans H₂) (by positivity)).trans_lt H₃

#print axioms momentSector_angle_reduction

end Nuttall
