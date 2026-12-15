import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIActualD7AmbientValueCaps

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set TruncatedDeformation CurvedRoot CurvedQuarterRoot OuterModel
open OuterLog SzegoRegularizedTrace SzegoInfinity SzegoLocalTubeBound SzegoPhysicalTube
open PhysicalCutClearance OuterPhysicalPrefactor Airy Airy.Saddle
open scoped Matrix Matrix.Norms.Operator
noncomputable section

theorem firstModeHalfWeight_both_norm_le {d L : ℝ} {w : ℂ}
    (hL : ‖firstModeLog d w‖ ≤ L) :
    ‖(firstModeHalfWeightUnit d w : Mat)‖ ≤ Real.exp (L/2) ∧
    ‖(↑(firstModeHalfWeightUnit d w)⁻¹ : Mat)‖ ≤ Real.exp (L/2) := by
  let x := firstModeLog d w / 2
  let t := Complex.exp x
  have hx : ‖x‖ ≤ L/2 := by
    have hh : ‖x‖ = ‖firstModeLog d w‖/2 := by
      dsimp only [x]
      rw [norm_div]
      norm_num
    rw [hh]
    linarith
  have h₁ : ‖t‖ ≤ Real.exp (L/2) := by
    change ‖Complex.exp x‖ ≤ _
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hx)
  have h₂ : ‖t⁻¹‖ ≤ Real.exp (L/2) := by
    change ‖(Complex.exp x)⁻¹‖ ≤ _
    rw [← Complex.exp_neg,Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simpa only [norm_neg] using hx))
  change ‖JumpAlgebra.gaugeInv t‖ ≤ _ ∧ ‖JumpAlgebra.gauge t‖ ≤ _
  constructor
  · rw [mat2_norm_eq_max_row_sum]
    change max (‖t‖+‖(0:ℂ)‖) (‖(0:ℂ)‖+‖t⁻¹‖) ≤ _
    simpa only [norm_zero,add_zero,zero_add] using (max_le h₁ h₂)
  · rw [mat2_norm_eq_max_row_sum]
    change max (‖t⁻¹‖+‖(0:ℂ)‖) (‖(0:ℂ)‖+‖t‖) ≤ _
    simpa only [norm_zero,add_zero,zero_add] using (max_le h₂ h₁)

/-- Literal first-mode Szegő and model value bounds away from either
tip. The regularized exponent is used directly, not the principal
logarithm of its exponential and not the full Mellin weight. -/
theorem firstMode_D7_value_caps_off_cut_in_tube
    {a b d Xr L η B G r T : ℝ} {χ : ℝ → ℝ} {w : ℂ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hr : 0 < r) (hT : 0 < T) (hw : w ∈ U) (hoff : w ∉ curvedCut b χ)
    (hA : r ≤ ‖w-cartPoint a b‖) (hB : r ≤ ‖w-cartPoint a (-b)‖)
    (hA' : ‖w-cartPoint a b‖ ≤ T) (hB' : ‖w-cartPoint a (-b)‖ ≤ T) :
    let N := firstModeOuterUnit a b d χ w
    let F := firstModeHalfWeightUnit d w
    let E := G/2+‖curvedRoot a b χ w‖*(max B (2*G/η)*(L+1)/2)
    let cap := 2*Real.exp (szegoInfinityExponentCap G L)*Real.exp E*quarterLensBound 1 T r
    ‖(↑N⁻¹ : Mat)‖ ≤ cap ∧ ‖(F : Mat)‖ ≤ Real.exp (G/2) ∧
      ‖(↑F⁻¹ : Mat)‖ ≤ Real.exp (G/2) := by
  intro N F E cap
  obtain ⟨hI,hIi⟩ := szegoInfinity_norm_and_inv_norm_le_of_local_data HS
  have hExp : ‖szegoExponent a b χ (deriv χ) (firstModeLog d) w‖ ≤ E :=
    HS.szegoExponent_norm_le hw hoff
  let D := szegoFunction a b χ (deriv χ) (firstModeLog d) w
  have hD : ‖D‖ ≤ Real.exp E := by
    change ‖Complex.exp (szegoExponent a b χ (deriv χ) (firstModeLog d) w)‖ ≤ _
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hExp)
  have hDi : ‖D⁻¹‖ ≤ Real.exp E := by
    change ‖(Complex.exp (szegoExponent a b χ (deriv χ) (firstModeLog d) w))⁻¹‖ ≤ _
    rw [← Complex.exp_neg,Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simpa only [norm_neg] using hExp))
  obtain ⟨hγ,hγi⟩ := curvedGamma_and_inv_le_of_tip_distances (by norm_num : (0:ℝ)<1)
    hT hr (by simpa only [one_mul] using hA) (by simpa only [one_mul] using hB) hA' hB'
  have hn := outerModel_norms_le hI hIi hD hDi hγ hγi
  exact ⟨hn.2,firstModeHalfWeight_both_norm_le (HS.value_bound w hw)⟩

theorem firstMode_D7_exit_inverse_norm_le {d U Φ : ℝ} (q : ℕ)
    (inside : Bool) {w φ : ℂ} (hDom : w ∈ firstModeLogDomain d)
    (hLog : ‖firstModeLog d w‖ ≤ U) (hφ : ‖φ‖ ≤ Φ) :
    ‖if inside then d7ExitShear (-d7ExitCoefficient (firstModePrefactor d w) φ (q:ℝ)) else (1:Mat)‖ ≤
      1 + Real.exp U * Real.exp ((q:ℝ)*Φ) := by
  rw [← exp_firstModeLog hDom]
  let f := Complex.exp (firstModeLog d w)
  let v := d7ExitCoefficient f φ (q:ℝ)
  have hf : ‖f‖ ≤ Real.exp U := by
    change ‖Complex.exp (firstModeLog d w)‖ ≤ _
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hLog)
  have hφExp : ‖Complex.exp ((q:ℂ)*φ)‖ ≤ Real.exp ((q:ℝ)*Φ) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [Complex.norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hφ (by positivity)
  have hv : ‖v‖ ≤ Real.exp U*Real.exp ((q:ℝ)*Φ) := by
    change ‖f*Complex.exp ((q:ℂ)*φ)‖ ≤ _
    rw [Complex.norm_mul]
    exact mul_le_mul hf hφExp (norm_nonneg _) (Real.exp_pos _).le
  cases inside
  · change ‖(1:Mat)‖ ≤ _
    rw [norm_one]
    exact le_add_of_nonneg_right (by positivity)
  · change ‖d7ExitShear (-v)‖ ≤ _
    have ht := norm_add_le (1:Mat) (d7ExitShear (-v)-1)
    rw [add_comm (1:Mat),sub_add_cancel,norm_one,d7ExitShear_sub_one_norm,norm_neg] at ht
    exact ht.trans (add_le_add (le_refl (1:ℝ)) hv)

end
end Nuttall.DeficitII
