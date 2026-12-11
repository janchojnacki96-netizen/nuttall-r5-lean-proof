import Nuttall.DeficitIPhysicalAiryInverseAnalytic
import Nuttall.DeficitIAiryPrefactorJumps
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Airy Airy.Saddle
noncomputable section

/-- Scaling a physical principal crescent l by the actual real
q^(2/3) converts the physical −4/3 principal cubic exactly into
the normalized Airy phase, at either oblique ray. No approximation,
logarithm period, or sign choice is inserted. -/
theorem physical_oblique_principal_phase_scale
    {q : ℕ} {l φ : ℂ} {θ : ℝ} (hq : 0 < q)
    (hl : l ∈ slitPlane) (hθ : l.arg = θ)
    (hφ : φ = -(4/3:ℂ)*Complex.exp ((3/2:ℂ)*Complex.log l)) :
    let ζ := (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
    ζ ∈ slitPlane ∧ ζ.arg = θ ∧
      -(4/3:ℂ)*d7PolarPower ‖ζ‖ θ (3/2) = (q:ℂ)*φ := by
  intro ζ
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  let r : ℝ := (q:ℝ)^(2/3:ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hqR _
  have hζ : ζ = (r:ℂ)*l := rfl
  have hζarg : ζ.arg = θ := by
    rw [hζ,Complex.arg_real_mul l hr,hθ]
  have hζ0 : ζ ≠ 0 := by
    rw [hζ]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.slitPlane_ne_zero hl)
  have hζslit : ζ ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨?_,hζ0⟩
    rw [hζarg,← hθ]
    exact Complex.slitPlane_arg_ne_pi hl
  refine ⟨hζslit,hζarg,?_⟩
  have hLog : Complex.log ζ = (Real.log r:ℂ) + Complex.log l := by
    rw [hζ]
    exact Complex.log_ofReal_mul hr (Complex.slitPlane_ne_zero hl)
  have hrlog : (3/2:ℂ)*(Real.log r:ℂ) = (Real.log (q:ℝ):ℂ) := by
    dsimp only [r]
    rw [Real.log_rpow hqR]
    push_cast
    ring
  have he : Complex.exp ((Real.log (q:ℝ):ℝ):ℂ) = (q:ℂ) := by
    rw [← Complex.ofReal_exp,Real.exp_log hqR,Complex.ofReal_natCast]
  rw [← hζarg, physical_Airy_polarPower_eq_cpow hζ0, Complex.cpow_def_of_ne_zero hζ0, hLog,
    show ((3/2:ℝ):ℂ) = (3/2:ℂ) by norm_num]
  rw [show ((Real.log r:ℂ)+Complex.log l)*(3/2:ℂ) =
      (3/2:ℂ)*(Real.log r:ℂ)+(3/2:ℂ)*Complex.log l by ring,
    hrlog,Complex.exp_add,he,hφ]
  ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_oblique_principal_phase_scale
