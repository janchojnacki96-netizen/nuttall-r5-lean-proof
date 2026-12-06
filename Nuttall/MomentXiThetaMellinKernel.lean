import Nuttall.MomentXiThetaDifferential
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace Nuttall

open Complex Set

private theorem xi_evenKernel_eq (x : ℝ) :
    HurwitzZeta.evenKernel 0 x = (jacobiTheta (I * (x : ℂ))).re := by
  have H := congrArg Complex.re (HurwitzZeta.evenKernel_def 0 x)
  simpa [jacobiTheta_eq_jacobiTheta₂] using H

/-- Identify the two theta conventions before passing to the logarithmic
coordinate in Mathlib's completed Mellin transform. -/
theorem weightedTheta_eq_zeta_evenKernel (t : ℝ) :
    weightedTheta t = Real.exp t * HurwitzZeta.evenKernel 0 (Real.exp (4*t)) := by
  rw [xi_evenKernel_eq]
  rfl

theorem momentXiTheta_eq_zeta_evenKernel (t : ℝ) :
    momentXiTheta t = Real.exp t * (HurwitzZeta.evenKernel 0 (Real.exp (4*t)) - 1) / 2 := by
  rw [momentXiTheta, weightedTheta_eq_zeta_evenKernel]
  ring

/-- Above one, the modified Mellin kernel is the theta series with its
constant term removed. -/
theorem zeta_modified_mellin_kernel_exp_pos (t : ℝ) (ht : 0 < t) :
    (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (Real.exp (4*t)) =
      (2 * Real.exp (-t) * momentXiTheta t : ℝ) := by
  have hx : 1 < Real.exp (4*t) := Real.one_lt_exp_iff.mpr (by positivity)
  have hh : Real.exp (4*t) ∉ Ioo (0:ℝ) 1 := fun hx' => hx'.2.not_gt hx
  simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr hx),
    indicator_of_notMem hh, add_zero]
  simp only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, if_true]
  rw [momentXiTheta_eq_zeta_evenKernel, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  congr 1
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero] <;> ring

private theorem xi_zeta_modified_symm {x : ℝ} (hx : 1 < x) :
    (HurwitzZeta.hurwitzEvenFEPair 0).g_modif x =
      (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x := by
  have hn : x ∉ Ioo (0:ℝ) 1 := fun h => h.2.not_gt hx
  simp only [WeakFEPair.g_modif, WeakFEPair.f_modif, Pi.add_apply,
    indicator_of_mem (mem_Ioi.mpr hx), indicator_of_notMem hn, add_zero]
  simp only [HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, if_true]
  rw [HurwitzZeta.evenKernel_eq_cosKernel_of_zero]

/-- Below one, inversion gives the same half-kernel with the opposite
exponential weight. -/
theorem zeta_modified_mellin_kernel_exp_neg (t : ℝ) (ht : 0 < t) :
    (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (Real.exp (-(4*t))) =
      (2 * Real.exp t * momentXiTheta t : ℝ) := by
  have hp := Real.exp_pos (4*t)
  have h := (HurwitzZeta.hurwitzEvenFEPair 0).hf_modif_FE (Real.exp (4*t)) hp
  rw [one_div, ← Real.exp_neg, xi_zeta_modified_symm (Real.one_lt_exp_iff.mpr (by positivity)),
    zeta_modified_mellin_kernel_exp_pos t ht] at h
  change _ = (1 * (((Real.exp (4*t))^(1/2:ℝ):ℝ):ℂ)) •
    ((2 * Real.exp (-t) * momentXiTheta t : ℝ) : ℂ) at h
  rw [Real.rpow_def_of_pos hp, Real.log_exp,
    show (4*t)*(1/2:ℝ) = 2*t by ring, one_mul, smul_eq_mul, ← Complex.ofReal_mul] at h
  rw [h]
  congr 1
  rw [show Real.exp (2*t) * (2 * Real.exp (-t) * momentXiTheta t) =
      2 * (Real.exp (2*t)*Real.exp (-t)) * momentXiTheta t by ring,
    ← Real.exp_add, show 2*t + -t = t by ring]

#print axioms zeta_modified_mellin_kernel_exp_pos
#print axioms zeta_modified_mellin_kernel_exp_neg

end Nuttall
