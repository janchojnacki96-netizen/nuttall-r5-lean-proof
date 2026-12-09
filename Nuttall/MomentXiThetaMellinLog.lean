import Nuttall.MomentXiThetaMellinKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

namespace Nuttall

open Complex Set MeasureTheory

private noncomputable def xiMellinIntegrand (s u : ℝ) : ℂ :=
  (u : ℂ) ^ ((s : ℂ) / 2 - 1) • (HurwitzZeta.hurwitzEvenFEPair 0).f_modif u

private noncomputable def xiLogIntegrand (s u : ℝ) : ℂ :=
  Real.exp u • xiMellinIntegrand s (Real.exp u)

private theorem xiLogIntegrand_eq (s u : ℝ) :
    xiLogIntegrand s u =
      (Real.exp (u * (s / 2)) : ℝ) * (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (Real.exp u) := by
  have hc : (s : ℂ) / 2 - 1 = ((s / 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  unfold xiLogIntegrand xiMellinIntegrand
  rw [hc, ← Complex.ofReal_cpow (Real.exp_pos u).le,
    Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp,
    Complex.real_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show u + u*(s/2-1) = u*(s/2) by ring]

private theorem xiLogIntegrand_pos (s t : ℝ) (ht : 0 < t) :
    xiLogIntegrand s (4*t) = (2 * Real.exp ((2*s-1)*t) * momentXiTheta t : ℝ) := by
  rw [xiLogIntegrand_eq, zeta_modified_mellin_kernel_exp_pos t ht, ← Complex.ofReal_mul]
  congr 1
  rw [show Real.exp (4*t*(s/2)) * (2 * Real.exp (-t) * momentXiTheta t) =
       2 * (Real.exp (4*t*(s/2))*Real.exp (-t)) * momentXiTheta t by ring,
      ← Real.exp_add, show 4*t*(s/2) + -t = (2*s-1)*t by ring]

private theorem xiLogIntegrand_neg (s t : ℝ) (ht : 0 < t) :
    xiLogIntegrand s (-(4*t)) = (2 * Real.exp (-(2*s-1)*t) * momentXiTheta t : ℝ) := by
  rw [xiLogIntegrand_eq, zeta_modified_mellin_kernel_exp_neg t ht, ← Complex.ofReal_mul]
  congr 1
  rw [show Real.exp (-(4*t)*(s/2)) * (2 * Real.exp t * momentXiTheta t) =
       2 * (Real.exp (-(4*t)*(s/2))*Real.exp t) * momentXiTheta t by ring,
      ← Real.exp_add, show -(4*t)*(s/2) + t = -(2*s-1)*t by ring]

/-- Logarithmic substitution and reflection, retaining the two half-axis
integrals so their normalization can be checked separately. -/
theorem completedRiemannZeta₀_eq_logarithmic_halves (s : ℝ) :
    completedRiemannZeta₀ (s : ℂ) =
      2 * ((∫ t in Ioi (0:ℝ), ((2 * Real.exp ((2*s-1)*t) * momentXiTheta t : ℝ) : ℂ)) +
          (∫ t in Ioi (0:ℝ), ((2 * Real.exp (-(2*s-1)*t) * momentXiTheta t : ℝ) : ℂ))) := by
  have hi : IntegrableOn (xiMellinIntegrand s) (Ioi 0) :=
    ((HurwitzZeta.hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin
      ((s : ℂ)/2)).1
  have he : Integrable (xiLogIntegrand s) := (integrable_comp_exp (xiMellinIntegrand s)).2 hi
  change (∫ u in Ioi (0:ℝ), xiMellinIntegrand s u) / 2 = _
  rw [← integral_comp_exp (xiMellinIntegrand s)]
  change (∫ u, xiLogIntegrand s u) / 2 = _
  have hsplit : (∫ x in Ioi (0:ℝ), xiLogIntegrand s (-x)) =
      ∫ x in Iic (0:ℝ), xiLogIntegrand s x := by
    simpa only [neg_zero] using integral_comp_neg_Ioi (0:ℝ) (xiLogIntegrand s)
  rw [← integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi he, compl_Ioi, ← hsplit]
  have scale (g : ℝ → ℂ) : (∫ u in Ioi (0:ℝ), g u) = (4:ℂ) * ∫ t in Ioi (0:ℝ), g (4*t) := by
    simpa [zero_mul, Complex.real_smul] using
      (integral_comp_mul_left_Ioi' g (0:ℝ) (by norm_num : (0:ℝ)<4)).symm
  rw [scale (xiLogIntegrand s), scale (fun u => xiLogIntegrand s (-u))]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => xiLogIntegrand_pos s t ht),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => xiLogIntegrand_neg s t ht)]
  ring

#print axioms completedRiemannZeta₀_eq_logarithmic_halves

end Nuttall
