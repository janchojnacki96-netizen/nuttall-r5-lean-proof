import Nuttall.PhiOscillationAmplitude

namespace Nuttall

open Complex

/-- The local angular integrand is exactly the normalized amplitude times
the centered phase and the constant value factored out at the saddle. -/
theorem phiOscillation_angular_integrand_factor (k : ℕ) (a w : ℂ) (v : ℝ)
    (hk : k ≠ 0) (hw : w ≠ 0) :
    phiOscillationIntegrand ((k:ℂ)*a) (w*exp (I*(v:ℂ))) /
        (w*exp (I*(v:ℂ)))^k =
      (((k:ℂ)^2 * exp ((k:ℂ)*phiOscillationAngularPhase a w 0))/w^k) *
        (phiOscillationSaddleAmplitude (k:ℝ) a w v *
          exp ((k:ℂ)*(phiOscillationAngularPhase a w (v:ℂ)-
            phiOscillationAngularPhase a w 0))) := by
  let u := w*exp (I*(v:ℂ))
  have hkn : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hphase : (k:ℂ)*phiOscillationAngularPhase a w 0 +
      (k:ℂ)*(phiOscillationAngularPhase a w (v:ℂ)-phiOscillationAngularPhase a w 0) =
        -((k:ℂ)*a*exp u)-(k:ℂ)*(I*(v:ℂ)) := by
    unfold phiOscillationAngularPhase u
    ring
  have hexp : exp ((k:ℂ)*phiOscillationAngularPhase a w 0) *
      exp ((k:ℂ)*(phiOscillationAngularPhase a w (v:ℂ)-phiOscillationAngularPhase a w 0)) =
      exp (-((k:ℂ)*a*exp u)) / exp (I*(v:ℂ))^k := by
    rw [← exp_add, hphase, sub_eq_add_neg, exp_add, exp_neg, exp_neg, exp_nat_mul, div_eq_mul_inv]
  have hamp : ((k:ℂ)^2)*phiOscillationSaddleAmplitude (k:ℝ) a w v =
      2*((k:ℂ)*a)^2*exp (9*u/4)-3*((k:ℂ)*a)*exp (5*u/4) := by
    unfold phiOscillationSaddleAmplitude u
    rw [Complex.ofReal_natCast]
    field_simp
  rw [phiOscillationIntegrand, mul_pow]
  change _ = (((k:ℂ)^2 * exp ((k:ℂ)*phiOscillationAngularPhase a w 0))/w^k) *
    (phiOscillationSaddleAmplitude (k:ℝ) a w v *
      exp ((k:ℂ)*(phiOscillationAngularPhase a w (v:ℂ)-phiOscillationAngularPhase a w 0)))
  let M := phiOscillationSaddleAmplitude (k:ℝ) a w v
  let P := exp ((k:ℂ)*phiOscillationAngularPhase a w 0)
  let E := exp ((k:ℂ)*(phiOscillationAngularPhase a w (v:ℂ)-phiOscillationAngularPhase a w 0))
  change _ = (((k:ℂ)^2 * P)/w^k) * (M*E)
  have hfactor : (((k:ℂ)^2 * P)/w^k) * (M*E) =
      (((k:ℂ)^2)*M)*(P*E)/w^k := by ring
  rw [hfactor, show ((k:ℂ)^2)*M = _ from hamp, show P*E = _ from hexp]
  dsimp only [u]
  field_simp [hw, Complex.exp_ne_zero]
  ring

#print axioms phiOscillation_angular_integrand_factor

end Nuttall
