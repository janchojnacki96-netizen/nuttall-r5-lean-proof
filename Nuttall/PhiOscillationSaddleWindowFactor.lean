import Nuttall.PhiOscillationAngularFactor
import Nuttall.PhiOscillationSaddlePhase

namespace Nuttall

open Complex MeasureTheory

/-- Rotating the angular coordinate to the saddle yields its centered phase
and extracts the exact complex factor from the Cauchy integral. -/
theorem phiOscillation_angular_window_factor {k : ℕ} {a w : ℂ} (δ : ℝ)
    (hk : k ≠ 0) (hs : a*w*exp w = -1) :
    (∫ θ in w.arg-δ..w.arg+δ,
      phiOscillationIntegrand ((k:ℂ)*a) (circleMap 0 ‖w‖ θ) / (circleMap 0 ‖w‖ θ)^k) =
      ((k:ℂ)^2*exp ((k:ℂ)*(1/w-log w))) *
        (∫ v in -δ..δ, phiOscillationSaddleAmplitude (k:ℝ) a w v *
          exp ((k:ℂ)*(phiOscillationAngularPhase a w (v:ℂ)-phiOscillationAngularPhase a w 0))) := by
  have hw : w ≠ 0 := by
    intro hw
    simp [hw] at hs
  let f (θ : ℝ) :=
    phiOscillationIntegrand ((k:ℂ)*a) (circleMap 0 ‖w‖ θ) / (circleMap 0 ‖w‖ θ)^k
  have hrotate (v : ℝ) : circleMap 0 ‖w‖ (v+w.arg) = w*exp (I*(v:ℂ)) := by
    rw [circleMap_zero, Complex.ofReal_add, add_mul, add_comm, exp_add, ← mul_assoc,
      norm_mul_exp_arg_mul_I, mul_comm (v:ℂ) I]
  have hphase : phiOscillationAngularPhase a w 0 = 1/w := by
    simp only [phiOscillationAngularPhase, mul_zero, exp_zero, mul_one, sub_zero]
    apply (eq_div_iff hw).2
    convert congrArg Neg.neg hs using 1
    · ring
    · simp
  have hconst : ((k:ℂ)^2 * exp ((k:ℂ)*phiOscillationAngularPhase a w 0))/w^k =
      (k:ℂ)^2*exp ((k:ℂ)*(1/w-log w)) := by
    have hp : exp ((k:ℂ)*log w) = w^k := by rw [exp_nat_mul, exp_log hw]
    rw [hphase, mul_sub, sub_eq_add_neg, exp_add, exp_neg, hp, div_eq_mul_inv, mul_assoc]
  have hshift : (∫ v in -δ..δ, f (v+w.arg)) = ∫ θ in w.arg-δ..w.arg+δ, f θ := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  change (∫ θ in w.arg-δ..w.arg+δ, f θ) = _
  rw [← hshift, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  simp only [f, hrotate]
  rw [phiOscillation_angular_integrand_factor k a w v hk hw, hconst]

#print axioms phiOscillation_angular_window_factor

end Nuttall
