import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

namespace Nuttall

open Complex

/-- The angular phase based at w. The additive constant in the local
logarithm has no effect on its derivatives. -/
noncomputable def phiOscillationAngularPhase (a w v : ℂ) : ℂ :=
  -a * exp (w * exp (I*v)) - I*v

private theorem hasDerivAt_rotatedPoint (w v : ℂ) :
    HasDerivAt (fun v => w * exp (I*v)) ((w * exp (I*v))*I) v := by
  have hI : HasDerivAt (fun v : ℂ => I*v) I v := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul I
  have hv := ((hasDerivAt_exp (I*v)).comp v hI).const_mul w
  simpa only [Function.comp_apply, mul_assoc] using hv

private theorem deriv_phiOscillationAngularPhase (a w v : ℂ) :
    deriv (phiOscillationAngularPhase a w) v =
      (-a*I) * ((w*exp (I*v))*exp (w*exp (I*v))) - I := by
  have hI : HasDerivAt (fun v : ℂ => I*v) I v := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul I
  have hg := hasDerivAt_rotatedPoint w v
  have hexp := (hasDerivAt_exp (w * exp (I*v))).comp v hg
  have hd : HasDerivAt (fun u : ℂ => -a * exp (w * exp (I*u)) - I*u) _ v :=
    (hexp.const_mul (-a)).sub hI
  unfold phiOscillationAngularPhase
  rw [hd.deriv]
  ring

/-- At a saddle with a*w*exp(w) = −1 the angular phase has vanishing
first derivative and the exact second derivative −(1+w). -/
theorem phiOscillationAngularPhase_derivatives_at_saddle {a w : ℂ}
    (h : a*w*exp w = -1) :
    deriv (phiOscillationAngularPhase a w) 0 = 0 ∧
      deriv (deriv (phiOscillationAngularPhase a w)) 0 = -(1+w) := by
  constructor
  · rw [deriv_phiOscillationAngularPhase]
    simp only [mul_zero, exp_zero, mul_one]
    linear_combination (-I) * h
  · rw [funext (deriv_phiOscillationAngularPhase a w)]
    have hg := hasDerivAt_rotatedPoint w 0
    have hexp := (hasDerivAt_exp (w * exp (I*0))).comp 0 hg
    have hd : HasDerivAt (fun u : ℂ =>
        (-a*I) * ((w*exp (I*u))*exp (w*exp (I*u))) - I) _ 0 :=
      ((hg.mul hexp).const_mul (-a*I)).sub_const I
    rw [hd.deriv]
    simp only [Function.comp_apply, mul_zero, exp_zero, mul_one]
    have hI : I*I = -1 := Complex.I_mul_I
    linear_combination (1+w)*h - (a*w*exp w*(1+w))*hI

#print axioms phiOscillationAngularPhase_derivatives_at_saddle

end Nuttall
