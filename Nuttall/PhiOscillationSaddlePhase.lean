import Nuttall.PhiOscillationSaddleBranch
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.LinearCombination

namespace Nuttall

open Complex Filter
open scoped Topology

/-- The complex value of the exponent at a nonzero saddle on the principal log branch. -/
noncomputable def phiOscillationSaddleValue (w : ℂ → ℂ) (x : ℂ) : ℂ :=
  (w x)⁻¹ - log (w x)

/-- Differentiating the local saddle equation gives the derivative
of its phase value as the inverse saddle point. -/
theorem eventually_deriv_phiOscillationSaddleValue {w : ℂ → ℂ} {C : ℂ}
    (ha : AnalyticAt ℂ w 0) (hslit : w 0 ∈ slitPlane)
    (he : ∀ᶠ x : ℂ in 𝓝 0, w x*exp (w x) = C*exp (-x)) :
    (deriv (phiOscillationSaddleValue w)) =ᶠ[𝓝 0] fun x => (w x)⁻¹ := by
  have hs : ∀ᶠ x : ℂ in 𝓝 0, w x ∈ slitPlane :=
    ha.continuousAt.eventually (isOpen_slitPlane.mem_nhds hslit)
  have he' : ∀ᶠ x : ℂ in 𝓝 0,
      (fun z => w z*exp (w z)) =ᶠ[𝓝 x] (fun z => C*exp (-z)) :=
    eventually_eventually_nhds.2 he
  filter_upwards [ha.eventually_analyticAt, hs, he'] with x hx hxslit hxe
  let d := deriv w x
  have hd : HasDerivAt w d x := hx.differentiableAt.hasDerivAt
  have hn : w x ≠ 0 := slitPlane_ne_zero hxslit
  have hL : HasDerivAt (fun z => w z*exp (w z))
      (d*exp (w x)+w x*(exp (w x)*d)) x :=
    hd.mul ((hasDerivAt_exp (w x)).comp x hd)
  have hR : HasDerivAt (fun z => C*exp (-z)) (-(C*exp (-x))) x := by
    have h := ((hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).const_mul C
    simpa only [Function.comp_apply, id_eq, mul_neg, mul_one] using h
  have hc := hxe.deriv_eq
  rw [hL.deriv, hR.deriv, ← hxe.eq_of_nhds] at hc
  have hdw : (1+w x)*d = -w x := by
    apply mul_right_cancel₀ (exp_ne_zero (w x))
    linear_combination hc
  have hp : HasDerivAt (phiOscillationSaddleValue w)
      (-(w x ^ 2)⁻¹*d - (w x)⁻¹*d) x :=
    ((hasDerivAt_inv hn).comp x hd).sub ((hasDerivAt_log hxslit).comp x hd)
  rw [hp.deriv]
  field_simp
  linear_combination -hdw

/-- The exact first two derivatives at the base point before specializing
the upper saddle to iπ/2. -/
theorem phiOscillationSaddleValue_derivatives_at_zero {w : ℂ → ℂ} {C : ℂ}
    (ha : AnalyticAt ℂ w 0) (hslit : w 0 ∈ slitPlane) (h₁ : 1+w 0 ≠ 0)
    (he : ∀ᶠ x : ℂ in 𝓝 0, w x*exp (w x) = C*exp (-x))
    (hd : HasDerivAt w (-(w 0)/(1+w 0)) 0) :
    deriv (phiOscillationSaddleValue w) 0 = (w 0)⁻¹ ∧
      deriv (deriv (phiOscillationSaddleValue w)) 0 =
        ((w 0)*(1+w 0))⁻¹ := by
  have h := eventually_deriv_phiOscillationSaddleValue ha hslit he
  refine ⟨h.eq_of_nhds, ?_⟩
  have hn : w 0 ≠ 0 := slitPlane_ne_zero hslit
  have hinv : HasDerivAt (fun x => (w x)⁻¹) _ 0 := (hasDerivAt_inv hn).comp 0 hd
  rw [h.deriv_eq, hinv.deriv]
  field_simp

#print axioms eventually_deriv_phiOscillationSaddleValue
#print axioms phiOscillationSaddleValue_derivatives_at_zero

end Nuttall
