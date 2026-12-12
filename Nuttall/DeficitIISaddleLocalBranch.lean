import Nuttall.DeficitIPhysicalEndpointChart
import Nuttall.DeficitIQuantitativeInverseChart
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitII

open Set Metric Complex Filter

open Nuttall.DeficitI
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalEndpointChart

open scoped Topology NNReal

noncomputable section

/-- Tempo §5 multiplier in the vertical coordinate t.

The existing rootFactor selects the square-root
germ with positive real value at t = 0. -/
def tempoSaddleH
    (a b u h R eps : ℝ) (t : ℂ) : ℂ :=
  Complex.I *
    (rootFactor
      ((2 * b : ℝ) : ℂ)
      (Real.sqrt (2 * b) : ℂ) t *
      phaseM u h R eps
        ((a : ℂ) + (b : ℂ) * Complex.I +
          Complex.I * t))

/-- The equation in the regular coordinate z = sqrt(t). -/
def tempoSaddleMap
    (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * H (z ^ 2)

/-- Exact derivative of the regular saddle map. -/
def tempoSaddleMapDeriv
    (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  H (z ^ 2) +
    z * (deriv H (z ^ 2) * (2 * z))

theorem tempoSaddleMap_zero (H : ℂ → ℂ) :
    tempoSaddleMap H 0 = 0 := by
  simp [tempoSaddleMap]

theorem tempoSaddleMapDeriv_zero (H : ℂ → ℂ) :
    tempoSaddleMapDeriv H 0 = H 0 := by
  simp [tempoSaddleMapDeriv]

/-- Exact limiting normalization of Tempo §5. -/
theorem tempoSaddleH_limit_value :
    tempoSaddleH 0 2 1 1 2 0 0 = 1 := by
  have hs : Real.sqrt (2 * (2 : ℝ)) = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

  have hM :
      phaseM 1 1 2 0 ((2 : ℂ) * Complex.I) =
        ((2 : ℂ) * Complex.I)⁻¹ := by
    norm_num [phaseM]

  have hA : (2 : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by norm_num) Complex.I_ne_zero

  rw [tempoSaddleH, rootFactor_zero, hs]

  rw [show
      ((0 : ℝ) : ℂ) +
        ((2 : ℝ) : ℂ) * Complex.I +
        Complex.I * 0 =
      (2 : ℂ) * Complex.I by norm_num,
    hM]

  norm_num only [Complex.ofReal_ofNat]

  calc
    Complex.I * (2 * ((2 : ℂ) * Complex.I)⁻¹) =
        ((2 : ℂ) * Complex.I) *
          ((2 : ℂ) * Complex.I)⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ hA

/-- The chosen root has the exact squared factor
required by T(A + i*z²).

The hypothesis harg keeps the logarithmic root
factor away from its zero. -/
theorem tempoSaddle_root_square
    {b : ℝ} (hb : 0 < b) (z : ℂ)
    (harg : 1 + z ^ 2 / ((2 * b : ℝ) : ℂ) ≠ 0) :
    (Complex.I * z *
      rootFactor
        ((2 * b : ℝ) : ℂ)
        (Real.sqrt (2 * b) : ℂ) (z ^ 2)) ^ 2 =
      -(z ^ 2) * (((2 * b : ℝ) : ℂ) + z ^ 2) := by

  have hc : ((2 * b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by norm_num) hb.ne')

  have hs :
      (Real.sqrt (2 * b) : ℂ) ^ 2 =
        ((2 * b : ℝ) : ℂ) := by
    exact_mod_cast
      (Real.sq_sqrt
        (show 0 ≤ 2 * b by positivity))

  have hr := rootFactor_square hc hs harg

  have hI : Complex.I ^ 2 = -1 := by
    simp [pow_two, Complex.I_mul_I]

  calc
    _ = Complex.I ^ 2 * z ^ 2 *
        (rootFactor
          ((2 * b : ℝ) : ℂ)
          (Real.sqrt (2 * b) : ℂ)
          (z ^ 2)) ^ 2 := by ring
    _ = _ := by
      rw [hr, hI]
      ring

/-- Exact translation of the physical stationary
equation into z*H(z²) = B*eps.

h4 is the local derivative identity from (4).
hT identifies the physical branch with this lift.
Neither (8) nor (9) is assumed. -/
theorem tempoSaddle_stationary_iff
    (a b u h R eps : ℝ)
    (z Tval dphi : ℂ)
    (h4 : dphi =
      Tval * phaseM u h R eps
        ((a : ℂ) + (b : ℂ) * Complex.I +
          Complex.I * z ^ 2))
    (hT : Tval =
      Complex.I * z *
        rootFactor
          ((2 * b : ℝ) : ℂ)
          (Real.sqrt (2 * b) : ℂ)
          (z ^ 2)) :
    dphi - (((2 * Real.log 2) * eps : ℝ) : ℂ) = 0 ↔
      tempoSaddleMap
        (tempoSaddleH a b u h R eps) z =
          (((2 * Real.log 2) * eps : ℝ) : ℂ) := by

  have heq :
      dphi =
        tempoSaddleMap
          (tempoSaddleH a b u h R eps) z := by
    rw [h4, hT]
    unfold tempoSaddleMap tempoSaddleH
    ring

  rw [heq, sub_eq_zero]

/-- Analyticity of the physical H germ follows
from analyticity of the actual multiplier M.

The multiplier hypothesis is explicit because
Tempo II also permits negative a. -/
theorem tempoSaddleH_analytic_zero
    (a b u h R eps : ℝ)
    (hM : AnalyticAt ℂ
      (fun ξ : ℂ =>
        phaseM u h R eps
          ((a : ℂ) + (b : ℂ) * Complex.I + ξ))
      0) :
    AnalyticAt ℂ (tempoSaddleH a b u h R eps) 0 := by

  have hrot :
      AnalyticAt ℂ
        (fun t : ℂ => Complex.I * t) 0 := by
    fun_prop

  have hm0 :
      AnalyticAt ℂ
        (fun ξ : ℂ =>
          phaseM u h R eps
            ((a : ℂ) + (b : ℂ) * Complex.I + ξ))
        (Complex.I * (0 : ℂ)) := by
    simpa only [mul_zero] using hM

  have hm := hm0.comp hrot

  change AnalyticAt ℂ
    (fun t : ℂ => phaseM u h R eps
      ((a : ℂ) + (b : ℂ) * Complex.I +
        Complex.I * t)) 0 at hm

  have hE := endpointH_analytic
    (c := ((2 * b : ℝ) : ℂ))
    (B₀ := (Real.sqrt (2 * b) : ℂ))
    hm

  have hconst :
      AnalyticAt ℂ
        (fun _ : ℂ => Complex.I) 0 :=
    analyticAt_const

  exact hconst.mul hE

theorem tempoSaddleMap_analytic
    {H : ℂ → ℂ} {z : ℂ}
    (hH : AnalyticAt ℂ H (z ^ 2)) :
    AnalyticAt ℂ (tempoSaddleMap H) z := by

  have hp :
      AnalyticAt ℂ (fun w : ℂ => w ^ 2) z := by
    fun_prop

  have hc : AnalyticAt ℂ (fun w : ℂ => H (w ^ 2)) z :=
    hH.comp (f := fun w : ℂ => w ^ 2) hp

  have hid :
      AnalyticAt ℂ (fun w : ℂ => w) z :=
    analyticAt_id

  exact hid.mul hc

theorem tempoSaddleMap_hasDerivAt
    {H : ℂ → ℂ} {z : ℂ}
    (hH : AnalyticAt ℂ H (z ^ 2)) :
    HasDerivAt (tempoSaddleMap H)
      (tempoSaddleMapDeriv H z) z := by

  have hp :
      HasDerivAt (fun w : ℂ => w ^ 2)
        (2 * z) z := by
    simpa using hasDerivAt_pow 2 z

  have hc :=
    hH.differentiableAt.hasDerivAt.comp z hp

  have hm := (hasDerivAt_id' z).mul hc

  change HasDerivAt
    (fun w : ℂ => w * H (w ^ 2))
    (1 * H (z ^ 2) +
      z * (deriv H (z ^ 2) * (2 * z))) z at hm

  change HasDerivAt (fun w : ℂ => w * H (w ^ 2))
    (tempoSaddleMapDeriv H z) z
  simpa only [tempoSaddleMapDeriv, one_mul] using hm

/-- Qualitative analytic small branch at each fixed
parameter value. Reuses the existing I.§6 inverse. -/
theorem tempoSaddle_local_inverse
    (H : ℂ → ℂ)
    (hH : AnalyticAt ℂ H 0)
    (h0 : H 0 ≠ 0) :
    ∃ Z : ℂ → ℂ,
      AnalyticAt ℂ Z 0 ∧
      Z 0 = 0 ∧
      HasDerivAt Z (H 0)⁻¹ 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ),
        Z (tempoSaddleMap H z) = z) ∧
      (∀ᶠ w in 𝓝 (0 : ℂ),
        tempoSaddleMap H (Z w) = w) := by

  have ha :
      AnalyticAt ℂ (tempoSaddleMap H) 0 :=
    tempoSaddleMap_analytic
      (by simpa using hH)

  have hd :
      HasDerivAt (tempoSaddleMap H) (H 0) 0 := by
    have hh := tempoSaddleMap_hasDerivAt
      (H := H) (z := 0)
      (by simpa using hH)
    simpa only [tempoSaddleMapDeriv_zero] using hh

  exact analytic_inverse_at_zero ha
    (tempoSaddleMap_zero H) hd h0

end

end Nuttall.DeficitII
