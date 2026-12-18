import Nuttall.DeficitIINearRingGeometry
import Nuttall.DeficitIIExteriorLiteralDerivative
import Nuttall.DeficitIISaddleSecondDerivative
import Nuttall.DeficitIISaddleTransitionHessian
import Nuttall.DeficitIISaddlePhysicalRadialEstimates
import Nuttall.DeficitIISaddlePhysicalCenterError
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Topology

noncomputable section

def c40Hessian (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  c17HessianNumerator H (z^2)/(2*I*z)

/-- Exact second derivative at the actual
upper lift.

The first derivative is supplied by C22.
The local sheet identity is PROVED here,
not assumed from a pointwise equality. -/
theorem c40_literal_second_at_lift
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (r : ℝ)
    (α z : ℂ)

    (hr : 0 < r)
    (hr1 : r ≤ 1)

    (disk :
      C18Disk S.a S.b S.u S.h S.R
        lam e r α)

    (hz : z ∈ ball (0:ℂ) r)
    (hzre : 0 < z.re)

    (hx : S.a < (c18W S.a S.b z).re)
    (hy : S.b < (c18W S.a S.b z).im) :

    let φ :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ

    let H :=
      tempoSaddleH S.a S.b S.u S.h S.R e

    (∀ w : ℂ, S.b < w.im →
      HasDerivAt φ
        (curvedRoot S.a S.b χ w *
          phaseM S.u S.h S.R e w) w) →

    AnalyticAt ℂ φ (c18W S.a S.b z) →

    HasDerivAt (deriv φ)
      (c40Hessian H z)
      (c18W S.a S.b z) := by

  intro φ H hRate hAna

  have hz0 : z ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hzre
    exact (lt_irrefl _) hzre

  have hr2 : r^2 ≤ r := by
    nlinarith only [
      mul_nonneg hr.le
        (sub_nonneg.mpr hr1)]

  have hSqMem {v : ℂ}
      (hv : v ∈ ball (0:ℂ) r) :
      v^2 ∈ ball (0:ℂ) r := by

    rw [mem_ball,dist_zero_right] at hv ⊢
    rw [norm_pow]

    exact
      ((sq_lt_sq₀
        (norm_nonneg v) hr.le).mpr hv
      ).trans_le hr2

  have hLocal (v : ℂ) :
      c18LocalT S.a S.b
        (c18W S.a S.b v) = v^2 := by

    unfold c18LocalT c18W

    rw [show cartPoint S.a S.b+I*v^2-
      cartPoint S.a S.b = I*v^2 by ring]

    rw [← mul_assoc]

    rw [show -I*I = 1 by
      rw [neg_mul,← pow_two,
        Complex.I_sq,neg_neg]]

    simp

  have hWc : Continuous (c18W S.a S.b) := by
    unfold c18W
    fun_prop

  have hPos :
      {v : ℂ | 0 < v.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const
      Complex.continuous_re).mem_nhds hzre

  have hRight :
      {v : ℂ |
        S.a < (c18W S.a S.b v).re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp hWc)
    ).mem_nhds hx

  have hAbove :
      {v : ℂ |
        S.b < (c18W S.a S.b v).im} ∈ 𝓝 z :=
    (isOpen_lt continuous_const
      (Complex.continuous_im.comp hWc)
    ).mem_nhds hy

  -- This is the missing neighborhood
  -- identity required by D13e.
  have hEq :
      ∀ᶠ v in 𝓝 z,

        deriv φ
          (cartPoint S.a S.b+I*v^2) =

        tempoSaddleMap H v-0 := by

    filter_upwards [
      isOpen_ball.mem_nhds hz,
      hPos,hRight,hAbove]
      with v hv hvre hvx hvy

    let w := c18W S.a S.b v

    have hsector :
        |(c18Factor S.b
          (c18LocalT S.a S.b w)).im| <
        (c18Factor S.b
          (c18LocalT S.a S.b w)).re := by

      change
        |(c18Factor S.b
          (c18LocalT S.a S.b
            (c18W S.a S.b v))).im| < _

      rw [hLocal]

      exact disk.factor_sector _ (hSqMem hv)

    obtain ⟨hSq,hRe,_,_,_,hRoot⟩ :=
      c18_actual_lift_receipt
        S.a S.b χ w S.b_pos
        hvx hvy.le hsector

    have hLift :
        c18ActualLift S.a S.b χ w = v :=
      c12_positive_square_unique
        _ _ hRe hvre
        (hSq.trans (hLocal v))

    rw [hLift] at hRoot

    change deriv φ w =
      tempoSaddleMap H v-0

    rw [(hRate w hvy).deriv,
      ← hRoot,sub_zero]

    unfold tempoSaddleMap H
      tempoSaddleH c18T
      c18Factor w c18W cartPoint

    ring

  have hD :
      HasDerivAt (deriv φ)
        (deriv (deriv φ) (c18W S.a S.b z))
        (c18W S.a S.b z) :=
    hAna.deriv.differentiableAt.hasDerivAt

  have hFormula :=
    tempoSaddle_second_derivative
      H (deriv φ)
      (cartPoint S.a S.b)
      z 0
      (deriv (deriv φ) (c18W S.a S.b z))
      hz0
      (disk.multiplier _ (hSqMem hz))
      hD hEq

  change
    deriv (deriv φ) (c18W S.a S.b z) =
      c40Hessian H z at hFormula

  rw [hFormula] at hD
  exact hD

/-- D31's joint Lipschitz estimate controls
the derivative on a fixed physical slice.

The two joint-ball memberships are supplied
by D25, with auxiliary size parameter K. -/
theorem c40_joint_H_caps
    {e lam ρ N : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)

    (hN : 0 ≤ N)

    (hLip :
      ∀ x ∈ ball tempoJointBase ρ,
      ∀ y ∈ ball tempoJointBase ρ,
        ‖tempoJointH x-tempoJointH y‖ ≤
          N*dist x y)

    (hCenter :
      (c18Params S.a S.b S.u S.h S.R e,
        (0:ℂ)) ∈ ball tempoJointBase ρ)

    (hPoint :
      (c18Params S.a S.b S.u S.h S.R e,
        z^2) ∈ ball tempoJointBase ρ) :

    let H :=
      tempoSaddleH S.a S.b S.u S.h S.R e

    ‖H (z^2)-H 0‖ ≤ N*‖z^2‖ ∧
    ‖deriv H (z^2)‖ ≤ N := by

  intro H

  let p :=
    c18Params S.a S.b S.u S.h S.R e

  have hLiteral (t : ℂ) :
      tempoJointH (p,t) = H t :=
    tempoJointH_literal
      S.a S.b S.u S.h S.R e t

  have hdist (v t : ℂ) :
      dist (p,v) (p,t) = ‖v-t‖ := by

    rw [Prod.dist_eq,dist_self,
      dist_eq_norm,
      max_eq_right (norm_nonneg _)]

  have hDiff :=
    hLip (p,z^2) hPoint (p,0) hCenter

  rw [hLiteral,hLiteral,hdist,sub_zero] at hDiff

  refine ⟨hDiff,?_⟩

  have hc :
      Continuous (fun t : ℂ => (p,t)) := by
    fun_prop

  have hNear :
      {t : ℂ |
        (p,t) ∈ ball tempoJointBase ρ}
          ∈ 𝓝 (z^2) :=
    (isOpen_ball.preimage hc).mem_nhds hPoint

  apply norm_deriv_le_of_lip' hN

  filter_upwards [hNear] with t ht

  have E :=
    hLip (p,t) ht (p,z^2) hPoint

  rw [hLiteral,hLiteral,hdist] at E

  exact E

/-- Uniform positive real Hessian for
the actual upper lift.

D25 puts the points in the joint D31 ball.
D30 supplies the imaginary central error.
D31 supplies the central and radial bounds.
C17 supplies the Hessian positivity. -/
theorem c40_physical_hessian_positive
    {e lam A K C N ρ : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)

    (he : 0 < e)
    (he1 : e ≤ 1)
    (hA : 0 ≤ A)
    (hK : 0 < K)
    (hC : 0 ≤ C)
    (hN : 0 ≤ N)

    (ha : |S.a| ≤ A*e^3)

    (hz : ‖z‖ ≤ K*e)
    (hzre : 0 < z.re)
    (hzim : z.im ≤ 0)
    (hzsector : |z.im| ≤ z.re)

    (hSize :
      d25JointSize K A*e < min ρ 1)

    (hD30 :
      d30GeomSize A*e ≤ 1/6)

    (hLip :
      ∀ x ∈ ball tempoJointBase ρ,
      ∀ y ∈ ball tempoJointBase ρ,
        ‖tempoJointH x-tempoJointH y‖ ≤
          N*dist x y)

    -- The central estimate from D31,
    -- with auxiliary B := K.
    (hCenter :
      ‖tempoSaddleH
        S.a S.b S.u S.h S.R e 0-1‖ ≤ C*e)

    (hSmallRe :
      C*e+3*N*K^2*e^2 ≤ 1)

    (hSmallIm :
      (d30ImagBudget A+3*N*K^2)*e ≤ 1/2) :

    let H :=
      tempoSaddleH S.a S.b S.u S.h S.R e

    1/(8*K) ≤ (c40Hessian H z).re := by

  intro H

  have hSizeZ :
      (7/16:ℝ)*‖z‖ ≤
        ‖((K*e:ℝ):ℂ)‖ := by

    rw [Complex.norm_of_nonneg
      (mul_nonneg hK.le he.le)]

    linarith only [hz,norm_nonneg z]

  have hZero :
      (7/16:ℝ)*‖(0:ℂ)‖ ≤
        ‖((K*e:ℝ):ℂ)‖ := by
    simpa only [norm_zero, mul_zero] using (norm_nonneg (((K*e:ℝ):ℂ)))

  have hPoint :=
    (d25_physical_joint_ball
      (B := K) (C := A)
      (r := ρ) (z := z)
      S hK.le he.le he1 hA ha
      hSizeZ hSize).2

  have hCenterBall :=
    (d25_physical_joint_ball
      (B := K) (C := A)
      (r := ρ) (z := (0:ℂ))
      S hK.le he.le he1 hA ha
      hZero hSize).1

  obtain ⟨hLocal,hDeriv⟩ :=
    c40_joint_H_caps
      S z hN hLip hCenterBall hPoint

  have hIm :=
    d30_physical_center_im_error
      S he.le he1 hA ha hD30

  have hD : 0 ≤ d30ImagBudget A := by

    by_contra! Hneg

    have H₁ :=
      mul_neg_of_neg_of_pos
        Hneg (pow_pos he 2)

    have H₂ :=
      (abs_nonneg _).trans hIm

    linarith only [H₁,H₂]

  have hNormSq : ‖z^2‖ ≤ K^2*e^2 := by

    rw [norm_pow]

    calc
      _ ≤ (K*e)^2 :=
        pow_le_pow_left₀
          (norm_nonneg z) hz 2
      _ = _ := by ring

  obtain ⟨hJre,hJim⟩ :=
    c17_multiplier_signs
      H (z^2)
      e K N C (d30ImagBudget A)
      he hK.le hN hC hD
      hNormSq hLocal hDeriv
      hCenter hIm
      hSmallRe hSmallIm

  -- C17 uses the scaled lift ζ = z/e.
  let ζ : ℂ := ((1/e:ℝ):ℂ)*z

  have hζre : ζ.re = z.re/e := by

    simp only [
      ζ,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]

    ring

  have hζim : ζ.im = z.im/e := by

    simp only [
      ζ,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero]

    ring

  have hζR : 0 < ζ.re := by
    rw [hζre]
    exact div_pos hzre he

  have hζI : ζ.im ≤ 0 := by
    rw [hζim]
    exact div_nonpos_of_nonpos_of_nonneg
      hzim he.le

  have hζS : |ζ.im| ≤ ζ.re := by

    rw [hζim,hζre,abs_div,abs_of_pos he]

    exact div_le_div_of_nonneg_right
      hzsector he.le

  have hζK : ζ.re ≤ K := by

    rw [hζre]

    exact (div_le_iff₀ he).mpr
      ((Complex.re_le_norm z).trans hz)

  have hScaled : (e:ℂ)*ζ = z := by

    unfold ζ
    rw [← mul_assoc,← Complex.ofReal_mul]

    rw [show e*(1/e)=1 by
      field_simp [he.ne']]

    simp

  have hDen :
      2*I*(e:ℂ)*ζ = 2*I*z := by
    rw [mul_assoc,hScaled]

  exact c17_hessian_positive
    (c17HessianNumerator H (z^2))
    ζ (c40Hessian H z)
    e K he hK
    hζR hζI hζS hζK
    hJre hJim
    (by unfold c40Hessian; rw [hDen])

end
end Nuttall.DeficitII
