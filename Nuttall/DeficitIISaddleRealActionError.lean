import Nuttall.DeficitIISaddleJointRadial
import Nuttall.DeficitIISaddlePhysicalPhaseReceipt
import Nuttall.DeficitIISaddleExpansion
import Nuttall.DeficitIISaddleCenterStability
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped Topology

noncomputable section

def d20JointCorrection (x : TempoJointSpace) : ℂ :=
  tempoJointJ1 x-(2/3 : ℂ)*tempoJointH1 x

/-- A common physical neighborhood for the
two exact radial factorizations and their
regular remainder coefficient. -/
theorem d20_joint_action_data :
    ∃ r > 0, ∃ M0 > 0,
      ∀ x ∈ ball tempoJointBase r,
        tempoJointH x =
          tempoJointH (x.1,0)+x.2*tempoJointH1 x ∧
        tempoJointJ x =
          (2/3 : ℂ)*tempoJointH (x.1,0)+
            x.2*tempoJointJ1 x ∧
        ‖d20JointCorrection x‖ ≤ M0 := by

  let M0 := ‖d20JointCorrection tempoJointBase‖+1

  have hM : 0 < M0 := by
    unfold M0
    positivity

  have hC :
      AnalyticAt ℂ d20JointCorrection tempoJointBase := by
    unfold d20JointCorrection
    exact tempoJointJ1_analytic.sub
      (analyticAt_const.mul tempoJointH1_analytic)

  have hbound :
      ∀ᶠ x in 𝓝 tempoJointBase,
        ‖d20JointCorrection x‖ < M0 :=
    Filter.Tendsto.eventually_lt_const
      (show ‖d20JointCorrection tempoJointBase‖ < M0
        by unfold M0; linarith)
      hC.continuousAt.norm

  obtain ⟨r,hr,hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (tempoJointH_factor.and
        (tempoJointJ_factor.and hbound))

  refine ⟨r,hr,M0,hM,?_⟩

  intro x hx

  obtain ⟨hH,hJ,hM'⟩ := hball x hx

  exact ⟨hH,hJ,hM'.le⟩

/-- Fifth-order real action error.

The action is the literal C18 phase on the
actual curved-root lift. Its additive period
is retained and removed only by taking Re.

No amplitude-zero hypothesis is used. -/
theorem d20_physical_real_action_error
    {a b u h R lam e r B K M C D M0 : ℝ}
    {α w : ℂ} {χ : ℝ → ℝ}
    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hα : α^2 = I)
    (hu : 0 < u)
    (hh : 0 < h)
    (hb : 0 < b)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hsolve :
      2/R = 1+e*(Real.log u+1-
        (9/4-2*Real.log 2)))
    (disk : C18Disk a b u h R lam e r α)
    (hx : a < w.re)
    (hy : b ≤ w.im)
    (hsmall : ‖w-cartPoint a b‖ < r^2)
    (hB : 0 ≤ B)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hK : 0 ≤ K)
    (hM : 0 ≤ M)
    (hC : 0 ≤ C)
    (hD : 0 ≤ D)
    (hM0 : 0 ≤ M0) :

    let z := c18ActualLift a b χ w
    let H := tempoSaddleH a b u h R e
    let x := (c18Params a b u h R e,z^2)

    ‖z‖ ≤ K*e →

    ‖H 0-1‖ ≤ C*e →

    |(H 0).im-e| ≤ D*e^2 →

    ‖H (z^2)-H 0‖ ≤ M*‖z^2‖ →

    z*H (z^2) = ((B*e : ℝ) : ℂ) →

    tempoJointH x =
      tempoJointH (x.1,0)+x.2*tempoJointH1 x →

    tempoJointJ x =
      (2/3 : ℂ)*tempoJointH (x.1,0)+
        x.2*tempoJointJ1 x →

    ‖d20JointCorrection x‖ ≤ M0 →

    |(c18LiteralPhi a b u h R lam e χ w -
        ((B*e : ℝ) : ℂ)*w).re +
          B*e*(a+(2/3)*B^2*e^3)| ≤
      (M0*K^5+
        (B/3)*tempoSaddleImagBudget
          B K (M*K^3) C D)*e^5 := by

  intro z H x hz hnear him hlocal hstation
    hHfactor hJfactor hcoef

  -- Obtain the actual selected root and phase
  -- from the already proved C18 receipt.

  have receipt :=
    c18_literal_point a b u h R lam e r α χ w
      hr hr1 hα hu hh hb ha hb2 hsolve disk
      hx hy hsmall

  obtain ⟨_,_,_,_,hzsq,_,hphi⟩ := receipt

  have hW : w = cartPoint a b+I*z^2 := by

    rw [show z^2 = c18LocalT a b w from hzsq]

    unfold c18LocalT

    rw [← mul_assoc]

    have hI : I*(-I) = 1 := by
      rw [mul_neg,← pow_two,Complex.I_sq,neg_neg]

    rw [hI,one_mul]
    ring

  have hHlit :
      tempoJointH x = H (z^2) :=
    tempoJointH_literal a b u h R e (z^2)

  have hJlit :
      tempoJointJ x = radialJ H (z^2) := by

    change
      radialJ
        (fun t => tempoJointH
          (c18Params a b u h R e,t))
        (z^2) = _

    have Hfun :
        (fun t => tempoJointH
          (c18Params a b u h R e,t)) = H :=
      funext (tempoJointH_literal a b u h R e)

    rw [Hfun]

  -- Exact cancellation of H(0).
  -- No inverse multiplier expansion is needed.

  have hJminus :
      tempoJointJ x-(2/3 : ℂ)*H (z^2) =
        z^2*d20JointCorrection x := by

    rw [← hHlit,hJfactor,hHfactor]

    unfold d20JointCorrection

    change
      (2/3 : ℂ)*tempoJointH (x.1,0)+
        z^2*tempoJointJ1 x -
        (2/3 : ℂ)*
          (tempoJointH (x.1,0)+
            z^2*tempoJointH1 x) =
        z^2*(tempoJointJ1 x -
          (2/3 : ℂ)*tempoJointH1 x)

    ring

  let c : ℂ := ((B*e : ℝ) : ℂ)

  let S : ℂ :=
    c18LiteralPhi a b u h R lam e χ w-c*w

  have hstat : c = z*H (z^2) :=
    hstation.symm

  -- Exact fifth-order action identity, including
  -- the literal C18 period.

  have hAction :
      S+c*cartPoint a b+I*(c*z^2/3) -
        c18Period lam =
          I*z^5*d20JointCorrection x := by

    calc
      _ = I*z^3*
          (tempoJointJ x-(2/3 : ℂ)*H (z^2)) := by

        unfold S

        rw [show
          c18LiteralPhi a b u h R lam e χ w =
            I*z^3*radialJ H (z^2)+
              c18Period lam from hphi]

        rw [← hJlit,hW,hstat]
        ring

      _ = _ := by
        rw [hJminus]
        ring

  -- Take real parts only after the literal
  -- identity has been established.

  have hcA : (c*cartPoint a b).re = B*e*a := by
    simp [c,Complex.mul_re]

  have hcZ :
      (I*(c*z^2/3)).re =
        -(B*e/3)*(z^2).im := by

    rw [Complex.I_mul_re,
      show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_im]

    simp [c,Complex.mul_im] <;> ring

  have hReal :
      S.re+B*e*a-(B*e/3)*(z^2).im =
        (I*z^5*d20JointCorrection x).re := by

    have T := congrArg Complex.re hAction

    simp only [Complex.sub_re,
      Complex.add_re,hcA,hcZ,
      c18_period_real,sub_zero] at T

    linarith only [T]

  have hRemainder :
      |S.re+B*e*a-(B*e/3)*(z^2).im| ≤
        M0*K^5*e^5 := by

    rw [hReal]

    calc
      _ ≤ ‖I*z^5*d20JointCorrection x‖ :=
        Complex.abs_re_le_norm _

      _ = ‖z‖^5*‖d20JointCorrection x‖ := by
        simp [norm_mul,norm_pow]

      _ ≤ (K*e)^5*M0 :=
        mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg z) hz 5)
          hcoef
          (norm_nonneg _)
          (by positivity)

      _ = _ := by ring

  -- D10 already proves the correct imaginary
  -- cubic coefficient in the saddle displacement.

  have hIm :=
    tempoSaddle_im_square_expansion H
      hB he he1 hK hM hC hD
      hz hlocal hnear him hstation

  let E4 :=
    tempoSaddleImagBudget B K (M*K^3) C D

  change |(z^2).im+2*B^2*e^3| ≤
    E4*e^4 at hIm

  have hscale : 0 ≤ B*e/3 := by positivity

  change
    |S.re+B*e*(a+(2/3)*B^2*e^3)| ≤
      (M0*K^5+(B/3)*E4)*e^5

  rw [show
    S.re+B*e*(a+(2/3)*B^2*e^3) =
      (S.re+B*e*a-(B*e/3)*(z^2).im) +
      (B*e/3)*((z^2).im+2*B^2*e^3)
        by ring]

  calc
    _ ≤
        |S.re+B*e*a-(B*e/3)*(z^2).im| +
        |(B*e/3)*((z^2).im+2*B^2*e^3)| :=
      abs_add_le _ _

    _ ≤ M0*K^5*e^5+(B*e/3)*(E4*e^4) := by

      rw [abs_mul,abs_of_nonneg hscale]

      exact add_le_add hRemainder
        (mul_le_mul_of_nonneg_left hIm hscale)

    _ = _ := by ring

end
end Nuttall.DeficitII
