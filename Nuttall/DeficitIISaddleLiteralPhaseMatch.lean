import Nuttall.DeficitIISaddleCommonPhase
import Nuttall.DeficitIISaddlePhasePeriod
import Nuttall.DeficitIISaddleJointMultiplier
import Nuttall.DeficitIISaddleActionLift
import Nuttall.DeficitIISaddleSecondDerivative
import Nuttall.DeficitIILiteralWindowTransport
import Nuttall.DeficitIPhysicalTipCurvedRootLift
import Nuttall.DeficitIMellinActualLevelParity
import Nuttall.DeficitIISaddleGaussian
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.EndpointPhaseFTC
open Nuttall.DeficitI.LowerEndpointGraph
open scoped Topology Interval

noncomputable section

def c18Factor (b : ℝ) (t : ℂ) : ℂ :=
  rootFactor ((2*b : ℝ) : ℂ)
    (Real.sqrt (2*b) : ℂ) t

def c18W (a b : ℝ) (z : ℂ) : ℂ :=
  cartPoint a b+I*z^2

def c18T (b : ℝ) (z : ℂ) : ℂ :=
  I*z*c18Factor b (z^2)

theorem c18_joint_factor_literal
    (a b u h R e : ℝ) (t : ℂ) :
    c18JointFactor
      (c18Params a b u h R e,t) =
        c18Factor b t := by
  simp [c18JointFactor,c18Params,
    c18Factor,Complex.ofReal_mul]

theorem c18_joint_w_literal
    (a b u h R e : ℝ) (z : ℂ) :
    c18JointW
      (c18Params a b u h R e,z) =
        c18W a b z := by
  simp [c18JointW,c18Params,
    c18Square,tempoJointW,c18W,cartPoint]
  <;> ring

theorem c18_joint_sheet_literal
    (a b u h R e : ℝ) (s z : ℂ) :
    c18JointSheet s
      (c18Params a b u h R e,z) =
        rootSheet a u
          (c18W a b z) (s*c18T b z) := by

  unfold c18JointSheet c18JointT

  rw [c18_joint_w_literal]

  change
    ((c18Params a b u h R e) 0-
      c18W a b z+
      s*(I*z*c18JointFactor
        (c18Params a b u h R e,z^2))) /
      (2*(c18Params a b u h R e) 2) = _

  rw [c18_joint_factor_literal]

  simp [c18Params,rootSheet,c18T]

/-- Rotate the Part I physical lift into
the exact D12a vertical coordinate. -/
theorem c18_lifted_phase_literal
    (a b u h R lam e : ℝ)
    (α z : ℂ)
    (hb : 0 < b)
    (hα : α^2 = I) :
    tempoSaddleLiftedPhase
      a b u h R lam e α z =
        phaseWithRoot a u h R lam e
          (c18W a b z) (c18T b z) := by

  have hA :
      (a : ℂ)+(b : ℂ)*I =
        cartPoint a b := by
    unfold cartPoint
    ring

  have hv :
      (α*z)^2 =
        c18W a b z-cartPoint a b := by
    rw [mul_pow,hα]
    unfold c18W
    ring

  have hbC : ((2*b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by norm_num) hb.ne')

  have hrot :
      rootFactor
        (((2*b : ℝ) : ℂ)*I)
        (α*(Real.sqrt (2*b) : ℂ))
        (c18W a b z-cartPoint a b) =
          α*c18Factor b (z^2) := by

    rw [← hv,mul_pow,hα]

    unfold rootFactor c18Factor

    have he :
        I*z^2/(((2*b : ℝ) : ℂ)*I) =
          z^2/((2*b : ℝ) : ℂ) := by
      field_simp [hbC,Complex.I_ne_zero]
      <;> ring

    rw [he]
    simp only [c18Factor, rootFactor] <;> ring

  unfold tempoSaddleLiftedPhase

  rw [hA,physicalLocalPhase_eq_phaseWithRoot_at_lift hv,
    hrot]

  have hT :
      α*z*(α*c18Factor b (z^2)) =
        c18T b z := by

    calc
      _ = α^2*z*c18Factor b (z^2) := by ring
      _ = _ := by rw [hα]; rfl

  rw [hT]

theorem c18_joint_phi_literal
    (a b u h R lam e : ℝ)
    (α z : ℂ)
    (hb : 0 < b)
    (hα : α^2 = I)
    (hl : lam = h*(2/R+e)) :
    c18JointPhi
      (c18Params a b u h R e,z) =
      tempoSaddleLiftedPhase
        a b u h R lam e α z := by

  rw [c18_lifted_phase_literal
    a b u h R lam e α z hb hα]

  unfold c18JointPhi c18JointLocal

  simp only [c18_joint_sheet_literal,
    c18_joint_w_literal,one_mul,neg_one_mul]

  unfold phaseWithRoot localG

  simp [c18Params,hl,
    Complex.ofReal_mul,
    Complex.ofReal_add,
    Complex.ofReal_sub,
    Complex.ofReal_div] <;> ring

/-- A common physical disk with exact radial
identity and derivative, rather than a family
of unrelated parameter-dependent disks. -/
structure C18Disk
    (a b u h R lam e r : ℝ)
    (α : ℂ) : Prop where

  multiplier :
    ∀ t ∈ ball (0 : ℂ) r,
      AnalyticAt ℂ
        (tempoSaddleH a b u h R e) t

  factor_sector :
    ∀ t ∈ ball (0 : ℂ) r,
      |(c18Factor b t).im| <
        (c18Factor b t).re

  sheets :
    ∀ z ∈ ball (0 : ℂ) r,
      let w := c18W a b z
      let T := c18T b z
      let p := rootSheet a u w T
      let m := rootSheet a u w (-T)

      (p.im < 0 ∧ p.re < 1/2) ∧
      (m.im < 0 ∧ m.re < 1/2)

  derivative :
    ∀ z ∈ ball (0 : ℂ) r,
      HasDerivAt
        (tempoSaddleLiftedPhase
          a b u h R lam e α)
        (2*I*z^2*
          tempoSaddleH a b u h R e (z^2)) z

  radial :
    ∀ z ∈ ball (0 : ℂ) r,
      tempoSaddleLiftedPhase
        a b u h R lam e α z =
        I*z^3*
          radialJ
            (tempoSaddleH a b u h R e) (z^2)

/-- The common radius is derived before
choosing the physical parameters. -/
theorem c18_common_physical_disk :
    ∃ r > 0, r ≤ 1 ∧

      ∀ (a b u h R lam e : ℝ) (α : ℂ),

        ‖c18Params a b u h R e-
          tempoJointBase.1‖ < r →

        α^2 = I →
        0 < u →
        0 < b →
        0 < R →
        a = u-h →
        b^2 = 4*u*h →
        R = u+h →
        lam = h*(2/R+e) →

        C18Disk a b u h R lam e r α := by

  obtain ⟨r,hr,hr1,hGuard⟩ :=
    c18_joint_common_radius

  refine ⟨r,hr,hr1,?_⟩

  intro a b u h R lam e α hp
    hα hu hb hR ha hb2 hs hl

  let P := c18Params a b u h R e
  let H := tempoSaddleH a b u h R e
  let Phi :=
    tempoSaddleLiftedPhase
      a b u h R lam e α

  have hmem {z : ℂ}
      (hz : z ∈ ball (0 : ℂ) r) :
      (P,z) ∈ ball tempoJointBase r := by

    change (P,z) ∈
      ball (tempoJointBase.1,(0 : ℂ)) r

    rw [mem_ball,Prod.dist_eq,
      dist_eq_norm P _,dist_zero_right]

    exact max_lt hp
      (by
        simpa [mem_ball,dist_zero_right]
          using hz)

  have hEqH :
      (fun t : ℂ => tempoJointH (P,t)) =
        H :=
    funext
      (tempoJointH_literal a b u h R e)

  have hEqPhi :
      (fun z : ℂ => c18JointPhi (P,z)) =
        Phi :=
    funext
      (fun z =>
        c18_joint_phi_literal
          a b u h R lam e α z hb hα hl)

  have hH :
      AnalyticOnNhd ℂ H
        (ball (0 : ℂ) r) := by

    intro t ht

    have hslice :
        AnalyticAt ℂ
          (fun v : ℂ => (P,v)) t :=
      analyticAt_const.prod analyticAt_id

    have hh :=
      (hGuard (P,t) (hmem ht)).multiplier.comp
        hslice

    change
      AnalyticAt ℂ
        (fun v : ℂ => tempoJointH (P,v)) t
      at hh

    rwa [hEqH] at hh

  have hPhi :
      AnalyticOnNhd ℂ Phi
        (ball (0 : ℂ) r) := by

    intro z hz

    have hslice :
        AnalyticAt ℂ
          (fun v : ℂ => (P,v)) z :=
      analyticAt_const.prod analyticAt_id

    have hh :=
      (hGuard (P,z) (hmem hz)).phase.comp
        hslice

    change
      AnalyticAt ℂ
        (fun v : ℂ => c18JointPhi (P,v)) z
      at hh

    rwa [hEqPhi] at hh

  have hr2 : r^2 ≤ r := by
    nlinarith only [
      mul_nonneg hr.le
        (sub_nonneg.mpr hr1)]

  have hsq {z : ℂ}
      (hz : z ∈ ball (0 : ℂ) r) :
      z^2 ∈ ball (0 : ℂ) r := by

    have hn : ‖z‖ < r := by
      simpa [mem_ball,dist_zero_right] using hz

    rw [mem_ball,dist_zero_right,norm_pow]

    exact
      (pow_lt_pow_left₀ hn (norm_nonneg z) (by norm_num)).trans_le hr2

  let rate : ℂ → ℂ :=
    fun z => 2*I*z^2*H (z^2)

  have hRate :
      AnalyticOnNhd ℂ rate
        (ball (0 : ℂ) r) := by

    intro z hz

    have hz2 :
        AnalyticAt ℂ
          (fun v : ℂ => v^2) z :=
      analyticAt_id.pow 2

    have hh : AnalyticAt ℂ (fun v : ℂ => H (v^2)) z := by
      exact AnalyticAt.comp (g := H) (f := fun v : ℂ => v^2) (hH (z^2) (hsq hz)) hz2
    exact (analyticAt_const.mul hz2).mul hh

  -- D12a supplies only a parameter-dependent
  -- germ. We do NOT identify its radius with r.

  obtain ⟨r₀,hr₀,hLocal⟩ :=
    tempoSaddle_lifted_phase_radial
      hα hu hb hR ha hb2 hs hl
      (hH 0 (mem_ball_self hr))

  have hev :
      deriv Phi =ᶠ[𝓝 (0 : ℂ)] rate := by

    filter_upwards [
      Metric.ball_mem_nhds (0 : ℂ) hr₀]
      with z hz

    exact (hLocal z hz).1.deriv

  -- Identity theorem extends the equality
  -- of derivatives to the common disk.

  have hEq :
      EqOn (deriv Phi) rate
        (ball (0 : ℂ) r) :=
    hPhi.deriv.eqOn_of_preconnected_of_eventuallyEq
      hRate
      (convex_ball (0 : ℂ) r).isPreconnected
      (mem_ball_self hr)
      hev

  have hD :
      ∀ z ∈ ball (0 : ℂ) r,
        HasDerivAt Phi (rate z) z := by

    intro z hz
    rw [← hEq hz]

    exact (hPhi z hz).differentiableAt.hasDerivAt

  have hzero : Phi 0 = 0 := by
    simpa [Phi] using
      (hLocal 0 (mem_ball_self hr₀)).2

  have hCont :
      ContinuousOn
        (fun t : ℂ => I*H t)
        (ball (0 : ℂ) (r^2)) := by

    apply continuousOn_const.mul

    intro t ht

    exact
      (hH t (ball_subset_ball hr2 ht)).continuousAt.continuousWithinAt

  have hD' :
      ∀ z ∈ ball (0 : ℂ) r,
        HasDerivAt Phi
          (2*z^2*(I*H (z^2))) z := by
    intro z hz
    convert hD z hz using 1
    unfold rate
    ring

  have hJ (t : ℂ) :
      radialJ (fun v => I*H v) t =
        I*radialJ H t := by

    unfold radialJ

    have he (s : ℝ) :
        (s : ℂ)^2*(I*H ((s : ℂ)^2*t)) =
          I*((s : ℂ)^2*H ((s : ℂ)^2*t)) :=
      by ring

    simp_rw [he]

    rw [intervalIntegral.integral_const_mul]

    ring

  refine ⟨hH,?_,?_,hD,?_⟩

  · intro t ht

    have hh :=
      (hGuard (P,t) (hmem ht)).factor_sector

    simpa only [P,c18_joint_factor_literal]
      using hh

  · intro z hz

    have hh := hGuard (P,z) (hmem hz)

    simpa only [
      P,c18_joint_sheet_literal,
      one_mul,neg_one_mul]
      using And.intro hh.plus hh.minus

  · intro z hz

    have hh :=
      lifted_phase_eq_radial
        hr hz hzero hD' hCont

    rw [liftedPhase,hJ] at hh

    exact hh.trans (by ring)

end
end Nuttall.DeficitII

namespace Nuttall.DeficitII

open Complex
open Nuttall.DeficitI
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.CurvedRoot

noncomputable section

private theorem c18_log_mul_right
    {x y : ℂ}
    (hx : 0 < x.re)
    (hy : 0 < y.re) :
    Complex.log (x*y) =
      Complex.log x+Complex.log y := by

  have hx0 :=
    Complex.slitPlane_ne_zero
      (Complex.mem_slitPlane_iff.mpr
        (Or.inl hx))

  have hy0 :=
    Complex.slitPlane_ne_zero
      (Complex.mem_slitPlane_iff.mpr
        (Or.inl hy))

  have hxA :=
    abs_lt.mp
      (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl hx))

  have hyA :=
    abs_lt.mp
      (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl hy))

  exact
    (Complex.log_mul_eq_add_log_iff hx0 hy0).2
      ⟨by linarith only [hxA.1,hyA.1],
       by linarith only [hxA.2,hyA.2]⟩

private theorem c18_log_lower_pair
    {u h : ℝ} {p m : ℂ}
    (hu : 0 < u)
    (hh : 0 < h)
    (hp : p.im < 0)
    (hm : m.im < 0)
    (hprod :
      p*(-m) = ((h/u : ℝ) : ℂ)) :

    Complex.log p+Complex.log m =
      (Real.log h : ℂ)-
        (Real.log u : ℂ)-
        (Real.pi : ℂ)*I := by

  have hp0 : p ≠ 0 := by
    intro H
    simp [H] at hp

  have hm0 : m ≠ 0 := by
    intro H
    simp [H] at hm

  have hpA : p.arg < 0 :=
    Complex.arg_neg_iff.mpr hp

  have hmA : 0 ≤ (-m).arg :=
    Complex.arg_nonneg_iff.mpr
      (by simp; linarith)

  have hPair :
      Complex.log (p*(-m)) =
        Complex.log p+Complex.log (-m) :=
    (Complex.log_mul_eq_add_log_iff
      hp0 (neg_ne_zero.mpr hm0)).2
      ⟨by
          linarith only [
            Complex.neg_pi_lt_arg p,hmA],
       by
          linarith only [
            hpA,Complex.arg_le_pi (-m)]⟩

  have hPeriod :
      Complex.log (-m) =
        Complex.log m+(Real.pi : ℂ)*I := by

    apply Complex.ext

    · simp [Complex.log_re,Complex.mul_re]

    · simp [Complex.log_im,
        Complex.arg_neg_eq_arg_add_pi_of_im_neg hm,
        Complex.mul_im]

  rw [hprod,
    ← Complex.ofReal_log
      (div_nonneg hh.le hu.le),
    Real.log_div hh.ne' hu.ne',
    hPeriod] at hPair

  push_cast at hPair

  linear_combination -hPair

/-- Exact G sum at nonvertical points near
the upper endpoint, using actual branch guards.

The logarithmic period is computed, not assumed. -/
theorem c18_upper_G_sum
    {a b u h R lam e : ℝ}
    {w T : ℂ}
    (hu : 0 < u)
    (hh : 0 < h)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hw : w ≠ 0)
    (hT : T^2 = radicand a b w)
    (hsolve :
      2/R =
        1+e*(Real.log u+1-
          (9/4-2*Real.log 2))) :

    let p := rootSheet a u w T
    let m := rootSheet a u w (-T)

    p.im < 0 →
    m.im < 0 →
    p.re < 1/2 →
    m.re < 1/2 →

    localG u h R lam e w p+
      localG u h R lam e w m =
      physicalMellinPotential e w+
        upperVerticalGConstant
          a u h R lam e := by

  intro p m hp hm hpR hmR

  have hu0 : (u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hu.ne'

  have haC :
      (a : ℂ) = (u : ℂ)-(h : ℂ) := by
    exact_mod_cast ha

  have hbC :
      (b : ℂ)^2 = 4*(u : ℂ)*(h : ℂ) := by
    exact_mod_cast hb2

  have hsum :
      (u : ℂ)*(p+m) = (a : ℂ)-w := by
    dsimp [p,m,rootSheet]
    field_simp [hu0] <;> ring

  have hprod :
      (u : ℂ)*(p*m) = -(h : ℂ) := by

    change
      T^2 = (w-(a : ℂ))^2+(b : ℂ)^2 at hT

    dsimp [p,m,rootSheet]

    field_simp [hu0]

    rw [hbC] at hT

    linear_combination -hT

  have hBoth :
      (1-p)*(1-m) = w/(u : ℂ) := by
    apply (eq_div_iff hu0).2
    linear_combination hprod-hsum-haC

  have hNeg :
      p*(-m) = ((h/u : ℝ) : ℂ) := by
    rw [Complex.ofReal_div]
    apply (eq_div_iff hu0).2
    linear_combination -hprod

  have hL :
      Complex.log (1-p)+Complex.log (1-m) =
        Complex.log w-(Real.log u : ℂ) := by

    have hp1 : 0 < (1-p).re := by
      simp
      linarith

    have hm1 : 0 < (1-m).re := by
      simp
      linarith

    rw [← c18_log_mul_right hp1 hm1,
      hBoth,div_eq_mul_inv,
      ← Complex.ofReal_inv,
      Complex.log_mul_ofReal _
        (inv_pos.mpr hu) _ hw,
      Real.log_inv]

    push_cast <;> ring

  have hP :=
    c18_log_lower_pair hu hh hp hm hNeg

  have hRc :
      (2 : ℂ)/(R : ℂ) =
        1+(e : ℂ)*
          ((Real.log u : ℂ)+1-
            (9/4-2*(Real.log 2 : ℂ))) := by
    have hh := congrArg (fun x : ℝ => (x : ℂ)) hsolve
    convert hh using 1 <;> push_cast <;> ring

  unfold localG physicalMellinPotential
    upperVerticalGConstant

  push_cast

  linear_combination
    ((2 : ℂ)/(R : ℂ)-(e : ℂ))*hsum+
    (2-(e : ℂ)*w)*hL-
    (lam : ℂ)*hP-w*hRc

def c18LiteralG
    (a b u h R lam e : ℝ)
    (χ : ℝ → ℝ) (w : ℂ) : ℂ :=
  localG u h R lam e w
    (rootSheet a u w (curvedRoot a b χ w))

def c18LiteralPhi
    (a b u h R lam e : ℝ)
    (χ : ℝ → ℝ) : ℂ → ℂ :=
  c14Phase e
    (c18LiteralG a b u h R lam e χ)
    (calibratedMellinLevel a u h R lam e)


end
end Nuttall.DeficitII
