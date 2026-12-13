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
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.VerticalRoot
open scoped Topology Interval

noncomputable section

def c18Params
    (a b u h R e : ℝ) : TempoJointParams :=
  ![(a : ℂ), (b : ℂ), (u : ℂ),
    (h : ℂ), (R : ℂ), (e : ℂ),
    (Real.sqrt (2*b) : ℂ)]

def c18Square (x : TempoJointSpace) :
    TempoJointSpace :=
  (x.1, x.2^2)

def c18JointFactor (x : TempoJointSpace) : ℂ :=
  rootFactor (2*x.1 1) (x.1 6) x.2

def c18JointW (x : TempoJointSpace) : ℂ :=
  tempoJointW (c18Square x)

def c18JointT (x : TempoJointSpace) : ℂ :=
  I*x.2*c18JointFactor (c18Square x)

def c18JointSheet
    (s : ℂ) (x : TempoJointSpace) : ℂ :=
  (x.1 0-c18JointW x+s*c18JointT x) /
    (2*x.1 2)

/-- The additive constants of localG cancel
between the two sheets.

The physical degree relation is retained:
lambda = h*(2/R+epsilon). -/
def c18JointLocal
    (s : ℂ) (x : TempoJointSpace) : ℂ :=
  let p := c18JointSheet s x
  ((2/x.1 4-x.1 5)*x.1 2)*p +
    (2-x.1 5*c18JointW x)*Complex.log (1-p) -
    (x.1 3*(2/x.1 4+x.1 5))*Complex.log p

def c18JointPhi (x : TempoJointSpace) : ℂ :=
  c18JointLocal 1 x-c18JointLocal (-1) x

private theorem c18_coord
    (j : Fin 7) :
    AnalyticAt ℂ
      (fun x : TempoJointSpace => x.1 j)
      tempoJointBase :=
  (((ContinuousLinearMap.proj j :
      TempoJointParams →L[ℂ] ℂ)).comp
      (ContinuousLinearMap.fst ℂ
        TempoJointParams ℂ)).analyticAt _

private theorem c18_factor_base :
    c18JointFactor tempoJointBase = 2 := by
  norm_num [c18JointFactor,
    tempoJointBase,rootFactor_zero]

private theorem c18_sheet_base (s : ℂ) :
    c18JointSheet s tempoJointBase = -I := by
  norm_num [c18JointSheet,c18JointW,
    c18JointT,c18Square,tempoJointW,
    tempoJointBase] <;> ring

/-- All the actual lifted logarithms are analytic
in the same complexified parameter product. -/
theorem c18_joint_analytic :
    AnalyticAt ℂ c18JointFactor tempoJointBase ∧
    AnalyticAt ℂ c18JointPhi tempoJointBase ∧
    ∀ s : ℂ,
      AnalyticAt ℂ
        (c18JointSheet s) tempoJointBase := by

  have hp := c18_coord

  have ht :
      AnalyticAt ℂ
        (fun x : TempoJointSpace => x.2)
        tempoJointBase :=
    analyticAt_snd

  have harg :
      AnalyticAt ℂ
        (fun x : TempoJointSpace =>
          1+x.2/(2*x.1 1))
        tempoJointBase :=
    analyticAt_const.add
      (ht.div
        (analyticAt_const.mul (hp 1))
        (by norm_num [tempoJointBase]))

  have hargS :
      1+tempoJointBase.2 /
        (2*tempoJointBase.1 1) ∈
          Complex.slitPlane := by
    simp [tempoJointBase]

  have hlog :
      AnalyticAt ℂ
        (fun x : TempoJointSpace =>
          Complex.log (1+x.2/(2*x.1 1))/2)
        tempoJointBase :=
    (harg.clog hargS).div_const

  have hF :
      AnalyticAt ℂ c18JointFactor
        tempoJointBase := by
    unfold c18JointFactor rootFactor
    exact (hp 6).mul
      (analyticAt_cexp.comp hlog)

  have hsq :
      AnalyticAt ℂ c18Square tempoJointBase :=
    analyticAt_fst.prod (ht.pow 2)

  have hs0 :
      c18Square tempoJointBase =
        tempoJointBase := by
    simp [c18Square,tempoJointBase]

  have hF0 :
      AnalyticAt ℂ c18JointFactor
        (c18Square tempoJointBase) := by
    rw [hs0]
    exact hF

  have hT :
      AnalyticAt ℂ c18JointT tempoJointBase := by
    unfold c18JointT
    exact
      (analyticAt_const.mul ht).mul
        (hF0.comp hsq)

  have hW :
      AnalyticAt ℂ c18JointW tempoJointBase := by
    unfold c18JointW tempoJointW c18Square
    exact
      ((hp 0).add
        ((hp 1).mul analyticAt_const)).add
        (analyticAt_const.mul (ht.pow 2))

  have hP (s : ℂ) :
      AnalyticAt ℂ
        (c18JointSheet s) tempoJointBase := by
    unfold c18JointSheet
    exact
      (((hp 0).sub hW).add
        (analyticAt_const.mul hT)).div
        (analyticAt_const.mul (hp 2))
        (by norm_num [tempoJointBase])

  have hInvR :
      AnalyticAt ℂ
        (fun x : TempoJointSpace =>
          2/x.1 4) tempoJointBase :=
    analyticAt_const.div (hp 4)
      (by norm_num [tempoJointBase])

  have hLocal (s : ℂ) :
      AnalyticAt ℂ
        (c18JointLocal s) tempoJointBase := by

    have hs :
        c18JointSheet s tempoJointBase ∈
          Complex.slitPlane := by
      rw [c18_sheet_base]
      exact Complex.mem_slitPlane_iff.mpr
        (Or.inr (by simp))

    have hs1 :
        1-c18JointSheet s tempoJointBase ∈
          Complex.slitPlane := by
      rw [c18_sheet_base]
      exact Complex.mem_slitPlane_iff.mpr
        (Or.inl (by simp))

    have hP1 :
        AnalyticAt ℂ
          (fun x : TempoJointSpace =>
            1-c18JointSheet s x)
          tempoJointBase :=
      analyticAt_const.sub (hP s)

    unfold c18JointLocal

    exact
      ((((hInvR.sub (hp 5)).mul (hp 2)).mul
          (hP s)).add
        ((analyticAt_const.sub
          ((hp 5).mul hW)).mul
          (hP1.clog hs1))).sub
        (((hp 3).mul
          (hInvR.add (hp 5))).mul
          ((hP s).clog hs))

  exact ⟨hF,(hLocal 1).sub (hLocal (-1)),hP⟩

/-- One open parameter neighborhood controls H,
the actual lifted phase, and all relevant
principal logarithms. -/
structure C18JointGuard
    (x : TempoJointSpace) : Prop where

  multiplier :
    AnalyticAt ℂ tempoJointH x

  phase :
    AnalyticAt ℂ c18JointPhi x

  factor_sector :
    |(c18JointFactor x).im| <
      (c18JointFactor x).re

  plus :
    (c18JointSheet 1 x).im < 0 ∧
    (c18JointSheet 1 x).re < 1/2

  minus :
    (c18JointSheet (-1) x).im < 0 ∧
    (c18JointSheet (-1) x).re < 1/2

theorem c18_joint_common_radius :
    ∃ r > 0, r ≤ 1 ∧
      ∀ x ∈ ball tempoJointBase r,
        C18JointGuard x := by

  obtain ⟨hF,hPhi,hP⟩ := c18_joint_analytic

  have hfRe :
      ContinuousAt
        (fun x => (c18JointFactor x).re)
        tempoJointBase :=
    Complex.continuous_re.continuousAt.comp
      hF.continuousAt

  have hfIm :
      ContinuousAt
        (fun x => |(c18JointFactor x).im|)
        tempoJointBase :=
    continuous_abs.continuousAt.comp
      (Complex.continuous_im.continuousAt.comp
        hF.continuousAt)

  have hSector :
      ∀ᶠ x in 𝓝 tempoJointBase,
        |(c18JointFactor x).im| <
          (c18JointFactor x).re :=
    hfIm.eventually_lt hfRe
      (by
        change |(c18JointFactor tempoJointBase).im| <
          (c18JointFactor tempoJointBase).re
        rw [c18_factor_base]
        norm_num)

  have hSheets (s : ℂ) :
      ∀ᶠ x in 𝓝 tempoJointBase,
        (c18JointSheet s x).im < 0 ∧
        (c18JointSheet s x).re < 1/2 := by

    have hi :
        ContinuousAt
          (fun x => (c18JointSheet s x).im)
          tempoJointBase :=
      Complex.continuous_im.continuousAt.comp
        (hP s).continuousAt

    have hr :
        ContinuousAt
          (fun x => (c18JointSheet s x).re)
          tempoJointBase :=
      Complex.continuous_re.continuousAt.comp
        (hP s).continuousAt

    exact
      (hi.eventually_lt continuousAt_const
        (by
          change
            (c18JointSheet s tempoJointBase).im < 0
          rw [c18_sheet_base]
          simp)).and
      (hr.eventually_lt continuousAt_const
        (by
          change
            (c18JointSheet s tempoJointBase).re <
              1/2
          rw [c18_sheet_base]
          norm_num))

  have hGood :
      ∀ᶠ x in 𝓝 tempoJointBase,
        C18JointGuard x := by

    filter_upwards [
      tempoJointH_analytic.eventually_analyticAt,
      hPhi.eventually_analyticAt,
      hSector,hSheets 1,hSheets (-1)]
      with x hH hP hS hp hm

    exact ⟨hH,hP,hS,hp,hm⟩

  obtain ⟨r,hr,hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp hGood

  refine ⟨min r 1,lt_min hr zero_lt_one,
    min_le_right _ _,?_⟩

  intro x hx

  exact hball x
    (ball_subset_ball (min_le_left _ _) hx)

end
end Nuttall.DeficitII
