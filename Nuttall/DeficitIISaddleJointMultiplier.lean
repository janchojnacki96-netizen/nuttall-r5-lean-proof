import Nuttall.DeficitIIB5JointAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped Topology Interval

noncomputable section

abbrev TempoJointParams := Fin 7 → ℂ
abbrev TempoJointSpace := TempoJointParams × ℂ

def tempoJointBase : TempoJointSpace :=
  (![0, 2, 1, 1, 2, 0, 2], 0)

def tempoJointW (x : TempoJointSpace) : ℂ :=
  x.1 0 + x.1 1 * I + I * x.2

def tempoJointH (x : TempoJointSpace) : ℂ :=
  I *
    (rootFactor (2 * x.1 1) (x.1 6) x.2 *
      ((2 / x.1 4) * (tempoJointW x)⁻¹ +
        x.1 5 *
          tempoB5Integral
            ![x.1 2, x.1 3, tempoJointW x]))

private theorem tempoJoint_coord_analytic
    (j : Fin 7) :
    AnalyticAt ℂ
      (fun x : TempoJointSpace => x.1 j)
      tempoJointBase :=

  (((ContinuousLinearMap.proj j :
      TempoJointParams →L[ℂ] ℂ)).comp
      (ContinuousLinearMap.fst ℂ
        TempoJointParams ℂ)).analyticAt _

/-- Common analytic germ in all parameters and
the local complex variable t. -/
theorem tempoJointH_analytic :
    AnalyticAt ℂ tempoJointH tempoJointBase := by

  have hp := tempoJoint_coord_analytic

  have ht :
      AnalyticAt ℂ
        (fun x : TempoJointSpace => x.2)
        tempoJointBase :=
    analyticAt_snd

  have hw :
      AnalyticAt ℂ tempoJointW tempoJointBase := by
    unfold tempoJointW
    exact ((hp 0).add
      ((hp 1).mul analyticAt_const)).add
        (analyticAt_const.mul ht)

  have hw0 :
      tempoJointW tempoJointBase = 2 * I := by
    norm_num [tempoJointW, tempoJointBase]

  have hwne :
      tempoJointW tempoJointBase ≠ 0 := by
    rw [hw0]
    exact mul_ne_zero (by norm_num) I_ne_zero

  have hRne : tempoJointBase.1 4 ≠ 0 := by
    norm_num [tempoJointBase]

  have hbne :
      2 * tempoJointBase.1 1 ≠ 0 := by
    norm_num [tempoJointBase]

  let K (x : TempoJointSpace) : TempoB5Input :=
    ![x.1 2, x.1 3, tempoJointW x]

  have hK : AnalyticAt ℂ K tempoJointBase := by
    apply analyticAt_pi_iff.mpr
    intro j
    fin_cases j
    · simpa [K] using hp (2 : Fin 7)
    · simpa [K] using hp (3 : Fin 7)
    · simpa [K] using hw

  have hK0 : K tempoJointBase = tempoB5Base := by
    ext j
    fin_cases j <;>
      norm_num [K, tempoJointBase,
        tempoB5Base, tempoJointW]

  have hIntegral :
      AnalyticAt ℂ
        (fun x => tempoB5Integral (K x))
        tempoJointBase := by
    have hK' : AnalyticAt ℂ tempoB5Integral (K tempoJointBase) := by
      rw [hK0]
      exact tempoB5_integral_joint_analytic
    exact hK'.comp hK

  have hM :
      AnalyticAt ℂ
        (fun x : TempoJointSpace =>
          (2 / x.1 4) * (tempoJointW x)⁻¹ +
            x.1 5 * tempoB5Integral (K x))
        tempoJointBase :=

    ((analyticAt_const.div (hp 4) hRne).mul
      (hw.inv hwne)).add
        ((hp 5).mul hIntegral)

  have hden :
      AnalyticAt ℂ
        (fun x : TempoJointSpace => 2 * x.1 1)
        tempoJointBase :=
    analyticAt_const.mul (hp 1)

  have harg :
      AnalyticAt ℂ
        (fun x : TempoJointSpace =>
          1 + x.2 / (2 * x.1 1))
        tempoJointBase :=
    analyticAt_const.add (ht.div hden hbne)

  have hslit :
      (1 + tempoJointBase.2 /
        (2 * tempoJointBase.1 1)) ∈
          Complex.slitPlane := by
    simp [tempoJointBase]

  have hlog := harg.clog hslit

  have hlog2 :
      AnalyticAt ℂ
        (fun x : TempoJointSpace =>
          Complex.log
            (1 + x.2 / (2 * x.1 1)) / 2)
        tempoJointBase :=
    hlog.div_const

  have hroot :
      AnalyticAt ℂ
        (fun x : TempoJointSpace =>
          rootFactor (2 * x.1 1) (x.1 6) x.2)
        tempoJointBase := by
    unfold rootFactor
    exact (hp 6).mul
      (analyticAt_cexp.comp hlog2)

  exact analyticAt_const.mul (hroot.mul hM)

/-- Exact identification with the previously
defined literal physical multiplier. -/
theorem tempoJointH_literal
    (a b u h R e : ℝ) (t : ℂ) :
    tempoJointH
      (![a, b, u, h, R, e,
        (Real.sqrt (2 * b) : ℂ)], t) =
          tempoSaddleH a b u h R e t := by

  let W : ℂ :=
    (a : ℂ) + (b : ℂ) * I + I * t

  have hInt :
      tempoB5Integral ![(u : ℂ), (h : ℂ), W] =
        ∫ s in (0 : ℝ)..1,
          (phaseDenom u h W s)⁻¹ := by

    unfold tempoB5Integral

    apply intervalIntegral.integral_congr

    intro s hs

    congr 1

    simp [phaseDenom] <;> push_cast <;> ring

  simp [tempoJointH, tempoJointW,
    tempoSaddleH, phaseM, W, hInt,
    Complex.ofReal_mul, Complex.ofReal_div]

end

end Nuttall.DeficitII
