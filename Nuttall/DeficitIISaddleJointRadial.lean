import Nuttall.DeficitIIJointRadial

namespace Nuttall.DeficitII

open Filter
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped Topology

noncomputable section

def tempoJointJ (x : TempoJointSpace) : ℂ :=
  radialJ (fun t => tempoJointH (x.1, t)) x.2

def tempoJointH1 : TempoJointSpace → ℂ :=
  jointDivided tempoJointH

def tempoJointJ1 : TempoJointSpace → ℂ :=
  jointDivided tempoJointJ

theorem tempoJointJ_analytic :
    AnalyticAt ℂ tempoJointJ tempoJointBase :=
  jointRadialJ_analytic _ _
    tempoJointH_analytic

theorem tempoJointH1_analytic :
    AnalyticAt ℂ tempoJointH1 tempoJointBase :=
  jointDivided_analytic _ _
    tempoJointH_analytic

theorem tempoJointJ1_analytic :
    AnalyticAt ℂ tempoJointJ1 tempoJointBase :=
  jointDivided_analytic _ _
    tempoJointJ_analytic

theorem tempoJointH_factor :
    ∀ᶠ x in 𝓝 tempoJointBase,
      tempoJointH x =
        tempoJointH (x.1, 0) +
          x.2 * tempoJointH1 x :=
  jointDivided_factor _ _
    tempoJointH_analytic

theorem tempoJointJ_factor :
    ∀ᶠ x in 𝓝 tempoJointBase,
      tempoJointJ x =
        (2 / 3 : ℂ) * tempoJointH (x.1, 0) +
          x.2 * tempoJointJ1 x := by

  filter_upwards [
    jointDivided_factor tempoJointJ _
      tempoJointJ_analytic] with x hx

  change tempoJointJ x =
    (2 / 3 : ℂ) * tempoJointH (x.1, 0) +
      x.2 * jointDivided tempoJointJ x

  rw [hx]

  unfold tempoJointJ

  rw [radialJ_zero]

end

end Nuttall.DeficitII
