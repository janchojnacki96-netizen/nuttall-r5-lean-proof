import Nuttall.DeficitIISaddlePrefactorLiteral
import Nuttall.DeficitIISaddlePhysicalPhaseReceipt
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.SzegoRegularizedTrace
open scoped Topology

noncomputable section

/-- Uniform two-sided bound for the actual
regular Szego ratio on one common joint ball.

No assumption on the full prefactor. -/
theorem d21_szego_factor_uniform :
    ∃ r > 0, ∀ x ∈ ball tempoJointBase r,
      (1/2 : ℝ) ≤ ‖d17F x‖ ∧
        ‖d17F x‖ ≤ 2 := by

  have hp (j : Fin 7) :
      AnalyticAt ℂ
        (fun x : TempoJointSpace => x.1 j)
        tempoJointBase :=
    (((ContinuousLinearMap.proj j :
        TempoJointParams →L[ℂ] ℂ)).comp
        (ContinuousLinearMap.fst ℂ
          TempoJointParams ℂ)).analyticAt _

  have hz :
      AnalyticAt ℂ
        (fun x : TempoJointSpace => x.2)
        tempoJointBase :=
    analyticAt_snd

  have hW :
      AnalyticAt ℂ c18JointW tempoJointBase := by
    unfold c18JointW tempoJointW c18Square
    exact ((hp 0).add
      ((hp 1).mul analyticAt_const)).add
        (analyticAt_const.mul (hz.pow 2))

  have hW0 :
      c18JointW tempoJointBase = 2*I := by
    norm_num [c18JointW,tempoJointW,
      c18Square,tempoJointBase]

  have hV := c18_joint_analytic.2.2 (1 : ℂ)

  have hV0 :
      c18JointSheet 1 tempoJointBase = -I := by
    norm_num [c18JointSheet,c18JointW,
      c18JointT,c18Square,tempoJointW,
      tempoJointBase] <;> ring

  have hWslit :
      c18JointW tempoJointBase ∈ slitPlane := by
    rw [hW0]
    exact mem_slitPlane_iff.mpr
      (Or.inr (by simp [Complex.mul_im]))

  have huslit :
      tempoJointBase.1 2 ∈ slitPlane := by
    simp [tempoJointBase]

  have hvslit :
      1-c18JointSheet 1 tempoJointBase ∈ slitPlane := by
    rw [hV0]
    exact mem_slitPlane_iff.mpr
      (Or.inl (by simp))

  have hLogV :
      AnalyticAt ℂ
        (fun x => Complex.log (1-c18JointSheet 1 x))
        tempoJointBase :=
    (analyticAt_const.sub hV).clog hvslit

  have hFa :
      AnalyticAt ℂ d17F tempoJointBase := by
    unfold d17F
    exact analyticAt_cexp.comp
      (analyticAt_const.mul
        (((hW.clog hWslit).sub
          ((hp 2).clog huslit)).sub
            (analyticAt_const.mul hLogV)))

  have hF0 : d17F tempoJointBase = 1 := by
    unfold d17F
    rw [hW0,hV0]
    simpa [tempoJointBase] using
      tempoPrefactor_szegoRatio_base

  have hnorm :
      ContinuousAt (fun x => ‖d17F x‖)
        tempoJointBase :=
    hFa.continuousAt.norm

  have hlo :
      ∀ᶠ x in 𝓝 tempoJointBase,
        (1/2 : ℝ) < ‖d17F x‖ :=
    continuousAt_const.eventually_lt hnorm
      (by rw [hF0,norm_one]; norm_num)

  have hhi :
      ∀ᶠ x in 𝓝 tempoJointBase,
        ‖d17F x‖ < 2 :=
    hnorm.eventually_lt continuousAt_const
      (by rw [hF0,norm_one]; norm_num)

  obtain ⟨r,hr,hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (hlo.and hhi)

  exact ⟨r,hr,fun x hx =>
    ⟨(hball x hx).1.le,(hball x hx).2.le⟩⟩

/-- Identify the bounded factor with the actual
Szego ratio, using the selected physical lift.

No independent choice of root or sheet. -/
theorem d21_szego_factor_literal
    {a b u h R e M L : ℝ}
    {χ χ' : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 < h)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hmid : 0 < χ 0)
    (hχ : ∀ y ∈ Ioo (-b) b,
      a < χ y ∧ χ y ≤ M)
    (hd : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hcont : ContinuousOn χ (Icc (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hleft : χ (-b) = a)
    (hright : χ b = a)
    (hx : a < w.re)
    (hy : b < w.im)
    (hsector :
      |(c18Factor b (c18LocalT a b w)).im| <
        (c18Factor b (c18LocalT a b w)).re) :

    let z := c18ActualLift a b χ w
    let x := (c18Params a b u h R e,z)
    let D0 := szegoFunction a b χ χ'
      (fun s => (7/4 : ℂ)*Complex.log s) w

    d17F x = w^(7/4 : ℂ)/D0^2 := by

  intro z x D0

  obtain ⟨_,_,_,_,hw,hT⟩ :=
    c18_actual_lift_receipt
      a b χ w hb hx hy.le hsector

  have hwne : w ≠ 0 := by
    intro H
    rw [H,Complex.zero_im] at hy
    linarith

  have hW : c18JointW x = w :=
    (c18_joint_w_literal a b u h R e z).trans hw

  have hV :
      c18JointSheet 1 x =
        rootSheet a u w (curvedRoot a b χ w) := by
    change c18JointSheet 1
      (c18Params a b u h R e,z) = _
    rw [c18_joint_sheet_literal,one_mul,hw,hT]

  have hD :
      D0 = Complex.exp
        ((7/8 : ℂ)*Complex.log (u : ℂ) +
          (7/4 : ℂ)*Complex.log
            (1-rootSheet a u w
              (curvedRoot a b χ w))) :=
    tempoSzego_literal_exact
      hb hu hh ha hb2 hmid hχ hd hc hcont
      hL hleft hright hy

  have hucoord : x.1 2 = (u : ℂ) := by
    simp [x,c18Params]

  unfold d17F

  rw [hW,hV,hucoord,hD,
    Complex.cpow_def_of_ne_zero hwne,
    ← Complex.exp_nat_mul _ 2,
    ← Complex.exp_sub]

  congr 1
  push_cast
  ring

end
end Nuttall.DeficitII
