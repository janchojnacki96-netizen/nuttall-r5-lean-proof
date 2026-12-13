import Nuttall.DeficitIISaddleLiteralPhaseMatch
import Nuttall.DeficitIISaddlePhasePeriod
import Nuttall.DeficitIICentralParameterLimit
import Nuttall.DeficitIISaddleJointBranch
import Nuttall.DeficitIIPhaseDerivative20
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric

noncomputable section

/-- The regular action on exactly the joint C18
chart. The literal period is kept separately. -/
def d37ReducedAction
    (B : ℝ) (x : TempoJointSpace) : ℂ :=
  c18JointPhi x -
    (B:ℂ)*x.1 5*c18JointW x

theorem d37_reduced_action_analytic
    (B : ℝ) {x : TempoJointSpace}
    (hPhi : AnalyticAt ℂ c18JointPhi x) :
    AnalyticAt ℂ (d37ReducedAction B) x := by

  have hp (j : Fin 7) :
      AnalyticAt ℂ
        (fun v : TempoJointSpace => v.1 j) x :=
    (((ContinuousLinearMap.proj j :
        TempoJointParams →L[ℂ] ℂ)).comp
        (ContinuousLinearMap.fst ℂ
          TempoJointParams ℂ)).analyticAt _

  have hz :
      AnalyticAt ℂ
        (fun v : TempoJointSpace => v.2) x :=
    analyticAt_snd

  have hW : AnalyticAt ℂ c18JointW x := by
    unfold c18JointW tempoJointW c18Square
    exact ((hp 0).add
      ((hp 1).mul analyticAt_const)).add
        (analyticAt_const.mul (hz.pow 2))

  unfold d37ReducedAction

  exact hPhi.sub
    ((analyticAt_const.mul (hp 5)).mul hW)

/-- Exact envelope identity at the physical
stationary point.

Every radial tangent is annihilated, not merely
bounded by a higher-order error. -/
theorem d37_stationary_horizontal_derivative
    {e lam B r : ℝ}
    (S : TempoA16Saddle e lam)
    {α z : ℂ}
    (he : 0 ≤ e)
    (hα : α^2 = I)
    (disk : C18Disk S.a S.b S.u S.h S.R
      lam e r α)
    (hz : z ∈ ball (0:ℂ) r)
    (hstation :
      z*tempoSaddleH S.a S.b S.u S.h S.R
        e (z^2) = ((B*e:ℝ):ℂ)) :

    let Y :=
      c18Params S.a S.b S.u S.h S.R e

    let x := (Y,z)

    AnalyticAt ℂ c18JointPhi x →

    ∀ V : TempoJointSpace,

      fderiv ℂ (d37ReducedAction B) x V =
        fderiv ℂ (d37ReducedAction B) x
          (V.1,0) := by

  intro Y x hPhi V

  let c : ℂ := ((B*e:ℝ):ℂ)

  let D :=
    fderiv ℂ (d37ReducedAction B) x

  have hF :=
    d37_reduced_action_analytic B hPhi

  have hpath :
      HasDerivAt
        (fun v : ℂ => (Y,v))
        (0,1) z :=
    (hasDerivAt_const z Y).prodMk
      (hasDerivAt_id' z)

  have hD :=
    hF.differentiableAt.hasFDerivAt.comp_hasDerivAt
      z hpath

  change HasDerivAt
    (fun v : ℂ =>
      d37ReducedAction B (Y,v))
    (D (0,1)) z at hD

  have hEq :
      (fun v : ℂ =>
        d37ReducedAction B (Y,v)) =
      (fun v : ℂ =>
        tempoSaddleLiftedPhase
          S.a S.b S.u S.h S.R lam e α v -
            c*c18W S.a S.b v) := by

    funext v

    unfold d37ReducedAction

    change
      c18JointPhi (Y,v) -
        (B:ℂ)*Y 5*c18JointW (Y,v) = _

    dsimp only [Y]

    rw [c18_joint_phi_literal
      S.a S.b S.u S.h S.R lam e α v
      S.b_pos hα (a18_lambda_eq S he)]

    rw [c18_joint_w_literal]

    simp [c18Params,c,Complex.ofReal_mul]

  have hW :
      HasDerivAt (c18W S.a S.b)
        (I*(2*z)) z := by

    unfold c18W

    simpa using
      ((hasDerivAt_pow 2 z).const_mul I).const_add
        (Nuttall.DeficitI.TruncatedDeformation.cartPoint
          S.a S.b)

  have hRadial :=
    (disk.derivative z hz).sub
      (hW.const_mul c)

  have hcancel :
      2*I*z^2*
        tempoSaddleH S.a S.b S.u S.h S.R
          e (z^2) -
            c*(I*(2*z)) = 0 := by

    dsimp only [c]

    rw [← hstation]

    ring

  have hZero :
      HasDerivAt
        (fun v : ℂ =>
          d37ReducedAction B (Y,v))
        0 z := by

    rw [hEq]

    exact hRadial.congr_deriv hcancel

  have hVertical : D (0,1) = 0 :=
    hD.deriv.symm.trans hZero.deriv

  have hsplit :
      V = (V.1,0) +
        V.2 • ((0,1):TempoJointSpace) := by

    apply Prod.ext <;> simp

  change D V = D (V.1,0)

  calc
    D V =
        D ((V.1,0)+
          V.2 • ((0,1):TempoJointSpace)) :=
      congrArg (fun v => D v) hsplit

    _ = D (V.1,0) := by
      rw [map_add,map_smul,hVertical,
        smul_zero,add_zero]

/-- Exact derivative along a real parameter path
of the same analytic branch X from D35.

L is the local analytic logarithm of the exact
regular prefactor. The period is included in
the literal action but removed from the phase
used for the five-rank argument. -/
theorem d37_physical_phase_path
    (B q : ℝ)
    (X : TempoParam → TempoJointSpace)
    (L : TempoParam → ℂ)

    {p : TempoParam} {r : ℝ}
    (S : TempoA16Saddle p.1 p.2)
    {α z : ℂ}

    (he : 0 ≤ p.1)
    (hα : α^2 = I)
    (hX : AnalyticAt ℝ X p)
    (hL : AnalyticAt ℝ L p)

    (hXid :
      X p =
        (c18Params
          S.a S.b S.u S.h S.R p.1,z))

    (hPhi :
      AnalyticAt ℂ c18JointPhi (X p))

    (disk : C18Disk S.a S.b S.u S.h S.R
      p.2 p.1 r α)

    (hz : z ∈ ball (0:ℂ) r)

    (hstation :
      z*tempoSaddleH S.a S.b S.u S.h S.R
        p.1 (z^2) = ((B*p.1:ℝ):ℂ))

    (γ : ℝ → TempoParam)
    {t : ℝ} {d : TempoParam}
    (hγ0 : γ t = p)
    (hγ : HasDerivAt γ d t) :

    let V := fderiv ℝ X p d

    let D :=
      fderiv ℂ (d37ReducedAction B)
        (X p) (V.1,0)

    let L' := fderiv ℝ L p d

    HasDerivAt
      (fun v =>
        d37ReducedAction B (X (γ v)))
      D t ∧

    HasDerivAt
      (fun v =>
        d37ReducedAction B (X (γ v)) +
          c18Period (γ v).2)
      (D+c18Period d.2) t ∧

    HasDerivAt
      (fun v =>
        tempoUnwrappedPhase q
          (d37ReducedAction B (X (γ v)))
          (L (γ v)))
      (q*D.im+L'.im) t ∧

    HasDerivAt
      (fun v =>
        tempoUnwrappedPhase q
          (d37ReducedAction B (X (γ v))+
            c18Period (γ v).2)
          (L (γ v)))
      (q*(D+c18Period d.2).im+L'.im) t := by

  intro V D L'

  have hF :=
    d37_reduced_action_analytic B hPhi

  have hPhiPhysical :
      AnalyticAt ℂ c18JointPhi
        (c18Params S.a S.b S.u S.h S.R p.1,z) := by

    rw [← hXid]
    exact hPhi

  have hHorizontal :
      fderiv ℂ (d37ReducedAction B) (X p) V = D := by

    dsimp only [D]

    rw [hXid]

    exact d37_stationary_horizontal_derivative
      S he hα disk hz hstation
      hPhiPhysical V

  -- Pull the analytic D35 germ back along gamma.
  have hXd :
      HasFDerivAt X (fderiv ℝ X p)
        (γ t) := by

    rw [hγ0]
    exact hX.differentiableAt.hasFDerivAt

  have hXγ := hXd.comp_hasDerivAt t hγ

  have hFd :
      HasFDerivAt (d37ReducedAction B)
        ((fderiv ℂ (d37ReducedAction B)
          (X p)).restrictScalars ℝ)
        (X (γ t)) := by

    rw [hγ0]

    exact
      hF.differentiableAt.hasFDerivAt.restrictScalars ℝ

  have hA := hFd.comp_hasDerivAt t hXγ

  change HasDerivAt
    (fun v => d37ReducedAction B (X (γ v)))
    (fderiv ℂ (d37ReducedAction B) (X p) V)
    t at hA

  -- Exact disappearance of the z' component.
  rw [hHorizontal] at hA

  have hLd :
      HasFDerivAt L (fderiv ℝ L p)
        (γ t) := by
    rw [hγ0]
    exact hL.differentiableAt.hasFDerivAt

  have hLog := hLd.comp_hasDerivAt t hγ

  change HasDerivAt
    (fun v => L (γ v)) L' t at hLog

  -- Keep the exact C18 period when
  -- differentiating the literal action.
  have hLam :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      .comp_hasDerivAt t hγ

  change HasDerivAt
    (fun v => (γ v).2) d.2 t at hLam

  have hLamc :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt
      t hLam

  change HasDerivAt
    (fun v => ((γ v).2:ℂ))
    (d.2:ℂ) t at hLamc

  have hPeriod :
      HasDerivAt
        (fun v => c18Period (γ v).2)
        (c18Period d.2) t := by

    unfold c18Period

    exact
      ((hLamc.const_mul (2:ℂ)).mul_const
        (Real.pi:ℂ)).mul_const I

  have hLiteral := hA.add hPeriod

  have hAi :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt
      t hA

  have hLi :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt
      t hLog

  have hLiterali :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt
      t hLiteral

  refine ⟨hA,hLiteral,?_,?_⟩

  · unfold tempoUnwrappedPhase
    exact (hAi.const_mul q).add hLi

  · unfold tempoUnwrappedPhase
    exact (hLiterali.const_mul q).add hLi

end
end Nuttall.DeficitII
