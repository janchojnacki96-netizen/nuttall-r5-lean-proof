import Nuttall.DeficitIISaddleLiteralPhaseMatch
import Nuttall.DeficitIIPhysicalJointNeighborhood
import Nuttall.DeficitIIPrefactorLog
import Nuttall.DeficitIISaddlePrefactorLiteral
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- The two sheets coincide at the radial origin,
for every joint parameter vector. -/
private theorem d38_phi_axis
    (Y : TempoJointParams) :
    c18JointPhi (Y,0) = 0 := by
  simp [c18JointPhi,c18JointLocal,
    c18JointSheet,c18JointT]

/-- Exact first differential of the common
phase at the limiting physical point. -/
theorem d38_joint_phase_flat
    (α : ℂ) (hα : α^2 = I) :
    fderiv ℂ c18JointPhi tempoJointBase = 0 := by

  let Y := tempoJointBase.1

  let D :=
    fderiv ℂ c18JointPhi tempoJointBase

  have hD :
      HasFDerivAt c18JointPhi D (Y,0) :=
    c18_joint_analytic.2.1.differentiableAt.hasFDerivAt

  -- Horizontal directions: exact zero phase.
  have hHorizontal (U : TempoJointParams) :
      D (U,0) = 0 := by

    have hpath₁ :
        HasDerivAt
          (fun v : ℂ => Y+v • U) U 0 := by

      simpa using
        ((hasDerivAt_id' (0:ℂ)).smul_const U).const_add Y

    have hpath :
        HasDerivAt
          (fun v : ℂ => (Y+v • U,(0:ℂ)))
          (U,0) 0 :=
      hpath₁.prodMk
        (hasDerivAt_const (0:ℂ) (0:ℂ))

    have hD' :
        HasFDerivAt c18JointPhi D
          ((fun v : ℂ =>
            (Y+v • U,(0:ℂ))) 0) := by
      simpa only [zero_smul,add_zero] using hD

    have H := hD'.comp_hasDerivAt (f := fun v : ℂ => (Y + v • U, (0:ℂ))) 0 hpath

    change HasDerivAt
      (fun v : ℂ =>
        c18JointPhi (Y+v • U,0))
      (D (U,0)) 0 at H

    have heq :
        (fun v : ℂ =>
          c18JointPhi (Y+v • U,0)) =
        (fun _ : ℂ => (0:ℂ)) :=
      funext (fun v => d38_phi_axis _)

    rw [heq] at H

    exact H.deriv.symm.trans
      (hasDerivAt_const (0:ℂ) (0:ℂ)).deriv

  -- Radial direction: C18's exact derivative.
  have hsqrt : Real.sqrt (2*(2:ℝ)) = 2 := by
    rw [show (2:ℝ)*2 = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

  have hY :
      c18Params 0 2 1 1 2 0 = Y := by
    simp [Y,c18Params,tempoJointBase,hsqrt]

  obtain ⟨r,hr,hr1,hDisk⟩ :=
    c18_common_physical_disk

  have hpar :
      ‖c18Params 0 2 1 1 2 0-
        tempoJointBase.1‖ < r := by
    rw [hY]
    change ‖Y-Y‖ < r
    simpa using hr

  have disk :=
    hDisk 0 2 1 1 2 1 0 α
      hpar hα
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by norm_num)

  have hpath :
      HasDerivAt
        (fun v : ℂ => (Y,v))
        (0,1) 0 :=
    (hasDerivAt_const (0:ℂ) Y).prodMk
      (hasDerivAt_id' (0:ℂ))

  have hV := hD.comp_hasDerivAt 0 hpath

  change HasDerivAt
    (fun v : ℂ => c18JointPhi (Y,v))
    (D (0,1)) 0 at hV

  have hEq :
      (fun v : ℂ => c18JointPhi (Y,v)) =
        tempoSaddleLiftedPhase
          0 2 1 1 2 1 0 α := by

    funext v
    rw [← hY]

    exact c18_joint_phi_literal
      0 2 1 1 2 1 0 α v
      (by norm_num) hα (by norm_num)

  have hZero :
      HasDerivAt
        (fun v : ℂ => c18JointPhi (Y,v))
        0 0 := by

    rw [hEq]

    simpa using
      disk.derivative (0:ℂ) (mem_ball_self hr)

  have hVertical : D (0,1) = 0 :=
    hV.deriv.symm.trans hZero.deriv

  apply ContinuousLinearMap.ext

  intro v

  change D v = 0

  have hsplit :
      v = (v.1,0)+
        v.2 • ((0,1):TempoJointSpace) := by
    apply Prod.ext <;> simp

  calc
    D v =
        D ((v.1,0)+
          v.2 • ((0,1):TempoJointSpace)) :=
      congrArg (fun w => D w) hsplit

    _ = 0 := by
      rw [map_add,map_smul,hHorizontal,
        hVertical,smul_zero,add_zero]

/-- Exactly the reduced action used by D36
and D37 on the physical chart. -/
def d38Action
    (B : ℝ)
    (X : TempoParam → TempoJointSpace)
    (p : TempoParam) : ℂ :=
  c18JointPhi (X p)-
    ((B*p.1:ℝ):ℂ)*c18JointW (X p)

/-- Quantitative imaginary derivative estimates
from the actual analytic germ, not a pointwise
action remainder. -/
theorem d38_action_germ_slopes
    (B : ℝ)
    (α : ℂ) (hα : α^2 = I)
    (X : TempoParam → TempoJointSpace)
    (hX : AnalyticAt ℝ X (0,1))
    (hX0 : X (0,1) = tempoJointBase) :

    ∃ C > 0,

      ∀ᶠ p in 𝓝 ((0,1):TempoParam),

        AnalyticAt ℝ (d38Action B X) p ∧

        |(fderiv ℝ (d38Action B X)
          p (1,0)).im+2*B|
            ≤ C*dist p (0,1) ∧

        |(fderiv ℝ (d38Action B X)
          p (0,1)).im|
            ≤ C*dist p (0,1) := by

  let p0 : TempoParam := (0,1)

  let E (p : TempoParam) : ℂ :=
    ((B*p.1:ℝ):ℂ)

  let W (p : TempoParam) : ℂ :=
    c18JointW (X p)

  have hPhiOuter :
      AnalyticAt ℂ c18JointPhi (X p0) := by
    rw [show X p0 = tempoJointBase from hX0]
    exact c18_joint_analytic.2.1

  have hPhi :
      AnalyticAt ℝ
        (fun p => c18JointPhi (X p)) p0 :=
    (hPhiOuter.restrictScalars
      (𝕜:=ℝ)).comp hX

  have hp (j : Fin 7) :
      AnalyticAt ℂ
        (fun v : TempoJointSpace => v.1 j)
        tempoJointBase :=
    (((ContinuousLinearMap.proj j :
        TempoJointParams →L[ℂ] ℂ)).comp
        (ContinuousLinearMap.fst ℂ
          TempoJointParams ℂ)).analyticAt _

  have hWOuter :
      AnalyticAt ℂ c18JointW tempoJointBase := by
    unfold c18JointW tempoJointW c18Square
    exact ((hp 0).add
      ((hp 1).mul analyticAt_const)).add
        (analyticAt_const.mul
          (analyticAt_snd.pow 2))

  have hWAt :
      AnalyticAt ℂ c18JointW (X p0) := by
    rw [show X p0 = tempoJointBase from hX0]
    exact hWOuter

  have hWa : AnalyticAt ℝ W p0 :=
    (hWAt.restrictScalars (𝕜:=ℝ)).comp hX

  have hEa : AnalyticAt ℝ E p0 :=
    (Complex.ofRealCLM.analyticAt _).comp
      (analyticAt_const.mul analyticAt_fst)

  have hA : AnalyticAt ℝ (d38Action B X) p0 :=
    hPhi.sub (hEa.mul hWa)

  -- The exact base derivative, before estimating.
  have hPhiD₀ :
      HasFDerivAt c18JointPhi
        (0:TempoJointSpace →L[ℂ] ℂ)
        (X p0) := by

    rw [show X p0 = tempoJointBase from hX0]

    have H :=
      c18_joint_analytic.2.1.differentiableAt.hasFDerivAt

    rw [d38_joint_phase_flat α hα] at H

    exact H

  have hPhiD :
      HasFDerivAt
        (fun p => c18JointPhi (X p))
        (0:TempoParam →L[ℝ] ℂ) p0 := by

    simpa only [ContinuousLinearMap.restrictScalars_zero, ContinuousLinearMap.zero_comp, Function.comp_def] using
      (hPhiD₀.restrictScalars ℝ).comp p0
        hX.differentiableAt.hasFDerivAt

  let DE :=
    Complex.ofRealCLM.comp
      (B • ContinuousLinearMap.fst ℝ ℝ ℝ)

  have hDE : HasFDerivAt E DE p0 := by

    have H :=
      (hasFDerivAt_fst
        (𝕜:=ℝ) (p:=p0)).const_mul B

    exact Complex.ofRealCLM.hasFDerivAt.comp p0 H

  have hE0 : E p0 = 0 := by
    simp [E,p0]

  have hW0 : W p0 = 2*I := by
    unfold W
    rw [show X p0 = tempoJointBase from hX0]
    norm_num [c18JointW,tempoJointW,
      c18Square,tempoJointBase]

  have hAd :=
    hPhiD.sub
      (hDE.mul hWa.differentiableAt.hasFDerivAt)

  have hBase (v : TempoParam) :
      fderiv ℝ (d38Action B X) p0 v =
        -(2*I*(B:ℂ)*(v.1:ℂ)) := by

    change fderiv ℝ
      ((fun p => c18JointPhi (X p))-E*W)
      p0 v = _

    rw [hAd.fderiv]

    simp [hE0,hW0,DE,smul_eq_mul,
      ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply] <;>
      push_cast <;> ring

  -- Analyticity of the derivative provides
  -- a linear, quantitative variation bound.
  obtain ⟨C,hC⟩ :=
    hA.fderiv.differentiableAt.isBigO_sub.bound

  let K := max C 1

  have hK : 0 < K :=
    zero_lt_one.trans_le (le_max_right _ _)

  refine ⟨K,hK,?_⟩

  filter_upwards [
    hA.eventually_analyticAt,hC]
    with p hpa hCp

  have hn :
      ‖fderiv ℝ (d38Action B X) p-
        fderiv ℝ (d38Action B X) p0‖
          ≤ K*dist p p0 := by

    rw [dist_eq_norm]

    exact hCp.trans
      (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (norm_nonneg _))

  have hdir (v : TempoParam)
      (hv : ‖v‖ ≤ 1) :

      ‖fderiv ℝ (d38Action B X) p v-
        fderiv ℝ (d38Action B X) p0 v‖
          ≤ K*dist p p0 := by

    rw [← ContinuousLinearMap.sub_apply]

    exact
      (ContinuousLinearMap.le_opNorm_of_le
        (fderiv ℝ (d38Action B X) p-
         fderiv ℝ (d38Action B X) p0) hv).trans
        (by simpa using hn)

  have hε :=
    (Complex.abs_im_le_norm _).trans
      (hdir (1,0) (by norm_num))

  have hLam :=
    (Complex.abs_im_le_norm _).trans
      (hdir (0,1) (by norm_num))

  rw [Complex.sub_im,hBase] at hε hLam

  refine ⟨hpa,?_,?_⟩

  · simpa [Complex.mul_im,Complex.mul_re,
      sub_eq_add_neg] using hε

  · simpa [Complex.mul_im,Complex.mul_re]
      using hLam

end
end Nuttall.DeficitII
