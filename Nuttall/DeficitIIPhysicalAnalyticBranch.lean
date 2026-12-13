import Nuttall.DeficitIIPhysicalAnalyticGeometry
import Nuttall.DeficitIISaddlePrefactorLiteral
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

theorem d35_physical_analytic_branch
    (B : ℝ) (hB : 0 < B) :

    ∃ X : TempoParam → TempoJointSpace,

      AnalyticAt ℝ X (0,1) ∧
      X (0,1) = tempoJointBase ∧

      AnalyticAt ℝ
        (fun p => d17P B (X p)) (0,1) ∧

      ∃ s > 0,

        ∀ᶠ p in 𝓝 ((0,1):TempoParam),

          AnalyticAt ℝ X p ∧
          AnalyticAt ℝ
            (fun v => d17P B (X v)) p ∧

          (0 ≤ p.1 →
            0 < p.2 →
            p.2 ≤ 4/3 →

            ∀ (S : TempoA16Saddle p.1 p.2)
              (z : ℂ),

              z ∈ ball (0:ℂ) s →

              z*tempoSaddleH
                S.a S.b S.u S.h S.R p.1 (z^2)
                  = ((B*p.1:ℝ):ℂ) →

              X p =
                (c18Params
                  S.a S.b S.u S.h S.R p.1,z)) := by

  let p0 : TempoParam := (0,1)

  obtain ⟨Y,hY,hY0,hYid⟩ :=
    d35_physical_parameter_germ

  let H (x : TempoParamSpace) :=
    tempoJointH (Y x.1,x.2)

  let w (p : TempoParam) : ℂ :=
    ((B*p.1:ℝ):ℂ)

  have hMap :
      AnalyticAt ℝ
        (fun x : TempoParamSpace =>
          (Y x.1,x.2)) (p0,0) := by
    have hfst : AnalyticAt ℝ (fun x : TempoParamSpace => x.1) (p0, (0:ℂ)) := analyticAt_fst
    have hsnd : AnalyticAt ℝ (fun x : TempoParamSpace => x.2) (p0, (0:ℂ)) := analyticAt_snd
    exact (AnalyticAt.comp (f := fun x : TempoParamSpace => x.1) hY hfst).prod hsnd

  have hOuter :
      AnalyticAt ℝ tempoJointH
        (Y p0,0) := by
    rw [hY0]
    exact tempoJointH_analytic.restrictScalars
      (𝕜:=ℝ)

  have hH : AnalyticAt ℝ H (p0,0) := by
    change AnalyticAt ℝ
      (tempoJointH ∘
        (fun x : TempoParamSpace =>
          (Y x.1,x.2))) (p0,0)
    exact AnalyticAt.comp (f := fun x : TempoParamSpace => (Y x.1,x.2)) hOuter hMap

  have hbase : tempoJointH tempoJointBase = 1 := by
    have J := tempoJointH_literal 0 2 1 1 2 0 0
    rw [tempoSaddleH_limit_value] at J
    have hs : Real.sqrt (2*(2:ℝ)) = 2 := by
      norm_num
    simpa [tempoJointBase,hs] using J

  have hH0 : H (p0,0) = 1 := by
    unfold H
    rw [hY0]
    exact hbase

  have hw : AnalyticAt ℝ w p0 :=
    (Complex.ofRealCLM.analyticAt _).comp
      (analyticAt_const.mul analyticAt_fst)

  have hw0 : w p0 = 0 := by
    simp [w,p0]

  obtain ⟨Z,hZ,hZ0,s,hs,hUnique⟩ :=
    tempoSaddle_joint_branch_unique
      H w p0 hH hH0 hw hw0

  let X (p : TempoParam) : TempoJointSpace :=
    (Y p,Z p)

  have hX : AnalyticAt ℝ X p0 :=
    hY.prod hZ

  have hX0 : X p0 = tempoJointBase := by
    exact Prod.ext hY0 hZ0

  have hP :=
    (d17_prefactor_germ
      B hB X p0 hX hX0).1

  refine ⟨X,hX,hX0,hP,s,hs,?_⟩

  filter_upwards [
    hX.eventually_analyticAt,
    hP.eventually_analyticAt,
    hYid,hUnique]
    with p hXp hPp hYp hUp

  refine ⟨hXp,hPp,?_⟩

  intro he hlam hlamU S z hz hstat

  have hYeq := hYp he hlam hlamU S

  have hEq : z*H (p,z^2) = w p := by
    change z * tempoJointH (Y p,z^2) = ((B*p.1:ℝ):ℂ)
    rw [hYeq]
    unfold c18Params
    rw [tempoJointH_literal]
    exact hstat

  have hZeq : z = Z p :=
    hUp.2 z hz hEq

  exact Prod.ext hYeq hZeq.symm

end
end Nuttall.DeficitII
