import Nuttall.DeficitIIPhysicalAnalyticGeometry
import Nuttall.DeficitIICentralPhysicalSigns
import Nuttall.DeficitIISaddlePhysicalComposition
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- The actual D33 stationary root,
    including its exact C18 phase receipt. -/
structure A52StationaryData
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (z : ℂ)
    (B : ℝ) : Prop where

  size :
    (7/16:ℝ)*‖z‖ ≤ ‖((B*e:ℝ):ℂ)‖

  equation :
    z*tempoSaddleH
      S.a S.b S.u S.h S.R e (z^2) =
        ((B*e:ℝ):ℂ)

  literal :
    c18LiteralPhi
      S.a S.b S.u S.h S.R lam e f
      (c18W S.a S.b z) =

    c18JointPhi
      (c18Params S.a S.b S.u S.h S.R e,z) +
        c18Period lam

/-- Obtain the exact literal receipt from
    the existing D33/C18 data. -/
theorem a52_stationary_data_of_d33
    {e lam B r : ℝ}
    {α : ℂ}

    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (z : ℂ)

    (he : 0 ≤ e)
    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hα : α^2 = I)

    (disk :
      C18Disk S.a S.b S.u S.h S.R
        lam e r α)

    (hz :
      (7/16:ℝ)*‖z‖ ≤
        ‖((B*e:ℝ):ℂ)‖)

    (hstat :
      z*tempoSaddleH
        S.a S.b S.u S.h S.R e (z^2) =
          ((B*e:ℝ):ℂ))

    (hright : S.a < (c18W S.a S.b z).re)
    (htop : S.b ≤ (c18W S.a S.b z).im)

    (hsmall :
      ‖c18W S.a S.b z-
        cartPoint S.a S.b‖ < r^2)

    (hLift :
      c18ActualLift S.a S.b f
        (c18W S.a S.b z) = z) :

    A52StationaryData S f z B := by

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hsolve :
      2/S.R =
        1+e*(Real.log S.u+1-
          (9/4-2*Real.log 2)) := by

    simpa only [tempoSaddleC] using S.solve

  obtain ⟨_,_,_,_,_,hPhase,_⟩ :=
    c18_literal_point
      S.a S.b S.u S.h S.R lam e r
      α f (c18W S.a S.b z)
      hr hr1 hα hu S.h_pos S.b_pos
      S.a_eq S.b_eq hsolve disk
      hright htop hsmall

  rw [hLift] at hPhase

  refine ⟨hz,hstat,?_⟩

  rw [c18_joint_phi_literal
    S.a S.b S.u S.h S.R lam e
    α z S.b_pos hα
    (a18_lambda_eq S he)]

  exact hPhase

/-- A common real analytic germ of the
    EXACT stationary action.

    All supplied physical roots are
    identified by local uniqueness.

    The literal C18 period is retained
    until real parts are taken. -/
theorem a52_physical_real_action_germ
    (B : ℝ) :

    ∃ F : TempoParam → ℝ,
      ∃ r > 0, ∃ s > 0, ∃ L > 0,

        AnalyticAt ℝ F (0,1) ∧

        (∀ p ∈ ball ((0,1):TempoParam) r,
          ∀ p' ∈ ball ((0,1):TempoParam) r,

            |F p-F p'| ≤ L*dist p p') ∧

        ∀ {e lam : ℝ}
          (S : TempoA16Saddle e lam)
          (f : ℝ → ℝ)
          (z : ℂ),

          0 ≤ e →

          (e,lam) ∈
            ball ((0,1):TempoParam) r →

          z ∈ ball (0:ℂ) s →

          A52StationaryData S f z B →

          (d34Action B S f z).re =
            F (e,lam) := by

  let p₀ : TempoParam := (0,1)

  obtain ⟨Y,hYa,hY0,hYid⟩ :=
    d35_physical_parameter_germ

  let H (x : TempoParamSpace) : ℂ :=
    tempoJointH (Y x.1,x.2)

  let g (p : TempoParam) : ℂ :=
    ((B*p.1:ℝ):ℂ)

  have hMap :
      AnalyticAt ℝ
        (fun x : TempoParamSpace =>
          (Y x.1,x.2)) (p₀,0) := by
    have hfst : AnalyticAt ℝ (fun x : TempoParamSpace => x.1) (p₀,(0:ℂ)) := analyticAt_fst
    have hsnd : AnalyticAt ℝ (fun x : TempoParamSpace => x.2) (p₀,(0:ℂ)) := analyticAt_snd
    exact (AnalyticAt.comp (f := fun x : TempoParamSpace => x.1) hYa hfst).prod hsnd

  have hMap0 :
      (Y p₀,(0:ℂ)) =
        tempoJointBase := by

    rw [show Y p₀ =
      tempoJointBase.1 from hY0]

    rfl

  have hHa :
      AnalyticAt ℝ H (p₀,0) := by

    have E :
        AnalyticAt ℝ tempoJointH
          (Y p₀,(0:ℂ)) := by

      rw [hMap0]

      exact tempoJointH_analytic.restrictScalars
        (𝕜:=ℝ)

    exact AnalyticAt.comp (f := fun x : TempoParamSpace => (Y x.1,x.2)) E hMap

  have hbase :
      tempoJointH tempoJointBase = 1 := by

    have E :=
      tempoJointH_literal 0 2 1 1 2 0 0

    rw [tempoSaddleH_limit_value] at E

    have hsqrt :
        Real.sqrt (2*(2:ℝ)) = 2 := by

      rw [show (2:ℝ)*2 = 2^2 by norm_num,
        Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

    simpa [tempoJointBase,hsqrt] using E

  have hH0 : H (p₀,0) = 1 := by

    change tempoJointH
      (Y p₀,(0:ℂ)) = 1

    rw [hMap0]

    exact hbase

  have hg :
      AnalyticAt ℝ g p₀ :=

    (Complex.ofRealCLM.analyticAt _).comp
      (analyticAt_const.mul analyticAt_fst)

  have hg0 : g p₀ = 0 := by
    simp [g,p₀]

  -- Unique analytic stationary branch.
  -- No second physical saddle is chosen.

  obtain ⟨Z,hZa,hZ0,s,hs,hZ⟩ :=
    tempoSaddle_joint_branch_unique
      H g p₀ hHa hH0 hg hg0

  let Q (p : TempoParam) : TempoJointSpace :=
    (Y p,Z p)

  have hQa : AnalyticAt ℝ Q p₀ :=
    hYa.prod hZa

  have hQ0 : Q p₀ = tempoJointBase := by

    change (Y p₀,Z p₀) = tempoJointBase

    rw [hZ0]

    exact hMap0

  have hPhi :
      AnalyticAt ℝ
        (fun p => c18JointPhi (Q p)) p₀ := by

    have E :
        AnalyticAt ℝ c18JointPhi (Q p₀) := by

      rw [hQ0]

      exact c18_joint_analytic.2.1.restrictScalars
        (𝕜:=ℝ)

    exact E.comp hQa

  have hCoord (i : Fin 7) :
      AnalyticAt ℝ
        (fun p : TempoParam => Y p i) p₀ :=
    analyticAt_pi_iff.mp hYa i

  have hW :
      AnalyticAt ℝ
        (fun p => c18JointW (Q p)) p₀ := by

    change AnalyticAt ℝ
      (fun p : TempoParam =>
        Y p 0 + Y p 1*I + I*(Z p)^2) p₀

    exact
      (((hCoord 0).add
        ((hCoord 1).mul analyticAt_const)).add
        (analyticAt_const.mul (hZa.pow 2)))

  let F (p : TempoParam) : ℝ :=
    (c18JointPhi (Q p) -
      g p*c18JointW (Q p)).re

  have hFa : AnalyticAt ℝ F p₀ :=

    (Complex.reCLM.analyticAt _).comp
      (hPhi.sub (hg.mul hW))

  -- Same local Lipschitz mechanism as D31.

  obtain ⟨L₀,hL₀⟩ :=
    hFa.hasStrictFDerivAt.isBigO_sub.bound

  obtain ⟨rL,hrL,hLBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hL₀

  obtain ⟨rY,hrY,hYBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hYid

  obtain ⟨rZ,hrZ,hZBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hZ

  let L := max L₀ 1

  let r := min (1/4:ℝ)
    (min rL (min rY rZ))

  have hL : 0 < L :=
    zero_lt_one.trans_le (le_max_right _ _)

  have hr : 0 < r :=
    lt_min (by norm_num)
      (lt_min hrL (lt_min hrY hrZ))

  have hrL' : r ≤ rL :=
    (min_le_right _ _).trans
      (min_le_left _ _)

  have hrY' : r ≤ rY :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans
        (min_le_left _ _))

  have hrZ' : r ≤ rZ :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans
        (min_le_right _ _))

  refine ⟨F,r,hr,s,hs,L,hL,hFa,?_,?_⟩

  · intro p hp p' hp'

    have hPair :
        (p,p') ∈ ball (p₀,p₀) rL := by

      rw [mem_ball,Prod.dist_eq]

      exact max_lt
        ((mem_ball.mp hp).trans_le hrL')
        ((mem_ball.mp hp').trans_le hrL')

    have E := hLBall (p,p') hPair

    change ‖F p-F p'‖ ≤
      L₀*‖p-p'‖ at E

    rw [dist_eq_norm]

    exact
      (by
        simpa only [Real.norm_eq_abs]
          using E.trans
            (mul_le_mul_of_nonneg_right
              (le_max_left L₀ 1)
              (norm_nonneg (p-p'))))

  · intro e lam S f z he hp hz hData

    have hLamDist :
        |lam-1| < (1:ℝ)/4 := by

      have E := mem_ball.mp hp

      change
        dist (e,lam) p₀ < r at E

      rw [Prod.dist_eq] at E

      have H :=
        (le_max_right
          (dist e p₀.1)
          (dist lam p₀.2)).trans_lt E

      exact
        (by simpa [p₀,Real.dist_eq]
          using (H.trans_le (min_le_left _ _)))

    have hlam : 0 < lam := by
      linarith only [(abs_lt.mp hLamDist).1]

    have hlamU : lam ≤ 4/3 := by
      linarith only [(abs_lt.mp hLamDist).2]

    -- D35 identifies the supplied
    -- physical parameters.

    have hYP :
        Y (e,lam) =
          c18Params S.a S.b S.u S.h S.R e :=

      hYBall (e,lam)
        (ball_subset_ball hrY' hp)
        he hlam hlamU S

    have hEq :
        z*H ((e,lam),z^2) =
          g (e,lam) := by

      change z*tempoJointH
        (Y (e,lam),z^2) =
          ((B*e:ℝ):ℂ)

      rw [hYP]

      exact
        (show z*tempoJointH
          (c18Params S.a S.b S.u S.h S.R e,z^2) =
            ((B*e:ℝ):ℂ) by
          unfold c18Params
          rw [tempoJointH_literal]
          exact hData.equation)

    -- Identify THIS root with the
    -- analytic branch, by uniqueness.

    have hzEq : z = Z (e,lam) :=

      (hZBall (e,lam)
        (ball_subset_ball hrZ' hp)).2
          z hz hEq

    have hQeq :
        Q (e,lam) =
          (c18Params S.a S.b S.u S.h S.R e,z) := by

      simp only [Q,hYP,← hzEq]

    -- Exact literal action.
    -- The period has zero real part.

    unfold d34Action F

    dsimp only
    rw [hQeq,c18_joint_w_literal,hData.literal]

    simp only [
      g,Complex.sub_re,Complex.add_re,
      c18_period_real,add_zero]

end
end Nuttall.DeficitII



