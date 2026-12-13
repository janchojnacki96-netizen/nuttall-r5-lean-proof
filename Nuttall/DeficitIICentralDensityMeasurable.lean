import Nuttall.DeficitIISignedCentralPhase
import Nuttall.DeficitIICorrectionMomentAnalytic
import Nuttall.DeficitIICorrectionLipschitzFTC
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Batteries.Tactic.OpenPrivate

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open scoped Topology NNReal

noncomputable section

open private orientedG_continuousAt
  from Nuttall.DeficitIRightStripPhase

/-- Local measurability of the literal C14/C29
density, on the actual shifted central contour.

No integrability or wing estimates assumed. -/
theorem c30_central_density_measurable
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (χ : ℝ → ℝ)
    (xstar : ℝ)
    (J : NNReal)

    (hq : 0 < q)
    (he : 0 < e)

    (hstrip : 1 < 4*(q:ℝ)*e*xstar)

    (hside : ∀ y ∈ Icc (-S.b) S.b,
      S.a ≤ χ y)

    (hLip : ∀ y ∈ Icc (-S.b) S.b,
      ∀ z ∈ Icc (-S.b) S.b,
        |χ y-χ z| ≤ (J:ℝ)*|y-z|) :

    AEStronglyMeasurable

      (c14GlobalDensity q e S.b xstar χ
        (c18LiteralG
          S.a S.b S.u S.h S.R lam e χ)
        (calibratedMellinLevel
          S.a S.u S.h S.R lam e))

      (volume.restrict (Icc (-S.b) S.b)) := by

  let U := Icc (-S.b) S.b
  let d : ℝ := 4*(q:ℝ)*e
  let X := correctionX S.b xstar e χ
  let γ := correctionPoint S.b xstar e χ

  let G :=
    c18LiteralG
      S.a S.b S.u S.h S.R lam e χ

  let ell :=
    calibratedMellinLevel
      S.a S.u S.h S.R lam e

  let p (y : ℝ) :=
    rootSheet S.a S.u (γ y)
      (closedStripRoot S.a S.b (γ y))

  have hd : 0 < d := by
    unfold d
    positivity

  have hxstar : 0 < xstar := by
    by_contra! H
    have H' := mul_nonpos_of_nonneg_of_nonpos
      hd.le H
    change 1 < d*xstar at hstrip
    linarith only [H',hstrip]

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hR : 0 < S.R := by
    linarith only [S.R_box.1]

  have hγ : Continuous γ :=
    (correctionPoint_lipschitzWith
      (xstar := xstar) (ε := e)
      (L := J) S.b_pos.le hLip).continuous

  have him (y : ℝ) : (γ y).im = y := by
    simp [γ,correctionPoint]

  have hpos (y : ℝ) : 0 < (γ y).re :=
    hxstar.trans_le
      (correctionPoint_re_lower S.b xstar e χ y)

  -- The actual epsilon^6 displacement puts
  -- every central point strictly on the right.
  have hright :
      ∀ y ∈ U, χ y < (γ y).re := by

    intro y hy

    change χ y <
      (cartPoint
        (correctionX S.b xstar e χ y) y).re

    rw [cartPoint_re,correctionX,
      correctionHeight_eq hy]

    exact
      (lt_add_of_pos_right _
        (pow_pos he 6)).trans_le
        (le_max_right _ _)

  -- Full complex G, including the real-axis
  -- point, on the correct completed sheet.
  have hOrient :
      ContinuousOn
        (fun y =>
          orientedG S.u S.h S.R lam e
            1 (γ y) (p y)) U := by

    intro y hy

    have hyw : (γ y).im ∈
        Icc (-S.b) S.b := by
      rwa [him]

    have hxa : S.a ≤ (γ y).re :=
      (hside y hy).trans (hright y hy).le

    obtain ⟨hp0,_,hp1,_,_,_,_⟩ :=
      c24_closed_branches
        hu S.h_pos S.a_eq S.b_eq
        hxa hyw (Or.inl (hpos y))

    have hT :
        ContinuousAt
          (fun z =>
            closedStripRoot S.a S.b (γ z)) y :=
      continuousAt_closedStripRoot
        (a := fun _ : ℝ => S.a)
        (b := fun _ : ℝ => S.b)
        (w := γ)
        continuousAt_const continuousAt_const
        hγ.continuousAt hyw

    have hlin :
        ContinuousAt
          (fun z : ℝ => (S.a:ℂ)-γ z) y :=
      continuousAt_const.sub hγ.continuousAt

    have hp : ContinuousAt p y := by
      unfold p rootSheet
      exact (hlin.add hT).div_const _

    exact
      (orientedG_continuousAt
        (u := fun _ : ℝ => S.u)
        (h := fun _ : ℝ => S.h)
        (R := fun _ : ℝ => S.R)
        (lam := fun _ : ℝ => lam)
        (ε := fun _ : ℝ => e)
        (w := γ) (p := p)
        1 continuousAt_const continuousAt_const
        continuousAt_const hR.ne' S.h_pos.ne'
        continuousAt_const continuousAt_const
        hγ.continuousAt hp
        (by simpa only [one_mul] using hp0)
        hp1).continuousWithinAt

  have hG : ContinuousOn (fun y => G (γ y)) U := by

    apply hOrient.congr
    intro y hy

    have hRoot :=
      c23_right_root
        (a := S.a) (w := γ y) (χ := χ)
        S.b_pos
        (by rwa [him])
        (by rw [him]; exact hside y hy)
        (by rw [him]; exact hright y hy)

    unfold G c18LiteralG
    dsimp only
    rw [hRoot]

    simp only [p,orientedG,localG,one_mul]

  -- Existing analytic correction weight on
  -- the genuine Dirichlet convergence domain.
  have hDomain :
      MapsTo γ U {w : ℂ | 1 < d*w.re} := by

    intro y hy

    change 1 < d*(γ y).re

    exact hstrip.trans_le
      (mul_le_mul_of_nonneg_left
        (correctionPoint_re_lower
          S.b xstar e χ y) hd.le)

  have hRaw :
      ContinuousOn
        (fun y =>
          correctionMomentIntegrand
            q 0 d e (γ y)) U :=
    (correctionMoment_analyticOnNhd
      hd q 0 e).continuousOn.comp'
        hγ.continuousOn hDomain

  have hGauge :
      ContinuousOn
        (fun y =>
          Complex.exp
            ((q:ℂ)*(2*G (γ y)-ell))) U := by

    apply Complex.continuous_exp.comp_continuousOn
    exact continuousOn_const.mul
      ((continuousOn_const.mul hG).sub
        continuousOn_const)

  -- Exact conversion of the analytic raw
  -- weight into the literal Fredholm weight.
  have hWeight :
      ContinuousOn
        (fun y =>
          tempoFredholmWeight
            q d e G ell (γ y)) U := by

    apply (hRaw.mul hGauge).congr

    intro y hy

    unfold tempoFredholmWeight
      correctionMomentIntegrand firstModeWeight

    simp only [pow_zero,one_mul]

    rw [show
      (q:ℂ)*(2*G (γ y)-
        physicalMellinPotential e (γ y)-ell) =
      -((q:ℂ)*physicalMellinPotential e (γ y))+
        (q:ℂ)*(2*G (γ y)-ell)
      by ring,
      Complex.exp_add]

    simp only [Pi.mul_apply]
    ring

  -- The tangent is Borel measurable.
  -- No differentiability at switches needed.
  let τ (y : ℝ) :=
    ((deriv X y : ℝ):ℂ)+I

  have hτ : Measurable τ := by
    unfold τ
    exact
      (Complex.continuous_ofReal.measurable.comp
        (measurable_deriv X)).add measurable_const

  have hU : MeasurableSet U :=
    measurableSet_Icc

  change AEStronglyMeasurable
    (fun y =>
      τ y * tempoFredholmWeight
        q d e G ell (γ y) / tempoContourDen)
    (volume.restrict U)

  simpa only [div_eq_mul_inv, Pi.mul_def] using
    ((hτ.aestronglyMeasurable.mul
      (hWeight.aestronglyMeasurable hU)).mul
        (aestronglyMeasurable_const (b := tempoContourDen⁻¹)))

end
end Nuttall.DeficitII
