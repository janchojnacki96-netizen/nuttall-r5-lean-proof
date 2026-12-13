import Nuttall.DeficitIIExteriorPartition
import Nuttall.DeficitIIExteriorLiteralDerivative
import Nuttall.DeficitIICorrectionMomentAnalytic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open scoped ComplexConjugate Topology

noncomputable section

/-- Only the exterior part of the TRUE
complement of the two saddle windows. -/
def c47ExteriorSet
    (q : ℕ) (b ystar : ℝ) : Set ℝ :=
  {y : ℝ | b < |y|} ∩
    c43Remainder q ystar

/-- Local measurability on every measurable
subset of the actual exterior remainder.

C22/B9 on the upper vertical;
C42 reflection on the lower vertical.

No statement about either window interior,
global integrability, or phase decay. -/
theorem c47_exterior_density_measurable
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q p : ℕ)
    (χ : ℝ → ℝ)
    (xstar ystar : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (hp : (q:ℝ)*lam = (p:ℝ))

    (hstrip : 1 < 4*(q:ℝ)*e*xstar)

    (hχc :
      ContinuousOn χ (Icc (-S.b) S.b))

    (hends :
      χ (-S.b) = S.a ∧ χ S.b = S.a)

    (hχ : ∀ y ∈ Ioo (-S.b) S.b,
      S.a < χ y)

    (hgap : S.a+e^6 ≤ xstar) :

    let ν :=
      c14GlobalDensity q e S.b xstar χ
        (c18LiteralG
          S.a S.b S.u S.h S.R lam e χ)
        (calibratedMellinLevel
          S.a S.u S.h S.R lam e)

    ∀ T : Set ℝ,
      MeasurableSet T →
      T ⊆ c47ExteriorSet q S.b ystar →

      AEStronglyMeasurable ν
        (volume.restrict T) := by

  intro ν

  let E := c43Remainder q ystar
  let U := Ioi S.b ∩ E
  let L := (fun y : ℝ => -y) ⁻¹' U

  let d : ℝ := 4*(q:ℝ)*e

  let γ := cartPoint xstar

  let G :=
    c18LiteralG
      S.a S.b S.u S.h S.R lam e χ

  let ell :=
    calibratedMellinLevel
      S.a S.u S.h S.R lam e

  have hd : 0 < d := by
    unfold d
    positivity

  have hxstar : 0 < xstar := by
    by_contra! H

    have H' :=
      mul_nonpos_of_nonneg_of_nonpos
        hd.le H

    change 1 < d*xstar at hstrip
    linarith only [H',hstrip]

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hlo : χ (-S.b)+e^6 ≤ xstar := by
    rwa [hends.1]

  have hhi : χ S.b+e^6 ≤ xstar := by
    rwa [hends.2]

  have hγ : Continuous γ := by
    unfold γ cartPoint
    fun_prop

  -- Both closed saddle windows are removed.
  have hEopen : IsOpen E := by
    unfold E c43Remainder c14Window
    exact
      (isClosed_Icc.union isClosed_Icc
        ).isOpen_compl

  have hUopen : IsOpen U :=
    isOpen_Ioi.inter hEopen

  have hLopen : IsOpen L :=
    hUopen.preimage continuous_neg

  -- The actual analytic G producer used
  -- by C22, restricted to U only.
  have hG :
      ContinuousOn (fun y => G (γ y)) U := by

    intro y hy

    have hAbove : S.b < (γ y).im := by
      simpa only [γ,cartPoint_im] using (show S.b < y from hy.1)

    have hOff :
        γ y ∉ curvedCut S.b χ := by

      intro H

      exact (not_lt_of_ge H.1.2) hAbove

    have hIm : (γ y).im ≠ 0 :=
      (S.b_pos.trans hAbove).ne'

    have hAn : AnalyticAt ℂ G (γ y) :=
      (actual_curvedG_and_phase_analytic_nonreal_off_cut
        (h := S.h) (R := S.R)
        (lam := lam) (ε := e)
        S.b_pos hu hχc
        hends.1 hends.2 hχ
        hOff hIm).1

    exact
      (hAn.continuousAt.comp
        (f := γ) hγ.continuousAt
      ).continuousWithinAt

  -- B9 on the actual positive Dirichlet strip.
  have hDomain :
      MapsTo γ U {w : ℂ | 1 < d*w.re} := by

    intro y hy

    change 1 < d*(γ y).re

    simpa only [γ,cartPoint_re]
      using hstrip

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

  -- Literal identity, with the original
  -- calibration and Dirichlet weight.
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

  -- The actual correction contour is vertical
  -- on U, with its exact upward tangent I.
  have hUpper : ContinuousOn ν U := by

    apply ((continuousOn_const.mul hWeight
      ).div_const tempoContourDen).congr

    intro y hy

    have hyAbs : S.b < |y| :=
      hy.1.trans_le (le_abs_self y)

    have hpt :=
      correctionPoint_eq_vertical_outside
        S.b_pos.le hlo hhi hyAbs

    have hτ :=
      c14_exterior_deriv_zero
        S.b_pos.le hlo hhi hyAbs

    change
      (((deriv (correctionX
        S.b xstar e χ) y:ℝ):ℂ)+I) *
        tempoFredholmWeight q d e G ell
          (correctionPoint S.b xstar e χ y) /
            tempoContourDen =
      I*tempoFredholmWeight q d e G ell
        (γ y)/tempoContourDen

    rw [hpt,hτ,Complex.ofReal_zero,zero_add]

  -- C42: no new branch calculation below.
  have hRef :
      ∀ y > S.b, ν (-y) = conj (ν y) :=

    c42_literal_density_reflection
      q p χ hq he hu S.b_pos hxstar
      hlo hhi hp

  have hLower : ContinuousOn ν L := by

    have hNeg :
        MapsTo (fun y : ℝ => -y) L U :=
      fun y hy => hy

    have H :=
      Complex.continuous_conj.comp_continuousOn'
        (hUpper.comp'
          continuous_neg.continuousOn hNeg)

    apply H.congr

    intro y hy

    have hy' : -y ∈ U := hy

    simpa only [neg_neg] using
      hRef (-y) hy'.1

  -- Exact exterior domain, with both
  -- original windows still excluded.
  have hCover :
      c47ExteriorSet q S.b ystar = U ∪ L := by

    ext y

    change
      (S.b < |y| ∧ y ∈ E) ↔
      ((S.b < y ∧ y ∈ E) ∨
        (S.b < -y ∧ -y ∈ E))

    have hEneg : -y ∈ E ↔ y ∈ E :=
      c43_remainder_neg_mem q ystar y

    rw [hEneg]

    constructor

    · rintro ⟨hy,hE⟩

      by_cases H : 0 ≤ y

      · exact Or.inl
          ⟨by simpa only
            [abs_of_nonneg H] using hy,hE⟩

      · exact Or.inr
          ⟨by simpa only
            [abs_of_nonpos (le_of_not_ge H)]
              using hy,hE⟩

    · rintro (⟨hy,hE⟩ | ⟨hy,hE⟩)

      · exact ⟨hy.trans_le (le_abs_self y),hE⟩

      · exact ⟨hy.trans_le
          (by simpa only [abs_neg] using
            le_abs_self (-y)),hE⟩

  have hExterior :
      ContinuousOn ν
        (c47ExteriorSet q S.b ystar) := by

    rw [hCover]

    exact hUpper.union_of_isOpen
      hLower hUopen hLopen

  intro T hT hsub

  exact
    (hExterior.mono hsub).aestronglyMeasurable hT

end
end Nuttall.DeficitII
