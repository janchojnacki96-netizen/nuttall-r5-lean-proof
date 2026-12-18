import Nuttall.DeficitIIFirstModeMonicCDRows
import Nuttall.DeficitID10ActualClosedMiddleDisplacement
import Nuttall.DeficitISzegoLocalInfinity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory Bornology
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoLocalInfinity
open Nuttall.DeficitI.CurvedRoot

open scoped Matrix BigOperators Topology

noncomputable section

set_option maxHeartbeats 1500000

/-- All active finite deformations are
    confined to one bounded physical region.

    The middle receipt is precisely the output
    of closed_middle_height_and_displacement.

    No assumption about an exterior label. -/
theorem c85_stopped_far_none
    (stop : D10ActualStoppedContour)
    (b ρ Kmax : ℝ)
    (χ : ℝ → ℝ)

    (hK : ∀ z ∈ curvedCut b χ,
      ‖z‖ ≤ Kmax)

    (hMid : ∀ y ∈ Icc
        (d8ActualStoppedLensSeam stop.E stop.Q false)
        (d8ActualStoppedLensSeam stop.E stop.Q true),

      y ∈ Icc (-b) b ∧

      ∀ bank : Bool,
        |d8ActualStoppedLensMiddleAbscissa
          stop.E stop.Q ρ χ bank y-χ y|
          ≤ max (stop.Q.c₁/stop.Q.m) 1*ρ) :

    ∃ R > 0, ∀ w : ℂ, R ≤ ‖w‖ →

      (∀ tip : Bool,
        (stop.E tip).ρ ≤
          ‖w-(stop.E tip).chart.tip‖) ∧

      d8ActualStoppedOuterLensLabel
        stop.E stop.Q ρ stop.F χ w = none := by

  classical

  let β := max (stop.Q.c₁/stop.Q.m) 1

  let D (tip : Bool) :=
    ‖(stop.E tip).chart.tip‖ +
      max stop.Q.R (stop.E tip).ρ

  let R₀ :=
    max (D false)
      (max (D true) (Kmax+β*ρ))

  let R := max 1 R₀+1

  have hR : 0 < R := by
    unfold R
    have H := le_max_left (1:ℝ) R₀
    linarith

  refine ⟨R,hR,?_⟩

  intro w hw

  have hFar : R₀ < ‖w‖ := by

    have H := le_max_right (1:ℝ) R₀

    change max 1 R₀+1 ≤ ‖w‖ at hw

    linarith only [H,hw]

  have hD (tip : Bool) : D tip ≤ R₀ := by

    cases tip

    · exact le_max_left _ _

    · exact (le_max_left _ _).trans
        (le_max_right _ _)

  have hDist (tip : Bool) :

      max stop.Q.R (stop.E tip).ρ ≤
        ‖w-(stop.E tip).chart.tip‖ := by

    have H := norm_add_le
      (w-(stop.E tip).chart.tip)
      (stop.E tip).chart.tip

    rw [sub_add_cancel] at H

    have h := hD tip

    dsimp only [D] at h

    linarith only [H,h,hFar]

  have hDisk (tip : Bool) :

      (stop.E tip).ρ ≤
        ‖w-(stop.E tip).chart.tip‖ :=

    (le_max_right _ _).trans (hDist tip)

  have hInactive (tip : Bool) :

      ¬ d8ActualStoppedEndpointChartRegion
        stop.E stop.Q stop.F tip w := by

    intro H

    exact
      (not_lt_of_ge
        ((le_max_left _ _).trans
          (hDist tip))) H.1

  refine ⟨hDisk,?_⟩

  -- Both endpoint charts are inactive.
  by_cases hL :
      w.im <
        d8ActualStoppedLensSeam
          stop.E stop.Q false

  · simp only [
      d8ActualStoppedOuterLensLabel,
      if_pos hL,if_neg (hInactive false)]

  by_cases hU :
      d8ActualStoppedLensSeam
        stop.E stop.Q true < w.im

  · simp only [
      d8ActualStoppedOuterLensLabel,
      if_neg hL,if_pos hU,
      if_neg (hInactive true)]

  -- Only the actual middle selector remains.
  have hY :
      w.im ∈ Icc
        (d8ActualStoppedLensSeam
          stop.E stop.Q false)
        (d8ActualStoppedLensSeam
          stop.E stop.Q true) :=

    ⟨le_of_not_gt hL,le_of_not_gt hU⟩

  rw [d8ActualStoppedOuterLensLabel_middle
    stop.E stop.Q stop.F ρ χ hY]

  let G :=
    d8ActualStoppedLensMiddleAbscissa
      stop.E stop.Q ρ χ

  change openedGraphLipRegion
    (G false) (G true) χ w = none

  by_contra hActive

  have hRange :
      G false w.im ≤ w.re ∧
        w.re ≤ G true w.im := by

    constructor

    · by_contra! h

      exact hActive
        (by simp only [
          openedGraphLipRegion,
          if_pos (Or.inl h)])

    · by_contra! h

      exact hActive
        (by simp only [
          openedGraphLipRegion,
          if_pos (Or.inr h)])

  have hShift :
      |w.re-χ w.im| ≤ β*ρ := by

    have hLeft :=
      (abs_le.mp
        ((hMid w.im hY).2 false)).1

    have hRight :=
      (abs_le.mp
        ((hMid w.im hY).2 true)).2

    change -(β*ρ) ≤
      G false w.im-χ w.im at hLeft

    change G true w.im-χ w.im ≤
      β*ρ at hRight

    exact abs_le.mpr
      ⟨by linarith only [hLeft,hRange.1],
       by linarith only [hRight,hRange.2]⟩

  let k := cartPoint (χ w.im) w.im

  have hk : k ∈ curvedCut b χ := by

    change k.im ∈ Icc (-b) b ∧
      k.re=χ k.im

    simp only [k,cartPoint_re,cartPoint_im]

    exact ⟨(hMid w.im hY).1, trivial⟩

  have hDiff :
      w-k = ((w.re-χ w.im:ℝ):ℂ) := by

    apply Complex.ext <;>
      simp [k,Complex.sub_re,
        Complex.sub_im,
        cartPoint_re,cartPoint_im]

  have hGap : ‖w-k‖ ≤ β*ρ := by

    rw [hDiff,Complex.norm_real,
      Real.norm_eq_abs]

    exact hShift

  have hNorm :
      ‖w‖ ≤ Kmax+β*ρ := by

    have H := norm_add_le (w-k) k

    rw [sub_add_cancel] at H

    linarith only [H,hGap,hK k hk]

  have hBound :
      Kmax+β*ρ ≤ R₀ :=

    (le_max_right _ _).trans
      (le_max_right _ _)

  exact (not_lt_of_ge
    (hNorm.trans hBound)) hFar

/-- The actual deformed monic matrix.

    The coefficient count is n+2.
    BOTH rows retain phase rank p=n+1.

    Left calibration is exactly C81's. -/
def c85StoppedCDMatrix
    (stop : D10ActualStoppedContour)
    (q n : ℕ)
    {e : ℝ}
    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ)
    (ℓ : CDFunctional)
    (w : ℂ) :

    Matrix (Fin 2) (Fin 2) ℂ :=

  let lam := ((n+1:ℕ):ℝ)/(q:ℝ)

  let ell := calibratedMellinLevel
    S.a S.u S.h S.R lam e

  fun i j =>

    cdTempoLeftGauge ((q:ℂ)*ell/2) i i *

      (firstModeStoppedH
        stop q (n+2)
        S.a S.b S.u S.h S.R
        lam (4*(q:ℝ)*e) e (e^8)
        χ (c81CDCoeff ℓ n i) ell w).ofLp j

/-- Exact matrix identity when the literal
    finite deformations are inactive.

    Left calibration commutes with the
    right outer multiplication. -/
theorem c85_stopped_matrix_eq_outer
    (stop : D10ActualStoppedContour)
    (q n : ℕ)
    {e : ℝ}
    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ)
    (ℓ : CDFunctional)
    (w : ℂ)

    (hDisk : ∀ tip,
      (stop.E tip).ρ ≤
        ‖w-(stop.E tip).chart.tip‖)

    (hLabel :
      d8ActualStoppedOuterLensLabel
        stop.E stop.Q (e^8)
        stop.F χ w = none) :

    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j =>
        (c81NormalizedCDRow
          q n S χ ℓ i w).ofLp j

    c85StoppedCDMatrix
      stop q n S χ ℓ w =

      U*firstModeOuterModelInv
        S.a S.b (4*(q:ℝ)*e) χ w := by

  intro U

  let lam := ((n+1:ℕ):ℝ)/(q:ℝ)
  let d := 4*(q:ℝ)*e

  let ell := calibratedMellinLevel
    S.a S.u S.h S.R lam e

  let N := firstModeOuterModelInv
    S.a S.b d χ w

  ext i j

  let c := c81CDCoeff ℓ n i

  let l := cdTempoLeftGauge
    ((q:ℂ)*ell/2) i i

  let V := firstModeNormalizedRow
    q (n+2) S.a S.b S.u S.h S.R
    lam d e χ c ell w

  have hRaw :=
    firstModeStoppedH_outer
      stop q (n+2)
      S.a S.b S.u S.h S.R
      lam d e (e^8)
      χ c ell hDisk

  rw [hLabel] at hRaw

  have hLens :
      firstModeLensRow none
        q (n+2)
        S.a S.b S.u S.h S.R
        lam d e χ c ell w =
          ![V.1,V.2] := by

    simp [V,firstModeLensRow,
      physicalSLensCoefficient]

  have hRow (k : Fin 2) :

      U i k =
        l*(![V.1,V.2] : Fin 2 → ℂ) k := by

    fin_cases k <;> rfl

  change
    l*(firstModeStoppedH
      stop q (n+2)
      S.a S.b S.u S.h S.R
      lam d e (e^8)
      χ c ell w).ofLp j =
        (U*N) i j

  rw [hRaw,Matrix.mul_apply]

  change
    l*((firstModeLensRow none
      q (n+2)
      S.a S.b S.u S.h S.R
      lam d e χ c ell w) ᵥ* N) j =
        ∑ k, U i k*N k j

  rw [hLens,
    Matrix.vecMul_apply_eq_sum,
    Finset.mul_sum]

  apply Finset.sum_congr rfl

  intro k _

  rw [hRow k]

  ring

/-- C85: exact far-field deformation identity
    and normalized limit on the original
    off-source cocompact filter.

    The U-limit is the literal C84 conclusion,
    NOT a premise about H or its representation.

    No Cauchy representation is used. -/
theorem c85_stopped_cd_matrix_tendsto_one
    (stop : D10ActualStoppedContour)
    (q n : ℕ)

    {e Xr L η J G Kmax : ℝ}

    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))

    (χ : ℝ → ℝ)
    (ℓ : CDFunctional)

    {V W Z : Set ℂ}

    (HS : SzegoLocalTubeData
      S.a S.b Xr L η J G
      χ (deriv χ)
      (firstModeLog (4*(q:ℝ)*e))
      V W Z)

    (hK : ∀ z ∈ curvedCut S.b χ,
      ‖z‖ ≤ Kmax)

    (hMid : ∀ y ∈ Icc
        (d8ActualStoppedLensSeam stop.E stop.Q false)
        (d8ActualStoppedLensSeam stop.E stop.Q true),

      y ∈ Icc (-S.b) S.b ∧

      ∀ bank : Bool,
        |d8ActualStoppedLensMiddleAbscissa
          stop.E stop.Q (e^8) χ bank y-χ y|
          ≤ max (stop.Q.c₁/stop.Q.m) 1*e^8) :

    let U (w : ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j =>
        (c81NormalizedCDRow
          q n S χ ℓ i w).ofLp j

    let N := firstModeOuterModelInv
      S.a S.b (4*(q:ℝ)*e) χ

    let H :=
      c85StoppedCDMatrix
        stop q n S χ ℓ

    let F :=
      cocompact ℂ ⊓
        𝓟 ((range
          (physicalMomentPoint S.a S.b χ))ᶜ)

    Tendsto U F (𝓝 1) →

    (H =ᶠ[cocompact ℂ]
      (fun w => U w*N w)) ∧

    Tendsto H F (𝓝 1) := by

  intro U N H F hU

  obtain ⟨R,hR,hFar⟩ :=
    c85_stopped_far_none
      stop S.b (e^8) Kmax χ hK hMid

  have hEq :
      H =ᶠ[cocompact ℂ]
        (fun w => U w*N w) := by

    have hNorm : Tendsto (fun w : ℂ => ‖w‖) (cocompact ℂ) atTop :=
      tendsto_norm_cocompact_atTop
    filter_upwards [hNorm.eventually_ge_atTop R] with w hw

    obtain ⟨hDisk,hLabel⟩ := hFar w hw

    exact c85_stopped_matrix_eq_outer
      stop q n S χ ℓ w hDisk hLabel

  have hN :
      Tendsto N (cocompact ℂ) (𝓝 1) :=

    (localOuterModel_and_inverse_tendsto_one
      HS).2

  have hF : F ≤ cocompact ℂ :=
    inf_le_left

  have hProduct :
      Tendsto
        (fun w => U w*N w)
        F (𝓝 1) := by

    simpa only [one_mul] using
      hU.mul (hN.mono_left hF)

  exact ⟨hEq,
    hProduct.congr'
      (hEq.filter_mono hF).symm⟩

end
end Nuttall.DeficitII




