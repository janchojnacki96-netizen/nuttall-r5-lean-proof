import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitID10ActualStoppedPointNonzero
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.SzegoLocalTubeBound
open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

/-- Literal exterior germ of the checked
    stopped evaluator.

    The only local geometry input is the
    original selector's fixed label. -/
theorem firstModeStoppedH_exterior_germ
    (stop : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B G : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d) U V W)
    (hd : 0 < d)
    (hu : 0 < u)
    (c : Fin p → ℂ)
    (ell : ℂ)
    (hI : Integrable
      (firstModeSourceDensity
        q p a b d ε χ c))
    {w : ℂ}
    (hoff : w ∉ range
      (physicalMomentPoint a b χ))
    (hIm : w.im ≠ 0)
    (hDisk : ∀ tip : Bool,
      (stop.E tip).ρ <
        ‖w-(stop.E tip).chart.tip‖)
    (region : Option Bool)
    (hLabel : ∀ᶠ z : ℂ in 𝓝 w,
      d8ActualStoppedOuterLensLabel
        stop.E stop.Q (ε^8)
        stop.F χ z = region)
    (hDomain : region = none ∨
      w ∈ firstModeLogDomain d)
    (j : Fin 2) :
    AnalyticAt ℂ
      (fun z =>
        (firstModeStoppedH
          stop q p a b u h R lam d ε
          (ε^8) χ c ell z).ofLp j) w := by

  have hRadius (tip : Bool) :
      ∀ᶠ z : ℂ in 𝓝 w,
        (stop.E tip).ρ <
          ‖z-(stop.E tip).chart.tip‖ := by

    have hC :
        Continuous
          (fun z : ℂ =>
            ‖z-(stop.E tip).chart.tip‖) :=
      by fun_prop

    exact hC.continuousAt.tendsto.eventually
      (Ioi_mem_nhds (hDisk tip))

  have hEq :
      (fun z =>
        (firstModeLipRawRow
          q p a b u h R lam d ε χ c ell
          region z).ofLp j)
        =ᶠ[𝓝 w]
      (fun z =>
        (firstModeStoppedH
          stop q p a b u h R lam d ε
          (ε^8) χ c ell z).ofLp j) := by

    filter_upwards
      [hRadius false,hRadius true,hLabel]
      with z h₀ h₁ htag

    have hOutside (tip : Bool) :
        (stop.E tip).ρ ≤
          ‖z-(stop.E tip).chart.tip‖ := by

      cases tip
      · exact h₀.le
      · exact h₁.le

    rw [firstModeStoppedH_outer
      stop q p a b u h R lam d ε
      (ε^8) χ c ell hOutside,
      htag]

  exact
    (firstModeLipRawRow_analyticAt_signed
      HS hd hu c ell region hI
      hoff hIm hDomain j).congr hEq

/-- The literal selector is locally exterior
    in the strict right-middle physical pane.

    This is derived from the actual middle
    rail and the two actual splice heights. -/
theorem firstModeStopped_label_none_rightMiddle
    (stop : D10ActualStoppedContour)
    (ε : ℝ) (χ : ℝ → ℝ)
    {w : ℂ}
    (hMid : w.im ∈ Ioo
      (d8ActualStoppedLensSeam
        stop.E stop.Q false)
      (d8ActualStoppedLensSeam
        stop.E stop.Q true))
    (hRail : ContinuousAt
      (d8ActualStoppedLensMiddleAbscissa
        stop.E stop.Q (ε^8) χ true)
      w.im)
    (hRight :
      d8ActualStoppedLensMiddleAbscissa
        stop.E stop.Q (ε^8) χ true w.im <
          w.re) :
    ∀ᶠ z : ℂ in 𝓝 w,
      d8ActualStoppedOuterLensLabel
        stop.E stop.Q (ε^8) stop.F χ z =
          none := by

  let rail :=
    d8ActualStoppedLensMiddleAbscissa
      stop.E stop.Q (ε^8) χ true

  have hMidNear :
      ∀ᶠ z : ℂ in 𝓝 w,
        z.im ∈ Ioo
          (d8ActualStoppedLensSeam
            stop.E stop.Q false)
          (d8ActualStoppedLensSeam
            stop.E stop.Q true) :=
    Complex.continuous_im.continuousAt.tendsto.eventually
        (Ioo_mem_nhds hMid.1 hMid.2)

  have hC :
      ContinuousAt
        (fun z : ℂ => z.re-rail z.im) w :=
    Complex.continuous_re.continuousAt.sub
      (hRail.comp
        Complex.continuous_im.continuousAt)

  have hRightNear :
      ∀ᶠ z : ℂ in 𝓝 w,
        0 < z.re-rail z.im :=
    hC.tendsto.eventually
      (Ioi_mem_nhds (sub_pos.mpr hRight))

  filter_upwards [hMidNear,hRightNear]
    with z hz hR

  rw [d8ActualStoppedOuterLensLabel_middle
    stop.E stop.Q stop.F (ε^8) χ
    (Ioo_subset_Icc_self hz)]

  unfold openedGraphLipRegion

  rw [if_pos
    (Or.inr (sub_pos.mp hR))]

/-- A concrete local analytic case of the
    actual stopped H, without an assumed
    local equality of the stopped evaluator.

    Same stop, same physical middle rail,
    same c, same ell, same rho=epsilon^8. -/
theorem firstModeStoppedH_rightMiddle_analytic
    (stop : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B G : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d) U V W)
    (hd : 0 < d)
    (hu : 0 < u)
    (c : Fin p → ℂ)
    (ell : ℂ)
    (hI : Integrable
      (firstModeSourceDensity
        q p a b d ε χ c))
    {w : ℂ}
    (hoff : w ∉ range
      (physicalMomentPoint a b χ))
    (hIm : w.im ≠ 0)
    (hDisk : ∀ tip : Bool,
      (stop.E tip).ρ <
        ‖w-(stop.E tip).chart.tip‖)
    (hMid : w.im ∈ Ioo
      (d8ActualStoppedLensSeam
        stop.E stop.Q false)
      (d8ActualStoppedLensSeam
        stop.E stop.Q true))
    (hRail : ContinuousAt
      (d8ActualStoppedLensMiddleAbscissa
        stop.E stop.Q (ε^8) χ true)
      w.im)
    (hRight :
      d8ActualStoppedLensMiddleAbscissa
        stop.E stop.Q (ε^8) χ true w.im <
          w.re)
    (j : Fin 2) :
    AnalyticAt ℂ
      (fun z =>
        (firstModeStoppedH
          stop q p a b u h R lam d ε
          (ε^8) χ c ell z).ofLp j) w := by

  exact
    firstModeStoppedH_exterior_germ
      stop HS hd hu c ell hI
      hoff hIm hDisk none
      (firstModeStopped_label_none_rightMiddle
        stop ε χ hMid hRail hRight)
      (Or.inl rfl) j

/-- An artificial interface through an
    analytic point has the same limit
    from either normal direction.

    This is NOT a true lens or circle jump. -/
theorem firstModeStoppedH_regular_normal_limit
    (stop : D10ActualStoppedContour)
    (q p : ℕ)
    (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ)
    (c : Fin p → ℂ)
    (ell w v : ℂ)
    (j : Fin 2)
    (hA : AnalyticAt ℂ
      (fun z =>
        (firstModeStoppedH
          stop q p a b u h R lam d ε
          (ε^8) χ c ell z).ofLp j) w) :
    Tendsto
      (fun s : ℝ =>
        (firstModeStoppedH
          stop q p a b u h R lam d ε
          (ε^8) χ c ell
          (w+(s:ℂ)*v)).ofLp j)
      (𝓝[>] (0:ℝ))
      (𝓝 ((firstModeStoppedH
        stop q p a b u h R lam d ε
        (ε^8) χ c ell w).ofLp j)) := by

  have hPath :
      Continuous
        (fun s : ℝ => w+(s:ℂ)*v) :=
    by fun_prop

  have hT :
      Tendsto
        (fun s : ℝ => w+(s:ℂ)*v)
        (𝓝[>] (0:ℝ))
        (𝓝 w) := by

    simpa using (hPath.tendsto 0).mono_left
      (show 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)

  exact hA.continuousAt.tendsto.comp hT

end
end Nuttall.DeficitII
