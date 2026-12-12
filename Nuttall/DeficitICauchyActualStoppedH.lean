import Nuttall.DeficitID10ActualStoppedExteriorTail
import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitICauchyEndpointAngularProfile
import Nuttall.DeficitIAiryActualPairedCircleTrace
import Nuttall.DeficitILensActualCircleLocalClassifier
import Nuttall.DeficitICauchyActualRawNoneExteriorTuple

/-! One coefficient-indexed physical row on the actual stopped contour.
The lens selector uses the original-height middle carrier and the two
strict physical endpoint charts. The inside-disk values are the actual
Airy parametrix, not another outer evaluator. The endpoint/graph
switches still require the checked admissions when proving face or
normal trace statements; this file does not assert the Cauchy formula. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix

set_option autoImplicit false

/-- The two seam heights in the exact native stopped-lip constructor,
with the upper one returned to physical (not reference) height. -/
def d8ActualStoppedLensSeam (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (tip : Bool) : ℝ :=
  let w := d8AxisFixedWidth Q
  if tip then -((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀ : ℂ))).im-w
  else ((E false).chart.Z (-(Q.t₀ : ℂ))).im+w

/-- The actual middle abscissa between the two true stopped points.
The component definitions are the same as in the seven-parent cover. -/
def d8ActualStoppedLensMiddleAbscissa (E : Bool → CauchyLensEndpointAssemblyData)
    (Q : Scales) (ρ : ℝ) (χ : ℝ → ℝ) (bank : Bool) : ℝ → ℝ :=
  let w := d8AxisFixedWidth Q
  let yL := ((E false).chart.Z (-(Q.t₀ : ℂ))).im
  let yU := ((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀ : ℂ))).im
  let gL := joinedPhysical (yL+w) (yL+4*w) (yL+2*w) w ρ bank χ
    (d8ActualOldHorizontalBank Q (E false).chart.Z false bank ρ)
  let gU := fun y : ℝ => joinedPhysical (yU+w) (yU+4*w) (yU+2*w) w ρ bank
    (fun t => χ (-t)) (fun t => d8ActualOldHorizontalBank Q (E true).chart.Z true bank ρ (-t)) (-y)
  d8LipMiddleAbscissa (yL+4*w) (-(yU+4*w)) gL (fun y => χ y+sideSign bank*ρ) gU

def d8ActualStoppedEndpointChartRegion (E : Bool → CauchyLensEndpointAssemblyData)
    (Q : Scales) (F : Bool → ℂ → ℂ) (tip : Bool) (z : ℂ) : Prop :=
  ‖z-(E tip).chart.tip‖ < Q.R ∧ ‖F tip z‖ < Q.S

/-- Geometric outer lens choice. It never tests an extrapolated forward
chart outside the strict chart region, and never treats an unbounded
part of the horizontal frame as an inner bank. -/
def d8ActualStoppedOuterLensLabel (E : Bool → CauchyLensEndpointAssemblyData)
    (Q : Scales) (ρ : ℝ) (F : Bool → ℂ → ℂ) (χ : ℝ → ℝ) (z : ℂ) : Option Bool := by
  classical
  let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
  exact if z.im < d8ActualStoppedLensSeam E Q false then
    if d8ActualStoppedEndpointChartRegion E Q F false z then
      endpointTwoLipAngularRegion false (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F false z)
    else none
  else if d8ActualStoppedLensSeam E Q true < z.im then
    if d8ActualStoppedEndpointChartRegion E Q F true z then
      endpointTwoLipAngularRegion true (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F true z)
    else none
  else openedGraphLipRegion (G false) (G true) χ z

/-- The physical H used on both sides of the stopped contour, at one
fixed normalization level. At a lens or circle node the total function
has a representative; no analytical claim about that value is made. -/
def d8ActualStoppedH (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ) (z : ℂ) : D8Row :=
  let φ := fun w : ℂ => LowerEndpointGraph.phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
  let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
  let inner (tip : Bool) := WithLp.toLp 2
    (physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
      n p a b u h R lam d ε χ c ell z ᵥ*
      (if tip then PU z else OuterReflection.lowerParametrixReflection PU z)⁻¹)
  if ‖z-(E false).chart.tip‖ < (E false).ρ then inner false
  else if ‖z-(E true).chart.tip‖ < (E true).ρ then inner true
  else d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
    (d8ActualStoppedOuterLensLabel E Q ρ F χ z) z

theorem d8ActualStoppedH_outer
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ) {z : ℂ}
    (hz : ∀ tip : Bool, (E tip).ρ ≤ ‖z-(E tip).chart.tip‖) :
    d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell z =
    d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
      (d8ActualStoppedOuterLensLabel E Q ρ F χ z) z := by
  simp only [d8ActualStoppedH, if_neg (not_lt_of_ge (hz false)), if_neg (not_lt_of_ge (hz true))]

theorem d8ActualStoppedH_inside
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ) (tip : Bool) {z : ℂ}
    (hz : ‖z-(E tip).chart.tip‖ < (E tip).ρ)
    (hOther : (E (!tip)).ρ ≤ ‖z-(E (!tip)).chart.tip‖) :
    let φ := fun w : ℂ => LowerEndpointGraph.phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
    d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell z =
      WithLp.toLp 2 (physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
        n p a b u h R lam d ε χ c ell z ᵥ*
        (if tip then PU z else OuterReflection.lowerParametrixReflection PU z)⁻¹) := by
  cases tip
  · exact if_pos hz
  · have ho : ¬ ‖z-(E false).chart.tip‖ < (E false).ρ := not_lt_of_ge hOther
    simp only [d8ActualStoppedH, if_neg ho, if_pos hz]

theorem d8ActualStoppedOuterLensLabel_middle
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F : Bool → ℂ → ℂ) (ρ : ℝ) (χ : ℝ → ℝ) {z : ℂ}
    (hz : z.im ∈ Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true)) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    d8ActualStoppedOuterLensLabel E Q ρ F χ z = openedGraphLipRegion (G false) (G true) χ z := by
  simp only [d8ActualStoppedOuterLensLabel, if_neg (not_lt_of_ge hz.1), if_neg (not_lt_of_ge hz.2)]

theorem d8ActualStoppedOuterLensLabel_endpoint
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F : Bool → ℂ → ℂ) (ρ : ℝ) (χ : ℝ → ℝ) (tip : Bool) {z : ℂ}
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hy : if tip then d8ActualStoppedLensSeam E Q true < z.im
          else z.im < d8ActualStoppedLensSeam E Q false)
    (hz : d8ActualStoppedEndpointChartRegion E Q F tip z) :
    d8ActualStoppedOuterLensLabel E Q ρ F χ z =
      endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z) := by
  cases tip
  · have hy' : z.im < d8ActualStoppedLensSeam E Q false := hy
    simp only [d8ActualStoppedOuterLensLabel, if_pos hy', if_pos hz]
  · have hy' : d8ActualStoppedLensSeam E Q true < z.im := hy
    have hStart : ¬ z.im < d8ActualStoppedLensSeam E Q false :=
      not_lt_of_ge (hOrder.trans hy'.le)
    simp only [d8ActualStoppedOuterLensLabel, if_neg hStart, if_pos hy', if_pos hz]

/-- Without a disk or endpoint chart, the exact right exterior label
on the real axis follows simply from the actual right rail at height
zero. In particular this does not depend on a choice of face number. -/
theorem d8ActualStoppedOuterLensLabel_real_none
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F : Bool → ℂ → ℂ) (ρ : ℝ) (χ : ℝ → ℝ) {x : ℝ}
    (hChart : ∀ tip : Bool, Q.R ≤ ‖(x:ℂ)-(E tip).chart.tip‖)
    (hRail : d8ActualStoppedLensMiddleAbscissa E Q ρ χ true 0 < x) :
    d8ActualStoppedOuterLensLabel E Q ρ F χ (x:ℂ) = none := by
  have hN (tip : Bool) : ¬ d8ActualStoppedEndpointChartRegion E Q F tip (x:ℂ) :=
    fun hz => (not_lt_of_ge (hChart tip)) hz.1
  by_cases hL : (x:ℂ).im < d8ActualStoppedLensSeam E Q false
  · simp only [d8ActualStoppedOuterLensLabel, if_pos hL, if_neg (hN false)]
  by_cases hU : d8ActualStoppedLensSeam E Q true < (x:ℂ).im
  · simp only [d8ActualStoppedOuterLensLabel, if_neg hL, if_pos hU, if_neg (hN true)]
  have hR : d8ActualStoppedLensMiddleAbscissa E Q ρ χ true (x:ℂ).im < (x:ℂ).re := by
    simpa only [Complex.ofReal_im, Complex.ofReal_re] using hRail
  have hExt : (x:ℂ).re < d8ActualStoppedLensMiddleAbscissa E Q ρ χ false (x:ℂ).im ∨
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ true (x:ℂ).im < (x:ℂ).re := Or.inr hR
  simp only [d8ActualStoppedOuterLensLabel, if_neg hL, if_neg hU, openedGraphLipRegion, if_pos hExt]

set_option maxHeartbeats 700000 in
/-- The same coefficient-indexed H defined above gives the raw-none
receipt on the literal stopped exterior tail. No hypothesis places
the exterior label or fixes the H value on that component. -/
theorem d8ActualStoppedH_real_raw_none_of_native_carrier
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (RR : D8StoppedArcRefinement M) (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (M bank i).closedSource))
    (hOut : ∀ i, (E i).o = if i then I else -I)
    (Q : Scales) (F : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (hχ : ContinuousOn χ (Icc (-b) b))
    (c : Fin p → ℂ) (ell : ℂ) {Sasm : Set ℂ}
    (hSasm : Sasm = (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ bank, Lip bank)) :
    ∀ᶠ x : ℝ in atTop, let z := (x:ℂ)
      z ∉ Sasm ∧ d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell z =
        d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell none z := by
  obtain ⟨X, _, hTail, _⟩ := d8ActualStoppedContour_positive_real_exterior_tail E M RR Lip
    hLip hOut hχ hSasm
  let C := max (E false).chart.tip.re (E true).chart.tip.re
  let T := max ((max Q.R (max (E false).ρ (E true).ρ))+C)
    (d8ActualStoppedLensMiddleAbscissa E Q ρ χ true 0)
  filter_upwards [eventually_ge_atTop X, eventually_gt_atTop T] with x hX hT
  have hS := (hTail x (mem_Ici.mpr hX)).1
  change (x:ℂ) ∉ Sasm ∪ ((⋃ i, closedBall (E i).chart.tip (E i).ρ) ∪ curvedCut b χ) at hS
  have hNorm (tip : Bool) : max Q.R (max (E false).ρ (E true).ρ) ≤ ‖(x:ℂ)-(E tip).chart.tip‖ := by
    have hC : (E tip).chart.tip.re ≤ C := by
      cases tip
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hLarge := (le_max_left _ _ : max Q.R (max (E false).ρ (E true).ρ)+C ≤ T).trans hT.le
    have hRe := (le_abs_self ((x:ℂ)-(E tip).chart.tip).re).trans
      (Complex.abs_re_le_norm ((x:ℂ)-(E tip).chart.tip))
    rw [Complex.sub_re, Complex.ofReal_re] at hRe
    linarith only [hC,hLarge,hRe]
  have hR : ∀ tip : Bool, (E tip).ρ ≤ ‖(x:ℂ)-(E tip).chart.tip‖ := by
    intro tip
    have hM : (E tip).ρ ≤ max (E false).ρ (E true).ρ := by
      cases tip
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact hM.trans ((le_max_right _ _).trans (hNorm tip))
  have hL := d8ActualStoppedOuterLensLabel_real_none E Q F ρ χ
    (fun tip => (le_max_left _ _).trans (hNorm tip)) ((le_max_right _ _ : _ ≤ T).trans_lt hT)
  refine ⟨fun hz => hS (Or.inl hz), ?_⟩
  rw [d8ActualStoppedH_outer E Q F n p a b u h R lam d ε ρ χ c ell hR, hL]


/-- Coordinates of the same H on the cofinal real exterior, in the
exact form used by the D10 contradiction. -/
theorem d8ActualStoppedH_real_exterior_tuple_of_native_carrier
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (RR : D8StoppedArcRefinement M) (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (M bank i).closedSource))
    (hOut : ∀ i, (E i).o = if i then I else -I)
    (Q : Scales) (F : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (hχ : ContinuousOn χ (Icc (-b) b))
    (c : Fin p → ℂ) (ell : ℂ) {Sasm : Set ℂ}
    (hSasm : Sasm = (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ bank, Lip bank)) :
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    ∀ᶠ x : ℝ in atTop, let z := (x:ℂ)
      z ∉ Sasm ∧ ((H z).ofLp 0, (H z).ofLp 1) =
        physicalMellinExteriorRow n p a b u h R lam d ε χ c ell z := by
  intro H
  exact d8ActualMellinLipRawRow_none_real_tail_receipt
    (d8ActualStoppedH_real_raw_none_of_native_carrier E M RR Lip hLip hOut Q F
      n p a b u h R lam d ε ρ χ hχ c ell hSasm)

end Nuttall.DeficitI
