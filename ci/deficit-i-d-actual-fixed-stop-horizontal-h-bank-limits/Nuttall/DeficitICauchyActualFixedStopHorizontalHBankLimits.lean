import Nuttall.DeficitICauchyActualFixedStopHorizontalBankLabels
import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitIPhysicalUpperVerticalGSum

/-! The two literal selectors produce matching horizontal bank limits
at the fixed-stop rails. Continuity of the actual fixed-label Mellin row
is invoked at the literal rail points using the same physical source
and tube. No normal or full-contour trace is asserted. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open scoped Topology Matrix

set_option autoImplicit false

/-- Both actual evaluators use one raw row. Their four one-sided
horizontal filters terminate at the same fixed-label value in each
channel, with the side labels in physical left-to-right order. -/
def D8FixedStopHorizontalHBankLimits
    (s : Scales) (F : ℂ → ℂ) (χ : ℝ → ℝ) (G : Bool → ℝ → ℝ) (tip : Bool)
    (y ρ a b : ℝ) (raw : Option Bool → ℂ → D8Row) : Prop :=
  let w := fun e => shiftedPoint χ y e
  let E := fun e => raw (endpointTwoLipAngularRegion tip
    (lensTurnAngleAtSq ρ s.c₁ s.C₁) (F (w e))) (w e)
  let J := fun e => raw (openedGraphLipRegion (G false) (G true) χ (w e)) (w e)
  let Ends := fun (f : Filter ℝ) (e : ℝ) (label : Option Bool) =>
    Tendsto E f (𝓝 (raw label (w e))) ∧ Tendsto J f (𝓝 (raw label (w e)))
  Ends (𝓝[<] a) a none ∧ Ends (𝓝[>] a) a (some true) ∧
    Ends (𝓝[<] b) b (some false) ∧ Ends (𝓝[>] b) b none

/-- Transfer fixed-label continuity along the exact horizontal
parameter and the previously checked one-sided label germs. -/
theorem d8FixedStop_horizontal_HBankLimits_of_fixed_labels
    {s : Scales} {F : ℂ → ℂ} {χ : ℝ → ℝ} {G : Bool → ℝ → ℝ} {tip : Bool}
    {y ρ a b : ℝ} {raw : Option Bool → ℂ → D8Row}
    (hLabels : D8FixedStopHorizontalBankLabels s F χ G tip y ρ a b)
    (hA : ∀ g : Option Bool, ContinuousAt (raw g) (shiftedPoint χ y a))
    (hB : ∀ g : Option Bool, ContinuousAt (raw g) (shiftedPoint χ y b)) :
    D8FixedStopHorizontalHBankLimits s F χ G tip y ρ a b raw := by
  let w := fun e => shiftedPoint χ y e
  let E := fun e => raw (endpointTwoLipAngularRegion tip
    (lensTurnAngleAtSq ρ s.c₁ s.C₁) (F (w e))) (w e)
  let J := fun e => raw (openedGraphLipRegion (G false) (G true) χ (w e)) (w e)
  have hw : Continuous w := by
    change Continuous (fun d : ℝ => graphPoint χ y + (d : ℂ))
    fun_prop
  have hOne (f : Filter ℝ) (x : ℝ) (g : Option Bool) (hf : f ≤ 𝓝 x)
      (hg : ∀ᶠ e in f, D8FixedStopHorizontalLabel s F χ G tip y ρ e g)
      (hc : ContinuousAt (raw g) (w x)) :
      Tendsto E f (𝓝 (raw g (w x))) ∧ Tendsto J f (𝓝 (raw g (w x))) := by
    have hT : Tendsto (fun e => raw g (w e)) f (𝓝 (raw g (w x))) :=
      (hc.tendsto.comp (hw.tendsto x)).mono_left hf
    refine ⟨hT.congr' ?_, hT.congr' ?_⟩
    · filter_upwards [hg] with e he
      change raw g (w e) = raw
        (endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ s.c₁ s.C₁) (F (w e))) (w e)
      rw [he.1]
    · filter_upwards [hg] with e he
      change raw g (w e) = raw (openedGraphLipRegion (G false) (G true) χ (w e)) (w e)
      rw [he.2]
  exact ⟨hOne (𝓝[<] a) a none nhdsWithin_le_nhds hLabels.1 (hA none),
    hOne (𝓝[>] a) a (some true) nhdsWithin_le_nhds hLabels.2.1 (hA (some true)),
    hOne (𝓝[<] b) b (some false) nhdsWithin_le_nhds hLabels.2.2.1 (hB (some false)),
    hOne (𝓝[>] b) b none nhdsWithin_le_nhds hLabels.2.2.2 (hB none)⟩

/-- The offset contact is the literal physical graph point. -/
private theorem d8FixedStop_offset_eq_graphPoint
    {χ g : ℝ → ℝ} {y e : ℝ} (he : g y = χ y + e) :
    shiftedPoint χ y e = graphPoint g y := by
  apply Complex.ext <;> simp [graphPoint, shiftedPoint, he, Complex.mul_re,
    Complex.mul_im, add_right_comm]

set_option maxHeartbeats 1500000 in
/-- Same-`w, χ, c, ell` ordinary horizontal bank limits for the
actual physical Mellin raw row at its upper level. The source and
real-part clearance are at the literal joined graph points, not
at a surrogate branch, and no bank convergence is a premise. -/
theorem d8ActualFixedStop_horizontal_HBankLimits
    {q p : ℕ} (hq : 0 < q) (c : Fin p → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam dTube ρ δ Kmax M Xr Ls η B Gcap : ℝ} {χ : ℝ → ℝ}
    {s : Scales} {F : ℂ → ℂ} {G : Bool → ℝ → ℝ} {tip : Bool} {y eL eR : ℝ}
    (hu : 0 < u) (hh : 0 < h) (hb : 0 < b) (hρ : 0 ≤ ρ)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q : ℝ)*lam = (p : ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ t ∈ Ioo (-b) b, a < χ t)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    {Tube Wdomain Guard : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr Ls η B Gcap χ (deriv χ) (weightLog dTube)
      Tube Wdomain Guard)
    (hRailL : G false y = χ y + eL) (hRailR : G true y = χ y + eR)
    (hLabels : D8FixedStopHorizontalBankLabels s F χ G tip y ρ eL eR)
    (hOffL : graphPoint (G false) y ∉ range (physicalMomentPoint a b χ))
    (hOffR : graphPoint (G true) y ∉ range (physicalMomentPoint a b χ)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q : ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let raw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
    dTube = d → 128 ≤ d*a →
    128 ≤ d*(graphPoint (G false) y).re → 128 ≤ d*(graphPoint (G true) y).re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    D8FixedStopHorizontalHBankLimits s F χ G tip y ρ eL eR raw := by
  intro ε d ell raw hScale hBase hL hR hInt
  have hCont (w : ℂ) (hOff : w ∉ range (physicalMomentPoint a b χ))
      (hClear : 128 ≤ d*w.re) (g : Option Bool) : ContinuousAt (raw g) w := by
    have hCut : w ∉ curvedCut b χ := by
      intro hw
      apply hOff
      rw [physicalMomentPoint_range_eq hEnds]
      exact Or.inl hw
    have hH := actual_mellin_outer_lip_fixed_label_H_continuousAt
      hq c τ hX (R:=R) ell (w₀:=w) g hu hh hb hρ ha hb₂ hDegree
      hχ hEnds hRight hCut hOff HT HS hScale hBase hClear hInt
    have hTo : Continuous (WithLp.toLp 2 : (Fin 2 → ℂ) → D8Row) :=
      PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)
    exact hTo.continuousAt.comp hH
  refine d8FixedStop_horizontal_HBankLimits_of_fixed_labels hLabels ?_ ?_
  · intro g
    rw [d8FixedStop_offset_eq_graphPoint hRailL]
    exact hCont _ hOffL hL g
  · intro g
    rw [d8FixedStop_offset_eq_graphPoint hRailR]
    exact hCont _ hOffR hR g

end Nuttall.DeficitI
