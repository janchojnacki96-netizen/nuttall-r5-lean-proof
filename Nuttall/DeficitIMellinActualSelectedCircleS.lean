import Nuttall.DeficitIMellinActualRegularCircleS
import Nuttall.DeficitILensActualCircleLocalClassifier

/-! Literal local S chosen in the actual endpoint chart, and
its two radial-side restrictions. No arbitrary global strip
classifier, Airy model, or normal limit is assumed. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- The ordinary S germ uses the *actual* upper/lower chart
classifier, with the exact lip-ray exceptions. Its inner and
outer radius traces are the same literal row value. The two
sides are not permitted to choose independently a fixed label
or to substitute different Mellin/phase data. -/
theorem actual_mellin_selected_S_radial_sides
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M σ dlo dhi : ℝ} {χ : ℝ→ℝ}
    (c : Fin p→ℂ) (ell : ℂ) (tipUpper : Bool)
    (hSign : σ=(if tipUpper then 1 else -1))
    (Q : Scales) {Lc chart F₁ F₂ : ℂ→ℂ} {w : ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a (σ*b)) Lc Q.R Q.S dlo dhi Q.K)
    (DC : Chart Q (cartPoint a (σ*b)) chart F₁ F₂ D.Z D.Z₁ σ)
    (hU : Q.U=(10/9:ℝ)*dhi) (hdhi : 0<dhi) (hC₁ : 2*dhi≤Q.C₁)
    (hAxis : ∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ))∈curvedCut b χ)
    (rExit : Bool→ℝ)
    (hOffExit : ∀ j, w ≠ D.Z (lensRay j (rExit j))) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let A := cartPoint a (σ*b)
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let region (z : ℂ) := endpointCircleLensRegion tipUpper (chart z)
    let S (r : Option Bool) := physicalMellinLensRow r q p a b u h R lam d ε χ c ell
    let row := fun z : ℂ => S (region z) z
    PhaseData a b u h R lam ε →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    ρ<b → ρ<Q.R → Q.C₁*ρ≤Q.S → ‖w-A‖=ρ →
    w∉range (physicalMomentPoint a b χ) →
    (∀ j, rExit j∈Icc 0 (Q.C₁*ρ) ∧ ‖D.Z (lensRay j (rExit j))-A‖=ρ) →
    (row =ᶠ[𝓝 w] S (region w)) ∧ ContinuousAt row w ∧
      Tendsto row (𝓝[{z : ℂ | ‖z-A‖<ρ}] w) (𝓝 (S (region w) w)) ∧
      Tendsto row (𝓝[{z : ℂ | ρ<‖z-A‖}] w) (𝓝 (S (region w) w)) := by
  intro ε d ρ A Kmax U region S row DP HT HS hρb hρR hCutρ hCircle hOff hExit
  have hσ : σ=1 ∨ σ= -1 := by
    cases tipUpper with
    | false => exact Or.inr (by simpa using hSign)
    | true => exact Or.inl (by simpa using hSign)
  have hqR : (1:ℝ)<q := by exact_mod_cast hq₁
  have hρ : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos (Real.log_pos hqR))
  have hCut : w∉curvedCut b χ := by
    intro H
    apply hOff
    rw [physicalMomentPoint_range_eq ⟨HS.graph.left_end,HS.graph.right_end⟩]
    exact Or.inl H
  have hGerm := actual_regular_circle_local_lens_germ tipUpper D DC hU hdhi hC₁ hρ hρR hCutρ
    hCircle hAxis hCut rExit hExit hOffExit
  have hEq : row =ᶠ[𝓝 w] S (region w) := by
    filter_upwards [hGerm] with z hz
    change S (region z) z=S (region w) z
    rw [show region z=region w from hz.2.2.2.2]
  have hFixed : ContinuousAt (S (region w)) w :=
    actual_mellin_lensRow_continuousAt_regular_circle hq hq₁ t hX c (region w) ell hσ
      DP HT HS hρb hCircle hOff
  have hRow : ContinuousAt row w := hFixed.congr hEq.symm
  exact ⟨hEq,hRow,hRow.continuousWithinAt,hRow.continuousWithinAt⟩

end

#print axioms Nuttall.DeficitI.actual_mellin_selected_S_radial_sides

end Nuttall.DeficitI
