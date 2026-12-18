import Nuttall.DeficitICauchyActualParallelOrdinaryH
import Nuttall.DeficitICauchyEndpointAngularProfileProbes

/-! The same actual parallel arm and upper level, now evaluated by
the endpoint profile selector also used on collar and turn. No
equality across a different physical chart is inferred. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology Matrix

set_option autoImplicit false

set_option maxHeartbeats 1700000 in
theorem PhysicalEndpointInverseCertificate.actual_parallel_upper_level_profile_ordinary
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ c₁ C₁ stop s : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K) (tipUpper right : Bool)
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hSmall : 2*c₁≤C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hStop : 2 * (C₁ * ρ) ≤ stop) (hS : stop < S)
    (hF : AnalyticOnNhd ℂ L (Metric.ball (0:ℂ) R))
    {q p : ℕ} (hq : 0<q) (c : Fin p→ℂ) (t : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R₀ lam dTube δ Kmax M Xr Ls η B Gcap : ℝ} {χ : ℝ→ℝ}
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    {Tube Wdomain Guard : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr Ls η B Gcap χ (deriv χ) (weightLog dTube)
      Tube Wdomain Guard) :
    let bank := endpointLensUpper tipUpper right
    let Dρ := C₁*ρ
    let vv := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ bank
    let W := cauchyCurveArclengthParam
      (fun x => D.Z (lensTransition ρ c₁ C₁ bank x)) vv (2*Dρ) (Dρ/2) S
    let V := cauchyCurveArclengthTangent vv (2*Dρ) (Dρ/2) S
    let w := W s
    let σ : ℝ := if tipUpper then -1 else 1
    let Z (τ k : ℝ) := openedLipPhysicalNormal w (V s) (σ*τ) k
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R₀ lam ε
    let raw := d8ActualMellinLipRawRow q p a b u h R₀ lam d ε χ c ell
    let H := d8EndpointUpperLevelH q p a b u h R₀ lam d ε χ c A L
      (endpointTwoLipAngularRegion tipUpper (lensTurnAngleAtSq ρ c₁ C₁))
    s∈Ioo 0 (cauchyCurveArclength vv (2*Dρ) stop) →
    PhaseData a b u h R₀ lam ε →
    w∉range (physicalMomentPoint a b χ) →
    dTube=d → 128≤d*a → 128≤d*w.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    (2*Dρ < ‖L (w-A)‖ ∧ (L (w-A)).re < 0 ∧ (L (w-A)).im ≠ 0) ∧
    Tendsto (fun k => H (Z 1 k)) (𝓝[>] (0:ℝ))
      (𝓝 (raw (if right then some false else none) w)) ∧
    Tendsto (fun k => H (Z (-1) k)) (𝓝[>] (0:ℝ))
      (𝓝 (raw (if right then none else some true) w)) := by
  intro bank Dρ vv W V w σ Z ε d ell raw H hs DP hOff hScale hBase hClear hInt
  obtain ⟨hRad,hChart,_,hDer,_,_⟩ := D.parallel_arclength_chart_vector bank hρ hc hC
    hSmall hdlo hdhi hStop hS hF (s:=s) hs
  have hL : ContinuousAt L (w-A) := by
    have hShift : ContinuousAt (fun z : ℂ => z+A) (w-A) :=
      continuousAt_id.add continuousAt_const
    have hComp : ContinuousAt
        ((fun z : ℂ => L (z-A)) ∘ (fun z : ℂ => z+A)) (w-A) :=
      hDer.continuousAt.comp_of_eq hShift (show (w-A)+A=w from sub_add_cancel w A)
    simpa only [Function.comp_def,add_sub_cancel_right] using hComp
  obtain ⟨hPlus,hMinus⟩ := D.actual_parallel_upper_level_H_ordinary tipUpper right hρ hc hC
    hSmall hdlo hdhi hStop hS hF (s:=s) hq c t hX hDegree hχ hEnds hRight HT HS
    hs DP hOff hScale hBase hClear hInt
  have hStrict := endpointProfile_horizontal_point_strict_guards hρ hc hSmall hRad bank hChart
  refine ⟨hStrict,?_,?_⟩
  · exact d8EndpointProfileH_horizontal_signed_normal_of_local q p a b u h R₀ lam d ε χ c
      tipUpper (A:=A) (w:=w) (v:=V s) (L:=L) (σ*1) hρ hc hSmall bank hRad hL hChart
      (raw (if right then some false else none) w) hPlus
  · exact d8EndpointProfileH_horizontal_signed_normal_of_local q p a b u h R₀ lam d ε χ c
      tipUpper (A:=A) (w:=w) (v:=V s) (L:=L) (σ*(-1)) hρ hc hSmall bank hRad hL hChart
      (raw (if right then none else some true) w) hMinus

end Nuttall.DeficitI
