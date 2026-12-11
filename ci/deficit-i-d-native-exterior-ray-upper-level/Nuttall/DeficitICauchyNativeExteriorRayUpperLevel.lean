import Nuttall.DeficitICauchyNativeExteriorRaySequence
import Nuttall.DeficitIMellinActualExteriorUpperLevelDelta

/-! Specialize the already verified native pullback to B's literal
upper level. The source y=s+ρ, signed normal probes and the one
positive sequence for all four banks are unchanged. -/

noncomputable section

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.PhysicalVerticalJumpBound Nuttall.DeficitI.PhysicalVerticalOuterBound
open scoped Topology ENNReal Matrix

namespace Nuttall.DeficitI

set_option maxHeartbeats 1400000 in
theorem actual_mellin_exterior_nativeRays_same_sequence_and_verticalDelta_upper_level
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (MM : Bool → ι → CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (hp : 0<p) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M : ℝ} {χ : ℝ→ℝ}
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (c : Fin p → ℂ)
    (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a (if i then b else -b))
    (hOut : ∀ i, (E i).o = if i then I else -I) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let ell := upperVerticalGConstant a u h R lam ε
    (∀ i, (E i).ρ = ρ) →
    PhaseData a b u h R lam ε →
    (2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2))) →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)
    (∀ j < p, Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0) →
    let A := fun i => CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
      (d8NativeExteriorRayIndex E MM RR i)
    let e := fun i => d8StoppedContourOrientation circle kind (d8NativeExteriorRayIndex E MM RR i).1
    let Z (i : Bool) (s : ℝ) := physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s
    let H₀ (i : Bool) := physicalMellinY₂HeightPart q p a b d ε χ c
      (physicalMellinOffRayHeights b (physicalMellinBankSign i))
    let Δ (i : Bool) (s : ℝ) :=
      let σ := physicalMellinBankSign i
      physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h R lam ε σ d (q:ℝ) s
    let H := physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
    ∃ v : Bool → Bool → CauchyArcL2, ∃ k : ℕ → ℝ, Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      let r (i j : Bool) (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
        (Z i s) (v i j s+H₀ i (Z i s))
      D8ExteriorNativeSequence A e (fun z => d8ExteriorPairRow (H z)) k
        (fun i j s => d8ExteriorPairRow (r i j (s+ρ))) (fun i s => Δ i (s+ρ)) := by
  intro ε d ρ Kmax U ell hRadius DP hsolve HT HS γ g hMom A e Z H₀ Δ H
  obtain ⟨v,k,hk,hAE,hLp⟩ := actual_mellin_exterior_fourBank_sequence_and_verticalDelta_upper_level
    (Xr:=Xr) (δ:=δ) (L:=L) (M:=M) hq hq₁ hp t hX hDegree c DP hsolve HT HS hMom
  refine ⟨v,k,hk,?_⟩
  let r (i j : Bool) (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
    (Z i s) (v i j s+H₀ i (Z i s))
  have hBank : ∀ᵐ s ∂volume.restrict (Ioi ρ),
      (∀ i j : Bool, Tendsto (fun n => H (physicalMellinTailPoint a b
        (physicalMellinBankSign i) (-physicalMellinBankSign j*k n) s)) atTop (𝓝 (r i j s))) ∧
      (∀ i : Bool, (![ (r i true s).1,(r i true s).2 ] : Fin 2 → ℂ) =
        (![ (r i false s).1,(r i false s).2 ] : Fin 2 → ℂ) ᵥ* (1+Δ i s)) := by
    exact hAE
  exact d8NativeExteriorRay_pullback_same_sequence E MM RR circle kind
    hTip hOut hRadius H k r Δ hBank hLp

end Nuttall.DeficitI
