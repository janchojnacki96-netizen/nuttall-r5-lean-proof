import Nuttall.DeficitIMellinActualExteriorVerticalAbsorption
import Nuttall.DeficitIMellinActualExteriorVerticalDeltaTail

/-! Apply B44b to the same canonical D1 labels and the *given*
pair of HT/HS witnesses after their single fixed anchor choice.
No new analytic estimate or choice of chart is made here. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.PhysicalVerticalOuterBound Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.OuterLog
open scoped ENNReal Matrix Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

/-- After fixing the common B42 Xr,δ,L, choose just one eventual
cutoff for both actual exterior jumps. The input HS is literally
the local data of that exact indexed cut and weight, and the
radius is the standard logarithmic radius. -/
theorem exists_actual_anchor_exterior_jump_estimate {Xr δ L : ℝ} (hL : 0≤L) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E := mellinEpsilonUpper 1400
    let B₀ := endpointRMax C
    let U₀ := 2*B₀
    let u₀ := endpointUMin C
    let b₀ := endpointBMin C E
    let Kmax := Xr+B₀
    let G := physicalSzegoValueCap δ Kmax
    let c := exteriorRayDecayCoeff u₀ U₀ b₀ B₀
    ∃ Q : ℕ, 0<Q ∧ ∀ q : ℕ, Q≤q →
    ∀ (hq : 0<q) (t : ℝ), 0 ≤ t →
    ∀ (hX : 0<thetaScale t) (p : ℕ) (a b u h R M : ℝ),
      let X := thetaScale t
      let lam := (p:ℝ)/(q:ℝ)
      let ε := (mellinW q X hq hX)⁻¹
      let d := 4*(q:ℝ)*ε
      let ρ := 1/(Real.log (q:ℝ))^2
      let χ := closedZeroCoordinate a b u h R lam ε Xr
      let U := physicalCutTube (curvedCut b χ) (M*ρ)
      let k := c*((q:ℝ)*ε)
      let I₀ := szegoInfinityExponentCap G L
      let A := (verticalOuterUniformConstant I₀ B₀ a b/Real.sqrt ρ)*Real.exp (-k*ρ^(3/2:ℝ)/4)
      (![a,b,u,h,R,lam,ε] : PhaseParameterVector) ∈ saddleParamDomain C E →
      (2/R=1+ε*(Real.log u+1-C)) →
      PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ) G
        χ (deriv χ) (weightLog d) U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      let j (s : ℝ) :=
        physicalMellinExteriorRayJump q a b u h R lam d ε χ
          (calibratedMellinLevel a u h R lam ε) (physicalMellinTailPoint a b σ 0 s)-1
      (∀ s ∈ Ioi ρ, ‖j s‖ ≤ A*Real.exp (-s)) ∧
      MemLp j ∞ (volume.restrict (Ioi ρ)) ∧
      (∀ s ∈ Ioi ρ, ‖j s‖ ≤ A) ∧
      MemLp j 2 (volume.restrict (Ioi ρ)) ∧
      (∫ s in Ioi ρ, ‖j s‖^2) ≤ A^2/2 := by
  intro C E B₀ U₀ u₀ b₀ Kmax G c
  obtain ⟨Q,hQ,hBudget⟩ := exists_actual_exterior_vertical_absorption Xr δ L
  refine ⟨Q,hQ,?_⟩
  intro q hqMin hq t ht hX p a b u h R M X lam ε d ρ χ U k I₀ A hp hSolve HT HS σ hσ j
  obtain ⟨DP,hDegree,_,hd,hρ,hρ₁,hda,hu₀,hu,hb₀,hb,hB,hU,hk,hlarge⟩ :=
    hBudget q hqMin hq t ht hX p a b u h R M hp HT
  exact actual_calibrated_exterior_jump_sub_one_Linfty_L2 (q:=q) (p:=p) HS DP hDegree
    hSolve hσ hL hu₀ hu hb₀ hb hB hU hρ hρ₁ hd hda hk hlarge

end

#print axioms Nuttall.DeficitI.exists_actual_anchor_exterior_jump_estimate

end Nuttall.DeficitI
