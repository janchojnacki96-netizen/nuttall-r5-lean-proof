import Nuttall.DeficitIEndpointTwoLipAngularRegions
import Nuttall.DeficitIOpenedLipGraphNormalSides
import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitIMellinActualOuterLipHJump

/-! Ordinary exterior H on a regular native endpoint opening
(collar or turn). The two proven chart labels are transported
into the same physical H as used by the existing pointwise
shear, not a newly normalized row. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow JumpAlgebra
open CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1500000 in
theorem actual_mellin_endpoint_lip_H_normal_and_jump
    {q p : ℕ} (hq : 0<q) (c : Fin p→ℂ) (t : ℝ)
    (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam dTube ρ δ Kmax M Xr L η B Gcap : ℝ}
    {χ Ω : ℝ→ℝ} {A W v : ℂ} {chart : ℂ→ℂ}
    (ell : ℂ) (tipUpper right : Bool)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hOff : W∉range (physicalMomentPoint a b χ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    {Tube Wdomain Guard : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) Tube Wdomain Guard) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let Hfix (g : Option Bool) (z : ℂ) :=
      physicalMellinLensRow g q p a b u h R lam d ε χ c ell z ᵥ* physicalMellinOuterModelInv a b d χ z
    let label (z : ℂ) := endpointTwoLipAngularRegion tipUpper Ω (chart (z-A))
    let H (z : ℂ) := Hfix (label z) z
    let E : ℝ := if tipUpper then -1 else 1
    let Z (τ k : ℝ) := openedLipPhysicalNormal W v (E*τ) k
    let gPlus := if right then some false else none
    let gMinus := if right then none else some true
    let f := Complex.exp (weightLog d W)
    let φ := phaseWithRoot a u h R lam ε W (curvedRoot a b χ W)
    let β := f⁻¹*Complex.exp (-((q:ℂ)*φ))
    let N := actualD7OuterUnit a b d χ (deriv χ) W
    let J := (N:Mat2)*lower β*(↑N⁻¹:Mat2)
    dTube=d → 128≤d*a → 128≤d*W.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    (∀ᶠ k in 𝓝[>] (0:ℝ), label (Z 1 k)=gPlus) →
    (∀ᶠ k in 𝓝[>] (0:ℝ), label (Z (-1) k)=gMinus) →
    Tendsto (fun k => H (Z 1 k)) (𝓝[>] (0:ℝ)) (𝓝 (Hfix gPlus W)) ∧
    Tendsto (fun k => H (Z (-1) k)) (𝓝[>] (0:ℝ)) (𝓝 (Hfix gMinus W)) ∧
    Hfix gPlus W=Hfix gMinus W ᵥ* J := by
  intro ε d Hfix label H E Z gPlus gMinus f φ β N J had hBase hClear hInt hP hM
  have hCut : W∉curvedCut b χ := by
    intro hw
    apply hOff
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hw
  have hFixed (g : Option Bool) : ContinuousAt (Hfix g) W :=
    actual_mellin_outer_lip_fixed_label_H_continuousAt hq c t hX (R:=R)
      ell g hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight hCut hOff HT HS
      had hBase hClear hInt
  have hZ (τ : ℝ) : Tendsto (Z τ) (𝓝[>] (0:ℝ)) (𝓝 W) :=
    openedLipPhysicalNormal_tendsto W v (E*τ)
  have hLimit (τ : ℝ) (g : Option Bool)
      (hL : ∀ᶠ k in 𝓝[>] (0:ℝ), label (Z τ k)=g) :
      Tendsto (fun k => H (Z τ k)) (𝓝[>] (0:ℝ)) (𝓝 (Hfix g W)) := by
    have ht := (hFixed g).tendsto.comp (hZ τ)
    refine ht.congr' ?_
    filter_upwards [hL] with k hk
    change Hfix g (Z τ k)=Hfix (label (Z τ k)) (Z τ k)
    rw [hk]
  refine ⟨hLimit 1 gPlus hP,hLimit (-1) gMinus hM,?_⟩
  have hj := actual_mellin_outer_lip_H_pointwise_jump q p a b u h R lam d ε χ c ell W (!right)
  cases right <;> exact hj

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_endpoint_lip_H_normal_and_jump
