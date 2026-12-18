import Nuttall.DeficitIMellinActualHAmbientAtCircleNode
import Nuttall.DeficitIActualRegularNodeScalarExitCaps

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter OuterModel
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube SzegoInfinity
open Airy Airy.Saddle OuterReflection CurvedQuarterRoot OuterPhysicalPrefactor
open scoped ComplexConjugate Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- The scalar gauge, signed lens coefficient and positive exit shear
are bounded by one actual compact two-sheet argument, so no scalar
estimate enters this geometry-only version of the ambient bank bound. -/
theorem actual_mellin_H_ambient_banks_bounded_with_geometric_guards
    {q n : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam ρ dTube δ Kmax M Xr Lcap : ℝ} {χ χ'' : ℝ → ℝ}
    {chart : ℂ → ℂ} (region : ℂ → Option Bool) (lower : Bool)
    {w₀ ℓ : ℂ} (hCircle : ‖w₀-cartPoint a (if !lower then b else -b)‖=ρ)
    (hρ : 0 < ρ) (hρb : ρ < b) (hM : 1 < M)
    (hχm : Measurable χ) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ y ∈ Ioo (-b) b, a ≤ χ y)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog dTube)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain dTube) (physicalSzegoGuard a))
    (hL : 0 ≤ Lcap) (hu : 0 < u)
    (hIm : w₀.im ≠ 0) (hA : w₀ ≠ cartPoint a b) (hB : w₀ ≠ cartPoint a (-b))
    (hClear : 128 < dTube*w₀.re)
    {r Tphys κ Tζ Cr CA : ℝ} (hr : 0 < r) (hT : 0 < Tphys) (hκ : 0 < κ) :
    let X := Real.pi*Real.exp (4*τ)
    let ε := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let S := fun w => physicalMellinLensRow (region w) q n a b u h R lam d ε χ c₀ ℓ w
    let Pu := actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ
    let P := fun w => if lower then lowerParametrixReflection Pu w else Pu w
    let Nv := physicalMellinOuterModelInv a b d χ
    dTube=d → 128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d)) →
    (∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      let wp := if lower then conj w else w
      let l := chart wp
      let z := (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
      (∀ v ∈ ({w,wp} : Set ℂ), v ∈ physicalCutTube (curvedCut b χ) (M*ρ) ∧
        v ∉ curvedCut b χ ∧ r ≤ ‖v-cartPoint a b‖ ∧ r ≤ ‖v-cartPoint a (-b)‖ ∧
        ‖v-cartPoint a b‖ ≤ Tphys ∧ ‖v-cartPoint a (-b)‖ ≤ Tphys) ∧
      κ*r ≤ ‖z‖ ∧ ‖z‖ ≤ Tζ ∧ ‖d7Right z l.arg‖ ≤ Cr ∧
      ‖(physicalAiryMatrix z (d7CircleTableSector l.arg))⁻¹‖ ≤ CA) →
    ∃ B : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul (S w) (P w)⁻¹)‖ ≤ B ∧
      ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul (S w) (Nv w))‖ ≤ B := by
  classical
  intro X ε d φ S Pu P Nv hd ha hg hGeom
  have hClear' : 128 < d*w₀.re := by rwa [← hd]
  obtain ⟨Aminus,Aplus,V,E,hBounds⟩ := actual_regular_node_ambient_scalar_exit_caps
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (d:=d) (ε:=ε) (χ:=χ)
    q ℓ w₀ hu (hρ.trans hρb) (by
      have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
      exact mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1))
    hIm hA hB hClear'
  apply actual_mellin_H_ambient_banks_bounded_at_circle_node hq c₀ τ hX region lower
    hCircle hρ hρb hM hχm hχ hEnds hRight hEven hDeriv hDerivCont hSecond HT HS hL
    (Aminus:=Aminus) (Aplus:=Aplus) (V:=V) (E:=E)
    hr hT hκ hd ha hg
  filter_upwards [hGeom,hBounds] with w hGw hw
  intro hOff
  obtain ⟨hTube,hζlo,hζhi,hRightW,hAiry⟩ := hGw hOff
  exact ⟨hTube,hζlo,hζhi,hRightW,hAiry,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2 lower _⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_H_ambient_banks_bounded_with_geometric_guards
