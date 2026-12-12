import Nuttall.DeficitIActualSelectedD7InverseAmbientBound
import Nuttall.DeficitIActualD7AmbientValueCaps
import Nuttall.DeficitIPhysicalY2ActualCircleEnvelope
import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIMellinActualExteriorRow

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter OuterModel
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube SzegoInfinity
open Airy Airy.Saddle OuterReflection CurvedQuarterRoot OuterPhysicalPrefactor
open scoped ComplexConjugate Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- Same actual ambient matrix factor estimate using any literal local Y₂ cap. -/
theorem actual_mellin_H_ambient_banks_bounded_of_local_Y2_cap
    {q n : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam ρ dTube δ Kmax M Xr Lcap : ℝ} {χ : ℝ → ℝ}
    {chart : ℂ → ℂ} (region : ℂ → Option Bool) (lower : Bool)
    {w₀ ℓ : ℂ} (hRight : ∀ y ∈ Ioo (-b) b, a ≤ χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog dTube)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain dTube) (physicalSzegoGuard a))
    (hL : 0 ≤ Lcap)
    {r Tphys κ Tζ Cr CA Aminus Aplus V E : ℝ} (hr : 0 < r) (hT : 0 < Tphys) (hκ : 0 < κ) :
    let X := Real.pi*Real.exp (4*τ)
    let ε := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let G := fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let S := fun w => physicalMellinLensRow (region w) q n a b u h R lam d ε χ c₀ ℓ w
    let Pu := actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ
    let P := fun w => if lower then lowerParametrixReflection Pu w else Pu w
    let Nv := physicalMellinOuterModelInv a b d χ
    dTube=d → 128 ≤ d*a →
    (∃ B₂ : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖physicalHomogeneousY c₀ a b χ q τ d w 1‖ ≤ B₂) →
    (∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      let wp := if lower then conj w else w
      let l := chart wp
      let z := (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
      let f := Complex.exp (weightLog d wp)
      let inside : Bool := @decide
        (physicalSameRadiusExitWedge chart (cartPoint a b) Complex.I 1 (2*ρ) wp)
        (Classical.propDecidable _)
      (∀ v ∈ ({w,wp} : Set ℂ), v ∈ physicalCutTube (curvedCut b χ) (M*ρ) ∧
        v ∉ curvedCut b χ ∧ r ≤ ‖v-cartPoint a b‖ ∧ r ≤ ‖v-cartPoint a (-b)‖ ∧
        ‖v-cartPoint a b‖ ≤ Tphys ∧ ‖v-cartPoint a (-b)‖ ≤ Tphys) ∧
      κ*r ≤ ‖z‖ ∧ ‖z‖ ≤ Tζ ∧ ‖d7Right z l.arg‖ ≤ Cr ∧
      ‖(physicalAiryMatrix z (d7CircleTableSector l.arg))⁻¹‖ ≤ CA ∧
      ‖Complex.exp (-((q:ℂ)*(G w-ℓ/2)))‖ ≤ Aminus ∧
      ‖Complex.exp ((q:ℂ)*(G w-ℓ/2))‖ ≤ Aplus ∧
      ‖(Complex.exp (weightLog d w))⁻¹ * Complex.exp (-((q:ℂ)*φ w))‖ ≤ V ∧
      ‖if inside then d7ExitShear (-d7ExitCoefficient f (φ wp) q) else (1:Mat)‖ ≤ E) →
    ∃ B : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul (S w) (P w)⁻¹)‖ ≤ B ∧
      ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul (S w) (Nv w))‖ ≤ B := by
  classical
  intro X ε d G φ S Pu P Nv hd ha hLocalY hGuard
  let Cw := physicalSzegoValueCap δ Kmax
  let Fcap := Real.exp (Cw/2)
  let Ncap := 2*Real.exp (szegoInfinityExponentCap Cw Lcap)*
    Real.exp (physicalSzegoExponentCap δ Kmax Lcap)*quarterLensBound 1 Tphys r
  let Pcap := E*Fcap*Cr*CA*((2*d7B0GrowthConstant κ Tζ)/r^(1/4:ℝ))*Fcap*Ncap
  let Y₁ := fun w => (kernelPolynomial c₀).eval w
  have hPoly : ContinuousAt (fun w => ‖Y₁ w‖) w₀ :=
    ((Polynomial.continuous (kernelPolynomial c₀)).continuousAt).norm
  let B₁ := ‖Y₁ w₀‖+1
  have hY₁ : ∀ᶠ w in 𝓝 w₀, ‖Y₁ w‖ < B₁ :=
    hPoly.eventually (Iio_mem_nhds (by dsimp only [B₁]; linarith))
  obtain ⟨B₂,hY₂⟩ := hLocalY
  have HT' : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) := hd ▸ HT
  have HS' : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) := hd ▸ HS
  let cap := B₁*Aminus+B₂*Aplus*(V+1)
  refine ⟨max (cap*Pcap) (cap*Ncap),?_⟩
  filter_upwards [hGuard,hY₁,hY₂] with w hB hPolyW hY₂W
  intro hoff
  let wp := if lower then conj w else w
  obtain ⟨hTube,hzlo,hzhi,hCr,hCA,hAm,hAp,hV,hE⟩ := hB hoff
  have hPhys (v : ℂ) (hv : v ∈ ({w,wp} : Set ℂ)) :=
    actual_D7_value_caps_off_cut_in_tube HT' HS' hL hr hT
      (hTube v hv).1 (hTube v hv).2.1 (hTube v hv).2.2.1 (hTube v hv).2.2.2.1
      (hTube v hv).2.2.2.2.1 (hTube v hv).2.2.2.2.2
  obtain ⟨hNp,hFp,hFip⟩ := hPhys wp (by simp)
  have hNv : ‖Nv w‖ ≤ Ncap := (hPhys w (by simp)).1
  have hPi : ‖(P w)⁻¹‖ ≤ Pcap :=
    actual_selected_D7_inverse_norm_of_factors (q:=q) (ρ:=ρ) (chart:=chart)
      (φ:=φ) lower w hr hκ hzlo hzhi hCr hCA hFp hFip hNp hE
  have hSw : ‖S w 0‖+‖S w 1‖ ≤ cap := by
    have hEq := actualMellin_lensRow_eq_rawYUSRow (u:=u) (h:=h) (R:=R) (lam:=lam)
      hq τ hX c₀ hRight ha (region w) ℓ w
    change S w = _ at hEq
    rw [hEq]
    have hYp : ‖physicalHomogeneousY c₀ a b χ q τ d w 0‖ ≤ B₁ := hPolyW.le
    exact physicalYUSRow_norm_sum_le hYp (hY₂W hoff) hAm hAp hV
  have hCap : 0 ≤ cap := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hSw
  exact ⟨((physicalTip_row_mul_norm_le (S w) (P w)⁻¹).trans
      (mul_le_mul hSw hPi (norm_nonneg _) hCap)).trans (le_max_left _ _),
    ((physicalTip_row_mul_norm_le (S w) (Nv w)).trans
      (mul_le_mul hSw hNv (norm_nonneg _) hCap)).trans (le_max_right _ _)⟩


/-- Ambient (not only angular) local bound for the two actual H banks
at a regular circle/source junction. The coefficient vector is unchanged.
The compact scalar and chart guards can be supplied on any smaller
physical neighborhood; no phase continuity or nontangential filter is used. -/
theorem actual_mellin_H_ambient_banks_bounded_at_circle_node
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
    (hL : 0 ≤ Lcap)
    {r Tphys κ Tζ Cr CA Aminus Aplus V E : ℝ} (hr : 0 < r) (hT : 0 < Tphys) (hκ : 0 < κ) :
    let X := Real.pi*Real.exp (4*τ)
    let ε := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let G := fun z => localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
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
      let f := Complex.exp (weightLog d wp)
      let inside : Bool := @decide
        (physicalSameRadiusExitWedge chart (cartPoint a b) Complex.I 1 (2*ρ) wp)
        (Classical.propDecidable _)
      (∀ v ∈ ({w,wp} : Set ℂ), v ∈ physicalCutTube (curvedCut b χ) (M*ρ) ∧
        v ∉ curvedCut b χ ∧ r ≤ ‖v-cartPoint a b‖ ∧ r ≤ ‖v-cartPoint a (-b)‖ ∧
        ‖v-cartPoint a b‖ ≤ Tphys ∧ ‖v-cartPoint a (-b)‖ ≤ Tphys) ∧
      κ*r ≤ ‖z‖ ∧ ‖z‖ ≤ Tζ ∧ ‖d7Right z l.arg‖ ≤ Cr ∧
      ‖(physicalAiryMatrix z (d7CircleTableSector l.arg))⁻¹‖ ≤ CA ∧
      ‖Complex.exp (-((q:ℂ)*(G w-ℓ/2)))‖ ≤ Aminus ∧
      ‖Complex.exp ((q:ℂ)*(G w-ℓ/2))‖ ≤ Aplus ∧
      ‖(Complex.exp (weightLog d w))⁻¹ * Complex.exp (-((q:ℂ)*φ w))‖ ≤ V ∧
      ‖if inside then d7ExitShear (-d7ExitCoefficient f (φ wp) q) else (1:Mat)‖ ≤ E) →
    ∃ B : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul (S w) (P w)⁻¹)‖ ≤ B ∧
      ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul (S w) (Nv w))‖ ≤ B := by
  intro X ε d G φ S Pu P Nv hd ha hg hGuard
  have hLocalY := physical_homogeneousY₂_local_envelope_on_actual_circle hq c₀ τ hX
    (!lower) hρ hρb hM hχm hχ hEnds hEven hDeriv hDerivCont hSecond HT hCircle hd hg
  exact actual_mellin_H_ambient_banks_bounded_of_local_Y2_cap
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq c₀ τ hX region lower
    hRight HT HS hL hr hT hκ hd ha hLocalY hGuard

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_H_ambient_banks_bounded_at_circle_node
#print axioms Nuttall.DeficitI.actual_mellin_H_ambient_banks_bounded_of_local_Y2_cap
