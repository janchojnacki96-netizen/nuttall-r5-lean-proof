import Nuttall.DeficitIMellinActualHAmbientGeometryOnly
import Nuttall.DeficitIActualRegularCircleAmbientAiryCaps
import Nuttall.DeficitIActualRegularCircleAmbientTubeGuards

namespace Nuttall.DeficitI
open Complex Set Metric Filter MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot OuterLog LowerEndpointGraph OuterReflection PhysicalCutClearance
open SzegoLocalTubeBound SzegoPhysicalTube LensCommonCollar Airy Airy.Saddle
open scoped ComplexConjugate Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- Both literal H banks are locally bounded at every point of either
actual D8 circle, from the actual chart certificate and same physical
tube/weights. The estimate is only on nearby off-original-source points;
in particular no arbitrary contact value enters the claim. -/
theorem actual_mellin_H_ambient_banks_bounded_on_certified_circle
    {q n : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam ρ dTube δ Kmax M Xr Lcap : ℝ} {χ χ'' : ℝ → ℝ}
    (Q : Scales) {chart F₁ F₂ Z Z₁ : ℂ → ℂ}
    (DC : Chart Q (cartPoint a b) chart F₁ F₂ Z Z₁ 1) (region : ℂ → Option Bool) (lower : Bool)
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
    (hL : 0 ≤ Lcap) (hu : 0 < u) (hρR : ρ ≤ Q.R) (hρS : Q.U*ρ ≤ Q.S) :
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
    ∃ B : ℝ, ∀ᶠ w in 𝓝 w₀, w ∉ range (physicalMomentPoint a b χ) →
      ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul (S w) (P w)⁻¹)‖ ≤ B ∧
      ‖Matrix.replicateRow (Fin 1) (Matrix.vecMul (S w) (Nv w))‖ ≤ B := by
  classical
  intro X ε d φ S Pu P Nv hd ha hg
  let A := cartPoint a b
  let B := cartPoint a (-b)
  let C := if !lower then A else B
  have hb : 0 < b := hρ.trans hρb
  have hC0 : ‖w₀-C‖=ρ := by cases lower <;> exact hCircle
  have hDelta := (Complex.abs_im_le_norm (w₀-C)).trans_eq hC0
  rw [Complex.sub_im] at hDelta
  have hCim : C.im = if !lower then b else -b := by
    cases lower
    · exact cartPoint_im _ _
    · exact cartPoint_im _ _
  rw [hCim] at hDelta
  have hIm : w₀.im ≠ 0 := by
    intro eq
    rw [eq,zero_sub,abs_neg] at hDelta
    cases lower
    · change |b| ≤ ρ at hDelta
      rw [abs_of_pos hb] at hDelta
      exact hρb.not_ge hDelta
    · change |-b| ≤ ρ at hDelta
      rw [abs_neg,abs_of_pos hb] at hDelta
      exact hρb.not_ge hDelta
  have hA : w₀ ≠ A := by
    intro eq
    cases lower
    · change ‖w₀-A‖=ρ at hC0
      rw [eq,sub_self,norm_zero] at hC0
      exact hρ.ne' hC0.symm
    · rw [eq] at hDelta
      change |(cartPoint a b).im - -b| ≤ ρ at hDelta
      rw [cartPoint_im,abs_of_nonneg (by linarith : 0 ≤ b - -b)] at hDelta
      linarith
  have hB : w₀ ≠ B := by
    intro eq
    cases lower
    · rw [eq] at hDelta
      change |(cartPoint a (-b)).im - b| ≤ ρ at hDelta
      rw [cartPoint_im,abs_of_nonpos (by linarith : -b-b ≤ 0)] at hDelta
      linarith
    · change ‖w₀-B‖=ρ at hC0
      rw [eq,sub_self,norm_zero] at hC0
      exact hρ.ne' hC0.symm
  have hCK : C ∈ curvedCut b χ := by
    change C.im ∈ Icc (-b) b ∧ C.re=χ C.im
    cases lower
    · change (cartPoint a b).im ∈ Icc (-b) b ∧
        (cartPoint a b).re=χ (cartPoint a b).im
      rw [cartPoint_im,cartPoint_re,hEnds.2]
      exact ⟨⟨by linarith,le_rfl⟩,rfl⟩
    · change (cartPoint a (-b)).im ∈ Icc (-b) b ∧
        (cartPoint a (-b)).re=χ (cartPoint a (-b)).im
      rw [cartPoint_im,cartPoint_re,hEnds.1]
      exact ⟨⟨le_rfl,by linarith⟩,rfl⟩
  have hTube : w₀ ∈ physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist w₀ (curvedCut b χ) < M*ρ
    have H := infDist_le_dist_of_mem hCK (x:=w₀)
    rw [dist_eq_norm,hC0] at H
    exact H.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hM hρ)
  have hClear : 128 < dTube*w₀.re := by
    have H := (HT.tube_disk_pointwise w₀ hTube w₀ (mem_closedBall_self hρ.le)).1
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using H
  have hChartCircle : ‖(if lower then conj w₀ else w₀)-A‖=ρ := by
    cases lower
    · exact hC0
    · change ‖conj w₀-A‖=ρ
      have hAB : conj B=A := by
        apply Complex.ext <;> simp only [A,B,Complex.conj_re,Complex.conj_im,
          cartPoint_re,cartPoint_im,neg_neg]
      rw [← hAB,← map_sub,Complex.norm_conj]
      exact hC0
  have hr : 0 < ρ/2 := by positivity
  obtain ⟨κ,Tζ,Cr,CA,hκ,hAiry⟩ :=
    actual_regular_circle_ambient_chart_and_Airy_caps hq Q DC lower hρ hρR hρS hr hChartCircle
  have hNear := actual_regular_circle_ambient_tube_tip_guards lower hρ hρb hM hEnds hEven hCircle
  apply actual_mellin_H_ambient_banks_bounded_with_geometric_guards hq c₀ τ hX region lower hCircle
    hρ hρb hM hχm hχ hEnds hRight hEven hDeriv hDerivCont hSecond HT HS hL hu hIm hA hB hClear
    (κ:=κ) (Tζ:=Tζ) (Cr:=Cr) (CA:=CA) hr (by positivity : 0 < 4*b) hκ hd ha hg
  filter_upwards [hNear,hAiry] with w hw hwA
  intro hoff
  exact ⟨hw hoff,hwA⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_H_ambient_banks_bounded_on_certified_circle
