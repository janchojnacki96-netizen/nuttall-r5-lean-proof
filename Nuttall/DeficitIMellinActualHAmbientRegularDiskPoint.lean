import Nuttall.DeficitIMellinActualHAmbientAtCircleNode
import Nuttall.DeficitIActualRegularNodeScalarExitCaps
import Nuttall.DeficitIActualRegularCircleAmbientAiryCaps
import Nuttall.DeficitIActualRegularCircleAmbientTubeGuards

namespace Nuttall.DeficitI
open Complex Set Metric Filter MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot OuterLog LowerEndpointGraph OuterReflection PhysicalCutClearance
open SzegoLocalTubeBound SzegoPhysicalTube LensCommonCollar Airy Airy.Saddle
open scoped ComplexConjugate Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- Same literal D7 inner and outer banks are bounded near every regular non-tip point of the actual closed physical disk. The geometric radius s₀ is used only for guards; the physical parametrix still uses the original aperture ρ. -/
theorem actual_mellin_H_ambient_banks_bounded_at_any_regular_actual_disk_point_of_local_continuity
    {q n : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam ρ dTube δ Kmax M Xr Lcap : ℝ} {χ χ'' : ℝ → ℝ}
    (Q : Scales) {chart F₁ F₂ Z Z₁ : ℂ → ℂ}
    (DC : Chart Q (cartPoint a b) chart F₁ F₂ Z Z₁ 1) (region : ℂ → Option Bool) (lower : Bool)
    {w₀ ℓ : ℂ} {s₀ : ℝ} (hCircle : ‖w₀-cartPoint a (if !lower then b else -b)‖=s₀)
    (hs₀ : 0<s₀) (hsρ : s₀≤ρ)
    (hρ : 0 < ρ) (hρb : ρ < b) (hM : 1 < M)
    (hχ : ContinuousOn χ (Icc (-b) b))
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
  have hC0 : ‖w₀-C‖=s₀ := by cases lower <;> exact hCircle
  have hDelta := ((Complex.abs_im_le_norm (w₀-C)).trans_eq hC0).trans hsρ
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
    · change ‖w₀-A‖=s₀ at hC0
      rw [eq,sub_self,norm_zero] at hC0
      exact hs₀.ne' hC0.symm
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
    · change ‖w₀-B‖=s₀ at hC0
      rw [eq,sub_self,norm_zero] at hC0
      exact hs₀.ne' hC0.symm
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
    exact (H.trans hsρ).trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hM hρ)
  have hClear : 128 < dTube*w₀.re := by
    have H := (HT.tube_disk_pointwise w₀ hTube w₀ (mem_closedBall_self hρ.le)).1
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using H
  have hChartCircle : ‖(if lower then conj w₀ else w₀)-A‖=s₀ := by
    cases lower
    · exact hC0
    · change ‖conj w₀-A‖=s₀
      have hAB : conj B=A := by
        apply Complex.ext <;> simp only [A,B,Complex.conj_re,Complex.conj_im,
          cartPoint_re,cartPoint_im,neg_neg]
      rw [← hAB,← map_sub,Complex.norm_conj]
      exact hC0
  have hr : 0 < s₀/2 := by positivity
  have hsR : s₀≤Q.R := hsρ.trans hρR
  have hsS : Q.U*s₀≤Q.S := (mul_le_mul_of_nonneg_left hsρ Q.U_pos.le).trans hρS
  obtain ⟨κ,Tζ,Cr,CA,hκ,hAiry⟩ :=
    actual_regular_circle_ambient_chart_and_Airy_caps hq Q DC lower hs₀ hsR hsS hr hChartCircle
  have hNear := actual_regular_circle_ambient_tube_tip_guards lower hs₀ (hsρ.trans_lt hρb) hM hEnds hEven hCircle
  have hClear' : 128 < d*w₀.re := by rwa [←hd]
  have hLocalY := physical_homogeneousY₂_off_source_local_envelope_of_local_continuity hq c₀ τ hX hb  hχ
    hEnds hEven hDeriv hDerivCont hSecond hA hB hClear' hg
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd' : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  obtain ⟨Aminus,Aplus,V,E,hBounds⟩ := actual_regular_node_ambient_scalar_exit_caps
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (d:=d) (ε:=ε) (χ:=χ)
    q ℓ w₀ hu hb hd' hIm hA hB hClear'
  apply actual_mellin_H_ambient_banks_bounded_of_local_Y2_cap
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq c₀ τ hX region lower
    hRight HT HS hL (κ:=κ) (Tζ:=Tζ) (Cr:=Cr) (CA:=CA)
    (Aminus:=Aminus) (Aplus:=Aplus) (V:=V) (E:=E)
    hr (by positivity : 0<4*b) hκ hd ha hLocalY
  filter_upwards [hNear,hAiry,hBounds] with w hw hwA hB
  intro hOff
  obtain ⟨hζlo,hζhi,hRightW,hAiryW⟩ := hwA
  refine ⟨?_,hζlo,hζhi,hRightW,hAiryW,hB.1,hB.2.1,hB.2.2.1,hB.2.2.2 lower _⟩
  intro v hv
  have hh := hw hOff v hv
  refine ⟨?_,hh.2⟩
  have hTubeSmall : infDist v (curvedCut b χ)<M*s₀ := hh.1
  exact hTubeSmall.trans_le (mul_le_mul_of_nonneg_left hsρ (by linarith only [hM]))

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem actual_mellin_H_ambient_banks_bounded_at_any_regular_actual_disk_point
    {q n : ℕ} (hq : 0 < q) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam ρ dTube δ Kmax M Xr Lcap : ℝ} {χ χ'' : ℝ → ℝ}
    (Q : Scales) {chart F₁ F₂ Z Z₁ : ℂ → ℂ}
    (DC : Chart Q (cartPoint a b) chart F₁ F₂ Z Z₁ 1) (region : ℂ → Option Bool) (lower : Bool)
    {w₀ ℓ : ℂ} {s₀ : ℝ} (hCircle : ‖w₀-cartPoint a (if !lower then b else -b)‖=s₀)
    (hs₀ : 0<s₀) (hsρ : s₀≤ρ)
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
  exact @actual_mellin_H_ambient_banks_bounded_at_any_regular_actual_disk_point_of_local_continuity
    q n hq c₀ τ hX a b u h R lam
    ρ dTube δ Kmax M Xr Lcap χ χ'' Q chart F₁
    F₂ Z Z₁ DC region lower w₀ ℓ s₀ hCircle hs₀ hsρ
    hρ hρb hM hχ hEnds hRight hEven hDeriv hDerivCont hSecond HT HS
    hL hu hρR hρS

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_H_ambient_banks_bounded_at_any_regular_actual_disk_point

#print axioms Nuttall.DeficitI.actual_mellin_H_ambient_banks_bounded_at_any_regular_actual_disk_point_of_local_continuity
