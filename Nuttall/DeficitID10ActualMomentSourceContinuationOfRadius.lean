import Nuttall.DeficitID10ActualMomentSourceContinuation
import Nuttall.DeficitIMellinActualD7FarField

/-! Radius-independent companions to the checked physical source
continuation. These use the exact same coefficient, source, Mellin
weight, orientation and moment density. The physical radius is
only used through the nonnegative radius and on-tube data. -/

namespace Nuttall.DeficitI

open Complex Set MeasureTheory Filter Polynomial TruncatedDeformation CurvedRoot HomogeneousRow
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open scoped Interval Topology

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1800000 in
theorem physicalMellin_weightedSource_integrable_of_tube_of_radius
    {q : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b Xr δ L ρ M : ℝ} {χ : ℝ→ℝ} {p : ℕ} (c : Fin p → ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    0 ≤ ρ →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    ∀ j : ℕ,
      let γ := physicalMomentPoint a b χ
      let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (physicalMellinExpWeight q d ε)
      Integrable (fun y => (γ y)^j*g y) := by
  intro ε d Kmax U hρ HT HS j γ g
  let ω := physicalMellinExpWeight q d ε
  let F (z : ℂ) := z^j*(kernelPolynomial c).eval z*ω z
  let f (y : ℝ) := F (cartPoint (χ y) y)*(((deriv χ y:ℝ):ℂ)+I)
  let v (y : ℝ) := F (cartPoint a y)*I
  let S := Ioo (-b) b
  let V := {z : ℂ | 128<d*z.re}
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hPos := mul_nonneg hd.le hρ
  have hA : 128<d*a := by nlinarith only [HT.guarded_disk_margin,hPos]
  have hω : DifferentiableOn ℂ ω V := physicalMellinExpWeight_differentiableOn hq t hX
  have hP : DifferentiableOn ℂ (kernelPolynomial c).eval V :=
    fun _ _ => (kernelPolynomial c).differentiableAt.differentiableWithinAt
  have hF : DifferentiableOn ℂ F V := ((differentiableOn_id.pow j).mul hP).mul hω
  have hPath (y : ℝ) (hy : y∈Icc (-b) b) : cartPoint (χ y) y∈V := by
    have hCut : cartPoint (χ y) y∈curvedCut b χ :=
      ⟨by simpa only [cartPoint_im] using hy,by simp only [cartPoint_re,cartPoint_im]⟩
    exact hA.trans_le (mul_le_mul_of_nonneg_left (HT.cut_geometry.pointwise _ hCut).1 hd.le)
  have hMid : IntervalIntegrable f volume (-b) b :=
    physicalMoment_graph_intervalIntegrable (a:=a) HS.graph.height_pos.le HS.graph.graph_cont
      HS.graph.graph_deriv_cont HS.graph.graph_deriv_bound hPath hF.continuousOn
  have hMono (k : Fin p) :
      Integrable (fun y : ℝ => (cartPoint a y)^(j+k.val)*ω (cartPoint a y)) :=
    physical_mellin_straight_monomial_integrable hq (j+k.val) t a hX hA.le
  have hVert : Integrable v := (physicalMoment_line_eq_finite_sum c j hMono).1
  have hbb : -b≤b := by linarith only [HS.graph.height_pos]
  have hFi : IntegrableOn f S :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hbb (by finiteness) (by finiteness)).mp hMid
  have hVi : IntegrableOn v Sᶜ := hVert.integrableOn
  have hBoth : Integrable (S.piecewise f v) := by
    rw [←Set.indicator_add_compl_eq_piecewise]
    exact (hFi.integrable_indicator measurableSet_Ioo).add
      (hVi.integrable_indicator measurableSet_Ioo.compl)
  refine hBoth.congr (ae_of_all _ fun y => ?_)
  by_cases hy : y∈Ioo (-b) b <;>
    simp [γ,g,physicalMomentDensity,physicalMomentPoint,physicalMomentTangent,
      hy,S,Set.piecewise,f,v,F] <;> ring

private theorem actual_upward_tail_carrier_subset_of_radius {a b : ℝ} {χ : ℝ→ℝ}
    (hends : χ (-b)=a ∧ χ b=a) :
    cauchyD7VerticalRays a b ⊆ range (physicalMomentPoint a b χ) := by
  rw [physicalMomentPoint_range_eq hends]
  intro z hz
  right
  rcases hz with ⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩
  · have hs₀ : (0:ℝ) ≤ s := hs
    have he : cauchySeparatedLine (cauchyD7VerticalPoint a b) I s=cartPoint a (b+s) := by
      unfold cauchySeparatedLine cauchyD7VerticalPoint cartPoint
      push_cast <;> ring
    rw [he]
    exact ⟨cartPoint_re _ _,Or.inr (by rw [cartPoint_im]; linarith only [hs₀])⟩
  · have hs₀ : (0:ℝ) ≤ s := hs
    have he : cauchySeparatedLine (cauchyD7VerticalPoint a (-b)) (-I) s=cartPoint a (-b-s) := by
      unfold cauchySeparatedLine cauchyD7VerticalPoint cartPoint
      push_cast <;> ring
    rw [he]
    exact ⟨cartPoint_re _ _,Or.inl (by rw [cartPoint_im]; linarith only [hs₀])⟩


set_option maxHeartbeats 1800000 in
theorem actual_mellin_source_D7_farField_of_radius
    {q : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b Xr δ L ρ M : ℝ} {χ : ℝ→ℝ} {p : ℕ} (c : Fin p → ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)
    0 ≤ ρ →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    (∀ j < p, Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0) →
    ∃ R K : ℝ, 0<R ∧ 0≤K ∧ ∀ w : ℂ, R≤‖w‖ → w∉range γ →
      ‖cauchyArcCauchyScale 1*cauchySourceTransform volume γ g w‖≤K/‖w‖^(p+1) := by
  intro ε d Kmax U γ g hρ HT HS hMom
  let S := Ioo (-b) b
  let μ₀ : Measure ℝ := volume.restrict S
  let ω := physicalMellinExpWeight q d ε
  let F (z : ℂ) := z^p*(kernelPolynomial c).eval z*ω z
  let gp (y : ℝ) := (γ y)^p*g y
  let A := cauchyArcCauchyScale 1
  let B (w : ℂ) := A*cauchySourceTransform μ₀ γ gp w
  let R₀ := max 1 (2*Kmax)
  let K₀ := 2*‖A‖*(∫ y, ‖gp y‖ ∂μ₀)
  have he := And.intro HS.graph.left_end HS.graph.right_end
  have hχ := HS.graph.graph_cont
  have hγ : Continuous γ := physicalMomentPoint_continuous hχ he
  have hRays : cauchyD7VerticalRays a b⊆range γ := actual_upward_tail_carrier_subset_of_radius he
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hPos := mul_nonneg hd.le hρ
  have hA : 128<d*a := by nlinarith only [HT.guarded_disk_margin,hPos]
  have hGI (j : ℕ) : Integrable (fun y => (γ y)^j*g y) :=
    physicalMellin_weightedSource_integrable_of_tube_of_radius hq t hX c hρ HT HS j
  have hRow (w : ℂ) (hw : w∉range γ) (j : ℕ) :
      Integrable (fun y => (γ y)^j*g y/(γ y-w)) :=
    integrable_physicalMoment_div_of_off_source hχ he (hGI j) hw
  have hR₀ : 0<R₀ := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  have hK₀ : 0≤ K₀ := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
    (integral_nonneg fun _ => norm_nonneg _)
  have hMid : ∀ᵐ y ∂μ₀, ‖γ y‖≤Kmax := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=S) measurableSet_Ioo] with y hy
    have hy' : y∈Ioo (-b) b := hy
    have hcut : cartPoint (χ y) y∈curvedCut b χ :=
      ⟨by simpa only [cartPoint_im] using Ioo_subset_Icc_self hy',
        by simp only [cartPoint_re,cartPoint_im]⟩
    simpa only [γ,physicalMomentPoint,if_pos hy'] using (HT.cut_geometry.pointwise _ hcut).2.2
  have hB (w : ℂ) (hw : R₀≤‖w‖) :
      ‖B w‖≤K₀/‖w‖ :=
    (cauchyD7_boundedContribution_farField (μ:=μ₀) (γ:=γ) (g:=gp) (M:=Kmax) (w:=w)
      hγ.measurable (hGI p).integrableOn
      hMid (hR₀.trans_le hw) ((le_max_right _ _).trans hw)).2
  have hSplit (w : ℂ) (hw : w∉range γ) :
      A*cauchySourceTransform volume γ gp w=B w+cauchyD7UpwardVerticalTails a b F w := by
    have hWhole := physicalMoment_weighted_integral_tail_split (a:=a) (b:=b) (χ:=χ)
      (χ':=deriv χ) (P:=kernelPolynomial c) (ω:=ω) HS.graph.height_pos p w (hRow w hw p)
    have hMiddle :
        cauchySourceTransform μ₀ γ gp w =
          ∫ y in S, F (cartPoint (χ y) y)*(((deriv χ y:ℝ):ℂ)+I)/(cartPoint (χ y) y-w) := by
      unfold cauchySourceTransform μ₀
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      have hy' : y∈Ioo (-b) b := hy
      simp only [gp,γ,g,F,physicalMomentPoint,physicalMomentDensity,physicalMomentTangent,
        if_pos hy'] <;> ring
    have hv (y : ℝ) : cartPoint a y=cauchyD7VerticalPoint a y := by
      unfold cartPoint cauchyD7VerticalPoint
      ring
    change (∫ y, gp y/(γ y-w)) = _ at hWhole
    rw [←hMiddle] at hWhole
    simp only [hv] at hWhole
    change A*(∫ y, gp y/(γ y-w)) = _
    rw [hWhole]
    unfold B cauchyD7UpwardVerticalTails cauchyD7UpwardUpper cauchyD7UpwardLower A
    ring
  let r := (d*a-128)/(2*d)
  have hr : 0<r := div_pos (sub_pos.mpr hA) (by positivity)
  have hDr : d*r=(d*a-128)/2 := by dsimp [r]; field_simp [hd.ne'] <;> ring
  have hClear : 128<d*(a-r) := by nlinarith only [hA,hDr]
  obtain ⟨hStrip,Ks,hKs,hEst⟩ :=
    physicalMellinExpWeight_weighted_strip hq p (kernelPolynomial c) t a hr hX hClear
  obtain ⟨Rt,Kt,hRt,hKt,hTail⟩ :=
    cauchyD7_upwardVerticalTails_farField_of_strip (b:=b) (F:=F) hr hKs hStrip hEst
  have hTail' : ∃ R K : ℝ, 0<R ∧ 0≤K ∧ ∀ w : ℂ, R≤‖w‖ →
      w∉cauchyD7VerticalRays a b →
      ‖cauchyD7UpwardVerticalTails a b F w‖≤K/‖w‖ :=
    ⟨Rt,‖A‖*Kt,hRt,mul_nonneg (norm_nonneg _) hKt,fun w hw hw' => (hTail w hw hw').2⟩
  exact cauchyD7_globalMoments_farField_of_tail_split hR₀ hK₀ hRays hMom
    (fun w _ hw j _ => hRow w hw j) (fun w hw _ => hB w hw)
      (fun w _ hw => hSplit w hw) hTail'

set_option maxHeartbeats 1800000 in
theorem actual_mellin_raw_density_and_far_field_of_literal_moments_of_radius
    {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (t : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    {a b Xr δ L ρ M : ℝ} {χ : ℝ → ℝ} (c : Fin p → ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    0 ≤ ρ →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128 ≤ d*a →
    D10LiteralMomentZero q p a b d ε χ c →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) ∧
    (∃ RF KF : ℝ, 0 < RF ∧ 0 ≤ KF ∧ ∀ w : ℂ, RF ≤ ‖w‖ →
      w ∉ range (physicalMomentPoint a b χ) →
      ‖physicalMellinY₂ q p a b d ε χ c w‖ ≤ KF/‖w‖^(p+1)) := by
  intro ε d Kmax U hρ HT HS hClear hMom
  have hM := hMom
  unfold D10LiteralMomentZero at hM
  have hI : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)) := by
    simpa only [pow_zero,one_mul] using (hM 0 hp).1
  have hRight (y : ℝ) (hy : y ∈ Ioo (-b) b) : a ≤ χ y :=
    (HS.graph.graph_value y hy).1.le
  have hRaw := actualMellin_rawDensity_eq_physicalDensity hq t hX c hRight hClear
  refine ⟨?_,?_⟩
  · rw [hRaw]
    exact hI
  · simpa only [physicalMellinY₂] using actual_mellin_source_D7_farField_of_radius hq t hX c hρ HT HS hM

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalMellin_weightedSource_integrable_of_tube_of_radius
#print axioms Nuttall.DeficitI.actual_mellin_source_D7_farField_of_radius
#print axioms Nuttall.DeficitI.actual_mellin_raw_density_and_far_field_of_literal_moments_of_radius
