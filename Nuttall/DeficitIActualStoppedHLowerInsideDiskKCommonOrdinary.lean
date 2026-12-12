import Nuttall.DeficitIActualStoppedHLowerKCommonOrdinaryBanks
import Nuttall.DeficitIActualUpperKNegativeAxisPTwoBanks
import Nuttall.DeficitIActualUpperKOrdinaryWedgeInactive
import Nuttall.DeficitIActualInsideDiskKOrdinarySignedModelBanks
import Nuttall.DeficitIPhysicalHomogeneousY2RegularCutOrdinary

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot CurvedQuarterRoot
open HomogeneousRow OuterLog SzegoLocalTubeBound PhysicalPhaseAdapter LowerEndpointGraph VerticalRoot
open LensCommonCollar LensHorizontalOverlap JumpAlgebra
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Ordinary literal same-row compensation at every regular physical K
point inside the actual lower open disk. The opposite canonical chart
is evaluated at the exact reflected height, with no coefficient change. -/
theorem actual_stopped_H_lower_inside_disk_K_common_ordinary
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr L η B G ρ y : ℝ} {χ : ℝ→ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hEven : ∀ s∈Ioo (-b) b, χ (-s)=χ s) (hy : y∈Ioo (-b) b)
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ)
    {F₁ F₂ Lc : Bool→ℂ→ℂ} {dlo dhi : Bool→ℝ} {χ'' : ℝ→ℝ}
    (D : ∀ tip : Bool, PhysicalEndpointInverseCertificate
      (cartPoint a (if tip then b else -b)) (Lc tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip : Bool, Chart Q (cartPoint a (if tip then b else -b))
      (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (if tip then 1 else -1))
    (hAxisCut : ∀ (tip : Bool) r, r∈Icc 0 Q.S → (D tip).Z (-(r:ℂ))∈curvedCut b χ)
    (hSingle : ∀ tip : Bool, ∃ v : ℂ, curvedCut b χ ∩
      {z : ℂ | ‖z-cartPoint a (if tip then b else -b)‖=ρ}={v})
    (hMeas : Measurable χ) (hDχ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχC₁ : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hDχ' : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (hTip : (E false).chart.tip=cartPoint a (-b)) (hRad : (E false).ρ=ρ)
    (hρ : 0<ρ) (hdhi : 0<dhi true) (hρR : 2*ρ ≤ Q.R) (hρS : Q.U*(2*ρ) ≤ Q.S)
    (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let k := cartPoint (χ y) y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let ℓW := 𝓝[betweenCuts a b χ] k
    let ℓE := 𝓝[rightPatch a b χ] k
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    ‖k-(E false).chart.tip‖<(E false).ρ →
    (E true).ρ<‖k-(E true).chart.tip‖ →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ∃ H₀ : Row2, Tendsto (fun w => (H w).ofLp) ℓW (𝓝 H₀) ∧
      Tendsto (fun w => (H w).ofLp) ℓE (𝓝 H₀) := by
  intro ε d ell k H ℓW ℓE hdEq hDA hRC hIn hOut hInt
  let km := cartPoint (χ (-y)) (-y)
  let ℓmW := 𝓝[betweenCuts a b χ] km
  let ℓmE := 𝓝[rightPatch a b χ] km
  let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqr) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hyM : -y∈Ioo (-b) b := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have hClear : 128<d*χ y := hDA.trans_lt (mul_lt_mul_of_pos_left (hRight y hy) hd)
  have hClearM : 128<d*χ (-y) := hDA.trans_lt (mul_lt_mul_of_pos_left (hRight (-y) hyM) hd)
  have hNear : ‖k-cartPoint a (-b)‖<ρ := by simpa only [hTip,hRad] using hIn
  have hConj : conj k=km := by
    apply Complex.ext
    · simp only [k,km,Complex.conj_re,cartPoint_re,hEven y hy]
    · simp only [k,km,Complex.conj_im,cartPoint_im]
  have hConjTip : conj (cartPoint a (-b)) = cartPoint a b := by
    apply Complex.ext <;> simp [cartPoint_re,cartPoint_im]
  have hNearM : ‖km-cartPoint a b‖<ρ := by
    rw [←hConj,←hConjTip,←map_sub,Complex.norm_conj]
    exact hNear
  have hRadius : ρ≤Q.R := by linarith only [hρR,hρ]
  have hKball : k∈closedBall (cartPoint a (-b)) Q.R := by
    rw [mem_closedBall,dist_eq_norm]; exact hNear.le.trans hRadius
  have hMball : km∈closedBall (cartPoint a b) Q.R := by
    rw [mem_closedBall,dist_eq_norm]; exact hNearM.le.trans hRadius
  have hF : ContinuousAt (F false) k := ((C false).forward _ hKball).1.continuousAt
  have hFM : ContinuousAt (F true) km := ((C true).forward _ hMball).1.continuousAt
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  obtain ⟨hRe,hIm,hBank⟩ := actual_inside_disk_K_ordinary_signed_model_banks false (C false)
    hρ hρR hρS hb hEnds HS.graph.graph_cont (hAxisCut false) hy hNear (hSingle false)
  obtain ⟨hReM,hImM,hBankM⟩ := actual_inside_disk_K_ordinary_signed_model_banks true (C true)
    hρ hρR hρS hb hEnds HS.graph.graph_cont (hAxisCut true) hyM hNearM (hSingle true)
  have hW : ∀ᶠ z in ℓW, (F false z).im<0 := by
    filter_upwards [hBank.filter_mono (show ℓW≤𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓW, z∈betweenCuts a b χ)] with z hz hB
    have h := hz.1 hB.2.2
    change (-(-1:ℝ))*(F false z).im<0 at h
    linarith only [h]
  have hE : ∀ᶠ z in ℓE, 0<(F false z).im := by
    filter_upwards [hBank.filter_mono (show ℓE≤𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓE, z∈rightPatch a b χ)] with z hz hB
    have h := hz.2 hB.2.2
    change 0<(-(-1:ℝ))*(F false z).im at h
    linarith only [h]
  have hMW : ∀ᶠ z in ℓmW, 0<(F true z).im := by
    filter_upwards [hBankM.filter_mono (show ℓmW≤𝓝 km from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓmW, z∈betweenCuts a b χ)] with z hz hB
    have h := hz.1 hB.2.2
    change (-(1:ℝ))*(F true z).im<0 at h
    linarith only [h]
  have hME : ∀ᶠ z in ℓmE, (F true z).im<0 := by
    filter_upwards [hBankM.filter_mono (show ℓmE≤𝓝 km from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓmE, z∈rightPatch a b χ)] with z hz hB
    have h := hz.2 hB.2.2
    change 0<(-(1:ℝ))*(F true z).im at h
    linarith only [h]
  have hkMpos : 0<‖km-cartPoint a b‖ := by
    apply norm_pos_iff.mpr
    intro H
    have hh := congrArg Complex.im (sub_eq_zero.mp H)
    simp only [km,cartPoint_im] at hh
    exact hyM.2.ne hh
  obtain ⟨hw,he,_,_⟩ := actual_upper_K_negative_axis_argument_and_table_banks hFM hReM hImM hMW hME
  obtain ⟨hSW,hSE⟩ := actual_upper_K_wedge_inactive_ordinary_banks (D true) (C true)
    hρ hdhi hρR hρS hSmall (hAxisCut true) hkMpos hNearM.le hw he
  have HSD : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W := hdEq ▸ HS
  have hPU := actual_upper_K_negative_axis_P_two_banks (ρ:=ρ) (φ:=φ) hqr hd HSD
    hyM (hRight (-y) hyM) hClearM hFM hReM hImM hMW hME hSW hSE
  obtain ⟨Y₀,hYP,hYM⟩ := physical_homogeneousY₂_regular_cut_ordinary_limits hq coef τ hX hb hy
    hMeas HS.graph.graph_cont hEnds hDχ hχC₁ hDχ' hClear hInt
  exact actual_stopped_H_lower_K_common_ordinary_banks (h:=h) (R:=R) (lam:=lam) hq τ hX coef HS
    hu hh hb ha hb₂ hDegree hRight hy Y₀ hEven E Q F
    hdEq hDA hRC hF hRe hIm hIn hOut hW hE hPU hYP hYM


/-! Local-cut continuity variant. The old global-measurability API above is unchanged. -/

set_option maxHeartbeats 3200000 in
/-- Ordinary literal same-row compensation at every regular physical K
point inside the actual lower open disk. The opposite canonical chart
is evaluated at the exact reflected height, with no coefficient change. -/
theorem actual_stopped_H_lower_inside_disk_K_common_ordinary_of_local_continuity
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr L η B G ρ y : ℝ} {χ : ℝ→ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hEven : ∀ s∈Ioo (-b) b, χ (-s)=χ s) (hy : y∈Ioo (-b) b)
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ)
    {F₁ F₂ Lc : Bool→ℂ→ℂ} {dlo dhi : Bool→ℝ} {χ'' : ℝ→ℝ}
    (D : ∀ tip : Bool, PhysicalEndpointInverseCertificate
      (cartPoint a (if tip then b else -b)) (Lc tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip : Bool, Chart Q (cartPoint a (if tip then b else -b))
      (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (if tip then 1 else -1))
    (hAxisCut : ∀ (tip : Bool) r, r∈Icc 0 Q.S → (D tip).Z (-(r:ℂ))∈curvedCut b χ)
    (hSingle : ∀ tip : Bool, ∃ v : ℂ, curvedCut b χ ∩
      {z : ℂ | ‖z-cartPoint a (if tip then b else -b)‖=ρ}={v})
    (hDχ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχC₁ : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hDχ' : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (hTip : (E false).chart.tip=cartPoint a (-b)) (hRad : (E false).ρ=ρ)
    (hρ : 0<ρ) (hdhi : 0<dhi true) (hρR : 2*ρ ≤ Q.R) (hρS : Q.U*(2*ρ) ≤ Q.S)
    (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let k := cartPoint (χ y) y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let ℓW := 𝓝[betweenCuts a b χ] k
    let ℓE := 𝓝[rightPatch a b χ] k
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    ‖k-(E false).chart.tip‖<(E false).ρ →
    (E true).ρ<‖k-(E true).chart.tip‖ →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ∃ H₀ : Row2, Tendsto (fun w => (H w).ofLp) ℓW (𝓝 H₀) ∧
      Tendsto (fun w => (H w).ofLp) ℓE (𝓝 H₀) := by
  intro ε d ell k H ℓW ℓE hdEq hDA hRC hIn hOut hInt
  let km := cartPoint (χ (-y)) (-y)
  let ℓmW := 𝓝[betweenCuts a b χ] km
  let ℓmE := 𝓝[rightPatch a b χ] km
  let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqr) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hyM : -y∈Ioo (-b) b := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have hClear : 128<d*χ y := hDA.trans_lt (mul_lt_mul_of_pos_left (hRight y hy) hd)
  have hClearM : 128<d*χ (-y) := hDA.trans_lt (mul_lt_mul_of_pos_left (hRight (-y) hyM) hd)
  have hNear : ‖k-cartPoint a (-b)‖<ρ := by simpa only [hTip,hRad] using hIn
  have hConj : conj k=km := by
    apply Complex.ext
    · simp only [k,km,Complex.conj_re,cartPoint_re,hEven y hy]
    · simp only [k,km,Complex.conj_im,cartPoint_im]
  have hConjTip : conj (cartPoint a (-b)) = cartPoint a b := by
    apply Complex.ext <;> simp [cartPoint_re,cartPoint_im]
  have hNearM : ‖km-cartPoint a b‖<ρ := by
    rw [←hConj,←hConjTip,←map_sub,Complex.norm_conj]
    exact hNear
  have hRadius : ρ≤Q.R := by linarith only [hρR,hρ]
  have hKball : k∈closedBall (cartPoint a (-b)) Q.R := by
    rw [mem_closedBall,dist_eq_norm]; exact hNear.le.trans hRadius
  have hMball : km∈closedBall (cartPoint a b) Q.R := by
    rw [mem_closedBall,dist_eq_norm]; exact hNearM.le.trans hRadius
  have hF : ContinuousAt (F false) k := ((C false).forward _ hKball).1.continuousAt
  have hFM : ContinuousAt (F true) km := ((C true).forward _ hMball).1.continuousAt
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  obtain ⟨hRe,hIm,hBank⟩ := actual_inside_disk_K_ordinary_signed_model_banks false (C false)
    hρ hρR hρS hb hEnds HS.graph.graph_cont (hAxisCut false) hy hNear (hSingle false)
  obtain ⟨hReM,hImM,hBankM⟩ := actual_inside_disk_K_ordinary_signed_model_banks true (C true)
    hρ hρR hρS hb hEnds HS.graph.graph_cont (hAxisCut true) hyM hNearM (hSingle true)
  have hW : ∀ᶠ z in ℓW, (F false z).im<0 := by
    filter_upwards [hBank.filter_mono (show ℓW≤𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓW, z∈betweenCuts a b χ)] with z hz hB
    have h := hz.1 hB.2.2
    change (-(-1:ℝ))*(F false z).im<0 at h
    linarith only [h]
  have hE : ∀ᶠ z in ℓE, 0<(F false z).im := by
    filter_upwards [hBank.filter_mono (show ℓE≤𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓE, z∈rightPatch a b χ)] with z hz hB
    have h := hz.2 hB.2.2
    change 0<(-(-1:ℝ))*(F false z).im at h
    linarith only [h]
  have hMW : ∀ᶠ z in ℓmW, 0<(F true z).im := by
    filter_upwards [hBankM.filter_mono (show ℓmW≤𝓝 km from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓmW, z∈betweenCuts a b χ)] with z hz hB
    have h := hz.1 hB.2.2
    change (-(1:ℝ))*(F true z).im<0 at h
    linarith only [h]
  have hME : ∀ᶠ z in ℓmE, (F true z).im<0 := by
    filter_upwards [hBankM.filter_mono (show ℓmE≤𝓝 km from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓmE, z∈rightPatch a b χ)] with z hz hB
    have h := hz.2 hB.2.2
    change 0<(-(1:ℝ))*(F true z).im at h
    linarith only [h]
  have hkMpos : 0<‖km-cartPoint a b‖ := by
    apply norm_pos_iff.mpr
    intro H
    have hh := congrArg Complex.im (sub_eq_zero.mp H)
    simp only [km,cartPoint_im] at hh
    exact hyM.2.ne hh
  obtain ⟨hw,he,_,_⟩ := actual_upper_K_negative_axis_argument_and_table_banks hFM hReM hImM hMW hME
  obtain ⟨hSW,hSE⟩ := actual_upper_K_wedge_inactive_ordinary_banks (D true) (C true)
    hρ hdhi hρR hρS hSmall (hAxisCut true) hkMpos hNearM.le hw he
  have HSD : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W := hdEq ▸ HS
  have hPU := actual_upper_K_negative_axis_P_two_banks (ρ:=ρ) (φ:=φ) hqr hd HSD
    hyM (hRight (-y) hyM) hClearM hFM hReM hImM hMW hME hSW hSE
  obtain ⟨Y₀,hYP,hYM⟩ := physical_homogeneousY₂_regular_cut_ordinary_limits_of_local_continuity hq coef τ hX hb hy
    HS.graph.graph_cont hEnds hDχ hχC₁ hDχ' hClear hInt
  exact actual_stopped_H_lower_K_common_ordinary_banks (h:=h) (R:=R) (lam:=lam) hq τ hX coef HS
    hu hh hb ha hb₂ hDegree hRight hy Y₀ hEven E Q F
    hdEq hDA hRC hF hRe hIm hIn hOut hW hE hPU hYP hYM

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_lower_inside_disk_K_common_ordinary

#print axioms Nuttall.DeficitI.actual_stopped_H_lower_inside_disk_K_common_ordinary_of_local_continuity
