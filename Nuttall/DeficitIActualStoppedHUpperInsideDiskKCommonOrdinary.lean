import Nuttall.DeficitIActualStoppedHUpperKCommonOrdinaryBanks
import Nuttall.DeficitIActualUpperKOrdinaryWedgeInactive
import Nuttall.DeficitIActualInsideDiskKOrdinarySignedModelBanks
import Nuttall.DeficitIPhysicalHomogeneousY2RegularCutOrdinary

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot CurvedQuarterRoot
open HomogeneousRow OuterLog SzegoLocalTubeBound PhysicalPhaseAdapter LowerEndpointGraph VerticalRoot
open LensCommonCollar LensHorizontalOverlap JumpAlgebra
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1600000 in
/-- Complete ordinary K bank compensation at every regular point in
the literal upper open disk. Actual no-reentry and direct local chart
orientation remove the previous fixed inward-axis-height restriction. -/
theorem actual_stopped_H_upper_inside_disk_K_common_ordinary
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr L η B G ρ y : ℝ} {χ : ℝ→ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hy : y∈Ioo (-b) b)
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ)
    {F₁ F₂ Lc : ℂ→ℂ} {dlo dhi : ℝ} {χ'' : ℝ→ℝ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) (F true) F₁ F₂ D.Z D.Z₁ 1)
    (hAxisCut : ∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ))∈curvedCut b χ)
    (hSingle : ∃ v : ℂ, curvedCut b χ ∩ {z : ℂ | ‖z-cartPoint a b‖=ρ}={v})
    (hMeas : Measurable χ) (hDχ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχC₁ : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hDχ' : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (hTip : (E true).chart.tip=cartPoint a b) (hRad : (E true).ρ=ρ)
    (hρ : 0<ρ) (hdhi : 0<dhi) (hρR : 2*ρ ≤ Q.R) (hρS : Q.U*(2*ρ) ≤ Q.S)
    (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let k := cartPoint (χ y) y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let ℓW := 𝓝[betweenCuts a b χ] k
    let ℓE := 𝓝[rightPatch a b χ] k
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    ‖k-(E true).chart.tip‖<(E true).ρ →
    (E false).ρ<‖k-(E false).chart.tip‖ →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ∃ H₀ : Row2, Tendsto (fun w => (H w).ofLp) ℓW (𝓝 H₀) ∧
      Tendsto (fun w => (H w).ofLp) ℓE (𝓝 H₀) := by
  intro ε d ell k H ℓW ℓE hdEq hDA hRC hIn hOut hInt
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqr) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hClear : 128<d*χ y := hDA.trans_lt (mul_lt_mul_of_pos_left (hRight y hy) hd)
  have hNear : ‖k-cartPoint a b‖<ρ := by simpa only [hTip,hRad] using hIn
  have hKball : k∈closedBall (cartPoint a b) Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hNear.le.trans (by linarith only [hρR,hρ])
  have hkpos : 0<‖k-cartPoint a b‖ := by
    apply norm_pos_iff.mpr
    intro hh'
    have heq := sub_eq_zero.mp hh'
    have he := congrArg Complex.im heq
    rw [show k.im=y from cartPoint_im _ _,cartPoint_im] at he
    exact hy.2.ne he
  have hFc : ContinuousAt (F true) k := (C.forward _ hKball).1.continuousAt
  obtain ⟨hRe,hIm,hB⟩ := actual_inside_disk_K_ordinary_signed_model_banks true C
    hρ hρR hρS hb ⟨HS.graph.left_end,HS.graph.right_end⟩ HS.graph.graph_cont hAxisCut hy hNear hSingle
  have hW : ∀ᶠ z in ℓW, 0<(F true z).im := by
    filter_upwards [hB.filter_mono (show ℓW ≤ 𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓW, z ∈ betweenCuts a b χ)] with z hBank hz
    have h := hBank.1 hz.2.2
    change (-(1:ℝ))*(F true z).im<0 at h
    linarith only [h]
  have hE : ∀ᶠ z in ℓE, (F true z).im<0 := by
    filter_upwards [hB.filter_mono (show ℓE ≤ 𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓE, z ∈ rightPatch a b χ)] with z hBank hz
    have h := hBank.2 hz.2.2
    change 0<(-(1:ℝ))*(F true z).im at h
    linarith only [h]
  obtain ⟨hw,he,_,_⟩ := actual_upper_K_negative_axis_argument_and_table_banks hFc hRe hIm hW hE
  obtain ⟨hSW,hSE⟩ := actual_upper_K_wedge_inactive_ordinary_banks D C hρ hdhi hρR hρS hSmall hAxisCut
    hkpos hNear.le hw he
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  obtain ⟨Y₀,hYP,hYM⟩ := physical_homogeneousY₂_regular_cut_ordinary_limits hq coef τ hX hb hy
    hMeas HS.graph.graph_cont hEnds hDχ hχC₁ hDχ' hClear hInt
  exact actual_stopped_H_upper_K_common_ordinary_banks (h:=h) (R:=R) (lam:=lam) hq τ hX coef HS
    hu hh hb ha hb₂ hDegree hRight hy Y₀ E Q F hdEq hDA hRC hFc hRe hIm hIn hOut hW hE hSW hSE hYP hYM


/-! Local-cut continuity variant. The old global-measurability API above is unchanged. -/

set_option maxHeartbeats 1600000 in
/-- Complete ordinary K bank compensation at every regular point in
the literal upper open disk. Actual no-reentry and direct local chart
orientation remove the previous fixed inward-axis-height restriction. -/
theorem actual_stopped_H_upper_inside_disk_K_common_ordinary_of_local_continuity
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr L η B G ρ y : ℝ} {χ : ℝ→ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hy : y∈Ioo (-b) b)
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ)
    {F₁ F₂ Lc : ℂ→ℂ} {dlo dhi : ℝ} {χ'' : ℝ→ℝ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) (F true) F₁ F₂ D.Z D.Z₁ 1)
    (hAxisCut : ∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ))∈curvedCut b χ)
    (hSingle : ∃ v : ℂ, curvedCut b χ ∩ {z : ℂ | ‖z-cartPoint a b‖=ρ}={v})
    (hDχ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχC₁ : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hDχ' : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (hTip : (E true).chart.tip=cartPoint a b) (hRad : (E true).ρ=ρ)
    (hρ : 0<ρ) (hdhi : 0<dhi) (hρR : 2*ρ ≤ Q.R) (hρS : Q.U*(2*ρ) ≤ Q.S)
    (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let k := cartPoint (χ y) y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    let ℓW := 𝓝[betweenCuts a b χ] k
    let ℓE := 𝓝[rightPatch a b χ] k
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    ‖k-(E true).chart.tip‖<(E true).ρ →
    (E false).ρ<‖k-(E false).chart.tip‖ →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ∃ H₀ : Row2, Tendsto (fun w => (H w).ofLp) ℓW (𝓝 H₀) ∧
      Tendsto (fun w => (H w).ofLp) ℓE (𝓝 H₀) := by
  intro ε d ell k H ℓW ℓE hdEq hDA hRC hIn hOut hInt
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqr) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hClear : 128<d*χ y := hDA.trans_lt (mul_lt_mul_of_pos_left (hRight y hy) hd)
  have hNear : ‖k-cartPoint a b‖<ρ := by simpa only [hTip,hRad] using hIn
  have hKball : k∈closedBall (cartPoint a b) Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hNear.le.trans (by linarith only [hρR,hρ])
  have hkpos : 0<‖k-cartPoint a b‖ := by
    apply norm_pos_iff.mpr
    intro hh'
    have heq := sub_eq_zero.mp hh'
    have he := congrArg Complex.im heq
    rw [show k.im=y from cartPoint_im _ _,cartPoint_im] at he
    exact hy.2.ne he
  have hFc : ContinuousAt (F true) k := (C.forward _ hKball).1.continuousAt
  obtain ⟨hRe,hIm,hB⟩ := actual_inside_disk_K_ordinary_signed_model_banks true C
    hρ hρR hρS hb ⟨HS.graph.left_end,HS.graph.right_end⟩ HS.graph.graph_cont hAxisCut hy hNear hSingle
  have hW : ∀ᶠ z in ℓW, 0<(F true z).im := by
    filter_upwards [hB.filter_mono (show ℓW ≤ 𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓW, z ∈ betweenCuts a b χ)] with z hBank hz
    have h := hBank.1 hz.2.2
    change (-(1:ℝ))*(F true z).im<0 at h
    linarith only [h]
  have hE : ∀ᶠ z in ℓE, (F true z).im<0 := by
    filter_upwards [hB.filter_mono (show ℓE ≤ 𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin : ∀ᶠ z in ℓE, z ∈ rightPatch a b χ)] with z hBank hz
    have h := hBank.2 hz.2.2
    change 0<(-(1:ℝ))*(F true z).im at h
    linarith only [h]
  obtain ⟨hw,he,_,_⟩ := actual_upper_K_negative_axis_argument_and_table_banks hFc hRe hIm hW hE
  obtain ⟨hSW,hSE⟩ := actual_upper_K_wedge_inactive_ordinary_banks D C hρ hdhi hρR hρS hSmall hAxisCut
    hkpos hNear.le hw he
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  obtain ⟨Y₀,hYP,hYM⟩ := physical_homogeneousY₂_regular_cut_ordinary_limits_of_local_continuity hq coef τ hX hb hy
    HS.graph.graph_cont hEnds hDχ hχC₁ hDχ' hClear hInt
  exact actual_stopped_H_upper_K_common_ordinary_banks (h:=h) (R:=R) (lam:=lam) hq τ hX coef HS
    hu hh hb ha hb₂ hDegree hRight hy Y₀ E Q F hdEq hDA hRC hFc hRe hIm hIn hOut hW hE hSW hSE hYP hYM

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_upper_inside_disk_K_common_ordinary

#print axioms Nuttall.DeficitI.actual_stopped_H_upper_inside_disk_K_common_ordinary_of_local_continuity
