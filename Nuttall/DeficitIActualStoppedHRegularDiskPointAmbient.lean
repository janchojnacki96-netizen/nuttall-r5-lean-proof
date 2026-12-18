import Nuttall.DeficitIActualStoppedHAmbientCircleBanks
import Nuttall.DeficitIMellinActualHAmbientRegularDiskPoint

namespace Nuttall.DeficitI
open Complex Filter Set Metric MeasureTheory TruncatedDeformation HomogeneousRow
open LowerEndpointGraph CurvedRoot OuterReflection PhysicalCutClearance OuterLog
open SzegoLocalTubeBound SzegoPhysicalTube LensCommonCollar Airy Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 3500000 in
/-- Ambient literal H bound at every non-tip point of a true closed physical disk. Keeps the true aperture, coefficient row, and all actual selectors. -/
theorem actual_stopped_H_ambient_bounded_at_regular_actual_disk_point_of_local_continuity
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ dTube δ Kmax M Xr Lcap : ℝ} {χ χ'' : ℝ→ℝ}
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {F₁ F₂ Z Z₁ : ℂ→ℂ}
    (DC : Chart Q (cartPoint a b) (F true) F₁ F₂ Z Z₁ 1)
    (tip : Bool) (ell z₀ : ℂ)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hRho : ∀ t : Bool, (E t).ρ=ρ)
    (hClose : ‖z₀-(E tip).chart.tip‖≤(E tip).ρ)
    (hNotTip : z₀≠(E tip).chart.tip)
    (hρ : 0<ρ) (hρb : ρ<b) (hM : 1<M)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ y∈Ioo (-b) b, a≤χ y)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog dTube)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain dTube) (physicalSzegoGuard a))
    (hL : 0≤Lcap) (hu : 0<u) (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∃ C≥0, ∀ᶠ z in 𝓝 z₀, z∉range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp j‖≤C := by
  intro ε d hdEq hA hInt
  have hb : 0<b := hρ.trans hρb
  let s₀ := ‖z₀-(E tip).chart.tip‖
  have hs₀ : 0<s₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hNotTip)
  have hsρ : s₀≤ρ := by simpa only [hRho] using hClose
  have hCir : ‖z₀-cartPoint a (if tip then b else -b)‖=s₀ := by
    simp only [s₀,hTip]
  have hOpp : (E (!tip)).ρ < ‖z₀-(E (!tip)).chart.tip‖ := by
    have hD : 2*b ≤ ‖(E tip).chart.tip-(E (!tip)).chart.tip‖ := by
      have hMI := Complex.abs_im_le_norm ((E tip).chart.tip-(E (!tip)).chart.tip)
      rw [Complex.sub_im,hTip,hTip,cartPoint_im,cartPoint_im] at hMI
      rw [hTip,hTip]
      cases tip
      · change |-b-b|≤_ at hMI
        rw [abs_of_nonpos (by linarith only [hb])] at hMI
        linarith only [hMI]
      · change |b- -b|≤_ at hMI
        rw [abs_of_nonneg (by linarith only [hb])] at hMI
        linarith only [hMI]
    have hTri : ‖(E tip).chart.tip-(E (!tip)).chart.tip‖ ≤
        ‖z₀-(E tip).chart.tip‖+‖z₀-(E (!tip)).chart.tip‖ := by
      have ht := norm_sub_le ((E tip).chart.tip-z₀) ((E (!tip)).chart.tip-z₀)
      have he : ((E tip).chart.tip-z₀)-((E (!tip)).chart.tip-z₀) =
          (E tip).chart.tip-(E (!tip)).chart.tip := by ring
      rw [he,norm_sub_rev (E tip).chart.tip z₀,norm_sub_rev (E (!tip)).chart.tip z₀] at ht
      exact ht
    change ‖(E tip).chart.tip-(E (!tip)).chart.tip‖ ≤ s₀+‖z₀-(E (!tip)).chart.tip‖ at hTri
    rw [hRho]
    linarith only [hD,hTri,hρb,hsρ]
  apply actual_stopped_H_ambient_circle_of_fixed_bank_caps E Q F q p a b u h R lam d ε ρ χ c ell tip z₀ hOpp
  intro tag
  have hCir' : ‖z₀-cartPoint a (if !(!tip) then b else -b)‖=s₀ := by cases tip <;> exact hCir
  have hB := actual_mellin_H_ambient_banks_bounded_at_any_regular_actual_disk_point_of_local_continuity
    (h:=h) (R:=R) (lam:=lam) (ℓ:=ell) hq c τ hX Q DC
    (fun _ => tag) (!tip) hCir' hs₀ hsρ hρ hρb hM  hχ hEnds hRight hEven hDeriv hDerivCont hSecond
    HT HS hL hu hρR hρS hdEq hA hInt
  cases tip <;> simpa using hB

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem actual_stopped_H_ambient_bounded_at_regular_actual_disk_point
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ dTube δ Kmax M Xr Lcap : ℝ} {χ χ'' : ℝ→ℝ}
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {F₁ F₂ Z Z₁ : ℂ→ℂ}
    (DC : Chart Q (cartPoint a b) (F true) F₁ F₂ Z Z₁ 1)
    (tip : Bool) (ell z₀ : ℂ)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hRho : ∀ t : Bool, (E t).ρ=ρ)
    (hClose : ‖z₀-(E tip).chart.tip‖≤(E tip).ρ)
    (hNotTip : z₀≠(E tip).chart.tip)
    (hρ : 0<ρ) (hρb : ρ<b) (hM : 1<M)
    (hχm : Measurable χ) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ y∈Ioo (-b) b, a≤χ y)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog dTube)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain dTube) (physicalSzegoGuard a))
    (hL : 0≤Lcap) (hu : 0<u) (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∃ C≥0, ∀ᶠ z in 𝓝 z₀, z∉range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp j‖≤C := by
  exact @actual_stopped_H_ambient_bounded_at_regular_actual_disk_point_of_local_continuity
    q p hq τ hX c a b u h R lam
    ρ dTube δ Kmax M Xr Lcap χ χ'' E Q F
    F₁ F₂ Z Z₁ DC tip ell z₀ hTip hRho hClose hNotTip
    hρ hρb hM hχ hEnds hRight hEven hDeriv hDerivCont hSecond HT HS
    hL hu hρR hρS

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_ambient_bounded_at_regular_actual_disk_point

#print axioms Nuttall.DeficitI.actual_stopped_H_ambient_bounded_at_regular_actual_disk_point_of_local_continuity
