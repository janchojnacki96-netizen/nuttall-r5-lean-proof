import Nuttall.DeficitIActualStoppedHRegularDiskPointAmbient
import Nuttall.DeficitIActualStoppedHExteriorAmbientUniformLabels
import Nuttall.DeficitIActualStoppedHRegularExteriorKAmbient
import Nuttall.DeficitIActualStoppedHExteriorRayAmbient
import Nuttall.DeficitIActualOriginalSourceOutsideDisksClassifier
import Nuttall.DeficitICauchyActualStoppedHExteriorRays

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot
open HomogeneousRow LensCommonCollar LensPhysicalOrientation PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube SzegoInfinity OuterLog
open scoped Topology
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Complete literal fixed-q ambient domination away from the two
tips on every nonreal horizontal section. The proof uses the two
physical disks, the literal off-source exterior, regular K, and
strictly positive native physical ray cases. No face atlas cover,
ordinary continuation on genuine jumps, or representative value
of H on the original source is assumed. -/
theorem actual_stopped_H_ambient_at_nonreal_nontip_of_local_continuity
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M Lcap : ℝ} {χ χ'' : ℝ→ℝ} {w : ℂ}
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (E t).ρ=ρ)
    (hOut : ∀ t : Bool, (E t).o = if t then I else -I)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρb : ρ<b) (hSmall : 2*Q.c₁≤Q.C₁) (hu : 0<u)
    (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < M)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog dTube)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain dTube) (physicalSzegoGuard a))
    (hL : 0≤Lcap)
    (hIm : w.im≠0) (hNoTip : ∀ tip, w≠(E tip).chart.tip) (ell : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    (∀ y∈Icc yL yU, y∈Icc (-b) b ∧ ∀ bank : Bool, |G bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    dTube=d →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∃ B≥0, ∀ᶠ z in 𝓝 w, z∉range (physicalMomentPoint a b χ) → ‖(H z).ofLp j‖≤B := by
  intro ε d H yL yU G hMid hdEq hg
  have hb : 0<b := hρ.1.trans hρb
  have hM1 : 1<M := (le_max_left (1:ℝ) _).trans_lt hM
  have hA : cartPoint a b ∈ curvedCut b χ := by
    change (cartPoint a b).im∈Icc (-b) b ∧ (cartPoint a b).re=χ (cartPoint a b).im
    rw [cartPoint_im,cartPoint_re,hEnds.2]
    exact ⟨⟨by linarith only [hb],le_rfl⟩,rfl⟩
  have hDA : 128<d*a := by
    have h := (HT.tube_disk_pointwise _ (HT.cut_subset hA) _ (mem_closedBall_self hρ.1.le)).1
    rw [hdEq] at h
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,cartPoint_re] using h
  by_cases hIn : ∃ tip, ‖w-(E tip).chart.tip‖≤(E tip).ρ
  · obtain ⟨tip,hIn⟩ := hIn
    have Cupper : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true)
        (E true).chart.Z (Z₁ true) 1 := by
      simpa only [hTip,ite_true,LensHorizontalOverlap.sideSign] using C true
    obtain ⟨B,hB,hNear⟩ := actual_stopped_H_ambient_bounded_at_regular_actual_disk_point_of_local_continuity
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c E Q F Cupper tip ell w hTip hRadius
      hIn (hNoTip tip) hρ.1 hρb hM1  hχ hEnds (fun y hy => (hRight y hy).le)
      hEven hDeriv hDerivCont hSecond HT HS hL hu hρR hρS hdEq hDA.le hg
    exact ⟨B,hB,hNear.mono (fun _ hz hw => hz hw j)⟩
  have hDisk (tip : Bool) : (E tip).ρ<‖w-(E tip).chart.tip‖ :=
    lt_of_not_ge (fun h => hIn ⟨tip,h⟩)
  by_cases hOff : w∉range (physicalMomentPoint a b χ)
  · obtain ⟨B,hB,hNear⟩ := actual_stopped_H_exterior_ambient_nonreal_off_source E Q F F₁ F₂ Z₁
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c C hρ.1 hSmall hb hu hM hAxis hDisk HT HS
      hχ hEnds hRight hOff hIm ell j hMid hdEq hDA.le hg
    exact ⟨B,hB.le,hNear.mono (fun _ hz _ => hz)⟩
  rcases actual_original_source_outside_disks_cut_or_open_native_ray E hb hρ.1 hEnds
      hTip hRadius hOut hDisk (not_not.mp hOff) with ⟨y,hy,he⟩|⟨tip,s,hs,he⟩
  · subst w
    have hyN : y≠0 := by simpa only [cartPoint_im] using hIm
    obtain ⟨B,hB,hNear⟩ := actual_stopped_H_ambient_at_regular_nonreal_exterior_K_of_local_continuity E Q F
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hρ.1 hb hu  hχ hEnds hRight
      hEven hDeriv hDerivCont hSecond HT HS hL hy hyN ell hDisk hdEq hDA.le hg
    exact ⟨B,hB,hNear.mono (fun _ hz hw => hz hw j)⟩
  · subst w
    let v := (E tip).outRay s
    have hB (j : Bool) : (E j).chart.tip.im=LensHorizontalOverlap.sideSign j*b := by
      cases j <;> simp [hTip,cartPoint_im,LensHorizontalOverlap.sideSign]
    obtain ⟨hV,hAt,hDV⟩ := d8ActualStoppedOutRay_physical_admission
      E Q F F₁ F₂ Z₁ tip (C tip) hRadius hB (hOut tip) hρ.1 hb hs
    have hRaw := d8ActualStoppedH_eventually_eq_raw_none_outRay E Q F F₁ F₂ Z₁ tip (C tip)
      hρ hSmall hPad hWidth hOrder (add_pos hρ.1 hs) q p a b u h R lam d ε χ c ell hV hAt hDV
    have hvRe : v.re=a := by
      have h := congrArg Complex.re hV
      simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,hTip,cartPoint_re] at h
      exact sub_eq_zero.mp h
    have hvIm : v.im=(E tip).chart.tip.im+LensHorizontalOverlap.sideSign tip*(ρ+s) := by
      have h := congrArg Complex.im hV
      simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero] at h
      linarith only [h]
    have hvY : b<v.im ∨ v.im< -b := by
      rw [hB] at hvIm
      cases tip
      · right
        norm_num [LensHorizontalOverlap.sideSign] at hvIm
        linarith only [hvIm,hρ.1,hs]
      · left
        norm_num [LensHorizontalOverlap.sideSign] at hvIm
        linarith only [hvIm,hρ.1,hs]
    have hvEq : cartPoint a v.im=v := by
      apply Complex.ext
      · rw [cartPoint_re,hvRe]
      · exact cartPoint_im _ _
    have hRaw' : H=ᶠ[𝓝 (cartPoint a v.im)] d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell none := by
      rwa [hvEq]
    have hNear := actual_stopped_H_ambient_of_raw_none_on_regular_exterior_ray E Q F
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hρ.1.le hb hu HT HS
      hχ hEnds hRight hEven hDeriv hvY ell j hdEq hDA hg hRaw'
    simpa only [hvEq] using hNear

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem actual_stopped_H_ambient_at_nonreal_nontip
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M Lcap : ℝ} {χ χ'' : ℝ→ℝ} {w : ℂ}
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (E t).ρ=ρ)
    (hOut : ∀ t : Bool, (E t).o = if t then I else -I)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρb : ρ<b) (hSmall : 2*Q.c₁≤Q.C₁) (hu : 0<u)
    (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < M)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hχm : Measurable χ) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog dTube)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain dTube) (physicalSzegoGuard a))
    (hL : 0≤Lcap)
    (hIm : w.im≠0) (hNoTip : ∀ tip, w≠(E tip).chart.tip) (ell : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    (∀ y∈Icc yL yU, y∈Icc (-b) b ∧ ∀ bank : Bool, |G bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    dTube=d →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∃ B≥0, ∀ᶠ z in 𝓝 w, z∉range (physicalMomentPoint a b χ) → ‖(H z).ofLp j‖≤B := by
  exact @actual_stopped_H_ambient_at_nonreal_nontip_of_local_continuity
    E Q F F₁ F₂ Z₁ q p hq τ hX c
    a b u h R lam dTube Xr δ Kmax ρ M
    Lcap χ χ'' w C hTip hRadius hOut hρ hρb hSmall hu
    hρR hρS hM hPad hWidth hOrder hAxis hχ hEnds hRight hEven hDeriv
    hDerivCont hSecond HT HS hL hIm hNoTip ell j

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_ambient_at_nonreal_nontip

#print axioms Nuttall.DeficitI.actual_stopped_H_ambient_at_nonreal_nontip_of_local_continuity
