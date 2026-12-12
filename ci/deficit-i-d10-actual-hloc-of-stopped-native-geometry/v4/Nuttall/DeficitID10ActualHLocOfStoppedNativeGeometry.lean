import Nuttall.DeficitIActualStoppedHAnalyticOffNativeOriginalInternal
import Nuttall.DeficitIActualStoppedHMiddleSpliceLocalGeometry
import Nuttall.DeficitIActualEndpointAngularEqualityNativeLip
import Nuttall.DeficitID10ActualStoppedPointNonzero

/-! Supply the existing growing-bands hLoc on the same native refinement.
The endpoint contact uses the original radius exit and true parallel
stop. The seam uses the literal all-offset original-height labels. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric TruncatedDeformation CurvedRoot MeasureTheory HomogeneousRow
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph
open scoped Topology Matrix ComplexConjugate

set_option autoImplicit false

theorem exists_actual_stopped_H_seam_offset_radius (Q : Scales) :
    ∃ r₀ : ℝ, 0<r₀ ∧ ∀ ρ≤r₀,
      Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my)≤Q.η := by
  let A := Q.V*Q.c₁+Q.V*((Q.V*Q.c₁)/Q.my)
  have hA : 0<A :=
    add_pos_of_pos_of_nonneg (mul_pos Q.V_pos Q.c₁_pos)
      (mul_nonneg Q.V_pos.le (div_nonneg (mul_nonneg Q.V_pos.le Q.c₁_pos.le) Q.my_pos.le))
  refine ⟨Q.η/A,div_pos (Scales.η_pos Q) hA,?_⟩
  intro ρ hρ
  calc
    _ = ρ*A := by dsimp only [A]; ring
    _ ≤ Q.η := (le_div_iff₀ hA).mp hρ

private def hLocCastEndpointCertificate {A B : ℂ} {L : ℂ→ℂ} {r S dlo dhi K : ℝ}
    (e : A=B) (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K) :
    PhysicalEndpointInverseCertificate B L r S dlo dhi K := by
  subst B
  exact D

private theorem hLocCastEndpointCertificate_fields {A B : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (e : A=B) (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K) :
    (hLocCastEndpointCertificate e D).Z=D.Z ∧ (hLocCastEndpointCertificate e D).Z₁=D.Z₁ ∧
    d8InternalAirySectorInterfaces (hLocCastEndpointCertificate e D) C₁ ρ =
      d8InternalAirySectorInterfaces D C₁ ρ := by
  subst B
  exact ⟨rfl,rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem D10ActualStoppedContour.literal_H_analytic_off_native_Bad
    (G : D10ActualStoppedContour) (F₁ F₂ Lchart : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    {a b u h R lam ρ Xr δ Kmax M L dlo dhi μ : ℝ} {χ : ℝ→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip
      (Lchart tip) G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : ∀ tip, Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (G.E tip).chart.Z=(D tip).Z)
    (hF : ∀ tip z, G.F tip z=Lchart tip (z-(G.E tip).chart.tip))
    (hTip : ∀ tip : Bool, (G.E tip).chart.tip=cartPoint a (if tip then b else -b))
    (hRadius : ∀ tip, (G.E tip).ρ=ρ)
    (hDepth : G.Q.V*G.Q.S≤b) (hρ : ρ∈Ioc 0 G.Q.ρmax) (hρb : ρ<b) (hu : 0<u)
    (hdhi : 0<dhi) (hC₁ : 2*dhi≤G.Q.C₁) (hSmall : 2*G.Q.c₁≤G.Q.C₁)
    (hρR : 2*ρ≤G.Q.R) (hρS : G.Q.U*(2*ρ)≤G.Q.S) (hKSmall : G.Q.K*(2*ρ)≤G.Q.V⁻¹/8)
    (hμ : 0<μ) (hOutAxis : μ*‖(D true).Z₁ 0‖≤(-(D true).Z₁ 0).re)
    (hOutSmall : G.Q.K*(2*ρ)<μ/G.Q.V) (hCut : G.Q.C₁*ρ<G.Q.S)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), (D false).Z (conj z)=conj ((D true).Z z))
    (hRight : ∀ y∈Ioo (-b) b, a<χ y) (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (hPad : G.Q.V*(G.Q.c₁*ρ)≤d8AxisFixedWidth G.Q) (hWidth : G.Q.c₁*ρ≤(G.Q.t₁-G.Q.t₀)/2)
    (hM : max 1 (max (G.Q.V*(2*G.Q.C₁)) (G.Q.c₁/G.Q.m))<M)
    (hAxisK : ∀ tip t, t∈Icc 0 G.Q.S → (G.E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hAxis : ∀ tip t, t∈Icc G.Q.t₀ G.Q.t₁ →
      graphPoint χ ((G.E tip).chart.Z (-(t:ℂ))).im=(G.E tip).chart.Z (-(t:ℂ)))
    (hTiny : G.Q.V*(2*(G.Q.C₁*ρ))<G.Q.my*G.Q.t₀)
    (hOffset : G.Q.V*(G.Q.c₁*ρ)+G.Q.V*((G.Q.V*(G.Q.c₁*ρ))/G.Q.my)≤G.Q.η)
    (start stop : Bool→Bool→ℝ)
    (hStart : ∀ tip right, start tip right∈Icc 0 G.Q.S ∧
      ‖(D tip).Z (lensRay (endpointLensUpper tip right) (start tip right))-(G.E tip).chart.tip‖=ρ)
    (hFrame : ∀ tip right, ((G.E tip).collar (endpointLensUpper tip right)).start=start tip right)
    (hCollar : ∀ tip right, ((G.E tip).collar (endpointLensUpper tip right)).stop=G.Q.C₁*ρ)
    (hStop : ∀ (tip right : Bool), (2:ℝ)*(G.Q.C₁*ρ) ≤ stop tip right ∧ stop tip right ≤ G.Q.S ∧
      ((D tip).Z (lensHorizontal (G.Q.c₁*ρ) (endpointLensUpper tip right) (stop tip right))).im =
        d8ActualStoppedLensSeam G.E G.Q tip)
    (gL gC gU : Bool→ℝ→ℝ) (lL rL u₀ u₁ : Bool→ℝ)
    (hLabels : ∀ right, D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right) (endpointLensUpper false right)
      (endpointLensUpper true right) (gL right) (gC right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (hData : ∀ right, D8LipMiddleData (gL right) (gC right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (hMiddleGraph : ∀ right, d8LipMiddleAbscissa (rL right) (u₀ right) (gL right) (gC right) (gU right)=
      d8ActualStoppedLensMiddleAbscissa G.E G.Q ρ χ right)
    (hMiddleEnds : ∀ right, lL right=d8ActualStoppedLensSeam G.E G.Q false ∧
      u₁ right=d8ActualStoppedLensSeam G.E G.Q true)
    (hχ : ContinuousOn χ (Icc (-b) b)) (c : Fin p→ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := G.H q p a b u h R lam d ε ρ χ ell
    let A := d10StoppedSource G.E G.N G.R
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) G.Q.C₁ (G.E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) G.Q.C₁ (G.E true).ρ)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let yL := d8ActualStoppedLensSeam G.E G.Q false
    let yU := d8ActualStoppedLensSeam G.E G.Q true
    let g := d8ActualStoppedLensMiddleAbscissa G.E G.Q ρ χ
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q τ d)) →
    ∀ (j : Fin 2) z, z∉Bad → z.im≠0 → AnalyticAt ℂ (fun v => (H c v).ofLp j) z := by
  intro ε d ell H A Bad U yL yU g HT HS hClear hInt j z hz hIm
  have hb : 0<b := hρ.1.trans hρb
  have hMU : 1<M := (le_max_left _ _).trans_lt hM
  have hA : (G.E true).chart.tip.im=b := by rw [hTip true]; simp [cartPoint_im]
  have hB : (G.E false).chart.tip.im= -b := by rw [hTip false]; simp [cartPoint_im]
  let Z₁ := fun t => (D t).Z₁
  have CE (tip : Bool) : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip)
      (G.E tip).chart.Z (Z₁ tip) (sideSign tip) := by
    rw [hZ tip]
    exact C tip
  have hCU' : Chart G.Q (G.E true).chart.tip (G.F true) (F₁ true) (F₂ true)
      (G.E true).chart.Z (Z₁ true) 1 := by simpa [sideSign] using CE true
  have hCL' : Chart G.Q (G.E false).chart.tip (G.F false) (F₁ false) (F₂ false)
      (G.E false).chart.Z (Z₁ false) (-1) := by simpa [sideSign] using CE false
  have hAL : (G.E false).chart.tip=cartPoint a (-b) := hTip false
  have hAU : (G.E true).chart.tip=cartPoint a b := hTip true
  let DU := hLocCastEndpointCertificate hAU (D true)
  let DL := hLocCastEndpointCertificate hAL (D false)
  have hDU := hLocCastEndpointCertificate_fields (C₁:=G.Q.C₁) (ρ:=ρ) hAU (D true)
  have hDL := hLocCastEndpointCertificate_fields (C₁:=G.Q.C₁) (ρ:=ρ) hAL (D false)
  have CU : Chart G.Q (cartPoint a b) (G.F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1 := by
    rw [show DU.Z=(D true).Z from hDU.1, show DU.Z₁=(D true).Z₁ from hDU.2.1,←hAU,←hZ true]
    exact hCU'
  have CL : Chart G.Q (cartPoint a (-b)) (G.F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1) := by
    rw [show DL.Z=(D false).Z from hDL.1, show DL.Z₁=(D false).Z₁ from hDL.2.1,←hAL,←hZ false]
    exact hCL'
  have hFU : G.F true = fun w => Lchart true (w-cartPoint a b) :=
    funext (fun w => by rw [hF true w,hAU])
  have hFL : G.F false = fun w => Lchart false (w-cartPoint a (-b)) :=
    funext (fun w => by rw [hF false w,hAL])
  have hOff : z∉⋃ j, (d8StoppedContourSource G.E G.N j).closedSource := by
    intro hMem
    apply hz
    apply Or.inl
    apply Or.inl
    change z∈⋃ j, (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) j).closedSource
    rw [CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents G.E G.N G.R)]
    exact hMem
  have hSrc : z∉range (physicalMomentPoint a b χ) := fun hm => hz (Or.inl (Or.inr hm))
  have hBadL : z∉d8InternalAirySectorInterfaces DL G.Q.C₁ ρ := by
    rw [show d8InternalAirySectorInterfaces DL G.Q.C₁ ρ =
      d8InternalAirySectorInterfaces (D false) G.Q.C₁ ρ from hDL.2.2,←hRadius false]
    exact fun hm => hz (Or.inr (Or.inl hm))
  have hBadU : z∉d8InternalAirySectorInterfaces DU G.Q.C₁ ρ := by
    rw [show d8InternalAirySectorInterfaces DU G.Q.C₁ ρ =
      d8InternalAirySectorInterfaces (D true) G.Q.C₁ ρ from hDU.2.2,←hRadius true]
    exact fun hm => hz (Or.inr (Or.inr hm))
  let w := d8AxisFixedWidth G.Q
  let yRefL := ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im
  let yRefU := ((d8ConjugateChartFn (G.E true).chart.Z) (-(G.Q.t₀:ℂ))).im
  have hYL : yL=yRefL+w := rfl
  have hYU : yU= -(yRefU+w) := by change -yRefU-w= -(yRefU+w); ring
  have hT₀ : G.Q.t₀∈Icc 0 G.Q.S :=
    ⟨G.Q.t₀_pos.le,(G.Q.t₀_lt_t₁.trans G.Q.t₁_lt_S).le⟩
  have hZero : (0:ℝ)∈Icc 0 G.Q.S := ⟨le_rfl,hT₀.1.trans hT₀.2⟩
  have hLow := hCL'.axisHeight_increment_closedModel hZero hT₀ G.Q.t₀_pos.le
  have hHigh := hCU'.axisHeight_increment_closedModel hZero hT₀ G.Q.t₀_pos.le
  simp only [sub_zero,Complex.ofReal_zero,neg_zero,hCL'.zero,neg_neg,one_mul,hB] at hLow
  simp only [sub_zero,Complex.ofReal_zero,neg_zero,hCU'.zero,neg_one_mul,hA] at hHigh
  have hw : 0<w := (d8AxisFixedWidth_admissible G.Q).1
  have hTime : 0<G.Q.my*G.Q.t₀ := mul_pos G.Q.my_pos G.Q.t₀_pos
  have hRefL : -b+G.Q.my*G.Q.t₀≤yRefL := by dsimp [yRefL]; linarith only [hLow]
  have hRefU : -yRefU≤b-G.Q.my*G.Q.t₀ := by
    dsimp only [yRefU]
    rw [d8ConjChart_negativeAxis,Complex.conj_im,neg_neg]
    linarith only [hHigh]
  have hBand : Icc yL yU ⊆ Ioo (-b) b := by
    intro t ht
    have htL : yL≤t := ht.1
    have htU : t≤yU := ht.2
    rw [hYL] at htL
    rw [hYU] at htU
    exact ⟨by linarith only [htL,hRefL,hw,hTime],by linarith only [htU,hRefU,hw,hTime]⟩
  have hMid (t : ℝ) (ht : t∈Icc yL yU) :
      t∈Icc (-b) b ∧ ∀ right, |g right t-χ t|≤(max (G.Q.c₁/G.Q.m) 1)*ρ := by
    refine ⟨Ioo_subset_Icc_self (hBand ht),?_⟩
    intro right
    rw [hYL,hYU] at ht
    exact (d8ActualFixedWindow_middle_signed_and_absolute_displacement hCU' hCL'
      hA hB hDepth (hAxis false) (hAxis true) hρ right t ht).2.2
  have hRail (t : ℝ) (ht : t∈Icc yL yU) (right : Bool) :
      cartPoint (g right t) t ∈ G.Lip right := by
    have hInt' : t∈Icc (lL right) (u₁ right) := by
      rw [(hMiddleEnds right).1,(hMiddleEnds right).2]
      exact ht
    have hm : cartPoint (g right t) t ∈
        graphPoint (d8LipMiddleAbscissa (rL right) (u₀ right) (gL right) (gC right) (gU right)) ''
          Icc (lL right) (u₁ right) := by
      refine ⟨t,hInt',?_⟩
      rw [hMiddleGraph right]
      simp [g,cartPoint,graphPoint,mul_comm]
    rw [(hData right).image_union] at hm
    rw [G.hLip right]
    apply Or.inr
    rcases hm with ((hh|hh)|hh)
    · exact mem_iUnion_of_mem (.inr (some false)) (by rw [(hLabels right).lowerMiddle]; exact hh)
    · exact mem_iUnion_of_mem (.inr none) (by rw [(hLabels right).centralMiddle]; exact hh)
    · exact mem_iUnion_of_mem (.inr (some true)) (by rw [(hLabels right).upperMiddle]; exact hh)
  have hContact (tip right : Bool) (hH : if tip then yU<z.im else z.im<yL)
      (hr : (G.E tip).ρ≤‖z-(G.E tip).chart.tip‖)
      (hin : d8ActualStoppedEndpointChartRegion G.E G.Q G.F tip z)
      (hArg : (G.F tip z).arg=endpointSignedLipAngle tip right
        (lensTurnAngleAtSq ρ G.Q.c₁ G.Q.C₁) (‖G.F tip z‖^2)) : z∈G.Lip right := by
    let side := endpointLensUpper tip right
    let st := ((G.E tip).collar side).start
    let en := if tip then stop true right else stop false right
    have hen : en=stop tip right := by cases tip <;> rfl
    have hst₀ : (0:ℝ) ≤ st := by
      change (0:ℝ) ≤ ((G.E tip).collar (endpointLensUpper tip right)).start
      rw [hFrame tip right]
      exact (hStart tip right).1.1
    have hst₁ : st ≤ G.Q.C₁*ρ := by
      have hh := ((G.E tip).collar side).regular.ordered
      change ((G.E tip).collar (endpointLensUpper tip right)).start ≤
        ((G.E tip).collar (endpointLensUpper tip right)).stop at hh
      rw [hCollar tip right] at hh
      exact hh
    have hExit : ‖(D tip).Z (lensRay side st)-(G.E tip).chart.tip‖=ρ := by
      change ‖(D tip).Z (lensRay (endpointLensUpper tip right)
        (((G.E tip).collar (endpointLensUpper tip right)).start))-(G.E tip).chart.tip‖=ρ
      rw [hFrame tip right]
      exact (hStart tip right).2
    have hEnd : ((D tip).Z (lensHorizontal (G.Q.c₁*ρ) side en)).im=d8ActualStoppedLensSeam G.E G.Q tip := by
      rw [hen]
      exact (hStop tip right).2.2
    have hDisk : ρ≤‖z-(G.E tip).chart.tip‖ := by rw [←hRadius tip]; exact hr
    rw [G.hLip right]
    exact actual_endpoint_angular_equality_mem_stopped_native_lip G.E G.Q G.F
      (hLabels right) (hData right) (hCollar false right) (hCollar true right) tip
      (D tip) (C tip) (hZ tip).symm hρ hSmall hdhi hin hDisk hH hArg
      hst₀ hst₁ hExit (by change 2 * (G.Q.C₁ * ρ) ≤ en; rw [hen]; exact (hStop tip right).1)
      (by change en ≤ G.Q.S; rw [hen]; exact (hStop tip right).2.1) hEnd
  have hOrder : yL≤yU :=
    ((hMiddleEnds false).1.symm.trans_le
      ((hData false).lower_order.trans ((hData false).middle_order.le.trans (hData false).upper_order))).trans_eq
        (hMiddleEnds false).2
  have hLoc := actual_stopped_H_analytic_off_native_original_internal G.E G.Q G.F F₁ F₂
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c DU DL CU CL hFU hFL hTip hRadius
    hρ.1 hb hu hMU hdhi hdhi hC₁ hC₁ hρR hρS hKSmall hμ
    (show μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re by rw [show DU.Z₁=(D true).Z₁ from hDU.2.1]; exact hOutAxis)
    hOutSmall hCut (by simpa only [show DU.Z=(D true).Z from hDU.1,show DL.Z=(D false).Z from hDL.1] using hInv)
    hRight hEven Z₁ CE G.N G.Lip G.hLip hρ hρb hSmall hPad hWidth hOrder hM hAxisK
    hIm hOff hSrc hBadU hBadL ell j HT HS hχ hClear hInt hMid hRail hContact
    (fun hzY => actual_stopped_H_middle_and_splice_local_geometry G.E G.Q G.F F₁ F₂ Z₁ hCL' hCU'
      q p a b u h R lam d ε χ c ell hA hB hDepth (hAxis false) (hAxis true) hχ hρ hSmall hTiny hOffset
      hBand z.im hzY)
  exact hLoc

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_stopped_H_seam_offset_radius
#print axioms Nuttall.DeficitI.D10ActualStoppedContour.literal_H_analytic_off_native_Bad
