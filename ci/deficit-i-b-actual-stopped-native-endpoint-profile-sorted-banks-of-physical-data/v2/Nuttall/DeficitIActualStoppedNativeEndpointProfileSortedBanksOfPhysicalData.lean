import Nuttall.DeficitIActualStoppedEndpointSortedBanksOfPhysicalData
import Nuttall.DeficitIActualRefinedEndpointProfileRegularAdmission
import Nuttall.DeficitIActualEndpointProfileNativeEntrance

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar LensEndpointAngles LensPhysicalOrientation
  LensHorizontalOverlap LensActualEndpointSupport TruncatedDeformation HomogeneousRow
  CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter PhysicalCutClearance
  SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Both ordinary face banks of an actual selected finite collar,
turn, or parallel row. The genuine radial model and strict
stop-chart geometry come from the native parent and the deleted
physical endpoint marks; they are not assumptions about samples. -/
theorem actual_stopped_native_endpoint_profile_sorted_banks_of_physical_data
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {ρ b : ℝ} {χ : ℝ → ℝ} (tip : Bool)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource))
    {L : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ} (F₁ F₂ : Bool → ℂ → ℂ)
    (D : ∀ t, PhysicalEndpointInverseCertificate (E t).chart.tip (L t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ z, F tip z = L tip (z-(E tip).chart.tip))
    (hZ : ∀ t, (D t).Z = (E t).chart.Z) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdhi : 0 < dhi tip)
    (hAxis : ∀ t ∈ Icc 0 Q.S, (E tip).chart.Z (-(t:ℂ)) ∈ CurvedRoot.curvedCut b χ)
    (stop : Bool → Bool → ℝ)
    (hStop : ∀ right, let s := stop tip right
      2*(Q.C₁*ρ) ≤ s ∧ s ≤ Q.S ∧
      ((D tip).Z (lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) s)).im =
        d8ActualStoppedLensSeam E Q tip)
    (hCollar : ∀ t right, ((E t).collar (endpointLensUpper t right)).stop = Q.C₁*ρ)
    (hρE : ∀ t, (E t).ρ=ρ)
    (gL c gU : Bool → ℝ → ℝ) (lL rL u₀ u₁ : Bool → ℝ)
    (N : ∀ right, D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z
      ρ Q.c₁ Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (c right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (G : ∀ right, D8LipMiddleData (gL right) (c right) (gU right)
      (lL right) (rL right) (u₀ right) (u₁ right))
    {q p : ℕ} (hq : 0 < q) (coef : Fin p→ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a u h R₀ lam dTube δ Kmax MTube Xr Ls η Bcap Gcap : ℝ}
    (ell : ℂ)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ MTube 128 (curvedCut b χ))
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr Ls η Bcap Gcap χ (deriv χ) (weightLog dTube) U V W)
    (htModel : ∀ t j, ∀ z∈modelSupport ρ Q.c₁ Q.C₁
      ((E t).collar (endpointLensUpper t j)).start (stop t j) (endpointLensUpper t j),
      (E t).chart.Z z ∈ physicalCutTube (curvedCut b χ) (MTube*ρ))
    (htMiddle : ∀ j, ∀ z∈graphPoint (d8LipMiddleAbscissa (rL j) (u₀ j) (gL j) (c j) (gU j)) '' Icc (lL j) (u₁ j),
      z ∈ physicalCutTube (curvedCut b χ) (MTube*ρ))
    (right : Bool) {w : ℂ}
    (j : D8StoppedArcIndex E M R) (piece : Option Bool)
    (hParent : j.1=actualEndpointProfileParent tip right piece)
    (hwSource : w∈(CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j).closedSource)
    (marks : Set ℝ) (hMarks : actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁ stop ⊆ marks)
    (hwMarks : w.im∉marks)
    (hwCut : w∉curvedCut b χ) (hwOriginal : w∉range (physicalMomentPoint a b χ))
    (hDhi : 2*dhi tip≤Q.C₁)
    (hTips : 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hDepth : Q.V*Q.S≤b) (hOpp : (E (!tip)).ρ<b)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀) (hTurn : 2*(Q.C₁*ρ)≤Q.S)
    (hSeam : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    {m : ℕ} (X : Fin m→ℝ→ℝ) (i : Fin m) {lo hi : ℝ}
    (hY : w.im∈Ioo lo hi) (hXi : w.re=X i w.im)
    (hCont : ∀ j, ContinuousOn (X j) (Ioo lo hi))
    (hOrd : ∀ t∈Ioo lo hi, StrictMono (fun j => X j t)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let carrier := ⋃ z, d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ z
    let H := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ coef ell
    dTube=d → 128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    ∀ west : Bool, ∃ value : D8Row, ∀ k : Fin 2,
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | if west then z.re<X i z.im else X i z.im<z.re}] w) (𝓝 (value.ofLp k)) := by
  intro ε d carrier H hd haClear hDensity hFib
  obtain ⟨hStop₀,hStop₁,hStopY⟩ := hStop right
  obtain ⟨hModel,hBack,hCore,hFar,hOutside,hHeight⟩ :=
    actual_refined_endpoint_profile_regular_admission E Q M R tip right (D tip) C hF (hZ tip).symm
      (hρE tip) hdhi hDhi hSmall hTiny hTips hDepth hOpp stop hTurn hStop₁ hStop₀ hStopY
      (N right) (hCollar tip right) piece marks hMarks j hParent hwMarks hwSource
  have hBallM : F tip w∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact hModel.le
  have hBall : w∈ball (E tip).chart.tip Q.R := by
    rw [←hBack]
    exact ((D tip).right _ hBallM).1
  have hIn : d8ActualStoppedEndpointChartRegion E Q F tip w :=
    ⟨by simpa only [mem_ball,dist_eq_norm] using hBall,hModel⟩
  have hEntrance (bank : Bool) :=
    actual_endpoint_profile_native_entrance E Q tip bank (hρE tip) (hZ tip) (hCollar tip bank)
  have hwLip : w∈Lip right := by
    rw [hLip right]
    have hj := (d8StoppedArcParents E M R j.1).source_subset_parent j.2 hwSource
    rw [hParent] at hj
    cases piece with
    | none =>
      have hm : w∈((E tip).analyticSource (Sum.inr (some (endpointLensUpper tip right)))).closedSource := hj
      rw [(E tip).collar_closedSource] at hm
      have hb : w∈d8StoppedCollarCarrier E tip right := by
        simpa only [d8StoppedCollarCarrier,endpointLensUpper] using hm
      cases tip
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hb)
    | some k =>
      have hm : w∈(M right (Sum.inl (tip,k))).closedSource := hj
      exact Or.inr (mem_iUnion_of_mem (Sum.inl (tip,k)) hm)
  exact actual_stopped_endpoint_sorted_banks_of_physical_data E Q F M R tip Lip hLip F₁ F₂
    D C hF hZ hρ hSmall hdhi hAxis stop hStop hCollar hEntrance
    gL c gU lL rL u₀ u₁ N G hq coef τ hX ell hu hh hb ha hb₂ hDegree hχ hEnds hRight HT HS
    htModel htMiddle right hwLip hwCut hwOriginal (hρE tip) hIn hOutside hHeight hCore hFar hSeam
    X i hY hXi hCont hOrd hd haClear hDensity hFib

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_native_endpoint_profile_sorted_banks_of_physical_data
