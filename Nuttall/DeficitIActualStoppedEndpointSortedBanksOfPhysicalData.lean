import Nuttall.DeficitIActualEndpointProfileOrdinaryNeighborhood
import Nuttall.DeficitIActualStoppedEndpointSortedExistingOrdinaryBanks
import Nuttall.DeficitIActualStoppedRawOuterBankAllLabelsContinuous
import Nuttall.DeficitIActualStoppedClosedLipMellinClearance

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar LensEndpointAngles LensPhysicalOrientation
  LensHorizontalOverlap LensActualEndpointSupport TruncatedDeformation HomogeneousRow
  CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter PhysicalCutClearance
  SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 3000000 in
/-- Actual ordinary two-face banks for a regular outer endpoint edge.
The model and middle tube are the same hypotheses of the literal
D10 boundary constructor. Both label changes are confined to the
true augmented contour; no normal-anchor labels or bank limits are
assumed. -/
theorem actual_stopped_endpoint_sorted_banks_of_physical_data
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
    (hEntrance : ∀ right, let s := ((E tip).collar (endpointLensUpper tip right)).start
      0 ≤ s ∧ s ≤ Q.C₁*ρ ∧
      ‖(D tip).Z (lensRay (endpointLensUpper tip right) s)-(E tip).chart.tip‖ = ρ)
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
    (right : Bool) {w : ℂ} (hw : w∈Lip right)
    (hwCut : w∉curvedCut b χ) (hwOriginal : w∉range (physicalMomentPoint a b χ))
    (hρEq : (E tip).ρ = ρ)
    (hIn : d8ActualStoppedEndpointChartRegion E Q F tip w)
    (hOutside : ∀ t, (E t).ρ < ‖w-(E t).chart.tip‖)
    (hHeight : if tip then d8ActualStoppedLensSeam E Q true < w.im
      else w.im < d8ActualStoppedLensSeam E Q false)
    (hCore : ‖F tip w‖ ≠ Q.C₁*ρ) (hEnd : ‖F tip w‖ ≠ 2*(Q.C₁*ρ))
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
  have hTube : 128 < dTube*w.re :=
    actual_stopped_closed_lip_mellin_clearance E Q M HT hρ.1.le right stop
      (N right) (G right) (fun t => hCollar t right) (fun t => htModel t right) (htMiddle right)
      (by simpa only [hLip right] using hw)
  have hwClear : 128 ≤ d*w.re := by simpa only [hd] using hTube.le
  have hRaw := actual_stopped_raw_outer_bank_all_labels_continuousAt (R:=R₀) hq coef τ hX ell
    hu hh hb hρ.1.le ha hb₂ hDegree hχ hEnds hRight hwCut hwOriginal HT HS hd haClear hwClear hDensity
  have hAvoid : ∀ᶠ z in 𝓝 w, z∉curvedCut b χ :=
    (curvedCut_closed hχ).isOpen_compl.mem_nhds hwCut
  have hDisk : ρ < ‖w-(E tip).chart.tip‖ := by simpa only [hρEq] using hOutside tip
  obtain ⟨U',hU',hAna,hZero⟩ := actual_endpoint_profile_ordinary_neighborhood
    E Q F M R tip Lip hLip (D tip) C hF (hZ tip) hρ hSmall hdhi hAxis stop hStop hCollar
    hEntrance gL c gU lL rL u₀ u₁ N G hIn hDisk hHeight hCore hEnd hAvoid
  have hZero' (z : ℂ) (hz : z∈U') (j : Bool)
      (he : (F tip z).arg=endpointSignedLipAngle tip j (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (‖F tip z‖^2)) :
      z∈carrier := by
    obtain ⟨v,hv⟩ := mem_iUnion.mp (hZero z hz j he)
    exact mem_iUnion_of_mem (Sum.inl v) hv
  have hwB : w∈closedBall (E tip).chart.tip Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hIn.1.le
  have hlB : F tip w∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact hIn.2.le
  have hBack : (D tip).Z (F tip w) = w := C.left w hwB hlB
  have hB := actual_stopped_endpoint_sorted_has_both_ordinary_banks E Q F F₁ F₂ M R
    q p a b u h R₀ lam d ε ρ χ coef ell tip D C hF hSeam (l:=F tip w) hIn.2
    (by rwa [hBack]) (by rwa [hBack]) X i (by rwa [hBack])
    (by rwa [hBack]) hCont hOrd U' (by rwa [hBack]) hFib hAna hZero'
    (by rw [hBack]; exact hRaw)
  simpa only [hBack] using hB

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_endpoint_sorted_banks_of_physical_data
