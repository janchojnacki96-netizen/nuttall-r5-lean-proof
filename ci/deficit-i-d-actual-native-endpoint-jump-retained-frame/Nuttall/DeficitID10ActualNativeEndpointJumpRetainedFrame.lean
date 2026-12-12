import Nuttall.DeficitIActualEndpointLensGeometry
import Nuttall.DeficitICauchyActualNativeEndpointDeltaFields

/-! Read the measured endpoint jump from the original stopped frame
and its retained signed model support. The native start, chart,
radial refinement, support measure and literal jump are unchanged. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Metric Set MeasureTheory
open TruncatedDeformation RightStripBoundary LensHorizontalOverlap
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation
open LensActualEndpointSupport LensEndpointActualLift LensEndpointPhysicalSupport
open CurvedRoot PhysicalCutClearance OuterLog OuterPhysicalPrefactor
open SzegoLocalTubeBound SzegoPhysicalTube
open scoped Matrix.Norms.Operator

set_option autoImplicit false

/-- The physical metric and B43 bounds at a retained native exit.
This is the pointwise part of the support receipt, with the
signed decay already available on the same model. -/
theorem d8ActualEndpointModel_at_retained_exit
    {X d ρ δ Kmax L M rExit dlo dhi : ℝ} {p : PhaseParameterVector}
    (Q : Scales) (n : ℕ) (tip j : Bool)
    (D : PhysicalEndpointInverseCertificate
      (supportTip p (sideSign tip)) (supportChart p (sideSign tip))
      Q.R Q.S dlo dhi Q.K)
    (hρ : ρ ∈ Ioc 0 Q.ρmax) (hρb : ρ ≤ p 1)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hLarge : 2*dhi ≤ Q.C₁)
    (hV : Q.V = ((8/9:ℝ)*dlo)⁻¹) (hDepth : Q.V*Q.S ≤ p 1)
    (hM : 2*Q.V*Q.C₁ < M) (hL : 0 ≤ L)
    (hExit₀ : 0 < rExit) (hExit : rExit ≤ Q.C₁*ρ)
    (hCircle : ‖D.Z (lensRay j rExit)-supportTip p (sideSign tip)‖ = ρ)
    (hAfter : ∀ t ∈ Icc 0 Q.S, rExit < t →
      ρ < ‖D.Z (lensRay j t)-supportTip p (sideSign tip)‖) :
    let χ := supportCut p X
    let T := physicalCutTube (curvedCut (p 1) χ) (M*ρ)
    let P := modelSupport ρ Q.c₁ Q.C₁ rExit Q.upper j
    let c := endpointSupportDecayConstant Q.V Q.c₁ Q.C₁
    (∀ t ∈ Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut (p 1) χ) →
    (∀ l ∈ P, D.Z l ∉ curvedCut (p 1) χ ∧
      c*ρ^(3/2:ℝ) ≤ (physicalSupportPhase p X (D.Z l)).re) →
    PhysicalCutTubeClearance (p 0) δ Kmax d ρ M 128 (curvedCut (p 1) χ) →
    SzegoLocalTubeData (p 0) (p 1) X L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      T (physicalWeightLogDomain d) (physicalSzegoGuard (p 0)) →
    ∀ l ∈ P, let w := D.Z l
      w ∈ T ∧ w ∉ curvedCut (p 1) χ ∧
      ‖physicalOuterLensDelta (p 0) (p 1) d (n:ℝ) χ (deriv χ) w
        (physicalSupportPhase p X w)‖ ≤
        (physicalLensJumpPrefactor δ Kmax L 1 / Real.sqrt ρ) *
          Real.exp (-((n:ℝ)*c*ρ^(3/2:ℝ))) := by
  intro χ T P c hAxis hPhase HT HS l hl w
  have hSign : sideSign tip = 1 ∨ sideSign tip = -1 := by
    cases tip <;> simp [LensHorizontalOverlap.sideSign]
  have hEnd : 2*(Q.C₁*ρ) ≤ Q.upper := (Q.transition_radius hρ).trans
    (by unfold Scales.lower Scales.upper; linarith only [Q.t₀_pos,Q.t₀_lt_t₁,Q.t₁_lt_S])
  have hUpper : Q.upper ≤ Q.S := by
    unfold Scales.upper
    linarith only [Q.t₁_lt_S]
  have hYS : ((8/9:ℝ)*dlo)⁻¹*Q.S ≤ p 1 := by rwa [←hV]
  have hM' : 2*((8/9:ℝ)*dlo)⁻¹*Q.C₁ < M := by rwa [←hV]
  have hU : (10/9:ℝ)*dhi ≤ Q.C₁ := by linarith only [hLarge,hdhi]
  obtain ⟨hTube,hOff,hA,hB⟩ :=
    ActualEndpointLensGeometry.endpoint_support_point_tube_and_tip_distances
      (a:=p 0) (b:=p 1) (χ:=χ) (M:=M) (rExit:=rExit) (rEnd:=Q.upper) j
      hSign hρ.1 hρb Q.c₁_pos (by linarith only [hLarge,hdhi]) hSmall hExit₀ hExit hEnd hUpper hdlo hdhi hU hYS hM'
      D hAxis (fun l hl => (hPhase l hl).1) hCircle hAfter l hl
  refine ⟨hTube,hOff,?_⟩
  exact physicalOuterLensDelta_norm_le_on_tube HT HS hL (Nat.cast_nonneg n)
    hρ.1 zero_lt_one hTube hOff (by simpa only [one_mul] using hA)
    (by simpa only [one_mul] using hB) (hPhase l hl).2

/- Retain the pointwise tube field and both measured endpoint fields
required by the quantitative W on the very same native RR. The
per-tip frame receipts below have the type emitted when that frame is
chosen; no new first exit or choice of radial continuation is made. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem d8ActualNativeEndpointDelta_fields_of_retained_frame
    {C E₀ X d ρ δ Kmax L M dlo dhi : ℝ} {p : PhaseParameterVector}
    (Q : Scales) (n m : ℕ) (E : Bool → CauchyLensEndpointAssemblyData)
    (D : ∀ tip : Bool, PhysicalEndpointInverseCertificate
      (supportTip p (sideSign tip)) (supportChart p (sideSign tip))
      Q.R Q.S dlo dhi Q.K)
    {N : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : D8StoppedArcRefinement N)
    (stop : Bool → Bool → ℝ) {gL gC gU : Bool → ℝ → ℝ} {aL bL aU bU : ℝ}
    (hLabels : ∀ right, D8StoppedLipLabelCarriers (N right) (D false).Z (D true).Z
      ρ Q.c₁ Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (gC right) (gU right) aL bL aU bU)
    (hStop : ∀ tip right, stop tip right ≤ Q.upper)
    (hE : 0 ≤ E₀) (hp : p ∈ saddleParamDomain C E₀)
    (hρ : ρ ∈ Ioc 0 Q.ρmax) (hρb : ρ ≤ p 1)
    (hd : 0 < d) (hDegree : (n:ℝ)*(p 5) = (m:ℝ))
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hLarge : 2*dhi ≤ Q.C₁)
    (hV : Q.V = ((8/9:ℝ)*dlo)⁻¹) (hDepth : Q.V*Q.S ≤ p 1)
    (hM : 2*Q.V*Q.C₁ < M) (hL : 0 ≤ L) :
    let χ := supportCut p X
    let T := physicalCutTube (curvedCut (p 1) χ) (M*ρ)
    let c := endpointSupportDecayConstant Q.V Q.c₁ Q.C₁
    let e := fun tip j => ((E tip).collar j).start
    let P := fun tip j => modelSupport ρ Q.c₁ Q.C₁ (e tip j) Q.upper j
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
    let Δ := d8ActualMellinLipDelta n (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) d (p 6) χ
    let cell := fun S : CauchyAnalyticSource =>
      AEStronglyMeasurable (fun s => Δ (S.point s)) (volume.restrict S.support) ∧
      ∀ᵐ s ∂volume.restrict S.support, S.point s ∈ T \ curvedCut (p 1) χ ∧
        ‖Δ (S.point s)‖ ≤ (physicalLensJumpPrefactor δ Kmax L 1 / Real.sqrt ρ) *
          Real.exp (-((n:ℝ)*c*ρ^(3/2:ℝ)))
    (∀ (tip : Bool) (t : ℝ), t ∈ Icc 0 Q.S →
      (D tip).Z (-(t:ℂ)) ∈ curvedCut (p 1) χ) →
    (∀ tip right : Bool,
      let j := endpointLensUpper tip right
      let B := (E tip).collar j
      0 < B.start ∧ B.start < Q.C₁*ρ ∧ B.start ≤ Q.S ∧ B.stop = Q.C₁*ρ ∧
      ‖(D tip).Z (lensRay j B.start)-supportTip p (sideSign tip)‖ = ρ ∧
      B.point '' Icc 0 B.len =
        (fun t => (D tip).Z (lensRay j t)) '' Icc B.start (Q.C₁*ρ) ∧
      (∀ t ∈ Icc 0 Q.S, t < B.start →
        ‖(D tip).Z (lensRay j t)-supportTip p (sideSign tip)‖ < ρ) ∧
      (∀ t ∈ Icc 0 Q.S, B.start < t →
        ρ < ‖(D tip).Z (lensRay j t)-supportTip p (sideSign tip)‖) ∧
      (∀ l ∈ P tip j, (D tip).Z l ∉ curvedCut (p 1) χ ∧
        c*ρ^(3/2:ℝ) ≤ (physicalSupportPhase p X ((D tip).Z l)).re ∧
        ∀ t : ℝ, 0 ≤ t →
          ‖Complex.exp ((-(t:ℝ):ℂ)*physicalSupportPhase p X ((D tip).Z l))‖ ≤
            Real.exp (-(t*c*ρ^(3/2:ℝ))))) →
    PhysicalCutTubeClearance (p 0) δ Kmax d ρ M 128 (curvedCut (p 1) χ) →
    SzegoLocalTubeData (p 0) (p 1) X L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      T (physicalWeightLogDomain d) (physicalSzegoGuard (p 0)) →
    (∀ tip j, ∀ z ∈ P tip j, (D tip).Z z ∈ T) ∧
    (∀ tip j, cell ((E tip).analyticSource (.inr (some j)))) ∧
    (∀ bank tip par : Bool,
      ∀ k : Fin (d8StoppedArcParents E N R (.inr (bank,.inl (tip,par)))).count,
        cell (A ⟨.inr (bank,.inl (tip,par)),k⟩)) := by
  intro χ T c e P A Δ cell hAxis hFrame HT HS
  have hLocal (tip j : Bool) :
      (∀ l ∈ P tip j, let w := (D tip).Z l
        w ∈ T ∧ w ∉ curvedCut (p 1) χ ∧
        ‖physicalOuterLensDelta (p 0) (p 1) d (n:ℝ) χ (deriv χ) w
          (physicalSupportPhase p X w)‖ ≤
          (physicalLensJumpPrefactor δ Kmax L 1 / Real.sqrt ρ) *
          Real.exp (-((n:ℝ)*c*ρ^(3/2:ℝ)))) ∧
      ((E tip).collar j).point '' Icc 0 ((E tip).collar j).len =
        (fun t => (D tip).Z (lensRay j t)) '' Icc (e tip j) (Q.C₁*ρ) := by
    have hJ : endpointLensUpper tip (endpointLensUpper tip j) = j := by
      cases tip <;> cases j <;> rfl
    have hB := hFrame tip (endpointLensUpper tip j)
    simp only [hJ] at hB
    obtain ⟨hPos,hExit,_,_,hCircle,hImage,_,hAfter,hPhase⟩ := hB
    exact ⟨d8ActualEndpointModel_at_retained_exit Q n tip j (D tip) hρ hρb hdlo hdhi
      hSmall hLarge hV hDepth hM hL hPos hExit.le hCircle hAfter (hAxis tip)
      (fun l hl => ⟨(hPhase l hl).1,(hPhase l hl).2.1⟩) HT HS,hImage⟩
  have hCell (tip j : Bool) (S : CauchyAnalyticSource)
      (hSource : ∀ᵐ s ∂volume.restrict S.support, S.point s ∈ (D tip).Z '' P tip j) :
      cell S :=
    d8ActualNativeEndpointDelta_physical_fields_of_same_modelSupport
      (p:=p) (X:=X) (d:=d) (ρ:=ρ) (δ:=δ) (Kmax:=Kmax) (L:=L) (M:=M)
      (rExit:=e tip j) Q n m j (D tip).Z S hE hp hρ.1 hd hDegree HT HS
      (hLocal tip j).1 hSource
  refine ⟨fun tip j z hz => ((hLocal tip j).1 z hz).1,?_,?_⟩
  · intro tip j
    let S := (E tip).analyticSource (.inr (some j))
    apply hCell tip j S
    have hClosed : S.closedSource =
        (fun t => (D tip).Z (lensRay j t)) '' Icc (e tip j) (Q.C₁*ρ) := by
      rw [show S.closedSource =
        closure (((E tip).collar j).point '' Icc 0 ((E tip).collar j).len) from
          (E tip).analyticSource_closedSource (.inr (some j))]
      rw [(isCompact_Icc.image_of_continuousOn
        ((E tip).collar j).finiteData.continuousOn).isClosed.closure_eq]
      exact (hLocal tip j).2
    filter_upwards [ae_restrict_mem S.support_measurable] with s hs
    have h : S.point s ∈ S.closedSource := subset_closure ⟨s,hs,rfl⟩
    rw [hClosed] at h
    obtain ⟨t,ht,hEq⟩ := h
    exact ⟨lensRay j t, Or.inl (Or.inl ⟨t,ht,rfl⟩),hEq⟩
  · intro bank tip par k
    have hSrc := d8StoppedArc_radial_native_point_in_modelSupport E R bank tip par
      (rExitL:=e false (endpointLensUpper false bank))
      (rExitU:=e true (endpointLensUpper true bank)) (rEnd:=Q.upper)
      (hLabels bank) (hStop false bank) (hStop true bank) k
    exact hCell tip (endpointLensUpper tip bank) (A ⟨.inr (bank,.inl (tip,par)),k⟩)
      (by cases tip <;> exact hSrc)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualEndpointModel_at_retained_exit
#print axioms Nuttall.DeficitI.d8ActualNativeEndpointDelta_fields_of_retained_frame
