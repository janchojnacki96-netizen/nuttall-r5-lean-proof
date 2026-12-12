import Nuttall.DeficitICauchyActualIndexedLipModelCarrier
import Nuttall.DeficitICauchyActualEndpointMiddleIncidences
import Nuttall.DeficitICauchyActualClippedModelIncidences

/-! Incidences between the two original native frame collars of an
actual bank and the seven continuation parents of that same bank.
The only contacts are the physical collar-to-turn joints. A clipped
parallel or any part of the full middle has no additional contact. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensActualEndpointSupport

namespace Nuttall.DeficitI

theorem d8ActualStoppedLip_collars_to_continuation_nodes
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ}
    {ρ dhi dlo b δ stopL stopU lL rL u₀ u₁ : ℝ} {gL c gU : ℝ → ℝ}
    {M : D8StoppedLipParent → CauchyAnalyticSource} (right : Bool)
    (U : PhysicalEndpointInverseCertificate A FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate B FL q.R q.S dlo dhi q.K)
    (DU : Chart q A (fun z => FU (z-A)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q B (fun z => FL (z-B)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : A.im = b) (hB : B.im = -b) (hDepth : q.V*q.S ≤ b)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hBand : Icc lL u₁ ⊆ Icc (-b+δ) (b-δ))
    (hClear : q.V*(2*(q.C₁*ρ)) < δ)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (H : D8StoppedLipLabelCarriers M L.Z U.Z ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (hStopL : stopL ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (hStopU : stopU ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (E : Bool → CauchyLensEndpointAssemblyData)
    (hZL : (E false).chart.Z = L.Z) (hZU : (E true).chart.Z = U.Z)
    (hCollarL : ((E false).collar (endpointLensUpper false right)).stop = q.C₁*ρ)
    (hCollarU : ((E true).collar (endpointLensUpper true right)).stop = q.C₁*ρ) :
    let d := q.C₁*ρ
    let nL := L.Z (lensRay (endpointLensUpper false right) d)
    let nU := U.Z (lensRay (endpointLensUpper true right) d)
    ∀ tip i, d8StoppedCollarCarrier E tip right ∩ (M i).closedSource ⊆ ({nL,nU} : Set ℂ) := by
  intro d nL nU
  let jL := endpointLensUpper false right
  let jU := endpointLensUpper true right
  let r₁ := ((E false).collar jL).start
  let r₂ := ((E true).collar jU).start
  let f := d8LipMiddleAbscissa rL u₀ gL c gU
  let mid := ⋃ i : Option Bool, (M (.inr i)).closedSource
  let FL₀ := L.Z '' (lensRay jL '' Icc r₁ d)
  let FU₀ := U.Z '' (lensRay jU '' Icc r₂ d)
  let ML := L.Z '' modelSupport ρ q.c₁ q.C₁ r₁ stopL jL
  let MU := U.Z '' modelSupport ρ q.c₁ q.C₁ r₂ stopU jU
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hQ : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hLS : stopL ≤ q.S := hStopL.2.trans hQ.le
  have hUS : stopU ≤ q.S := hStopU.2.trans hQ.le
  have hCut : 2*d ≤ q.S := hStopL.1.trans hLS
  have hr₁ : 0 < r₁ := ((E false).collar jL).start_pos
  have hr₂ : 0 < r₂ := ((E true).collar jU).start_pos
  have hr₁d : r₁ ≤ d := by
    have h := ((E false).collar jL).regular.ordered
    rwa [hCollarL] at h
  have hr₂d : r₂ ≤ d := by
    have h := ((E true).collar jU).regular.ordered
    rwa [hCollarU] at h
  have hFL : d8StoppedCollarCarrier E false right = FL₀ :=
    d8StoppedCollarCarrier_eq_radial_image E false right hZL hCollarL
  have hFU : d8StoppedCollarCarrier E true right = FU₀ :=
    d8StoppedCollarCarrier_eq_radial_image E true right hZU hCollarU
  have hMid : mid = graphPoint f '' Icc lL u₁ := H.middle_closedSources_eq_graph G
  have hFLMid : Disjoint FL₀ mid := by
    rw [hMid]
    have h := d8ActualEarlyEndpoint_middle_disjoint DL jL f hρ.1 hr₁.le hCut
      (Or.inr hB) hBand hClear
    exact h.mono (fun _ ht => Or.inl ht) Subset.rfl
  have hFUMid : Disjoint FU₀ mid := by
    rw [hMid]
    have h := d8ActualEarlyEndpoint_middle_disjoint DU jU f hρ.1 hr₂.le hCut
      (Or.inl hA) hBand hClear
    exact h.mono (fun _ ht => Or.inl ht) Subset.rfl
  have hl := L.lensCollarTurn_native_node_intersections jL hρ.1 q.c₁_pos hC hSmall
    hr₁.le hr₁d hStopL.1 hLS
  have hu := U.lensCollarTurn_native_node_intersections jU hρ.1 q.c₁_pos hC hSmall
    hr₂.le hr₂d hStopU.1 hUS
  have hL₁ : FL₀ ∩ (M (.inl (false,false))).closedSource = {nL} := by
    rw [H.lowerTurn]
    exact hl.1
  have hU₁ : FU₀ ∩ (M (.inl (true,false))).closedSource = {nU} := by
    rw [H.upperTurn]
    exact hu.1
  have hL₂ : Disjoint FL₀ (M (.inl (false,true))).closedSource := by
    rw [H.lowerParallel]
    exact hl.2
  have hU₂ : Disjoint FU₀ (M (.inl (true,true))).closedSource := by
    rw [H.upperParallel]
    exact hu.2
  have hFsubL : FL₀ ⊆ ML := by
    rintro z ⟨w,hw,hwz⟩
    exact ⟨w,Or.inl (Or.inl hw),hwz⟩
  have hFsubU : FU₀ ⊆ MU := by
    rintro z ⟨w,hw,hwz⟩
    exact ⟨w,Or.inl (Or.inl hw),hwz⟩
  have hLM (k : Bool) : (M (.inl (false,k))).closedSource ⊆ ML := by
    cases k
    · rw [H.lowerTurn]
      rintro z ⟨w,hw,hwz⟩
      exact ⟨w,Or.inl (Or.inr hw),hwz⟩
    · rw [H.lowerParallel]
      rintro z ⟨w,hw,hwz⟩
      exact ⟨w,Or.inr hw,hwz⟩
  have hUM (k : Bool) : (M (.inl (true,k))).closedSource ⊆ MU := by
    cases k
    · rw [H.upperTurn]
      rintro z ⟨w,hw,hwz⟩
      exact ⟨w,Or.inl (Or.inr hw),hwz⟩
    · rw [H.upperParallel]
      rintro z ⟨w,hw,hwz⟩
      exact ⟨w,Or.inr hw,hwz⟩
  have hTips : 2*b ≤ ‖A-B‖ := by
    have h := Complex.im_le_norm (A-B)
    rw [Complex.sub_im,hA,hB] at h
    linarith only [h]
  have hSep : Disjoint MU ML := by
    obtain ⟨hδ,hGap⟩ :=
      d8ActualOppositeTips_stoppedModel_gap DU DL jU jL hTips hDepth hρ.1 hC hSmall hr₂ hr₁
        hr₂d hr₁d hStopU.1 hStopL.1 hStopU.2 hStopL.2
    apply Set.disjoint_left.mpr
    intro z hU hL
    have h := hGap z hU z hL
    rw [sub_self,norm_zero] at h
    exact (not_le_of_gt hδ) h
  intro tip i z hz
  cases tip
  · rw [hFL] at hz
    rcases i with ⟨opp,k⟩|j
    · cases opp
      · cases k
        · rw [hL₁] at hz
          exact Or.inl hz
        · exact (Set.disjoint_left.mp hL₂ hz.1 hz.2).elim
      · exact (Set.disjoint_left.mp hSep (hUM k hz.2) (hFsubL hz.1)).elim
    · exact (Set.disjoint_left.mp hFLMid hz.1 (mem_iUnion_of_mem j hz.2)).elim
  · rw [hFU] at hz
    rcases i with ⟨opp,k⟩|j
    · cases opp
      · exact (Set.disjoint_left.mp hSep (hFsubU hz.1) (hLM k hz.2)).elim
      · cases k
        · rw [hU₁] at hz
          exact Or.inr hz
        · exact (Set.disjoint_left.mp hU₂ hz.1 hz.2).elim
    · exact (Set.disjoint_left.mp hFUMid hz.1 (mem_iUnion_of_mem j hz.2)).elim

end Nuttall.DeficitI
