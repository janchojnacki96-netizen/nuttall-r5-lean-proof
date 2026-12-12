import Nuttall.DeficitICauchyActualIndexedMiddleIncidences
import Nuttall.DeficitICauchyActualIndexedParallelMiddleContacts
import Nuttall.DeficitICauchyActualEndpointMiddleIncidences
import Nuttall.DeficitICauchyActualClippedModelIncidences

/-! The seven actual continuation parents of one bank have only the
six genuine junctions as possible pair contacts. All supports are
the exact labeled closed images from the stopped physical bank. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensActualEndpointSupport

namespace Nuttall.DeficitI

theorem d8ActualStoppedLip_oneBank_parentContacts
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ}
    {ρ dhi dlo b δ stopL stopU lL rL u₀ u₁ : ℝ} {gL c gU : ℝ → ℝ}
    {M : D8StoppedLipParent → CauchyAnalyticSource} (right : Bool)
    (U : PhysicalEndpointInverseCertificate A FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate B FL q.R q.S dlo dhi q.K)
    (DU : Chart q A (fun z => FU (z-A)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q B (fun z => FL (z-B)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : A.im = b) (hB : B.im = -b) (hDepth : q.V*q.S ≤ b)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁)
    (hBand : Icc lL u₁ ⊆ Icc (-b+δ) (b-δ))
    (hClear : q.V*(2*(q.C₁*ρ)) < δ)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (H : D8StoppedLipLabelCarriers M L.Z U.Z ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (hStopL : stopL ∈ Ioo q.lower q.upper ∧ 2*(q.C₁*ρ) < stopL ∧
      L.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper false right) stopL) = graphPoint gL lL)
    (hStopU : stopU ∈ Ioo q.lower q.upper ∧ 2*(q.C₁*ρ) < stopU ∧
      U.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper true right) stopU) = graphPoint gU u₁) :
    ∃ N : Set ℂ, N.Finite ∧
      ∀ i j, i ≠ j → (M i).closedSource ∩ (M j).closedSource ⊆ N := by
  let d := q.C₁*ρ
  let jL := endpointLensUpper false right
  let jU := endpointLensUpper true right
  let f := d8LipMiddleAbscissa rL u₀ gL c gU
  let mid := ⋃ j : Option Bool, (M (.inr j)).closedSource
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hd : 0 < d := mul_pos hC hρ.1
  have hUpper : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hLS : stopL < q.S := hStopL.1.2.trans hUpper
  have hUS : stopU < q.S := hStopU.1.2.trans hUpper
  have hCut : 2*d ≤ q.S := (hStopL.2.1.trans hLS).le
  have hMid : mid = graphPoint f '' Icc lL u₁ := H.middle_closedSources_eq_graph G
  have hLP : (M (.inl (false,true))).closedSource ∩ mid = {graphPoint gL lL} :=
    H.lowerParallel_closed_inter_middle G DL hρ hSmall ⟨hStopL.2.1.le,hStopL.1.2.le⟩ hStopL.2.2
  have hUP : (M (.inl (true,true))).closedSource ∩ mid = {graphPoint gU u₁} :=
    H.upperParallel_closed_inter_middle G DU hρ hSmall ⟨hStopU.2.1.le,hStopU.1.2.le⟩ hStopU.2.2
  have hLT : Disjoint (M (.inl (false,false))).closedSource mid := by
    rw [H.lowerTurn,hMid]
    have D := d8ActualEarlyEndpoint_middle_disjoint (start := d) DL jL f
      hρ.1 hd.le hCut (Or.inr hB) hBand hClear
    exact D.mono (fun _ h => Or.inr h) Subset.rfl
  have hUT : Disjoint (M (.inl (true,false))).closedSource mid := by
    rw [H.upperTurn,hMid]
    have D := d8ActualEarlyEndpoint_middle_disjoint (start := d) DU jU f
      hρ.1 hd.le hCut (Or.inl hA) hBand hClear
    exact D.mono (fun _ h => Or.inr h) Subset.rfl
  obtain ⟨nL,hnL⟩ : ∃ n : ℂ,
      (M (.inl (false,false))).closedSource ∩ (M (.inl (false,true))).closedSource = {n} := by
    have H' := L.turnParallel_native_carriers jL hρ.1 q.c₁_pos hC hSmall hdlo hdhi
      hStopL.2.1 hLS
    refine ⟨cauchyCurveArclengthParam (fun t => L.Z (lensTransition ρ q.c₁ q.C₁ jL t))
      (d8PhysicalLensTurnD L.Z₁ ρ q.c₁ q.C₁ jL) (2*d) (d/2) q.S 0,?_⟩
    rw [H.lowerTurn,H.lowerParallel,← H'.2.1,← H'.2.2.1]
    exact H'.2.2.2.2
  obtain ⟨nU,hnU⟩ : ∃ n : ℂ,
      (M (.inl (true,false))).closedSource ∩ (M (.inl (true,true))).closedSource = {n} := by
    have H' := U.turnParallel_native_carriers jU hρ.1 q.c₁_pos hC hSmall hdlo hdhi
      hStopU.2.1 hUS
    refine ⟨cauchyCurveArclengthParam (fun t => U.Z (lensTransition ρ q.c₁ q.C₁ jU t))
      (d8PhysicalLensTurnD U.Z₁ ρ q.c₁ q.C₁ jU) (2*d) (d/2) q.S 0,?_⟩
    rw [H.upperTurn,H.upperParallel,← H'.2.1,← H'.2.2.1]
    exact H'.2.2.2.2
  have hTips : 2*b ≤ ‖A-B‖ := by
    have h := Complex.im_le_norm (A-B)
    rw [Complex.sub_im,hA,hB] at h
    linarith only [h]
  let modelL := L.Z '' modelSupport ρ q.c₁ q.C₁ d stopL jL
  let modelU := U.Z '' modelSupport ρ q.c₁ q.C₁ d stopU jU
  have hModelL (k : Bool) : (M (.inl (false,k))).closedSource ⊆ modelL := by
    cases k
    · rw [H.lowerTurn]
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨w,Or.inl (Or.inr hw),rfl⟩
    · rw [H.lowerParallel]
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨w,Or.inr hw,rfl⟩
  have hModelU (k : Bool) : (M (.inl (true,k))).closedSource ⊆ modelU := by
    cases k
    · rw [H.upperTurn]
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨w,Or.inl (Or.inr hw),rfl⟩
    · rw [H.upperParallel]
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨w,Or.inr hw,rfl⟩
  have hModels : Disjoint modelL modelU := by
    obtain ⟨hPos,hSep⟩ := d8ActualOppositeTips_stoppedModel_gap DU DL jU jL hTips hDepth
      hρ.1 hC hSmall hd hd le_rfl le_rfl hStopU.2.1.le hStopL.2.1.le
      hStopU.1.2.le hStopL.1.2.le
    apply Set.disjoint_left.mpr
    intro z hL hU
    have H' := hSep z hU z hL
    rw [sub_self,norm_zero] at H'
    exact (not_le_of_gt hPos) H'
  let N0 : Set ℂ := {nL,nU}
  let N1 : Set ℂ := {graphPoint gL lL,graphPoint gU u₁}
  let N2 := D8StoppedLipLabelCarriers.middleSeamNodes c rL u₀
  let N := (N0 ∪ N1) ∪ N2
  have hN0 : N0.Finite := (finite_singleton _).insert _
  have hN1 : N1.Finite := (finite_singleton _).insert _
  have hN2 : N2.Finite := D8StoppedLipLabelCarriers.middleSeamNodes_finite c rL u₀
  refine ⟨N,(hN0.union hN1).union hN2,?_⟩
  have hLT' {z : ℂ}
      (hz : z ∈ (M (.inl (false,false))).closedSource ∩ (M (.inl (false,true))).closedSource) :
      z ∈ N := by
    rw [hnL] at hz
    exact Or.inl (Or.inl (Or.inl hz))
  have hUT' {z : ℂ}
      (hz : z ∈ (M (.inl (true,false))).closedSource ∩ (M (.inl (true,true))).closedSource) :
      z ∈ N := by
    rw [hnU] at hz
    exact Or.inl (Or.inl (Or.inr hz))
  have hRadMid (tip k : Bool) {z : ℂ}
      (hz : z ∈ (M (.inl (tip,k))).closedSource ∩ mid) : z ∈ N := by
    cases tip <;> cases k
    · exact (Set.disjoint_left.mp hLT hz.1 hz.2).elim
    · rw [hLP] at hz
      exact Or.inl (Or.inr (Or.inl hz))
    · exact (Set.disjoint_left.mp hUT hz.1 hz.2).elim
    · rw [hUP] at hz
      exact Or.inl (Or.inr (Or.inr hz))
  intro i j hij z hz
  rcases i with ⟨tip,i⟩|i <;> rcases j with ⟨opp,j⟩|j
  · cases tip <;> cases opp
    · cases i <;> cases j
      · exact (hij rfl).elim
      · exact hLT' hz
      · exact hLT' ⟨hz.2,hz.1⟩
      · exact (hij rfl).elim
    · exact (Set.disjoint_left.mp hModels (hModelL i hz.1) (hModelU j hz.2)).elim
    · exact (Set.disjoint_left.mp hModels (hModelL j hz.2) (hModelU i hz.1)).elim
    · cases i <;> cases j
      · exact (hij rfl).elim
      · exact hUT' hz
      · exact hUT' ⟨hz.2,hz.1⟩
      · exact (hij rfl).elim
  · exact hRadMid tip i ⟨hz.1,mem_iUnion_of_mem j hz.2⟩
  · exact hRadMid opp j ⟨hz.2,mem_iUnion_of_mem i hz.1⟩
  · have hn : i ≠ j := fun e => hij (congrArg Sum.inr e)
    exact Or.inr (H.middle_closed_inter_subset_nodes G hn hz)

end Nuttall.DeficitI
