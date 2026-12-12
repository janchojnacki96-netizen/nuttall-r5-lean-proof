import Nuttall.DeficitICauchyActualIndexedParallelMiddleContacts
import Nuttall.DeficitICauchyActualRayAddedDisjoint
import Nuttall.DeficitICauchyActualRayMiddleOppositeModel

/-! Every exact indexed continuation parent is disjoint from the
two original outward ray sources. The pair table uses the actual
same-tip projective gap, opposite endpoint height, or common
middle height band as appropriate. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensActualEndpointSupport

namespace Nuttall.DeficitI

theorem d8ActualStoppedLip_rays_disjoint_continuations
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ}
    {ρ dhi dlo b δ stopL stopU lL rL u₀ u₁ : ℝ} {gL c gU : ℝ → ℝ}
    {M : D8StoppedLipParent → CauchyAnalyticSource} (right : Bool)
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip.im = b) (hB : (E false).chart.tip.im = -b)
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinearU : (E true).chart.linear = U.Z₁ 0)
    (hLinearL : (E false).chart.linear = L.Z₁ 0)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hDepth : q.V*q.S ≤ b) (hρ : ρ ∈ Ioc 0 q.ρmax) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁)
    (hBand : Icc lL u₁ ⊆ Icc (-b+δ) (b-δ)) (hδ : 0 ≤ δ)
    (G : D8LipMiddleData gL c gU lL rL u₀ u₁)
    (H : D8StoppedLipLabelCarriers M L.Z U.Z ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (hStopL : stopL ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (hStopU : stopU ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (hCollarL : ((E false).collar (endpointLensUpper false right)).stop = q.C₁*ρ)
    (hCollarU : ((E true).collar (endpointLensUpper true right)).stop = q.C₁*ρ) :
    ∀ tip i, Disjoint ((E tip).analyticSource (.inr none)).closedSource (M i).closedSource := by
  let jL := endpointLensUpper false right
  let jU := endpointLensUpper true right
  let r₁ := ((E false).collar jL).start
  let r₂ := ((E true).collar jU).start
  let f := d8LipMiddleAbscissa rL u₀ gL c gU
  let mid := ⋃ k : Option Bool, (M (.inr k)).closedSource
  let rayL := ((E false).analyticSource (.inr none)).closedSource
  let rayU := ((E true).analyticSource (.inr none)).closedSource
  let ML := L.Z '' modelSupport ρ q.c₁ q.C₁ r₁ stopL jL
  let MU := U.Z '' modelSupport ρ q.c₁ q.C₁ r₂ stopU jU
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hSup : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hLS : stopL ≤ q.S := hStopL.2.trans hSup.le
  have hUS : stopU ≤ q.S := hStopU.2.trans hSup.le
  have hCut : 2*(q.C₁*ρ) ≤ q.S := hStopL.1.trans hLS
  have hMid : mid = graphPoint f '' Icc lL u₁ := H.middle_closedSources_eq_graph G
  have hLJ : Disjoint rayL mid := by
    rw [hMid]
    exact (E false).ray_closed_disjoint_middle_image f (Or.inr ⟨hB,hoL⟩) hBand hδ
  have hUJ : Disjoint rayU mid := by
    rw [hMid]
    exact (E true).ray_closed_disjoint_middle_image f (Or.inl ⟨hA,hoU⟩) hBand hδ
  have hLT : Disjoint rayL (M (.inl (false,false))).closedSource := by
    rw [H.lowerTurn]
    have hc : 2*(q.C₁*(E false).ρ) ≤ q.S := by simpa only [hρL] using hCut
    simpa only [hρL] using (E false).ray_closed_disjoint_transition_image L hLinearL hdhi
      q.c₁_pos hC hSmall jL le_rfl hc
  have hUT : Disjoint rayU (M (.inl (true,false))).closedSource := by
    rw [H.upperTurn]
    have hc : 2*(q.C₁*(E true).ρ) ≤ q.S := by simpa only [hρU] using hCut
    simpa only [hρU] using (E true).ray_closed_disjoint_transition_image U hLinearU hdhi
      q.c₁_pos hC hSmall jU le_rfl hc
  have hLP : Disjoint rayL (M (.inl (false,true))).closedSource := by
    rw [H.lowerParallel]
    simpa only [hρL] using (E false).ray_closed_disjoint_parallel_image L hLinearL
      hdhi q.c₁_pos hC hSmall jL hLS
  have hUP : Disjoint rayU (M (.inl (true,true))).closedSource := by
    rw [H.upperParallel]
    simpa only [hρU] using (E true).ray_closed_disjoint_parallel_image U hLinearU
      hdhi q.c₁_pos hC hSmall jU hUS
  have hr₁ : 0 < r₁ := ((E false).collar jL).start_pos
  have hr₂ : 0 < r₂ := ((E true).collar jU).start_pos
  have hr₁d : r₁ ≤ q.C₁*ρ := by
    have h := ((E false).collar jL).regular.ordered
    rwa [hCollarL] at h
  have hr₂d : r₂ ≤ q.C₁*ρ := by
    have h := ((E true).collar jU).regular.ordered
    rwa [hCollarU] at h
  have hOppL : Disjoint rayL MU := by
    have hs : stopU ∈ Icc (2*(q.C₁*(E false).ρ)) q.upper := by simpa only [hρL] using hStopU
    have hr : r₂ ≤ q.C₁*(E false).ρ := by simpa only [hρL] using hr₂d
    simpa only [hρL] using (E false).ray_closed_disjoint_opposite_model DU jU
      (Or.inr ⟨hB,hoL,hA⟩) hDepth hSmall hr₂ hr hs
  have hOppU : Disjoint rayU ML := by
    have hs : stopL ∈ Icc (2*(q.C₁*(E true).ρ)) q.upper := by simpa only [hρU] using hStopL
    have hr : r₁ ≤ q.C₁*(E true).ρ := by simpa only [hρU] using hr₁d
    simpa only [hρU] using (E true).ray_closed_disjoint_opposite_model DL jL
      (Or.inl ⟨hA,hoU,hB⟩) hDepth hSmall hr₁ hr hs
  have hML (k : Bool) : (M (.inl (false,k))).closedSource ⊆ ML := by
    cases k
    · rw [H.lowerTurn]
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨w,Or.inl (Or.inr hw),rfl⟩
    · rw [H.lowerParallel]
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨w,Or.inr hw,rfl⟩
  have hMU (k : Bool) : (M (.inl (true,k))).closedSource ⊆ MU := by
    cases k
    · rw [H.upperTurn]
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨w,Or.inl (Or.inr hw),rfl⟩
    · rw [H.upperParallel]
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨w,Or.inr hw,rfl⟩
  intro tip k
  cases tip <;> rcases k with ⟨opp,k⟩|k
  · cases opp
    · cases k
      · exact hLT
      · exact hLP
    · exact hOppL.mono Subset.rfl (hMU k)
  · exact hLJ.mono Subset.rfl (fun _ h => mem_iUnion_of_mem k h)
  · cases opp
    · exact hOppU.mono Subset.rfl (hML k)
    · cases k
      · exact hUT
      · exact hUP
  · exact hUJ.mono Subset.rfl (fun _ h => mem_iUnion_of_mem k h)

end Nuttall.DeficitI
