import Nuttall.DeficitIActualTurnFiniteParameterEventMarks
import Nuttall.DeficitICauchyPhysicalFiniteCriticalArcGraphCover
import Nuttall.DeficitICauchyPhysicalHeightBandActivePieces
import Nuttall.DeficitICauchySameParentGapDisjoint
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Nuttall.DeficitI
open Complex Set Metric LensEndpointAngles LensCommonCollar
open scoped Interval
noncomputable section

set_option maxHeartbeats 2600000 in
/-- Literal bounded turn contribution to the complete regular-band
fibre. The active list retains *every* adjacent radial gap spanning
the band, including several on the same native parent. The event
heights automatically include both physical joins and all tangencies. -/
theorem actual_native_turn_complete_active_height_gaps
    {q : LensCommonCollar.Scales} {B : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {sgn : ℝ}
    (D : LensCommonCollar.Chart q B F FPrime FSecond Z ZPrime sgn)
    (side : Bool) {ρ : ℝ} (hρ : 0<ρ) (hsmall : 2*q.c₁ ≤ q.C₁)
    (hCap : 2*(q.C₁*ρ)<q.S) {levels : Set ℝ} (hLevels : levels.Finite)
    {lo hi anchor : ℝ} (hAnchor : anchor∈Ioo lo hi) :
    let a := q.C₁*ρ
    let b := 2*a
    let P := fun t : ℝ => Z (lensTransition ρ q.c₁ q.C₁ side t)
    let H := fun t => (P t).im
    let K := Icc a b ∩ (deriv H) ⁻¹' {0}
    let Events := levels ∪ H '' (({a,b}:Set ℝ) ∪ K)
    Disjoint (Ioo lo hi) Events →
    ∃ S : Finset ℝ, ∃ Act : Finset (ℝ×ℝ),
      a∈S ∧ b∈S ∧
      (∀ g, g∈Act ↔ g.1∈S ∧ g.2∈S ∧ g.1<g.2 ∧
        Disjoint (Ioo g.1 g.2) (S:Set ℝ) ∧ anchor∈uIcc (H g.1) (H g.2)) ∧
      (∀ g∈Act,
        Ioo lo hi ⊆ Ioo (min (H g.1) (H g.2)) (max (H g.1) (H g.2))) ∧
      (∀ z∈P '' Icc a b, z.im∈Ioo lo hi →
        ∃! g : ℝ×ℝ, g∈Act ∧ z∈P '' Ioo g.1 g.2) := by
  intro a b P H K Events hGap
  classical
  have hc : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  have hp : 0<a := mul_pos hc hρ
  have hab : a<b := by dsimp only [b]; linarith only [hp]
  have hCrit : K.Finite := actual_physical_turn_finite_height_critical D side hρ hsmall hCap
  have hPair : ({a,b}:Set ℝ).Finite := (finite_singleton b).insert a
  have hEF : Events.Finite := hLevels.union ((hPair.union hCrit).image H)
  let Marks := ({a,b}:Set ℝ) ∪ (Icc a b ∩ ((deriv H) ⁻¹' {0} ∪ H ⁻¹' Events))
  have hMF : Marks.Finite :=
    actual_physical_turn_finite_parameter_event_marks D side hρ hsmall hCap hEF
  let S := hMF.toFinset
  have hSa : a∈S := hMF.mem_toFinset.mpr (Or.inl (by simp))
  have hSb : b∈S := hMF.mem_toFinset.mpr (Or.inl (by simp))
  have hSJ (t : ℝ) (ht : t∈S) : t∈Icc a b := by
    rcases hMF.mem_toFinset.mp ht with ht|ht
    · simp only [mem_insert_iff,mem_singleton_iff] at ht
      rcases ht with rfl|rfl
      · exact ⟨le_rfl,hab.le⟩
      · exact ⟨hab.le,le_rfl⟩
    · exact ht.1
  have hSE (t : ℝ) (ht : t∈S) : H t∈Events := by
    rcases hMF.mem_toFinset.mp ht with ht|⟨ht,ht'|ht'⟩
    · exact Or.inr (mem_image_of_mem _ (Or.inl ht))
    · exact Or.inr (mem_image_of_mem _ (Or.inr ⟨ht,ht'⟩))
    · exact ht'
  have hNorm (t : ℝ) (ht : t∈Icc a b) : ‖lensTransition ρ q.c₁ q.C₁ side t‖=t :=
    lensPoint_norm t side _ (hp.le.trans ht.1)
  have hMod (t : ℝ) (ht : t∈Icc a b) :
      lensTransition ρ q.c₁ q.C₁ side t∈closedBall (0:ℂ) q.S := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hNorm t ht] using ht.2.trans hCap.le
  have hInj : InjOn P (Icc a b) := by
    intro u hu v hv he
    have h := congrArg F he
    change F (Z (lensTransition ρ q.c₁ q.C₁ side u)) =
      F (Z (lensTransition ρ q.c₁ q.C₁ side v)) at h
    rw [D.right _ (hMod u hu),D.right _ (hMod v hv)] at h
    exact (hNorm u hu).symm.trans ((congrArg norm h).trans (hNorm v hv))
  let G := (S.product S).filter (fun g => g.1<g.2 ∧ Disjoint (Ioo g.1 g.2) (S:Set ℝ))
  let low := fun g : (G : Set (ℝ×ℝ)) => min (H g.1.1) (H g.1.2)
  let high := fun g : (G : Set (ℝ×ℝ)) => max (H g.1.1) (H g.1.2)
  have hG (g : ℝ×ℝ) : g∈G ↔ g.1∈S ∧ g.2∈S ∧ g.1<g.2 ∧
      Disjoint (Ioo g.1 g.2) (S:Set ℝ) := by simp [G,and_assoc]
  have hLo (g : (G : Set (ℝ×ℝ))) : low g∈Events := by
    have hg := (hG g.1).mp g.2
    change min (H g.1.1) (H g.1.2)∈Events
    rcases le_total (H g.1.1) (H g.1.2) with h|h
    · simpa only [min_eq_left h] using hSE _ hg.1
    · simpa only [min_eq_right h] using hSE _ hg.2.1
  have hHi (g : (G : Set (ℝ×ℝ))) : high g∈Events := by
    have hg := (hG g.1).mp g.2
    change max (H g.1.1) (H g.1.2)∈Events
    rcases le_total (H g.1.1) (H g.1.2) with h|h
    · simpa only [max_eq_right h] using hSE _ hg.2.1
    · simpa only [max_eq_left h] using hSE _ hg.1
  obtain ⟨A,hA⟩ := physical_height_band_constant_active_pieces low high hLo hHi hAnchor hGap
  let Act := G.filter (fun g => anchor∈uIcc (H g.1) (H g.2))
  have hAct (g : ℝ×ℝ) : g∈Act ↔
      (g∈G ∧ anchor∈uIcc (H g.1) (H g.2)) := Finset.mem_filter
  have hActA (g : (G : Set (ℝ×ℝ))) : g.1∈Act ↔ g∈A := by
    rw [hAct]
    constructor
    · exact fun h => (hA anchor hAnchor g).1.mpr h.2
    · exact fun h => ⟨g.2,(hA anchor hAnchor g).1.mp h⟩
  refine ⟨S,Act,hSa,hSb,?_,?_,?_⟩
  · intro g
    rw [hAct,hG]
    simp only [and_assoc]
  · intro g hg y hy
    let gg : (G : Set (ℝ×ℝ)) := ⟨g,((hAct g).mp hg).1⟩
    exact (hA y hy gg).2 ((hActA gg).mp hg)
  · intro z hz hY
    obtain ⟨t,ht,rfl⟩ := hz
    have hNot : t∉S := fun ht' => Set.disjoint_left.mp hGap hY (hSE t ht')
    have ht' : t∈Ioo a b :=
      ⟨lt_of_le_of_ne ht.1 (fun he => hNot (he ▸ hSa)),
        lt_of_le_of_ne ht.2 (fun he => hNot (he.symm ▸ hSb))⟩
    obtain ⟨l,r,hl,hr,htG,hCut⟩ := physical_finite_events_adjacent_gap S hSa hSb ht' hNot
    let g : ℝ×ℝ := (l,r)
    have hGG : g∈G := (hG g).mpr ⟨hl,hr,htG.1.trans htG.2,hCut⟩
    let gg : (G : Set (ℝ×ℝ)) := ⟨g,hGG⟩
    have hPC : ContinuousOn P (Icc l r) := by
      intro s hs
      have hJ := Icc_subset_Icc (hSJ l hl).1 (hSJ r hr).2 hs
      have hT : LensTransitionRange ρ q.c₁ q.C₁ s :=
        ⟨hρ,q.c₁_pos,hc,hsmall,hJ.1,hJ.2⟩
      exact (((D.inverse _ (hMod s hJ)).1.continuousAt).comp
        (lensTransition_jet hT side).1.continuousAt).continuousWithinAt
    have hC : 0<q.C₁ := hc
    let w := fun s : ℝ => ZPrime (lensTransition ρ q.c₁ q.C₁ side s) *
      lensTransitionD ρ q.c₁ q.C₁ side s
    have hJet (s : ℝ) (hs : s∈Icc l r) : HasDerivAt P (w s) s := by
      have hJ := Icc_subset_Icc (hSJ l hl).1 (hSJ r hr).2 hs
      have hT : LensTransitionRange ρ q.c₁ q.C₁ s :=
        ⟨hρ,q.c₁_pos,hC,hsmall,hJ.1,hJ.2⟩
      simpa only [P,w,Function.comp_def,smul_eq_mul,mul_comm] using
        ((D.inverse _ (hMod s hJ)).1.scomp s (lensTransition_jet hT side).1)
    have hDer (s : ℝ) (hs : s∈Icc l r) : deriv H s=(w s).im := by
      have hJ : HasDerivAt H (w s).im s := by
        simpa only [H,Function.comp_def,Complex.imCLM_apply] using
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hJet s hs)
      exact hJ.deriv
    have hDiff : DifferentiableOn ℂ Z (ball (0:ℂ) q.S) :=
      fun v hv => ((D.inverse v (ball_subset_closedBall hv)).1).differentiableAt.differentiableWithinAt
    have hZA : AnalyticOnNhd ℂ Z (ball (0:ℂ) q.S) :=
      hDiff.analyticOnNhd isOpen_ball
    have hZC : ContinuousOn ZPrime (ball (0:ℂ) q.S) := by
      apply hZA.deriv.continuousOn.congr
      intro v hv
      exact ((D.inverse v (ball_subset_closedBall hv)).1).deriv.symm
    have hW (s : ℝ) (hs : s∈Icc l r) : ContinuousWithinAt w (Icc l r) s := by
      have hJ := Icc_subset_Icc (hSJ l hl).1 (hSJ r hr).2 hs
      have hT : LensTransitionRange ρ q.c₁ q.C₁ s :=
        ⟨hρ,q.c₁_pos,hC,hsmall,hJ.1,hJ.2⟩
      have hM : lensTransition ρ q.c₁ q.C₁ side s∈ball (0:ℂ) q.S := by
        simpa only [Metric.mem_ball,dist_zero_right,hNorm s hJ] using hJ.2.trans_lt hCap
      have hAt : ContinuousAt ZPrime (lensTransition ρ q.c₁ q.C₁ side s) :=
        hZC.continuousAt (isOpen_ball.mem_nhds hM)
      have hLeft : ContinuousAt (ZPrime ∘ lensTransition ρ q.c₁ q.C₁ side) s :=
        hAt.comp (lensTransition_jet hT side).1.continuousAt
      exact (hLeft.mul (lensTransition_jet hT side).2.continuousAt).continuousWithinAt
    have hDC : ContinuousOn (deriv H) (Ioo l r) := by
      have hIm : ContinuousOn (fun s : ℝ => (w s).im) (Icc l r) :=
        Complex.continuous_im.comp_continuousOn hW
      apply (hIm.mono Ioo_subset_Icc_self).congr
      intro s hs
      exact hDer s (Ioo_subset_Icc_self hs)
    have hNo (s : ℝ) (hs : s∈Ioo l r) : deriv H s≠0 := by
      intro he
      exact Set.disjoint_left.mp hCut hs (hMF.mem_toFinset.mpr
        (Or.inr ⟨Icc_subset_Icc (hSJ l hl).1 (hSJ r hr).2 (Ioo_subset_Icc_self hs),Or.inl he⟩))
    have hHmono := strict_height_on_each_critical_gap
      (Complex.continuous_im.comp_continuousOn hPC) hDC hNo
    obtain ⟨inv,_,_,hL,_⟩ := physical_monotone_height_piece_graph
      (htG.1.trans htG.2).le hPC hHmono
    have hT : H t∈uIcc (H l) (H r) := (hL t (Ioo_subset_Icc_self htG)).1
    have hgAct : g∈Act := (hActA gg).mpr ((hA (H t) hY gg).1.mpr hT)
    refine ⟨g,⟨hgAct,mem_image_of_mem _ htG⟩,?_⟩
    intro g' hg'
    obtain ⟨t',htG',hEq⟩ := hg'.2
    have hgS := (hG g').mp ((hAct g').mp hg'.1).1
    have htJ' := Icc_subset_Icc (hSJ _ hgS.1).1 (hSJ _ hgS.2.1).2
      (Ioo_subset_Icc_self htG')
    have htEq := hInj htJ' ht hEq
    by_contra hne
    have hDisj := physical_adjacent_parameter_gaps_disjoint
      hgS.1 hgS.2.1 hl hr hgS.2.2.2 hCut hne
    exact Set.disjoint_left.mp hDisj htG' (htEq.symm ▸ htG)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_turn_complete_active_height_gaps
