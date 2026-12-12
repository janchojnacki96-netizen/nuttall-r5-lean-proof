import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitICauchyPhysicalFiniteCriticalArcGraphCover
import Nuttall.DeficitICauchyPhysicalHeightBandActivePieces
import Nuttall.DeficitICauchyPhysicalHeightGraphStrictJets
import Nuttall.DeficitICauchySameParentGapDisjoint
import Nuttall.DeficitIActualNativeCircleHeightEventMarks

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation
open scoped Interval
noncomputable section

set_option maxHeartbeats 3500000 in
/-- Actual bounded native arclength source as rows of a regular
physical height band. The input jets are those of the genuine
source point/tangent via their true unpadded chart; native arclength, original support and every
same-parent crossing are retained. The event schedule only removes
finitely many preimages and places every stationary height in H. -/
theorem actual_bounded_native_source_height_band_rows_with_fragments
    (A₀ : CauchyAnalyticSource) {a b lo hi anchor : ℝ} (hab : a≤b)
    (hSupp : A₀.support=Icc a b)
    (hInj : InjOn A₀.point A₀.support)
    (P V γ₂ : ℝ→ℂ)
    (hPoint : EqOn P A₀.point (Icc a b)) (hVelocity : EqOn V A₀.tangent (Icc a b))
    (hJet0 : ∀ t∈Icc a b, HasDerivAt P (V t) t)
    (hJet1 : ∀ t∈Ioo a b, HasDerivAt V (γ₂ t) t)
    (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ} (hGap : Disjoint (Ioo lo hi) H) :
    let γ := P
    let h := fun t : ℝ => (γ t).im
    let J := Icc a b
    (J ∩ h ⁻¹' H).Finite →
    h a∈H → h b∈H →
    (∀ t∈Ioo a b, (A₀.tangent t).im=0→h t∈H) →
    ∃ rows : D8HeightBandArcRows A₀.closedSource lo hi,
      ∀ i : Fin rows.count, ∃ (l r : ℝ) (inv : ℝ → ℝ),
        a ≤ l ∧ l < r ∧ r ≤ b ∧ h l ∈ H ∧ h r ∈ H ∧
        Disjoint (Ioo l r) (h ⁻¹' H) ∧
        (StrictMonoOn h (Icc l r) ∨ StrictAntiOn h (Icc l r)) ∧
        ∀ y ∈ Ioo lo hi,
          inv y ∈ Ioo l r ∧ h (inv y) = y ∧
          A₀.point (inv y) = cartPoint (rows.X i y) y ∧
          rows.X₁ i y = (A₀.tangent (inv y)).re / (A₀.tangent (inv y)).im ∧
          (A₀.tangent (inv y)).im ≠ 0 ∧
          HasDerivAt inv ((A₀.tangent (inv y)).im)⁻¹ y := by
  intro γ h J hMF hFirst hLast hStat
  classical
  have hC : ContinuousOn γ J := fun t ht => (hJet0 t ht).continuousAt.continuousWithinAt
  have hClosed : A₀.closedSource=γ '' J := by
    rw [CauchyAnalyticSource.closedSource,hSupp,←Set.image_congr hPoint]
    exact (isCompact_Icc.image_of_continuousOn hC).isClosed.closure_eq
  have hInjJ : InjOn γ J := by
    intro u hu v hv huv
    have hu' : u∈A₀.support := by rw [hSupp]; exact hu
    have hv' : v∈A₀.support := by rw [hSupp]; exact hv
    apply hInj hu' hv'
    exact (hPoint hu).symm.trans (huv.trans (hPoint hv))
  let S := hMF.toFinset
  have hSa : a∈S := hMF.mem_toFinset.mpr ⟨⟨le_rfl,hab⟩,hFirst⟩
  have hSb : b∈S := hMF.mem_toFinset.mpr ⟨⟨hab,le_rfl⟩,hLast⟩
  have hSJ (t : ℝ) (ht : t∈S) : t∈J := (hMF.mem_toFinset.mp ht).1
  have hSE (t : ℝ) (ht : t∈S) : h t∈H := (hMF.mem_toFinset.mp ht).2
  let G := (S.product S).filter (fun g => g.1 < g.2 ∧ Disjoint (Ioo g.1 g.2) (S:Set ℝ))
  let low := fun g : (G : Set (ℝ×ℝ)) => min (h g.1.1) (h g.1.2)
  let high := fun g : (G : Set (ℝ×ℝ)) => max (h g.1.1) (h g.1.2)
  have hG (g : ℝ×ℝ) : g∈G ↔ g.1∈S ∧ g.2∈S ∧ g.1<g.2 ∧
      Disjoint (Ioo g.1 g.2) (S:Set ℝ) := by simp [G,and_assoc]
  have hLow (g : (G:Set (ℝ×ℝ))) : low g∈H := by
    have hg := (hG g.1).mp g.2
    change min (h g.1.1) (h g.1.2)∈H
    rcases le_total (h g.1.1) (h g.1.2) with hh|hh
    · simpa only [min_eq_left hh] using hSE _ hg.1
    · simpa only [min_eq_right hh] using hSE _ hg.2.1
  have hHigh (g : (G:Set (ℝ×ℝ))) : high g∈H := by
    have hg := (hG g.1).mp g.2
    change max (h g.1.1) (h g.1.2)∈H
    rcases le_total (h g.1.1) (h g.1.2) with hh|hh
    · simpa only [max_eq_right hh] using hSE _ hg.2.1
    · simpa only [max_eq_left hh] using hSE _ hg.1
  obtain ⟨B,hB⟩ := physical_height_band_constant_active_pieces low high hLow hHigh hAnchor hGap
  let A := G.filter (fun g => anchor∈uIcc (h g.1) (h g.2))
  have hAct (g : ℝ×ℝ) : g∈A ↔ (g∈G ∧ anchor∈uIcc (h g.1) (h g.2)) := Finset.mem_filter
  have hActB (g : (G:Set (ℝ×ℝ))) : g.1∈A ↔ g∈B := by
    rw [hAct]
    constructor
    · exact fun hg => (hB anchor hAnchor g).1.mpr hg.2
    · exact fun hg => ⟨g.2,(hB anchor hAnchor g).1.mp hg⟩
  have hSub (g : ℝ×ℝ) (hg : g∈G) : Icc g.1 g.2⊆J :=
    Icc_subset_Icc (hSJ _ ((hG g).mp hg).1).1 (hSJ _ ((hG g).mp hg).2.1).2
  have hSubOpen (g : ℝ×ℝ) (hg : g∈G) : Ioo g.1 g.2⊆Ioo a b :=
    Ioo_subset_Ioo (hSJ _ ((hG g).mp hg).1).1 (hSJ _ ((hG g).mp hg).2.1).2
  have hNo (g : ℝ×ℝ) (hg : g∈G) (s : ℝ) (hs : s∈Ioo g.1 g.2) : (V s).im≠0 := by
    intro he
    have hsJ := hSub g hg (Ioo_subset_Icc_self hs)
    exact Set.disjoint_left.mp ((hG g).mp hg).2.2.2 hs
      (hMF.mem_toFinset.mpr ⟨hsJ,hStat s (hSubOpen g hg hs) (by rw [←hVelocity hsJ]; exact he)⟩)
  have hIm (s : ℝ) (hs : s∈J) : HasDerivAt h (V s).im s := by
    simpa only [h,γ,Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hJet0 s hs)
  have hDirection (g : ℝ×ℝ) (hg : g∈G) :=
      strict_height_on_each_critical_gap
        (Complex.continuous_im.comp_continuousOn (hC.mono (hSub g hg)))
        (by
          have hD : ContinuousOn (fun s => (V s).im) (Ioo g.1 g.2) :=
            Complex.continuous_im.comp_continuousOn (fun s hs =>
              (hJet1 s (hSubOpen g hg hs)).continuousAt.continuousWithinAt)
          exact hD.congr (fun s hs => (hIm s (hSub g hg (Ioo_subset_Icc_self hs))).deriv))
        (fun t ht => by
          change deriv h t ≠ 0
          rw [(hIm t (hSub g hg (Ioo_subset_Icc_self ht))).deriv]
          exact hNo g hg t ht)
  have hGraphData (g : ℝ×ℝ) (hg : g∈G) :=
    physical_monotone_height_piece_graph ((hG g).mp hg).2.2.1.le (hC.mono (hSub g hg))
      (hDirection g hg)
  have hA (g : ℝ×ℝ) (hg : g∈A) : Icc g.1 g.2⊆J ∧
      ∃ x x₁ x₂ inv : ℝ→ℝ,
        (∀ y∈Ioo lo hi, HasDerivAt x (x₁ y) y ∧ HasDerivAt x₁ (x₂ y) y) ∧
        (∀ z : ℂ, z.im∈Ioo lo hi → (z∈γ '' Ioo g.1 g.2 ↔ z.re=x z.im)) ∧
        (∀ y ∈ Ioo lo hi, inv y ∈ Ioo g.1 g.2 ∧ h (inv y) = y ∧
          A₀.point (inv y) = cartPoint (x y) y ∧
          x₁ y = (A₀.tangent (inv y)).re / (A₀.tangent (inv y)).im ∧
          (A₀.tangent (inv y)).im ≠ 0 ∧
          HasDerivAt inv ((A₀.tangent (inv y)).im)⁻¹ y) := by
    have hgG := ((hAct g).mp hg).1
    let k : (G:Set (ℝ×ℝ)) := ⟨g,hgG⟩
    have hActB' := (hActB k).mp hg
    obtain ⟨inv,hInv,hR,hBack,_⟩ := hGraphData g hgG
    let x := fun y => (γ (inv y)).re
    let x₁ := fun y => (V (inv y)).re/(V (inv y)).im
    let x₂ := fun y =>
      ((γ₂ (inv y)).re*(V (inv y)).im -
        (V (inv y)).re*(γ₂ (inv y)).im)/((V (inv y)).im)^3
    refine ⟨hSub g hgG,x,x₁,x₂,inv,?_,?_,?_⟩
    · intro y hy
      have yy := (hB y hy k).2 hActB'
      exact (physical_monotone_height_graph_strict_interior_jet hInv hR
        (fun t ht => hJet0 t (hSub g hgG (Ioo_subset_Icc_self ht)))
        (fun t ht => hJet1 t (hSubOpen g hgG ht)) (hNo g hgG) yy).2
    · intro z hz
      have hz' := (hB z.im hz k).2 hActB'
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact congrArg (fun t => (γ t).re) (hBack u (Ioo_subset_Icc_self hu)).2.symm
      · intro hx
        have hz'' : z.im ∈ uIcc (h g.1) (h g.2) := Ioo_subset_Icc_self hz'
        have hinv := hR z.im hz''
        have hu : inv z.im∈Ioo g.1 g.2 := by
          refine ⟨lt_of_le_of_ne hinv.1.1 ?_,lt_of_le_of_ne hinv.1.2 ?_⟩
          · intro he
            have hs : h g.1=z.im := by rw [he]; exact hinv.2
            rcases le_total (h g.1) (h g.2) with hle|hle
            · have hh : min (h g.1) (h g.2) < z.im := hz'.1
              rw [min_eq_left hle,hs] at hh
              exact (lt_irrefl _) hh
            · have hh : z.im < max (h g.1) (h g.2) := hz'.2
              rw [max_eq_left hle,hs] at hh
              exact (lt_irrefl _) hh
          · intro he
            have hs : h g.2=z.im := by rw [←he]; exact hinv.2
            rcases le_total (h g.1) (h g.2) with hle|hle
            · have hh : z.im < max (h g.1) (h g.2) := hz'.2
              rw [max_eq_right hle,hs] at hh
              exact (lt_irrefl _) hh
            · have hh : min (h g.1) (h g.2) < z.im := hz'.1
              rw [min_eq_right hle,hs] at hh
              exact (lt_irrefl _) hh
        exact ⟨inv z.im,hu,Complex.ext hx.symm hinv.2⟩
    · intro y hy
      have yy : y ∈ Ioo (min (h g.1) (h g.2)) (max (h g.1) (h g.2)) :=
        (hB y hy k).2 hActB'
      obtain ⟨hinv,he⟩ := hR y (Ioo_subset_Icc_self yy)
      have hu : inv y ∈ Ioo g.1 g.2 := by
        constructor
        · refine lt_of_le_of_ne hinv.1 (fun e => ?_)
          have h0 : h g.1 = y := by rw [e]; exact he
          rcases le_total (h g.1) (h g.2) with hc|hc
          · have hBound : min (h g.1) (h g.2) < y := yy.1
            rw [min_eq_left hc,h0] at hBound
            exact (lt_irrefl y) hBound
          · have hBound : y < max (h g.1) (h g.2) := yy.2
            rw [max_eq_left hc,h0] at hBound
            exact (lt_irrefl y) hBound
        · refine lt_of_le_of_ne hinv.2 (fun e => ?_)
          have h0 : h g.2 = y := by rw [←e]; exact he
          rcases le_total (h g.1) (h g.2) with hc|hc
          · have hBound : y < max (h g.1) (h g.2) := yy.2
            rw [max_eq_right hc,h0] at hBound
            exact (lt_irrefl y) hBound
          · have hBound : min (h g.1) (h g.2) < y := yy.1
            rw [min_eq_right hc,h0] at hBound
            exact (lt_irrefl y) hBound
      have huJ := hSub g hgG (Ioo_subset_Icc_self hu)
      have hp : A₀.point (inv y) = γ (inv y) := (hPoint huJ).symm
      have hv : A₀.tangent (inv y) = V (inv y) := (hVelocity huJ).symm
      refine ⟨hu,he,hp.trans ?_,?_,?_,?_⟩
      · exact Complex.ext (by rw [cartPoint_re] <;> rfl) (by rw [cartPoint_im]; exact he)
      · rw [hv]
      · rw [hv]
        exact hNo g hgG (inv y) hu
      · rw [hv]
        exact (physical_monotone_height_graph_strict_interior_jet hInv hR
          (fun t ht => hJet0 t (hSub g hgG (Ioo_subset_Icc_self ht)))
          (fun t ht => hJet1 t (hSubOpen g hgG ht)) (hNo g hgG) yy).1
  have hCover (z : ℂ) (hz : z∈A₀.closedSource) (hY : z.im∈Ioo lo hi) :
      ∃! g : ℝ×ℝ, g∈A ∧ z∈γ '' Ioo g.1 g.2 := by
    rw [hClosed] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    have hNot : t∉S := fun ht' => Set.disjoint_left.mp hGap hY (hSE t ht')
    have ht' : t∈Ioo a b :=
      ⟨lt_of_le_of_ne ht.1 (fun he => hNot (he ▸ hSa)),
        lt_of_le_of_ne ht.2 (fun he => hNot (he.symm ▸ hSb))⟩
    obtain ⟨l,r,hl,hr,htG,hCutG⟩ := physical_finite_events_adjacent_gap S hSa hSb ht' hNot
    let g : ℝ×ℝ := (l,r)
    have hgG : g∈G := (hG g).mpr ⟨hl,hr,htG.1.trans htG.2,hCutG⟩
    let gg : (G:Set (ℝ×ℝ)) := ⟨g,hgG⟩
    obtain ⟨_,_,_,hBack,_⟩ := hGraphData g hgG
    have hT : h t∈uIcc (h l) (h r) := (hBack t (Ioo_subset_Icc_self htG)).1
    have hgAct : g∈A := (hActB gg).mpr ((hB (h t) hY gg).1.mpr hT)
    refine ⟨g,⟨hgAct,mem_image_of_mem _ htG⟩,?_⟩
    intro g' hg'
    obtain ⟨t',htG',hEq⟩ := hg'.2
    have hgS := (hG g').mp ((hAct g').mp hg'.1).1
    have htJ' := hSub g' ((hAct g').mp hg'.1).1 (Ioo_subset_Icc_self htG')
    have htEq := hInjJ htJ' ht hEq
    by_contra hne
    have hDisj := physical_adjacent_parameter_gaps_disjoint
      hgS.1 hgS.2.1 hl hr hgS.2.2.2 hCutG hne
    exact Set.disjoint_left.mp hDisj htG' (htEq.symm ▸ htG)
  have hCollect (g : ↥A) := (hA g.1 g.2).2
  choose X X₁ X₂ Inv hBoth using hCollect
  let m := Fintype.card ↥A
  let take : Fin m ≃ ↥A := (Fintype.equivFin ↥A).symm
  let rows : D8HeightBandArcRows A₀.closedSource lo hi := {
    count := m
    X := fun i => X (take i)
    X₁ := fun i => X₁ (take i)
    X₂ := fun i => X₂ (take i)
    jet := by
      intro i y hy
      exact (hBoth (take i)).1 y hy
    point := by
      intro i y hy
      let z := cartPoint (X (take i) y) y
      have hz : z.im=y := cartPoint_im _ _
      have hp : z.re=X (take i) z.im := by rw [hz]; exact cartPoint_re _ _
      have hMem := ((hBoth (take i)).2.1 z (by rw [hz]; exact hy)).mpr hp
      rw [hClosed]
      exact (Set.image_mono (Ioo_subset_Icc_self.trans (hA _ (take i).2).1)) hMem
    complete := by
      intro z hz hy
      obtain ⟨g,⟨hg,hG⟩,hUni⟩ := hCover z hz hy
      let i := take.symm ⟨g,hg⟩
      have hi : z.re=X (take i) z.im := by
        rw [take.apply_symm_apply]
        exact ((hBoth ⟨g,hg⟩).2.1 z hy).mp hG
      refine ⟨i,hi,?_⟩
      intro k hk
      apply take.injective
      apply Subtype.ext
      change (take k).1 = (take (take.symm ⟨g,hg⟩)).1
      rw [take.apply_symm_apply]
      exact hUni (take k).1 ⟨(take k).2,((hBoth (take k)).2.1 z hy).mpr hk⟩
  }
  refine ⟨rows,?_⟩
  · intro i
    let g := take i
    have hg := (hG g.1).mp ((hAct g.1).mp g.2).1
    refine ⟨g.1.1,g.1.2,Inv g,(hSJ _ hg.1).1,hg.2.2.1,
      (hSJ _ hg.2.1).2,hSE _ hg.1,hSE _ hg.2.1,?_,hDirection g.1 ((hAct g.1).mp g.2).1,?_⟩
    · exact Set.disjoint_left.mpr (fun t ht htH =>
        Set.disjoint_left.mp hg.2.2.2 ht
          (hMF.mem_toFinset.mpr ⟨(hSub g.1 ((hAct g.1).mp g.2).1) (Ioo_subset_Icc_self ht),htH⟩))
    · exact (hBoth g).2.2

set_option maxHeartbeats 1500000 in
theorem actual_bounded_native_source_height_band_rows
    (A₀ : CauchyAnalyticSource) {a b lo hi anchor : ℝ} (hab : a≤b)
    (hSupp : A₀.support=Icc a b)
    (hInj : InjOn A₀.point A₀.support)
    (P V γ₂ : ℝ→ℂ)
    (hPoint : EqOn P A₀.point (Icc a b)) (hVelocity : EqOn V A₀.tangent (Icc a b))
    (hJet0 : ∀ t∈Icc a b, HasDerivAt P (V t) t)
    (hJet1 : ∀ t∈Ioo a b, HasDerivAt V (γ₂ t) t)
    (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ} (hGap : Disjoint (Ioo lo hi) H) :
    let γ := P
    let h := fun t : ℝ => (γ t).im
    let J := Icc a b
    (J ∩ h ⁻¹' H).Finite →
    h a∈H → h b∈H →
    (∀ t∈Ioo a b, (A₀.tangent t).im=0→h t∈H) →
    Nonempty (D8HeightBandArcRows A₀.closedSource lo hi) := by
  intro γ height J hFin hFirst hLast hStat
  obtain ⟨rows,_⟩ := actual_bounded_native_source_height_band_rows_with_fragments
    A₀ hab hSupp hInj P V γ₂ hPoint hVelocity hJet0 hJet1 hAnchor hGap hFin hFirst hLast hStat
  exact ⟨rows⟩

/-- The 24 exact finite native circle cells satisfy the bounded-source
receipt at the actual arclength parameter. Both stationary circle
heights and the true cell endpoint heights are calendar entries. -/
theorem actual_native_circle_cell_height_band_rows
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24)
    {lo hi anchor : ℝ} (hAnchor : anchor∈Ioo lo hi)
    {H : Set ℝ} (hH : H.Finite) (hGap : Disjoint (Ioo lo hi) H)
    (hFirst : (E.cellPoint i 0).im∈H) (hLast : (E.cellPoint i (E.cellLen i)).im∈H)
    (hLo : E.chart.tip.im-E.ρ∈H) (hHi : E.chart.tip.im+E.ρ∈H) :
    Nonempty (D8HeightBandArcRows ((E.analyticSource (Sum.inl i)).closedSource) lo hi) := by
  let idx : CauchyLensEndpointPiece := Sum.inl i
  let A₀ := E.analyticSource idx
  let P := E.cellPoint i
  let V := E.cellVel i
  let u := cauchyLensCircleCellRadial E.o E.α E.β i
  let acc := cauchyCirclePatchAcc u E.ρ 1
  let h : ℝ→ℝ := fun x => (P x).im
  have hSupp : A₀.support=Icc 0 (E.cellLen i) := E.analyticSource_support idx
  have hInj : InjOn A₀.point A₀.support := E.analyticSource_injOn_support idx
  have hPoint : EqOn P A₀.point (Icc 0 (E.cellLen i)) :=
    fun _ ht => (E.analyticSource_point idx ht).symm
  have hVel : EqOn V A₀.tangent (Icc 0 (E.cellLen i)) :=
    fun _ ht => (E.analyticSource_tangent idx ht).symm
  have hp (t : ℝ) (_ : t∈Icc 0 (E.cellLen i)) : HasDerivAt P (V t) t :=
    cauchyCirclePatch_hasDerivAt E.ρ_pos E.chart.tip u 1 t
  have hv (t : ℝ) (_ : t∈Ioo 0 (E.cellLen i)) : HasDerivAt V (acc t) t :=
    cauchyCirclePatchVel_hasDerivAt E.ρ u 1 t
  obtain ⟨hFinite,hCrit⟩ := actual_circle_native_finite_parameter_event_marks E i hH
  have hFin : (Icc 0 (E.cellLen i) ∩ h ⁻¹' H).Finite := by
    apply hFinite.subset
    intro t ht
    exact Or.inr ⟨ht.1,Or.inr (Or.inl ht.2)⟩
  apply actual_bounded_native_source_height_band_rows A₀ (E.cellFinite i).length_nonneg
    hSupp hInj P V acc hPoint hVel hp hv hAnchor hGap hFin hFirst hLast
  intro t ht ht₀
  have hT := Ioo_subset_Icc_self ht
  have hY : deriv h t=(V t).im := (actual_circle_native_height_velocity E i t).1
  rw [←hVel hT,←hY] at ht₀
  rcases hCrit t hT ht₀ with he|he
  · exact he.symm ▸ hLo
  · exact he.symm ▸ hHi

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_circle_cell_height_band_rows

#print axioms Nuttall.DeficitI.actual_bounded_native_source_height_band_rows
