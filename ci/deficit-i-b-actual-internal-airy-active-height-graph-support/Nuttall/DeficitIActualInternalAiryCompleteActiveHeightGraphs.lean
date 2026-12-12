import Nuttall.DeficitIActualInternalAirySortedParameterMarks
import Nuttall.DeficitIActualInternalAiryStrictGapHeightGraph
import Nuttall.DeficitICauchyPhysicalHeightBandActivePieces
import Nuttall.DeficitICauchyPhysicalFiniteCriticalArcGraphCover
import Nuttall.DeficitICauchySameParentGapDisjoint

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation LensCommonCollar
open scoped Interval
noncomputable section

set_option maxHeartbeats 3300000 in
/-- Complete active graphs of one actual internal Airy arc over one
event-free physical height slab. The same actual clipped parameter
retains all active crossings (including several on one oblique),
and every row has ordinary first/second jets throughout the slab.
No inverse jet is requested at an event height. -/
theorem actual_internalAiry_complete_active_height_graphs_with_parameter_support
    (E : CauchyLensEndpointAssemblyData) (Q : Scales)
    {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q E.chart.tip F F₁ F₂ D.Z D.Z₁ σ)
    (hZ : E.chart.Z=D.Z) (hRadius : E.chart.R=Q.S)
    (hCut : Q.C₁*E.ρ<Q.S)
    (hSeed : ∀ k : Bool, ∃ t : ℝ, t∈Ioo (-E.chart.R) E.chart.R ∧ (E.chart.velocity k t).im≠0)
    (j : Bool⊕Bool) {e : ℝ} (he : e∈Ioo 0 (Q.C₁*E.ρ))
    {levels : Set ℝ} (hLevels : levels.Finite)
    {lo hi anchor : ℝ} (hAnchor : anchor∈Ioo lo hi) (hGap : Disjoint (Ioo lo hi) levels) :
    let v := actualInternalAiryDirection j
    let γ : ℝ→ℂ := fun t => D.Z (v*(t:ℂ))
    let h : ℝ→ℝ := fun t => (γ t).im
    d8InternalAiryUnitAxis D v Q.C₁ E.ρ=γ '' Icc 0 e →
    h 0∈levels → h e∈levels →
    (∀ t∈Icc 0 e, deriv h t=0→h t∈levels) →
    ∃ A : Finset (ℝ×ℝ),
      (∀ g∈A, Icc g.1 g.2 ⊆ Icc 0 e ∧
        ∃ x x₁ x₂ : ℝ→ℝ,
          (∀ y∈Ioo lo hi, HasDerivAt x (x₁ y) y ∧ HasDerivAt x₁ (x₂ y) y) ∧
          (∀ z : ℂ, z.im∈Ioo lo hi → (z∈γ '' Ioo g.1 g.2 ↔ z.re=x z.im))) ∧
      (∀ z∈d8InternalAiryUnitAxis D v Q.C₁ E.ρ, z.im∈Ioo lo hi →
        ∃! g : ℝ×ℝ, g∈A ∧ z∈γ '' Ioo g.1 g.2) := by
  intro v γ h hAxis hFirst hLast hStat
  classical
  let J : Set ℝ := Icc 0 e
  let Marks : Set ℝ := J ∩ h ⁻¹' levels
  obtain ⟨n,t,_,hRange,_,_,_⟩ := actual_internalAiry_sorted_parameter_marks E Q D C hZ hRadius hCut
    hSeed j he hLevels hAxis hFirst hLast hStat
  have hMF : Marks.Finite := by
    change (Icc 0 e ∩ h ⁻¹' levels).Finite
    rw [←hRange]
    exact finite_range t
  let S := hMF.toFinset
  have hSa : (0:ℝ)∈S := hMF.mem_toFinset.mpr ⟨⟨le_rfl,he.1.le⟩,hFirst⟩
  have hSb : e∈S := hMF.mem_toFinset.mpr ⟨⟨he.1.le,le_rfl⟩,hLast⟩
  have hSJ (t : ℝ) (ht : t∈S) : t∈J := (hMF.mem_toFinset.mp ht).1
  have hSE (t : ℝ) (ht : t∈S) : h t∈levels := (hMF.mem_toFinset.mp ht).2
  let G := (S.product S).filter (fun g => g.1<g.2 ∧ Disjoint (Ioo g.1 g.2) (S:Set ℝ))
  let low := fun g : (G : Set (ℝ×ℝ)) => min (h g.1.1) (h g.1.2)
  let high := fun g : (G : Set (ℝ×ℝ)) => max (h g.1.1) (h g.1.2)
  have hG (g : ℝ×ℝ) : g∈G ↔ g.1∈S ∧ g.2∈S ∧ g.1<g.2 ∧
      Disjoint (Ioo g.1 g.2) (S:Set ℝ) := by simp [G,and_assoc]
  have hLow (g : (G:Set (ℝ×ℝ))) : low g∈levels := by
    have hg := (hG g.1).mp g.2
    change min (h g.1.1) (h g.1.2)∈levels
    rcases le_total (h g.1.1) (h g.1.2) with hh|hh
    · simpa only [min_eq_left hh] using hSE _ hg.1
    · simpa only [min_eq_right hh] using hSE _ hg.2.1
  have hHigh (g : (G:Set (ℝ×ℝ))) : high g∈levels := by
    have hg := (hG g.1).mp g.2
    change max (h g.1.1) (h g.1.2)∈levels
    rcases le_total (h g.1.1) (h g.1.2) with hh|hh
    · simpa only [max_eq_right hh] using hSE _ hg.2.1
    · simpa only [max_eq_left hh] using hSE _ hg.1
  obtain ⟨A,hA⟩ := physical_height_band_constant_active_pieces low high hLow hHigh hAnchor hGap
  let Act := G.filter (fun g => anchor∈uIcc (h g.1) (h g.2))
  have hAct (g : ℝ×ℝ) : g∈Act ↔ (g∈G ∧ anchor∈uIcc (h g.1) (h g.2)) := Finset.mem_filter
  have hActA (g : (G:Set (ℝ×ℝ))) : g.1∈Act ↔ g∈A := by
    rw [hAct]
    constructor
    · exact fun hg => (hA anchor hAnchor g).1.mpr hg.2
    · exact fun hg => ⟨g.2,(hA anchor hAnchor g).1.mp hg⟩
  have hNo (g : ℝ×ℝ) (hg : g∈G) (s : ℝ) (hs : s∈Ioo g.1 g.2) : deriv h s≠0 := by
    obtain ⟨hl,hr,_,hNoHit⟩ := (hG g).mp hg
    have hSub : Icc g.1 g.2⊆J := Icc_subset_Icc (hSJ _ hl).1 (hSJ _ hr).2
    intro he'
    have hsJ := hSub (Ioo_subset_Icc_self hs)
    exact Set.disjoint_left.mp hNoHit hs (hMF.mem_toFinset.mpr ⟨hsJ,hStat s hsJ he'⟩)
  have hJets (g : ℝ×ℝ) (hg : g∈G) :=
    actual_internalAiry_strict_gap_height_graph_jets E Q D hZ hRadius hCut j
      (hSJ _ ((hG g).mp hg).1).1 ((hG g).mp hg).2.2.1
      ((hSJ _ ((hG g).mp hg).2.1).2.trans he.2.le) (hNo g hg)
  have hv : ‖v‖=1 := by
    cases j with
    | inl k => cases k <;> simp [v,actualInternalAiryDirection]
    | inr k => exact cauchyAiryLensDirection_unit k
  have hModel {t : ℝ} (ht : t∈J) : v*(t:ℂ)∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_mul,hv,one_mul,Complex.norm_of_nonneg ht.1]
    exact ht.2.trans ((he.2.trans hCut).le)
  have hInj : InjOn γ J := by
    intro a ha b hb hab
    have hh := congrArg (fun z : ℂ => L (z-E.chart.tip)) hab
    change L (D.Z (v*(a:ℂ))-E.chart.tip)=L (D.Z (v*(b:ℂ))-E.chart.tip) at hh
    rw [(D.right _ (hModel ha)).2,(D.right _ (hModel hb)).2] at hh
    simpa only [Complex.norm_mul,hv,one_mul,Complex.norm_of_nonneg ha.1,Complex.norm_of_nonneg hb.1]
      using congrArg norm hh
  refine ⟨Act,?_,?_⟩
  · intro g hg
    have hgG := ((hAct g).mp hg).1
    have hGJ := (hG g).mp hgG
    refine ⟨Icc_subset_Icc (hSJ _ hGJ.1).1 (hSJ _ hGJ.2.1).2,?_⟩
    let k : (G:Set (ℝ×ℝ)) := ⟨g,hgG⟩
    obtain ⟨inv,_,hR,hBack,hImage,hJet⟩ := hJets g hgG
    let x := fun y => (γ (inv y)).re
    let x₁ := fun y => (deriv γ (inv y)).re/(deriv γ (inv y)).im
    let x₂ := fun y =>
      ((deriv (deriv γ) (inv y)).re*(deriv γ (inv y)).im -
        (deriv γ (inv y)).re*(deriv (deriv γ) (inv y)).im)/((deriv γ (inv y)).im)^3
    refine ⟨x,x₁,x₂,?_,?_⟩
    · intro y hy
      exact (hJet y ((hA y hy k).2 ((hActA k).mp hg))).2
    · intro z hz
      have hz' : z.im∈Ioo (min (h g.1) (h g.2)) (max (h g.1) (h g.2)) :=
        (hA z.im hz k).2 ((hActA k).mp hg)
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact congrArg (fun t => (γ t).re) (hBack u (Ioo_subset_Icc_self hu)).2.symm
      · intro hx
        have hm : z.im∈uIcc (h g.1) (h g.2) := Ioo_subset_Icc_self hz'
        have hinv := hR z.im hm
        have hu : inv z.im∈Ioo g.1 g.2 := by
          refine ⟨lt_of_le_of_ne hinv.1.1 ?_,lt_of_le_of_ne hinv.1.2 ?_⟩
          · intro heq
            have hs : h g.1=z.im := by rw [heq]; exact hinv.2
            rcases le_total (h g.1) (h g.2) with hle|hle
            · have hh := hz'.1
              rw [min_eq_left hle,hs] at hh
              exact (lt_irrefl _) hh
            · have hh := hz'.2
              rw [max_eq_left hle,hs] at hh
              exact (lt_irrefl _) hh
          · intro heq
            have hs : h g.2=z.im := by rw [←heq]; exact hinv.2
            rcases le_total (h g.1) (h g.2) with hle|hle
            · have hh := hz'.2
              rw [max_eq_right hle,hs] at hh
              exact (lt_irrefl _) hh
            · have hh := hz'.1
              rw [min_eq_right hle,hs] at hh
              exact (lt_irrefl _) hh
        refine ⟨inv z.im,hu,?_⟩
        exact Complex.ext hx.symm hinv.2
  · intro z hz hY
    rw [hAxis] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    have hNot : t∉S := fun ht' => Set.disjoint_left.mp hGap hY (hSE t ht')
    have ht' : t∈Ioo 0 e :=
      ⟨lt_of_le_of_ne ht.1 (fun heq => hNot (heq ▸ hSa)),
        lt_of_le_of_ne ht.2 (fun heq => hNot (heq.symm ▸ hSb))⟩
    obtain ⟨l,r,hl,hr,htG,hCutG⟩ := physical_finite_events_adjacent_gap S hSa hSb ht' hNot
    let g : ℝ×ℝ := (l,r)
    have hgG : g∈G := (hG g).mpr ⟨hl,hr,htG.1.trans htG.2,hCutG⟩
    let gg : (G:Set (ℝ×ℝ)) := ⟨g,hgG⟩
    obtain ⟨_,_,_,hBack,_,_⟩ := hJets g hgG
    have hT : h t∈uIcc (h l) (h r) := (hBack t (Ioo_subset_Icc_self htG)).1
    have hgAct : g∈Act := (hActA gg).mpr ((hA (h t) hY gg).1.mpr hT)
    refine ⟨g,⟨hgAct,mem_image_of_mem _ htG⟩,?_⟩
    intro g' hg'
    obtain ⟨t',htG',hEq⟩ := hg'.2
    have hgS := (hG g').mp ((hAct g').mp hg'.1).1
    have htJ' := Icc_subset_Icc (hSJ _ hgS.1).1 (hSJ _ hgS.2.1).2
      (Ioo_subset_Icc_self htG')
    have htEq := hInj htJ' ht hEq
    by_contra hne
    have hDisj := physical_adjacent_parameter_gaps_disjoint
      hgS.1 hgS.2.1 hl hr hgS.2.2.2 hCutG hne
    exact Set.disjoint_left.mp hDisj htG' (htEq.symm ▸ htG)


set_option maxHeartbeats 3300000 in
/-- Complete active graphs of one actual internal Airy arc over one
event-free physical height slab. The same actual clipped parameter
retains all active crossings (including several on one oblique),
and every row has ordinary first/second jets throughout the slab.
No inverse jet is requested at an event height. -/
theorem actual_internalAiry_complete_active_height_graphs
    (E : CauchyLensEndpointAssemblyData) (Q : Scales)
    {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q E.chart.tip F F₁ F₂ D.Z D.Z₁ σ)
    (hZ : E.chart.Z=D.Z) (hRadius : E.chart.R=Q.S)
    (hCut : Q.C₁*E.ρ<Q.S)
    (hSeed : ∀ k : Bool, ∃ t : ℝ, t∈Ioo (-E.chart.R) E.chart.R ∧ (E.chart.velocity k t).im≠0)
    (j : Bool⊕Bool) {e : ℝ} (he : e∈Ioo 0 (Q.C₁*E.ρ))
    {levels : Set ℝ} (hLevels : levels.Finite)
    {lo hi anchor : ℝ} (hAnchor : anchor∈Ioo lo hi) (hGap : Disjoint (Ioo lo hi) levels) :
    let v := actualInternalAiryDirection j
    let γ : ℝ→ℂ := fun t => D.Z (v*(t:ℂ))
    let h : ℝ→ℝ := fun t => (γ t).im
    d8InternalAiryUnitAxis D v Q.C₁ E.ρ=γ '' Icc 0 e →
    h 0∈levels → h e∈levels →
    (∀ t∈Icc 0 e, deriv h t=0→h t∈levels) →
    ∃ A : Finset (ℝ×ℝ),
      (∀ g∈A,
        ∃ x x₁ x₂ : ℝ→ℝ,
          (∀ y∈Ioo lo hi, HasDerivAt x (x₁ y) y ∧ HasDerivAt x₁ (x₂ y) y) ∧
          (∀ z : ℂ, z.im∈Ioo lo hi → (z∈γ '' Ioo g.1 g.2 ↔ z.re=x z.im))) ∧
      (∀ z∈d8InternalAiryUnitAxis D v Q.C₁ E.ρ, z.im∈Ioo lo hi →
        ∃! g : ℝ×ℝ, g∈A ∧ z∈γ '' Ioo g.1 g.2) := by
  intro v γ h hAxis hFirst hLast hStat
  obtain ⟨A,hA,hB⟩ := actual_internalAiry_complete_active_height_graphs_with_parameter_support E Q
    D C hZ hRadius hCut hSeed j he hLevels hAnchor hGap hAxis hFirst hLast hStat
  exact ⟨A,fun g hg => (hA g hg).2,hB⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_internalAiry_complete_active_height_graphs_with_parameter_support
#print axioms Nuttall.DeficitI.actual_internalAiry_complete_active_height_graphs
