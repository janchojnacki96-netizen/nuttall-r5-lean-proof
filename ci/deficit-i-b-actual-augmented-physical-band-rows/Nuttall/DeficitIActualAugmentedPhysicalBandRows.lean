import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitIActualInternalAiryCompleteActiveHeightGraphs
import Nuttall.DeficitICauchyPhysicalHeightBandActivePieces

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation CurvedRoot LensCommonCollar
open scoped Interval
noncomputable section

set_option maxHeartbeats 2400000 in
/-- Promote the actual active-gap witnesses, including literal
parameter support, to the internal edge family of the global
slice atlas. The exact graph fibre carries both ordinary jets;
no one representative is chosen in place of other crossings. -/
theorem actual_internalAiry_active_heightBand_rows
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
    Nonempty (D8HeightBandArcRows (d8InternalAiryUnitAxis D v Q.C₁ E.ρ) lo hi) := by
  intro v γ h hAxis hFirst hLast hStat
  classical
  obtain ⟨A,hA,hCover⟩ := actual_internalAiry_complete_active_height_graphs_with_parameter_support
    E Q D C hZ hRadius hCut hSeed j he hLevels hAnchor hGap hAxis hFirst hLast hStat
  have hCollect (g : ↥A) := (hA g.1 g.2).2
  choose X X₁ X₂ hBoth using hCollect
  let m := Fintype.card ↥A
  let take : Fin m ≃ ↥A := (Fintype.equivFin ↥A).symm
  refine ⟨⟨m,fun i => X (take i),fun i => X₁ (take i),fun i => X₂ (take i),?_,?_,?_⟩⟩
  · intro i y hy
    exact (hBoth (take i)).1 y hy
  · intro i y hy
    let z := cartPoint (X (take i) y) y
    have hz : z.im=y := cartPoint_im _ _
    have hp : z.re=X (take i) z.im := by rw [hz]; exact cartPoint_re _ _
    have hMem := ((hBoth (take i)).2 z (by rw [hz]; exact hy)).mpr hp
    rw [hAxis]
    exact (Set.image_mono (Ioo_subset_Icc_self.trans (hA _ (take i).2).1)) hMem
  · intro z hz hy
    obtain ⟨g,⟨hg,hG⟩,hUni⟩ := hCover z hz hy
    let i := take.symm ⟨g,hg⟩
    have hi : z.re=X (take i) z.im := by
      rw [take.apply_symm_apply]
      exact ((hBoth ⟨g,hg⟩).2 z hy).mp hG
    refine ⟨i,hi,?_⟩
    intro k hk
    apply take.injective
    apply Subtype.ext
    change (take k).1 = (take (take.symm ⟨g,hg⟩)).1
    rw [take.apply_symm_apply]
    exact hUni (take k).1 ⟨(take k).2,((hBoth (take k)).2 z hy).mpr hk⟩

/-- On an event-free band, one original-height graph contributes
exactly one row if its literal height interval is active (zero if
not). This applies to K and the two true short old verticals. -/
theorem physical_closed_height_graph_band_rows
    (f f₁ f₂ : ℝ→ℝ) {a b lo hi anchor : ℝ} (hab : a≤b)
    (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ}
    (hGap : Disjoint (Ioo lo hi) H) (ha : a∈H) (hb : b∈H)
    (hJet : ∀ y∈Ioo a b, HasDerivAt f (f₁ y) y ∧ HasDerivAt f₁ (f₂ y) y) :
    Nonempty (D8HeightBandArcRows {z : ℂ | z.im∈Icc a b ∧ z.re=f z.im} lo hi) := by
  obtain ⟨A,hA⟩ := physical_height_band_constant_active_pieces (fun _ : Unit => a)
    (fun _ : Unit => b) (fun _ => ha) (fun _ => hb) hAnchor hGap
  by_cases h0 : anchor∈Icc a b
  · have hOn : ()∈A := (hA anchor hAnchor ()).1.mpr h0
    have hIn (y : ℝ) (hy : y∈Ioo lo hi) : y∈Ioo a b := (hA y hy ()).2 hOn
    refine ⟨⟨1,fun _ => f,fun _ => f₁,fun _ => f₂,?_,?_,?_⟩⟩
    · intro i y hy
      exact hJet y (hIn y hy)
    · intro i y hy
      change (cartPoint (f y) y).im∈Icc a b ∧ (cartPoint (f y) y).re=f (cartPoint (f y) y).im
      simp only [cartPoint_im,cartPoint_re]
      exact ⟨Ioo_subset_Icc_self (hIn y hy),True.intro⟩
    · intro z hz _
      exact ⟨0,hz.2,fun i _ => Subsingleton.elim i 0⟩
  · refine ⟨⟨0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,?_,?_,?_⟩⟩
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
    · intro z hz hy
      exact (h0 ((hA anchor hAnchor ()).1.mp ((hA z.im hy ()).1.mpr hz.1))).elim

theorem actual_old_cut_band_rows
    {b lo hi anchor : ℝ} (hb : 0<b) {χ χ₁ χ₂ : ℝ→ℝ}
    (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ}
    (hGap : Disjoint (Ioo lo hi) H) (hL : -b∈H) (hU : b∈H)
    (hJet : ∀ y∈Ioo (-b) b, HasDerivAt χ (χ₁ y) y ∧ HasDerivAt χ₁ (χ₂ y) y) :
    Nonempty (D8HeightBandArcRows (curvedCut b χ) lo hi) :=
  physical_closed_height_graph_band_rows χ χ₁ χ₂ (by linarith only [hb])
    hAnchor hGap hL hU hJet

theorem actual_short_original_vertical_eq_height_graph
    (E : Bool→CauchyLensEndpointAssemblyData) (tip : Bool)
    (hOut : (E tip).o=if tip then I else -I) :
    let A := (E tip).chart.tip
    let ρ := (E tip).ρ
    let l := if tip then A.im else A.im-ρ
    let u := if tip then A.im+ρ else A.im
    actualOriginalVerticalDiskPiece E tip = {z : ℂ | z.im∈Icc l u ∧ z.re=A.re} := by
  intro A ρ l u
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    change (A+(E tip).o*(t:ℂ)).im∈Icc l u ∧ (A+(E tip).o*(t:ℂ)).re=A.re
    rw [hOut]
    cases tip
    · have hp : (A+(-I)*(t:ℂ)).im=A.im-t := by simp [Complex.add_im,Complex.mul_im,sub_eq_add_neg]
      have hr : (A+(-I)*(t:ℂ)).re=A.re := by simp [Complex.add_re,Complex.mul_re]
      have hh : (A+(-I)*(t:ℂ)).im∈Icc (A.im-ρ) A.im := by
        rw [hp]
        exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
      exact ⟨hh,hr⟩
    · have hp : (A+I*(t:ℂ)).im=A.im+t := by simp [Complex.add_im,Complex.mul_im]
      have hr : (A+I*(t:ℂ)).re=A.re := by simp [Complex.add_re,Complex.mul_re]
      have hh : (A+I*(t:ℂ)).im∈Icc A.im (A.im+ρ) := by
        rw [hp]
        exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
      exact ⟨hh,hr⟩
  · intro hz
    cases tip
    · have hY : z.im∈Icc (A.im-ρ) A.im := hz.1
      refine ⟨A.im-z.im,⟨by linarith only [hY.2], by linarith only [hY.1]⟩,?_⟩
      change A+(E false).o*((A.im-z.im:ℝ):ℂ)=z
      rw [hOut]
      apply Complex.ext
      · simpa [Complex.add_re,Complex.mul_re] using hz.2.symm
      · simp [Complex.add_im,Complex.mul_im]
    · have hY : z.im∈Icc A.im (A.im+ρ) := hz.1
      refine ⟨z.im-A.im,⟨by linarith only [hY.1], by linarith only [hY.2]⟩,?_⟩
      change A+(E true).o*((z.im-A.im:ℝ):ℂ)=z
      rw [hOut]
      apply Complex.ext
      · simpa [Complex.add_re,Complex.mul_re] using hz.2.symm
      · simp [Complex.add_im,Complex.mul_im]

theorem actual_short_original_vertical_band_rows
    (E : Bool→CauchyLensEndpointAssemblyData) (tip : Bool)
    (hOut : (E tip).o=if tip then I else -I)
    {lo hi anchor : ℝ} (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ}
    (hGap : Disjoint (Ioo lo hi) H) :
    let A := (E tip).chart.tip
    let ρ := (E tip).ρ
    let l := if tip then A.im else A.im-ρ
    let u := if tip then A.im+ρ else A.im
    l∈H → u∈H →
    Nonempty (D8HeightBandArcRows (actualOriginalVerticalDiskPiece E tip) lo hi) := by
  intro A ρ l u hl hu
  have hOrd : l≤u := by
    have hp : 0≤ρ := (E tip).ρ_pos.le
    cases tip
    · change A.im-ρ≤A.im
      linarith only [hp]
    · change A.im≤A.im+ρ
      linarith only [hp]
  rw [actual_short_original_vertical_eq_height_graph E tip hOut]
  exact physical_closed_height_graph_band_rows (fun _ => A.re) (fun _ => 0) (fun _ => 0)
    hOrd hAnchor hGap hl hu (fun y _ => ⟨hasDerivAt_const y _,hasDerivAt_const y _⟩)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_old_cut_band_rows
#print axioms Nuttall.DeficitI.actual_short_original_vertical_eq_height_graph
#print axioms Nuttall.DeficitI.actual_short_original_vertical_band_rows

#print axioms Nuttall.DeficitI.actual_internalAiry_active_heightBand_rows
#print axioms Nuttall.DeficitI.physical_closed_height_graph_band_rows
