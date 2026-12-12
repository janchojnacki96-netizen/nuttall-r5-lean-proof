import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitICauchyPhysicalFiniteCriticalArcGraphCover
import Nuttall.DeficitICauchySameParentGapDisjoint

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation
open scoped Interval
noncomputable section

/-- The actual fixed-square height gaps with both endpoints in the
shared section event calendar. Distinct equal-height contacts are
kept in the native pullback, not duplicated as zero-width bands. -/
def d8ActualTrimmedSquareHeightGaps (marks : Finset ℝ) (bottom top : ℝ) : Finset (ℝ×ℝ) := by
  classical
  exact (marks.product marks).filter (fun g => bottom ≤ g.1 ∧ g.2 ≤ top ∧
    g.1 < g.2 ∧ Disjoint (Ioo g.1 g.2) (marks : Set ℝ))

theorem actual_trimmed_square_height_gap_iff
    (marks : Finset ℝ) {bottom top y δ : ℝ}
    (hBottom : bottom ∈ marks) (hTop : top ∈ marks) (hδ : 0 < δ)
    (hy : y ∈ Icc bottom top) :
    (∀ h ∈ marks, δ ≤ |y-h|) ↔
      ∃! g : (d8ActualTrimmedSquareHeightGaps marks bottom top : Set (ℝ×ℝ)),
        y ∈ Icc (g.1.1+δ) (g.1.2-δ) := by
  classical
  let G := d8ActualTrimmedSquareHeightGaps marks bottom top
  have hG (g : ℝ×ℝ) : g∈G ↔ g.1∈marks ∧ g.2∈marks ∧
      bottom≤g.1 ∧ g.2≤top ∧ g.1<g.2 ∧ Disjoint (Ioo g.1 g.2) (marks:Set ℝ) := by
    simp only [G,d8ActualTrimmedSquareHeightGaps,Finset.mem_filter,Finset.mem_product,and_assoc]
  have hInside (g : (G : Set (ℝ×ℝ))) (h : y ∈ Icc (g.1.1+δ) (g.1.2-δ)) :
      y ∈ Ioo g.1.1 g.1.2 :=
    ⟨by linarith only [h.1,hδ],by linarith only [h.2,hδ]⟩
  constructor
  · intro hKeep
    have hne : y ∉ marks := fun hm => (not_le_of_gt hδ) (by simpa using hKeep y hm)
    have hy' : y ∈ Ioo bottom top :=
      ⟨lt_of_le_of_ne hy.1 (fun he => hne (he ▸ hBottom)),
        lt_of_le_of_ne hy.2 (fun he => hne (he.symm ▸ hTop))⟩
    obtain ⟨l,r,hl,hr,hyG,hGap⟩ := physical_finite_events_adjacent_gap marks hBottom hTop hy' hne
    have hBl : bottom ≤ l := by
      by_contra he
      exact Set.disjoint_left.mp hGap ⟨lt_of_not_ge he,hy'.1.trans hyG.2⟩ hBottom
    have hrT : r ≤ top := by
      by_contra he
      exact Set.disjoint_left.mp hGap ⟨hyG.1.trans hy'.2,lt_of_not_ge he⟩ hTop
    let g : (G : Set (ℝ×ℝ)) := ⟨(l,r),(hG _).mpr
      ⟨hl,hr,hBl,hrT,hyG.1.trans hyG.2,hGap⟩⟩
    have hL := hKeep l hl
    have hR := hKeep r hr
    rw [abs_of_pos (sub_pos.mpr hyG.1)] at hL
    rw [abs_of_neg (sub_neg.mpr hyG.2)] at hR
    refine ⟨g,⟨by change l+δ ≤ y; linarith only [hL],
      by change y ≤ r-δ; linarith only [hR]⟩,?_⟩
    intro g' hg'
    apply Subtype.ext
    by_contra hne'
    have hg'' := (hG _).mp g'.2
    have hDis := physical_adjacent_parameter_gaps_disjoint
      hg''.1 hg''.2.1 hl hr hg''.2.2.2.2.2 hGap hne'
    exact Set.disjoint_left.mp hDis (hInside g' hg') hyG
  · rintro ⟨g,hyG,-⟩ h hh
    have hIn := hInside g hyG
    have hTopological := (hG _).mp g.2
    by_cases hl : h ≤ g.1.1
    · have hh' : 0 ≤ y-h := sub_nonneg.mpr (hl.trans hIn.1.le)
      rw [abs_of_nonneg hh']
      linarith only [hyG.1,hl]
    · have hr : g.1.2 ≤ h := by
        by_contra hn
        exact Set.disjoint_left.mp hTopological.2.2.2.2.2
          ⟨lt_of_not_ge hl,lt_of_not_ge hn⟩ hh
      have hh' : y-h ≤ 0 := sub_nonpos.mpr (hIn.2.le.trans hr)
      rw [abs_of_nonpos hh']
      linarith only [hyG.2,hr]

set_option maxHeartbeats 1300000 in
/-- Every retained point of a literal native D9 source has exactly
one actual sorted height gap and one active graph row on that gap.
The exact inverse returns the *original native parameter*, not a
distinct parent point with the same height. -/
theorem actual_native_square_slice_unique_fragment
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (marks : Finset ℝ)
    {T δ : ℝ} (hB : -T ∈ marks) (hT : T ∈ marks) (hδ : 0 < δ) :
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR j
    let G := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    ∀ (rows : ∀ g : G, D8HeightBandArcRows A.closedSource g.1.1 g.1.2)
      (inv : ∀ g : G, Fin (rows g).count → ℝ → ℝ),
    (∀ g i y, y∈Ioo g.1.1 g.1.2 →
      inv g i y ∈ A.support ∧ A.point (inv g i y) = cartPoint ((rows g).X i y) y) →
    ∀ s∈A.support, let y := (A.point s).im
      |y| ≤ T → (∀ h∈marks, δ ≤ |y-h|) →
      ∃! edge : Sigma (fun g : G => Fin (rows g).count),
        y∈Icc (edge.1.1.1+δ) (edge.1.1.2-δ) ∧ inv edge.1 edge.2 y=s := by
  intro RR A G rows inv hInv s hs y hWindow hKeep
  obtain ⟨g,hg,hOnly⟩ := (actual_trimmed_square_height_gap_iff marks hB hT hδ
    (abs_le.mp hWindow)).mp hKeep
  have hy : y∈Ioo g.1.1 g.1.2 :=
    ⟨by linarith only [hδ,hg.1],by linarith only [hδ,hg.2]⟩
  have hz : A.point s ∈ A.closedSource := subset_closure (mem_image_of_mem _ hs)
  obtain ⟨i,hi,hOnlyRow⟩ := (rows g).complete (A.point s) hz hy
  have hI := hInv g i y hy
  have hp : A.point (inv g i y) = A.point s := hI.2.trans
    (Complex.ext ((cartPoint_re _ _).trans hi.symm) (cartPoint_im _ _))
  have hpar : inv g i y = s := (RR j.1).injective j.2 hI.1 hs hp
  refine ⟨⟨g,i⟩,⟨hg,hpar⟩,?_⟩
  rintro ⟨g',i'⟩ ⟨hg',hh'⟩
  have he : g'=g := hOnly g' hg'
  subst g'
  have hI' := (hInv g i' y hy).2
  rw [hh'] at hI'
  have hr : (A.point s).re = (rows g).X i' (A.point s).im :=
    (congrArg Complex.re hI').trans (cartPoint_re _ _)
  rw [hOnlyRow i' hr]

end
end Nuttall.DeficitI
