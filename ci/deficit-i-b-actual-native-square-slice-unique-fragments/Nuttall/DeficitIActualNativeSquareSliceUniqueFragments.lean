import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitICauchyPhysicalFiniteCriticalArcGraphCover
import Nuttall.DeficitICauchySameParentGapDisjoint

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation MeasureTheory
open scoped Interval BigOperators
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
    have hp : g ∈ marks.product marks ↔ g.1 ∈ marks ∧ g.2 ∈ marks := Finset.mem_product
    simp only [G,d8ActualTrimmedSquareHeightGaps,Finset.mem_filter,hp,and_assoc]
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


/-- The exact trim in a single active native gap is literally the
sorted arclength inverse endpoint interval. Strict height monotonicity
on the gap, not a global derivative at a stationary endpoint, suffices. -/
theorem actual_native_trimmed_inverse_image_eq_Icc
    {A : CauchyAnalyticSource} {lo hi l r α β : ℝ}
    (hα : lo < α) (hαβ : α ≤ β) (hβ : β < hi)
    (inv : ℝ → ℝ) :
    let y := fun s : ℝ => (A.point s).im
    (StrictMonoOn y (Icc l r) ∨ StrictAntiOn y (Icc l r)) →
    (∀ t ∈ Ioo lo hi, inv t ∈ Icc l r ∧ y (inv t) = t) →
    inv '' (Icc α β) = Icc (min (inv α) (inv β)) (max (inv α) (inv β)) := by
  intro y hMono hInv
  have hA := hInv α ⟨hα,hαβ.trans_lt hβ⟩
  have hB := hInv β ⟨hα.trans_le hαβ,hβ⟩
  have hInj : InjOn y (Icc l r) := hMono.elim (fun h => h.injOn) (fun h => h.injOn)
  have ht (t : ℝ) (ht : t∈Icc α β) := hInv t ⟨hα.trans_le ht.1,ht.2.trans_lt hβ⟩
  rcases hMono with hM|hM
  · have hAB : inv α ≤ inv β := by
      by_contra hn
      have h := hM hB.1 hA.1 (lt_of_not_ge hn)
      rw [hB.2,hA.2] at h
      exact not_lt_of_ge hαβ h
    rw [min_eq_left hAB,max_eq_right hAB]
    ext s
    constructor
    · rintro ⟨t,htC,rfl⟩
      have hh := ht t htC
      constructor
      · by_contra hn
        have h := hM hh.1 hA.1 (lt_of_not_ge hn)
        rw [hh.2,hA.2] at h
        exact not_lt_of_ge htC.1 h
      · by_contra hn
        have h := hM hB.1 hh.1 (lt_of_not_ge hn)
        rw [hB.2,hh.2] at h
        exact not_lt_of_ge htC.2 h
    · intro hs
      have hsJ := (Icc_subset_Icc hA.1.1 hB.1.2) hs
      have hLo := hM.monotoneOn hA.1 hsJ hs.1
      have hHi := hM.monotoneOn hsJ hB.1 hs.2
      rw [hA.2] at hLo
      rw [hB.2] at hHi
      have hsY : y s ∈ Icc α β := ⟨hLo,hHi⟩
      exact ⟨y s,hsY,hInj (ht _ hsY).1 hsJ (ht _ hsY).2⟩
  · have hAB : inv β ≤ inv α := by
      by_contra hn
      have h := hM hA.1 hB.1 (lt_of_not_ge hn)
      rw [hB.2,hA.2] at h
      exact not_lt_of_ge hαβ h
    rw [min_eq_right hAB,max_eq_left hAB]
    ext s
    constructor
    · rintro ⟨t,htC,rfl⟩
      have hh := ht t htC
      constructor
      · by_contra hn
        have h := hM hh.1 hB.1 (lt_of_not_ge hn)
        rw [hh.2,hB.2] at h
        exact not_lt_of_ge htC.2 h
      · by_contra hn
        have h := hM hA.1 hh.1 (lt_of_not_ge hn)
        rw [hh.2,hA.2] at h
        exact not_lt_of_ge htC.1 h
    · intro hs
      have hsJ := (Icc_subset_Icc hB.1.1 hA.1.2) hs
      have hHi := hM.antitoneOn hB.1 hsJ hs.1
      have hLo := hM.antitoneOn hsJ hA.1 hs.2
      rw [hA.2] at hLo
      rw [hB.2] at hHi
      have hsY : y s ∈ Icc α β := ⟨hLo,hHi⟩
      exact ⟨y s,hsY,hInj (ht _ hsY).1 hsJ (ht _ hsY).2⟩


set_option maxHeartbeats 2200000 in
/-- Finite, exact native arclength reassembly in one fixed square
after deleting the common vertical-height event strips. Distinct
fragments for the same native source remain distinct. -/
theorem actual_native_square_trimmed_fragment_integral_sum
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M R) (marks : Finset ℝ)
    {T δ : ℝ} (hB : -T ∈ marks) (hT : T ∈ marks) (hδ : 0 < δ)
    (f : ℝ → ℂ) :
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR j
    let y := fun s : ℝ => (A.point s).im
    let G := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    ∀ (rows : ∀ g : G, D8HeightBandArcRows A.closedSource g.1.1 g.1.2)
      (inv : ∀ g : G, Fin (rows g).count → ℝ → ℝ),
    (∀ g i v, v∈Ioo g.1.1 g.1.2 →
      inv g i v ∈ A.support ∧ A.point (inv g i v) = cartPoint ((rows g).X i v) v) →
    (∀ g : G, g.1.1+δ ≤ g.1.2-δ) →
    (∀ g i, ∃ l r : ℝ,
      (StrictMonoOn y (Icc l r) ∨ StrictAntiOn y (Icc l r)) ∧
        ∀ v∈Ioo g.1.1 g.1.2, inv g i v ∈ Icc l r) →
    IntegrableOn f A.support volume →
    let K := fun g : G => Icc (g.1.1+δ) (g.1.2-δ)
    let J := fun e : Sigma (fun g : G => Fin (rows g).count) =>
      Icc (min (inv e.1 e.2 (e.1.1.1+δ)) (inv e.1 e.2 (e.1.1.2-δ)))
          (max (inv e.1 e.2 (e.1.1.1+δ)) (inv e.1 e.2 (e.1.1.2-δ)))
    (∑ e, ∫ s in J e, f s) =
      ∫ s in A.support ∩ {s : ℝ | ∀ u∈marks, δ≤|y s-u|} ∩ {s : ℝ | |y s|≤T}, f s := by
  intro RR A y G rows inv hInv hWidth hMono hInt K J
  classical
  let Edge := Sigma (fun g : G => Fin (rows g).count)
  have hTrim (g : G) {u : ℝ} (hu : u∈K g) : u∈Ioo g.1.1 g.1.2 :=
    ⟨by linarith only [hu.1,hδ],by linarith only [hu.2,hδ]⟩
  have hWindow (g : G) {u : ℝ} (hu : u∈K g) : |u|≤T := by
    have hg : g.1 ∈ d8ActualTrimmedSquareHeightGaps marks (-T) T := g.2
    have hg' := (Finset.mem_filter.mp (show g.1 ∈ (marks.product marks).filter _ from hg)).2
    exact abs_le.mpr ⟨hg'.1.trans (hTrim g hu).1.le,(hTrim g hu).2.le.trans hg'.2.1⟩
  have hJ (e : Edge) : inv e.1 e.2 '' K e.1 = J e := by
    obtain ⟨l,r,hMon',hMem⟩ := hMono e.1 e.2
    exact actual_native_trimmed_inverse_image_eq_Icc
      (A:=A) (show e.1.1.1 < e.1.1.1+δ by linarith)
      (hWidth e.1) (show e.1.1.2-δ < e.1.1.2 by linarith)
      (inv e.1 e.2) hMon'
      (fun v hv => ⟨hMem v hv,(congrArg Complex.im (hInv e.1 e.2 v hv).2).trans (cartPoint_im _ _)⟩)
  let P := A.support ∩ {s : ℝ | ∀ u∈marks, δ≤|y s-u|} ∩ {s : ℝ | |y s|≤T}
  have hIn (e : Edge) {s : ℝ} (hs : s ∈ J e) :
      s ∈ P ∧ y s∈K e.1 ∧ inv e.1 e.2 (y s)=s := by
    rw [←hJ] at hs
    obtain ⟨v,hv,rfl⟩ := hs
    have h := hInv e.1 e.2 v (hTrim e.1 hv)
    have hy : y (inv e.1 e.2 v)=v := (congrArg Complex.im h.2).trans (cartPoint_im _ _)
    have hW := hWindow e.1 hv
    have hC : ∀ u∈marks, δ≤|v-u| := by
      apply (actual_trimmed_square_height_gap_iff marks hB hT hδ (abs_le.mp hW)).mpr
      refine ⟨e.1,hv,?_⟩
      intro g hg
      have hSame : g=e.1 := by
        apply Subtype.ext
        by_contra hne
        have hP₁ : g.1 ∈ d8ActualTrimmedSquareHeightGaps marks (-T) T := g.2
        have hP₂ : e.1.1 ∈ d8ActualTrimmedSquareHeightGaps marks (-T) T := e.1.2
        have hGa := Finset.mem_filter.mp (show g.1 ∈ (marks.product marks).filter _ from hP₁)
        have hGb := Finset.mem_filter.mp (show e.1.1 ∈ (marks.product marks).filter _ from hP₂)
        have hGa' := Finset.mem_product.mp hGa.1
        have hGb' := Finset.mem_product.mp hGb.1
        have hDis := physical_adjacent_parameter_gaps_disjoint hGa'.1 hGa'.2 hGb'.1 hGb'.2
          hGa.2.2.2.2 hGb.2.2.2.2 hne
        exact Set.disjoint_left.mp hDis (hTrim g hg) (hTrim e.1 hv)
      exact hSame
    refine ⟨⟨⟨h.1,?_⟩,?_⟩,?_,?_⟩
    · change ∀ u∈marks, δ≤|y (inv e.1 e.2 v)-u|
      rw [hy]
      exact hC
    · change |y (inv e.1 e.2 v)|≤T
      rw [hy]
      exact hW
    · rw [hy]
      exact hv
    · rw [hy]
  have hCover : (⋃ e : Edge, J e) = P := by
    ext s
    constructor
    · intro hs
      obtain ⟨e,he⟩ := mem_iUnion.mp hs
      exact (hIn e he).1
    · intro hs
      obtain ⟨e,⟨hb,he⟩,_⟩ := actual_native_square_slice_unique_fragment
        E M R j marks hB hT hδ rows inv hInv s hs.1.1 hs.2 hs.1.2
      exact mem_iUnion_of_mem e (by rw [←hJ]; exact ⟨y s,hb,he⟩)
  have hDisj : Pairwise (fun e f : Edge => Disjoint (J e) (J f)) := by
    intro e f hef
    apply Set.disjoint_left.mpr
    intro s he hf
    have hE := hIn e he
    have hF := hIn f hf
    obtain ⟨k,_,hu⟩ := actual_native_square_slice_unique_fragment
      E M R j marks hB hT hδ rows inv hInv s hE.1.1.1 hE.1.2 hE.1.1.2
    exact hef ((hu e hE.2).trans (hu f hF.2).symm)
  have hMeas (e : Edge) : NullMeasurableSet (J e) volume := measurableSet_Icc.nullMeasurableSet
  have hU : IntegrableOn f (⋃ e : Edge, J e) := by
    rw [hCover]
    exact hInt.mono_set (fun _ hs => hs.1.1)
  have hSum := integral_iUnion_ae (ι:=Edge) (f:=f) hMeas hDisj.aedisjoint hU
  rw [hCover,tsum_fintype] at hSum
  exact hSum.symm

end
end Nuttall.DeficitI
