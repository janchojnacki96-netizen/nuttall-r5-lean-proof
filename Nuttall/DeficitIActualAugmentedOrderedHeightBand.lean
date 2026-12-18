import Nuttall.DeficitIActualAugmentedCrossFamilyEvents
import Nuttall.DeficitICauchyOrderedHeightFiberFaces

namespace Nuttall.DeficitI
open Complex Set Metric CurvedRoot TruncatedDeformation
noncomputable section

/-- Actual graph-family labels. A native cell keeps its dependent
source index. After deduplication the only artificial labels are
old K, two truncated old verticals, and three axes in either disk. -/
abbrev D8AugmentedHeightParent
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M) :=
  D8StoppedArcIndex E M R ⊕ Option (Bool ⊕ (Bool × Option Bool))

def d8AugmentedHeightParentCarrier
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ→ℝ) : D8AugmentedHeightParent E M R → Set ℂ
  | Sum.inl i => ((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)) i).closedSource
  | Sum.inr none => curvedCut b χ
  | Sum.inr (some (Sum.inl tip)) => actualOriginalVerticalDiskPiece E tip
  | Sum.inr (some (Sum.inr (tip,k))) =>
    d8InternalAiryUnitAxis (D tip) (actualInternalAiryDirection (actualAuxAiryDirection k)) C₁ (E tip).ρ

/-- All six already audited contact clauses close the one typed
contact guard used by the actual ordered graph family. The old
negative ray was removed before assigning edge labels. -/
theorem actual_augmented_parent_contact_height_of_physical_events
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ→ℝ) (H : Set ℝ) :
    let src := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let aux := fun k : Bool×Option Bool => d8InternalAiryUnitAxis (D k.1)
      (actualInternalAiryDirection (actualAuxAiryDirection k.2)) C₁ (E k.1).ρ
    let V := actualOriginalVerticalDiskPiece E
    let P := D8AugmentedHeightParent E M R
    let T := d8AugmentedHeightParentCarrier E M R D C₁ b χ
    (∀ i j, i≠j → ∀ z∈(src i).closedSource∩(src j).closedSource, z.im∈H) →
    (∀ i z, z∈(src i).closedSource → (z∈curvedCut b χ ∨ (∃ k, z∈aux k) ∨ (∃ tip, z∈V tip)) → z.im∈H) →
    (∀ z, z∈curvedCut b χ → ((∃ k, z∈aux k) ∨ (∃ tip, z∈V tip)) → z.im∈H) →
    (∀ k l z, k≠l → z∈aux k → z∈aux l → z.im∈H) →
    (∀ k tip z, z∈aux k → z∈V tip → z.im∈H) →
    (∀ tip s z, tip≠s → z∈V tip → z∈V s → z.im∈H) →
    ∀ p q : P, p≠q → ∀ z∈T p∩T q, z.im∈H := by
  intro src aux V P T hNN hN hK hAA hAV hVV p q hp z hz
  have hNn (i : D8StoppedArcIndex E M R) (p : Option (Bool ⊕ (Bool×Option Bool)))
      (hi : z∈(src i).closedSource) (h : z∈T (Sum.inr p)) : z.im∈H := by
    apply hN i z hi
    rcases p with _|k
    · exact Or.inl h
    rcases k with tip|k
    · exact Or.inr (Or.inr ⟨tip,h⟩)
    · exact Or.inr (Or.inl ⟨k,h⟩)
  have hKn (p : Bool ⊕ (Bool×Option Bool))
      (hk : z∈curvedCut b χ) (h : z∈T (Sum.inr (some p))) : z.im∈H := by
    apply hK z hk
    rcases p with tip|k
    · exact Or.inr ⟨tip,h⟩
    · exact Or.inl ⟨k,h⟩
  rcases p with i|p
  · rcases q with j|q
    · exact hNN i j (fun he => hp (congrArg Sum.inl he)) z hz
    · exact hNn i q hz.1 hz.2
  · rcases q with i|q
    · exact hNn i p hz.2 hz.1
    · rcases p with _|p <;> rcases q with _|q
      · exact (hp rfl).elim
      · exact hKn q hz.1 hz.2
      · exact hKn p hz.2 hz.1
      · rcases p with tip|p <;> rcases q with s|q
        · exact hVV tip s z (fun he => hp (by rw [he])) hz.1 hz.2
        · exact hAV q tip z hz.2 hz.1
        · exact hAV p s z hz.1 hz.2
        · exact hAA p q z (fun he => hp (by rw [he])) hz.1 hz.2

/-- The output of a physical active-gap search on one single parent.
Flat K and old-vertical parents use at most one active branch; genuine
native or internal turns can have more than one. -/
structure D8HeightBandArcRows (T : Set ℂ) (lo hi : ℝ) where
  count : ℕ
  X : Fin count → ℝ→ℝ
  X₁ : Fin count → ℝ→ℝ
  X₂ : Fin count → ℝ→ℝ
  jet : ∀ i y, y∈Ioo lo hi → HasDerivAt (X i) (X₁ i y) y ∧ HasDerivAt (X₁ i) (X₂ i y) y
  point : ∀ i y, y∈Ioo lo hi → cartPoint (X i y) y∈T
  complete : ∀ z∈T, z.im∈Ioo lo hi → ∃! i : Fin count, z.re=X i z.im

set_option maxHeartbeats 3400000 in
/-- The finite *actual* augmented graph atlas on a regular height
band. The active lists of the original cells and all analytic
interfaces enter without changing their labels. On a band avoiding
the preceding physical contact events, the order measured at the
anchor holds at every height and exhausts the exact carrier. -/
theorem actual_augmented_height_band_order_and_fibre
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ→ℝ)
    {lo hi anchor : ℝ} (hAnchor : anchor∈Ioo lo hi) {H : Set ℝ}
    (hGap : Disjoint (Ioo lo hi) H) :
    let P := D8AugmentedHeightParent E M R
    let T := d8AugmentedHeightParentCarrier E M R D C₁ b χ
    (∀ p q : P, p≠q → ∀ z∈T p∩T q, z.im∈H) →
    ∀ rows : ∀ p : P, D8HeightBandArcRows (T p) lo hi,
    ∃ m : ℕ, ∃ ord : Fin m ≃ (Sigma fun p : P => Fin (rows p).count),
      let X := fun i => (rows (ord i).1).X (ord i).2
      let X₁ := fun i => (rows (ord i).1).X₁ (ord i).2
      let X₂ := fun i => (rows (ord i).1).X₂ (ord i).2
      (∀ i y, y∈Ioo lo hi → HasDerivAt (X i) (X₁ i y) y ∧ HasDerivAt (X₁ i) (X₂ i y) y) ∧
      (∀ y∈Ioo lo hi, StrictMono (fun i => X i y)) ∧
      (∀ z : ℂ, z.im∈Ioo lo hi → (z∈⋃ p, T p ↔ ∃! i : Fin m, z.re=X i z.im)) := by
  intro P T hContact rows
  classical
  let J := Sigma fun p : P => Fin (rows p).count
  let x := fun j : J => (rows j.1).X j.2
  have hC (i : J) : ContinuousOn (x i) (Ioo lo hi) :=
    fun y hy => ((rows i.1).jet i.2 y hy).1.continuousAt.continuousWithinAt
  have hUnique (y : ℝ) (hy : y∈Ioo lo hi) : Function.Injective (fun i : J => x i y) := by
    intro i j he
    let z := cartPoint (x i y) y
    have hi : z∈T i.1 := (rows i.1).point i.2 y hy
    have hj : z∈T j.1 := by
      rw [show z=cartPoint (x j y) y from congrArg (fun t => cartPoint t y) he]
      exact (rows j.1).point j.2 y hy
    have hzy : z.im=y := cartPoint_im _ _
    have hP : i.1=j.1 := by
      by_contra hP
      have hH := hContact i.1 j.1 hP z ⟨hi,hj⟩
      rw [hzy] at hH
      exact Set.disjoint_left.mp hGap hy hH
    obtain ⟨p,i⟩ := i
    obtain ⟨p',j⟩ := j
    change p=p' at hP
    subst p'
    have hz : z.re=(rows p).X i z.im := by
      change (cartPoint ((rows p).X i y) y).re=(rows p).X i (cartPoint ((rows p).X i y) y).im
      rw [cartPoint_re,cartPoint_im]
    have hz' : z.re=(rows p).X j z.im := by
      rw [hzy]
      change z.re=x (⟨p,j⟩ : J) y
      change x (⟨p,i⟩ : J) y = x (⟨p,j⟩ : J) y at he
      rw [←he]
      exact cartPoint_re _ _
    obtain ⟨k,_,hk⟩ := (rows p).complete z hi (by rw [hzy]; exact hy)
    have hij := (hk i hz).trans (hk j hz').symm
    cases hij
    rfl
  have hNe (i j : J) (hij : i≠j) (y : ℝ) (hy : y∈Ioo lo hi) : x i y≠x j y :=
    fun h => hij (hUnique y hy h)
  obtain ⟨m,ord,hOrder⟩ := finite_height_graph_anchors_ordered_on_band hAnchor hC hNe
  refine ⟨m,ord,?_,hOrder,?_⟩
  · intro i y hy
    exact (rows (ord i).1).jet (ord i).2 y hy
  · intro z hy
    constructor
    · intro hz
      obtain ⟨p,hp⟩ := mem_iUnion.mp hz
      obtain ⟨j,hj,_⟩ := (rows p).complete z hp hy
      let i := ord.symm ⟨p,j⟩
      have hi : z.re = x (ord i) z.im := by rw [ord.apply_symm_apply]; exact hj
      refine ⟨i,hi,?_⟩
      intro k hk
      exact ord.injective (hUnique z.im hy (hk.symm.trans hi))
    · rintro ⟨i,hi,_⟩
      have hPoint : z=cartPoint (x (ord i) z.im) z.im := by
        apply Complex.ext
        · simpa only [cartPoint_re] using hi
        · exact (cartPoint_im _ _).symm
      apply mem_iUnion_of_mem (ord i).1
      rw [hPoint]
      exact (rows (ord i).1).point (ord i).2 z.im hy

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_augmented_parent_contact_height_of_physical_events
#print axioms Nuttall.DeficitI.actual_augmented_height_band_order_and_fibre
