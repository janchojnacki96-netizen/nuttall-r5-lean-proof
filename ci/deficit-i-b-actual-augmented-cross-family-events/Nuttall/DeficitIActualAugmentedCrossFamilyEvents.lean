import Nuttall.DeficitIActualShortOriginalVerticalNativeContact
import Nuttall.DeficitIActualInternalAiryPairwiseAxisContacts
import Nuttall.DeficitICauchyActualRefinedDiagonalFamily

namespace Nuttall.DeficitI
open Complex Set Metric CurvedRoot TruncatedDeformation
noncomputable section

/-- The three separated artificial internal axes after identifying
the negative model ray with the original K. -/
def actualAuxAiryDirection : Option Bool → Bool⊕Bool
  | none => Sum.inl true
  | some k => Sum.inr k

private theorem actualAuxAiryDirection_injective : Function.Injective actualAuxAiryDirection := by
  intro u v h
  cases u <;> cases v <;> simp_all [actualAuxAiryDirection]

set_option maxHeartbeats 3200000 in
/-- Event heights of every encounter between different genuine
families of the expanded physical contour. Existing D native/K and
native/internal incidences are on the same dependent native index;
all short vertical and distinct-internal incidences are derived.
Nothing is asserted about labels at these excluded heights. -/
theorem actual_augmented_physical_cross_family_events
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {a b C₁ : ℝ} {χ : ℝ→ℝ}
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (hC : ∀ tip, 0≤C₁*(E tip).ρ) (hS : ∀ tip, C₁*(E tip).ρ≤S tip)
    (hFrames : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hA : ∀ tip : Bool, (E tip).chart.tip.im=if tip then b else -b)
    (hO : ∀ tip : Bool, (E tip).o=if tip then I else -I)
    (hBank : ∀ bank tip z, z∈(d8StoppedCollarCarrier E false bank ∪
      d8StoppedCollarCarrier E true bank) ∪ (⋃ j, (M bank j).closedSource) →
      (E tip).ρ ≤ ‖z-(E tip).chart.tip‖)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ)
    (hVclear : ∀ tip : Bool, ∀ t∈Ioc 0 (E tip).ρ,
      (E tip).chart.tip+(E tip).o*(t:ℂ)∉d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ) :
    let src := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let Iair := fun tip => d8InternalAirySectorInterfaces (D tip) C₁ (E tip).ρ
    let aux := fun k : Bool×Option Bool => d8InternalAiryUnitAxis (D k.1)
      (actualInternalAiryDirection (actualAuxAiryDirection k.2)) C₁ (E k.1).ρ
    let V := actualOriginalVerticalDiskPiece E
    (∀ i, ((src i).closedSource ∩ curvedCut b χ).Finite) →
    (∀ i, ((src i).closedSource ∩ (Iair false ∪ Iair true)).Finite) →
    ∃ H : Set ℝ, H.Finite ∧ (∀ tip : Bool, (E tip).chart.tip.im∈H ∧ ((E tip).outRay 0).im∈H) ∧
      (∀ i z, z∈(src i).closedSource → (z∈curvedCut b χ ∨ (∃ k, z∈aux k) ∨ (∃ tip, z∈V tip)) → z.im∈H) ∧
      (∀ z, z∈curvedCut b χ → ((∃ k, z∈aux k) ∨ (∃ tip, z∈V tip)) → z.im∈H) ∧
      (∀ k l z, k≠l → z∈aux k → z∈aux l → z.im∈H) ∧
      (∀ k tip z, z∈aux k → z∈V tip → z.im∈H) ∧
      (∀ tip s z, tip≠s → z∈V tip → z∈V s → z.im∈H) := by
  intro src Iair aux V hNativeK hNativeI
  let S₀ := ⋃ i, (src i).closedSource
  let H := (range (fun tip : Bool => (E tip).chart.tip.im) ∪
      range (fun tip : Bool => ((E tip).outRay 0).im)) ∪
    (Complex.im '' (⋃ i, (src i).closedSource ∩ curvedCut b χ) ∪
      Complex.im '' (⋃ i, (src i).closedSource ∩ (Iair false ∪ Iair true)))
  have hFin : H.Finite := (finite_range _ |>.union (finite_range _)).union
    (((finite_iUnion hNativeK).image _).union ((finite_iUnion hNativeI).image _))
  have hTipH (tip : Bool) : (E tip).chart.tip.im∈H :=
    Or.inl (Or.inl ⟨tip,rfl⟩)
  have hOutH (tip : Bool) : ((E tip).outRay 0).im∈H :=
    Or.inl (Or.inr ⟨tip,rfl⟩)
  have hKN (i) {z} (hz : z∈(src i).closedSource) (hk : z∈curvedCut b χ) : z.im∈H :=
    Or.inr (Or.inl ⟨z,mem_iUnion_of_mem i ⟨hz,hk⟩,rfl⟩)
  have hIN (i) {z} (hz : z∈(src i).closedSource) (hk : z∈Iair false ∪ Iair true) : z.im∈H :=
    Or.inr (Or.inr ⟨z,mem_iUnion_of_mem i ⟨hz,hk⟩,rfl⟩)
  have hAux (tip : Bool) (k : Option Bool) : aux (tip,k)⊆actualInternalAiryOffCutInterfaces (D tip) C₁ (E tip).ρ := by
    intro z hz
    cases k with
    | none => exact Or.inl hz
    | some k =>
      have hh : z∈d8InternalAiryOblique (D tip) k C₁ (E tip).ρ := by
        rw [d8InternalAiryOblique_eq_unitAxis]
        exact hz
      cases k
      · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hh)
  have hAuxFull (tip : Bool) (k : Option Bool) : aux (tip,k)⊆Iair tip := by
    intro z hz
    rcases hAux tip k hz with hP|(hL|hR)
    · exact Or.inl (Or.inl hP)
    · exact Or.inr (Or.inl hL)
    · exact Or.inr (Or.inr hR)
  have hAuxB (t : Bool) (k : Option Bool) {z : ℂ} (hz : z∈aux (t,k)) :
      z∈closedBall (E t).chart.tip (E t).ρ :=
    d8InternalAirySectorInterfaces_subset_closedBall (D t) (hAuxFull t k hz)
  have hVB (tip : Bool) {z : ℂ} (hz : z∈V tip) : z∈closedBall (E tip).chart.tip (E tip).ρ := by
    obtain ⟨t,ht,rfl⟩ := hz
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,Complex.norm_mul,(E tip).o_unit,one_mul,
      Complex.norm_of_nonneg ht.1]
    exact ht.2
  have hBOpp (tip s : Bool) (hne : tip≠s) {z : ℂ}
      (h1 : z∈closedBall (E tip).chart.tip (E tip).ρ)
      (h2 : z∈closedBall (E s).chart.tip (E s).ρ) : False := by
    have a1 : z∈(E tip).closedEnvelope := Or.inl h1
    have a2 : z∈(E s).closedEnvelope := Or.inl h2
    cases tip <;> cases s
    · exact hne rfl
    · exact Set.disjoint_left.mp hFrames a2 a1
    · exact Set.disjoint_left.mp hFrames a1 a2
    · exact hne rfl
  have hCircleN {z : ℂ} (tip : Bool) (he : ‖z-(E tip).chart.tip‖=(E tip).ρ) :
      ∃ i, z∈(src i).closedSource := by
    have hm : z∈⋃ p, ((E tip).analyticSource p).closedSource := by
      rw [(E tip).closedCarrier_eq]
      exact Or.inl (Or.inl he)
    obtain ⟨p,hp⟩ := mem_iUnion.mp hm
    have hPar : z∈⋃ i, (d8StoppedContourSource E M i).closedSource :=
      mem_iUnion_of_mem (Sum.inl (tip,p)) hp
    have hUnion : (⋃ i, (src i).closedSource) = ⋃ i, (d8StoppedContourSource E M i).closedSource :=
      CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents E M R)
    rw [←hUnion] at hPar
    exact mem_iUnion.mp hPar
  have hVtip {z : ℂ} (tip : Bool) (hk : z∈curvedCut b χ) (hv : z∈V tip) : z=(E tip).chart.tip := by
    obtain ⟨t,ht,rfl⟩ := hv
    have he : t=0 := by
      have hk' := hk.1
      rw [Complex.add_im,hA tip,hO tip] at hk'
      cases tip
      · have hn : -b≤-b-t := by
          simpa [Complex.mul_im] using hk'.1
        linarith only [hn,ht.1]
      · have hn : b+t≤b := by
          simpa [Complex.mul_im] using hk'.2
        linarith only [hn,ht.1]
    simp only [he,Complex.ofReal_zero,mul_zero,add_zero]
  refine ⟨H,hFin,fun tip => ⟨hTipH tip,hOutH tip⟩,?_,?_,?_,?_,?_⟩
  · intro i z hz hh
    rcases hh with hk|(⟨⟨tip,k⟩,hk⟩|⟨tip,hv⟩)
    · exact hKN i hz hk
    · have hi := hAuxFull tip k hk
      cases tip
      · exact hIN i hz (Or.inl hi)
      · exact hIN i hz (Or.inr hi)
    · obtain ⟨p,k⟩ := i
      have hp : z∈(d8StoppedContourSource E M p).closedSource :=
        ((d8StoppedArcParents E M R) p).source_subset_parent k hz
      have ht := actual_parent_short_original_vertical_contact_is_attachment E M hFrames hBank tip p
        ⟨hp,hv⟩
      rw [mem_singleton_iff.mp ht]
      exact hOutH tip
  · intro z hk hh
    rcases hh with ⟨⟨tip,k⟩,hi⟩|⟨tip,hv⟩
    · have hb : ‖z-(E tip).chart.tip‖≤(E tip).ρ := by
        simpa only [mem_closedBall,dist_eq_norm] using hAuxB tip k hi
      rcases lt_or_eq_of_le hb with hopen|hc
      · have hm : z∈ball (E tip).chart.tip (E tip).ρ := by
          simpa only [mem_ball,dist_eq_norm] using hopen
        rw [actual_internalAiry_offCut_no_new_K_contact (D tip) (E tip).ρ_pos.le (hC tip) (hS tip)
          (hAxis tip) hm hk (hAux tip k hi)]
        exact hTipH tip
      · obtain ⟨i,hp⟩ := hCircleN tip hc
        exact hKN i hp hk
    · rw [hVtip tip hk hv]
      exact hTipH tip
  · rintro ⟨tip,j⟩ ⟨s,k⟩ z hne h1 h2
    by_cases he : tip=s
    · subst s
      have hjk : j≠k := fun he => hne (by rw [he])
      have hi := actual_internalAiry_indexed_axes_inter_eq_tip (D tip)
        (actualAuxAiryDirection j) (actualAuxAiryDirection k)
        (fun he => hjk (actualAuxAiryDirection_injective he)) (E tip).ρ_pos.le (hC tip) (hS tip)
      have hz : z∈aux (tip,j) ∩ aux (tip,k) := ⟨h1,h2⟩
      change z∈d8InternalAiryUnitAxis (D tip) (actualInternalAiryDirection (actualAuxAiryDirection j))
        C₁ (E tip).ρ ∩ d8InternalAiryUnitAxis (D tip)
          (actualInternalAiryDirection (actualAuxAiryDirection k)) C₁ (E tip).ρ at hz
      rw [hi] at hz
      rw [mem_singleton_iff.mp hz]
      exact hTipH tip
    · exact (hBOpp tip s he (hAuxB tip j h1) (hAuxB s k h2)).elim
  · rintro ⟨tip,j⟩ s z hi hv
    by_cases he : tip=s
    · subst s
      obtain ⟨t,ht,rfl⟩ := hv
      by_cases ht₀ : t=0
      · simp only [ht₀,Complex.ofReal_zero,mul_zero,add_zero]
        exact hTipH tip
      · exact (hVclear tip t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),ht.2⟩ (hAuxFull tip j hi)).elim
    · exact (hBOpp tip s he (hAuxB tip j hi) (hVB s hv)).elim
  · intro tip s z hn h1 h2
    exact (hBOpp tip s hn (hVB tip h1) (hVB s h2)).elim

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_augmented_physical_cross_family_events
