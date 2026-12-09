import Nuttall.MomentXiUpperZeroEnumeration

namespace Nuttall

open scoped BigOperators Classical

theorem riemannPhase_radius_eq_height_of_line {p : RiemannUpperZeroTag}
    (h : p.val.1.re=1/2) :
    riemannUpperTagRadius p=riemannUpperTagHeight p := by
  obtain ⟨⟨_,_,hi,_⟩,_⟩ := p.property
  simp [riemannUpperTagRadius,riemannUpperTagHeight,h,Real.sqrt_sq hi.le]

/-- The selected prefix is in the height section whenever that
section consists of critical-line zeros. Repeated ordinates are
permitted; the argument only uses multiplicity-tagged cardinality. -/
theorem riemannPhase_prefix_in_heightSection [Infinite RiemannUpperZeroTag]
    {U : ℝ} {K : ℕ}
    (hline : ∀ p : RiemannUpperZeroTag, riemannUpperTagHeight p≤U → p.val.1.re=1/2)
    (hcount : K≤(riemannUpperTagHeightSection riemannUpperTagRadiusEnumeration U).card) :
    Finset.range K ⊆ riemannUpperTagHeightSection riemannUpperTagRadiusEnumeration U := by
  let e := riemannUpperTagRadiusEnumeration
  let S := riemannUpperTagHeightSection e U
  intro i hi
  by_contra hnot
  have hiK : i<K := Finset.mem_range.mp hi
  have hnot' : ¬riemannUpperTagHeight (e i)≤U :=
    fun h => hnot ((mem_riemannUpperTagHeightSection e U i).mpr h)
  have hs : S ⊆ Finset.range i := by
    intro j hj
    rw [Finset.mem_range]
    by_contra! hji
    have H := (mem_riemannUpperTagHeightSection e U j).mp hj
    have H' := riemannPhase_radius_eq_height_of_line (hline (e j) H)
    apply hnot'
    exact (riemannUpperTagHeight_le_radius (e i)).trans
      ((monotone_riemannUpperTagRadiusEnumeration hji).trans (H'.trans_le H))
  have hsCard := Finset.card_le_card hs
  rw [Finset.card_range] at hsCard
  exact (not_lt_of_ge (hcount.trans hsCard)) hiK

theorem riemannPhase_prefix_secondMoment_le [Infinite RiemannUpperZeroTag]
    {U M : ℝ} {K : ℕ}
    (hline : ∀ p : RiemannUpperZeroTag, riemannUpperTagHeight p≤U → p.val.1.re=1/2)
    (hcount : K≤(riemannUpperTagHeightSection riemannUpperTagRadiusEnumeration U).card)
    (hMom : (∑ i∈riemannUpperTagHeightSection riemannUpperTagRadiusEnumeration U,
      (riemannUpperTagHeight (riemannUpperTagRadiusEnumeration i))^2)≤M) :
    (∑ i∈Finset.range K, (riemannUpperTagHeight (riemannUpperTagRadiusEnumeration i))^2)≤M :=
  (Finset.sum_le_sum_of_subset_of_nonneg (riemannPhase_prefix_in_heightSection hline hcount)
    (fun _ _ _ => sq_nonneg _)).trans hMom

#print axioms riemannPhase_prefix_in_heightSection
#print axioms riemannPhase_prefix_secondMoment_le

end Nuttall
