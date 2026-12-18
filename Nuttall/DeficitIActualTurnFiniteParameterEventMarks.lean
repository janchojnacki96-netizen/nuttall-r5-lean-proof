import Nuttall.DeficitIActualPhysicalTurnHeightCritical
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.DiscreteSubset

namespace Nuttall.DeficitI
open Complex Set Filter Metric LensEndpointAngles LensCommonCollar
open scoped Topology

/-- A compact height piece with only finitely many stationary parameters
has finitely many parameters at each chosen level. Rolle isolates each
level contact, including stationary inflections and end contacts. -/
private theorem compact_height_finite_level_of_finite_critical
    {h : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn h (Icc a b))
    (hcrit : (Icc a b ∩ (deriv h) ⁻¹' {0}).Finite) (y : ℝ) :
    (Icc a b ∩ h ⁻¹' {y}).Finite := by
  let J := Icc a b
  let S := J ∩ h ⁻¹' {y}
  let C := J ∩ (deriv h) ⁻¹' {0}
  have hS : IsCompact S := by
    letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
    have hh : Continuous (fun t : J => h (t:ℝ)) :=
      continuousOn_iff_continuous_restrict.mp hc
    have hK : IsCompact ((fun t : J => h (t:ℝ)) ⁻¹' ({y} : Set ℝ)) :=
      (isClosed_singleton.preimage hh).isCompact
    have hImage : (fun t : J => (t:ℝ)) '' ((fun t : J => h (t:ℝ)) ⁻¹' ({y} : Set ℝ)) = S := by
      ext t
      constructor
      · rintro ⟨⟨x,hx⟩,hy,rfl⟩
        exact ⟨hx,hy⟩
      · intro ht
        exact ⟨⟨t,ht.1⟩,ht.2,rfl⟩
    rw [← hImage]
    exact hK.image continuous_subtype_val
  apply hS.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  let O := (C \ {x})ᶜ
  have hOf : (C \ {x}).Finite := hcrit.subset diff_subset
  have hO : IsOpen O := hOf.isClosed.isOpen_compl
  have hxO : x∈O := by simp [O]
  obtain ⟨e,he,hB⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hxO)
  refine ⟨ball x e,isOpen_ball,?_⟩
  ext t
  constructor
  · intro ht
    have htJ : t∈J := ht.2.1
    have hxJ : x∈J := hx.1
    have hxY : h x=y := hx.2
    have htY : h t=y := ht.2.2
    have hspan {v : ℝ} (hv₁ : min x t ≤ v) (hv₂ : v ≤ max x t) : v∈ball x e := by
      have htDist := Metric.mem_ball.mp ht.1
      rw [Real.dist_eq] at htDist
      rw [Metric.mem_ball,Real.dist_eq]
      rcases le_total x t with he'|he'
      · simp only [min_eq_left he'] at hv₁
        simp only [max_eq_right he'] at hv₂
        exact (abs_of_nonneg (sub_nonneg.mpr hv₁)).trans_lt
          ((sub_le_sub_right hv₂ _).trans_lt (by simpa only [abs_of_nonneg (sub_nonneg.mpr he')] using htDist))
      · simp only [min_eq_right he'] at hv₁
        simp only [max_eq_left he'] at hv₂
        exact (abs_of_nonpos (sub_nonpos.mpr hv₂)).trans_lt
          ((neg_le_neg (sub_le_sub_right hv₁ _)).trans_lt
            (by simpa only [abs_of_nonpos (sub_nonpos.mpr he')] using htDist))
    rcases lt_trichotomy x t with hxt|heq|htx
    · obtain ⟨v,hv,hv₀⟩ := exists_deriv_eq_zero hxt
        (hc.mono (Icc_subset_Icc hxJ.1 htJ.2)) (hxY.trans htY.symm)
      have hvJ : v∈J := ⟨hxJ.1.trans hv.1.le,hv.2.le.trans htJ.2⟩
      have hvO : v∈O := hB (hspan (by simpa only [min_eq_left hxt.le] using hv.1.le)
        (by simpa only [max_eq_right hxt.le] using hv.2.le))
      exact False.elim (hvO ⟨⟨hvJ,hv₀⟩,hv.1.ne'⟩)
    · exact heq.symm
    · obtain ⟨v,hv,hv₀⟩ := exists_deriv_eq_zero htx
        (hc.mono (Icc_subset_Icc htJ.1 hxJ.2)) (htY.trans hxY.symm)
      have hvJ : v∈J := ⟨htJ.1.trans hv.1.le,hv.2.le.trans hxJ.2⟩
      have hvO : v∈O := hB (hspan (by simpa only [min_eq_right htx.le] using hv.1.le)
        (by simpa only [max_eq_left htx.le] using hv.2.le))
      exact False.elim (hvO ⟨⟨hvJ,hv₀⟩,hv.2.ne⟩)
  · intro ht
    have heq : t=x := ht
    subst t
    exact ⟨mem_ball_self he,hx⟩

/-- Pull one shared finite atlas of physical heights back to the literal
native turn's radial parameter. The marks include both joins, every
horizontal tangency, and every preimage of a scheduled height, not
just one preimage per height or only strict turning points. -/
theorem actual_physical_turn_finite_parameter_event_marks
    {q : LensCommonCollar.Scales} {A : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q A F FPrime FSecond Z ZPrime σ)
    (side : Bool) {ρ : ℝ} (hρ : 0<ρ) (hsmall : 2*q.c₁ ≤ q.C₁)
    (hCap : 2*(q.C₁*ρ)<q.S) {heights : Set ℝ} (hLevels : heights.Finite) :
    let L := q.C₁*ρ
    let R := 2*L
    let H := fun t : ℝ => (Z (lensTransition ρ q.c₁ q.C₁ side t)).im
    ({L,R} ∪ (Icc L R ∩ (deriv H ⁻¹' {0} ∪ H ⁻¹' heights))).Finite := by
  intro L R H
  have hC : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  have hL : 0<L := mul_pos hC hρ
  have hH : ContinuousOn H (Icc L R) := by
    intro t ht
    have hB : LensTransitionRange ρ q.c₁ q.C₁ t :=
      ⟨hρ,q.c₁_pos,hC,hsmall,ht.1,ht.2⟩
    have hn : ‖lensTransition ρ q.c₁ q.C₁ side t‖=t :=
      lensPoint_norm t side _ (hL.le.trans ht.1)
    have hm : lensTransition ρ q.c₁ q.C₁ side t∈closedBall (0:ℂ) q.S := by
      simpa only [mem_closedBall,dist_zero_right,hn] using ht.2.trans hCap.le
    have hP : ContinuousAt (fun t => Z (lensTransition ρ q.c₁ q.C₁ side t)) t :=
      ((D.inverse _ hm).1.continuousAt).comp ((lensTransition_jet hB side).1.continuousAt)
    exact (Complex.continuous_im.continuousAt.comp hP).continuousWithinAt
  have hCrit : (Icc L R ∩ (deriv H) ⁻¹' {0}).Finite :=
    actual_physical_turn_finite_height_critical D side hρ hsmall hCap
  have hFibre (y : ℝ) : (Icc L R ∩ H ⁻¹' {y}).Finite :=
    compact_height_finite_level_of_finite_critical hH hCrit y
  have hEvents : (Icc L R ∩ H ⁻¹' heights).Finite := by
    apply (hLevels.biUnion (fun y _ => hFibre y)).subset
    intro t ht
    exact mem_iUnion₂.mpr ⟨H t,ht.2,ht.1,rfl⟩
  have hPair : ({L,R} : Set ℝ).Finite := (finite_singleton R).insert L
  apply ((hPair.union hCrit).union hEvents).subset
  rintro t (ht|⟨ht,ht'|ht'⟩)
  · exact Or.inl (Or.inl ht)
  · exact Or.inl (Or.inr ⟨ht,ht'⟩)
  · exact Or.inr ⟨ht,ht'⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_physical_turn_finite_parameter_event_marks
