import Nuttall.MomentXiSquaredJensenCount
import Nuttall.MomentXiZetaMultiplicity
import Nuttall.MomentXiUpperTagVariable
import Nuttall.SectorMultiplicityCard
import Nuttall.SectorReciprocalSummability

namespace Nuttall

open Complex Filter Metric Set
open scoped BigOperators Topology

noncomputable def riemannUpperTagSquare (p : RiemannUpperZeroTag) : ℂ :=
  (p.val.1-1/2)^2

theorem norm_riemannUpperTagSquare (p : RiemannUpperZeroTag) :
    ‖riemannUpperTagSquare p‖ = riemannUpperTagRadius p^2 := by
  rw [riemannUpperTagSquare,norm_pow,Complex.norm_eq_sqrt_sq_add_sq,riemannUpperTagRadius]
  have hc : (1/2:ℂ)=((1/2:ℝ):ℂ) := by norm_num
  rw [hc]
  simp

theorem finite_riemannUpperTag_square_cut (R : ℝ) :
    ({p : RiemannUpperZeroTag | ‖riemannUpperTagSquare p‖ ≤ R} : Set _).Finite := by
  let Z : Set RiemannUpperZeroTag := {p | ‖riemannUpperTagSquare p‖≤R}
  have HF := finite_riemannUpperStripZeroTags_below (Real.sqrt R)
  refine Set.Finite.of_finite_image (f:=Subtype.val) (HF.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨p,hp,rfl⟩
  have H : riemannUpperTagRadius p ≤ Real.sqrt R := by
    change ‖riemannUpperTagSquare p‖≤R at hp
    rw [norm_riemannUpperTagSquare] at hp
    have := Real.sqrt_le_sqrt hp
    have hrad : 0 ≤ riemannUpperTagRadius p := by
      unfold riemannUpperTagRadius
      exact Real.sqrt_nonneg _
    simpa only [Real.sqrt_sq hrad] using this
  exact ⟨p.property,(riemannUpperTagHeight_le_radius p).trans H⟩

noncomputable def riemannUpperTagSquareCutFintype (R : ℝ) :
    Fintype {p : RiemannUpperZeroTag // ‖riemannUpperTagSquare p‖ ≤ R} :=
  (finite_riemannUpperTag_square_cut R).fintype

private theorem riemannUpperTagXiOrder_eq (p : RiemannUpperZeroTag) :
    analyticOrderAt xiIntegralSquaredSeries.sum (riemannUpperTagSquare p) =
      analyticOrderAt riemannZeta p.val.1 := by
  obtain ⟨⟨h₀,h₁,hi,_⟩,_⟩ := p.property
  have hne : p.val.1≠1/2 := by
    intro he
    rw [he] at hi
    norm_num at hi
  exact analyticOrderAt_squareSeries_eq_riemannZeta h₀ h₁ hne

theorem xiIntegralSquaredSeries_order_ne_top (z : ℂ) :
    analyticOrderAt xiIntegralSquaredSeries.sum z ≠ ⊤ := by
  have H : analyticOrderAt xiIntegralSquaredSeries.sum 0 ≠ ⊤ := by
    rw [(xiIntegralSquaredSeries_analytic 0 (mem_univ _)).analyticOrderAt_eq_zero.mpr
      xiIntegralSquaredSeries_at_zero_ne_zero]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected xiIntegralSquaredSeries_analytic
    isPreconnected_univ (mem_univ 0) (mem_univ z) H

/-- An upper-half-plane tag maps into the divisor at its square,
retaining its index and never confusing two upper zeros. -/
theorem riemannUpperTagSquareCut_card_le_divisor (R : ℝ) :
    letI := riemannUpperTagSquareCutFintype R
    ((Fintype.card {p : RiemannUpperZeroTag // ‖riemannUpperTagSquare p‖≤R} : ℕ):ℤ) ≤
      ∑ᶠ u, MeromorphicOn.divisor xiIntegralSquaredSeries.sum (closedBall 0 R) u := by
  classical
  letI := riemannUpperTagSquareCutFintype R
  let D := MeromorphicOn.divisor xiIntegralSquaredSeries.sum (closedBall 0 R)
  have han : AnalyticOnNhd ℂ xiIntegralSquaredSeries.sum (closedBall 0 R) :=
    xiIntegralSquaredSeries_analytic.mono (subset_univ _)
  let T := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
  let α := {p : RiemannUpperZeroTag // ‖riemannUpperTagSquare p‖≤R}
  have hD (x : α) : D (riemannUpperTagSquare x.val) =
      (analyticOrderNatAt riemannZeta x.val.val.1:ℤ) := by
    have hm : riemannUpperTagSquare x.val∈closedBall (0:ℂ) R := by
      simpa only [mem_closedBall,dist_zero_right] using x.property
    have hf := xiIntegralSquaredSeries_order_ne_top (riemannUpperTagSquare x.val)
    have hE := riemannUpperTagXiOrder_eq x.val
    rw [hE] at hf
    rw [show D (riemannUpperTagSquare x.val) = _ from MeromorphicOn.AnalyticOnNhd.divisor_apply han hm,
      hE,← Nat.cast_analyticOrderNatAt hf,ENat.map_natCast,WithTop.untop₀_coe]
  let point (x : α) : T := ⟨riemannUpperTagSquare x.val,by
    simp only [T,Set.Finite.mem_toFinset,Function.mem_support,hD]
    have hx := x.val.property.2
    exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hx))⟩
  let tag (x : α) : ℕ := x.val.val.2
  let mult (z : T) : ℕ := (D z.val).toNat
  have ht (x : α) : tag x < mult (point x) := by
    simpa only [tag,mult,point,hD,Int.toNat_natCast] using x.val.property.2
  have hinj : Function.Injective (fun x : α => (point x,tag x)) := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    have htEq := congrArg (fun x : T × ℕ => x.2) h
    change p.val.val.2 = q.val.val.2 at htEq
    refine Prod.ext ?_ htEq
    apply centeredSquare_injOn_upper p.val.property.1.2.2.1 q.val.property.1.2.2.1
    exact congrArg (fun x : T × ℕ => x.1.val) h
  have H := card_le_sum_of_multiplicity_tags point tag mult ht hinj
  have H' : (Fintype.card α:ℤ) ≤ (∑ z : T, mult z : ℕ) := by exact_mod_cast H
  have he (z : ℂ) : ((D z).toNat:ℤ)=D z := Int.toNat_of_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg han z)
  rw [Nat.cast_sum] at H'
  simp only [mult,he,Finset.sum_coe_sort] at H'
  have hT : (fun z => D z).support ⊆ ↑T := by
    intro z hz
    simpa only [T,Finset.mem_coe,Set.Finite.mem_toFinset] using hz
  change _ ≤ ∑ᶠ z, D z
  rw [finsum_eq_finsetSum_of_support_subset _ hT]
  exact H'

private theorem riemannUpperTagSquare_uniform_min :
    ∃ b : ℝ, 0<b ∧ ∀ p : RiemannUpperZeroTag, b≤‖riemannUpperTagSquare p‖ := by
  have hcont : Continuous xiIntegralSquaredSeries.sum := by
    rw [← continuousOn_univ]
    exact xiIntegralSquaredSeries_analytic.continuousOn
  have hop : IsOpen {z : ℂ | xiIntegralSquaredSeries.sum z≠0} :=
    isOpen_ne_fun hcont continuous_const
  obtain ⟨b,hb,hsub⟩ := Metric.isOpen_iff.mp hop 0 xiIntegralSquaredSeries_at_zero_ne_zero
  refine ⟨b,hb,?_⟩
  intro p
  apply le_of_not_gt
  intro hp
  have hm : riemannUpperTagSquare p∈ball (0:ℂ) b := by
    simpa only [mem_ball,dist_zero_right] using hp
  exact hsub hm ((xiIntegralSquaredSeries_eq_zero_iff_riemannZeta
    p.property.1.1 p.property.1.2.1).mpr p.property.1.2.2.2)

/-- The actual factor norms are summable, by multiplicity transfer,
Jensen's bound, and geometric shell summation. -/
theorem summable_norm_riemannUpperTagVariable :
    Summable (fun p : RiemannUpperZeroTag => ‖riemannUpperTagVariable p‖) := by
  obtain ⟨b,hb,hmin⟩ := riemannUpperTagSquare_uniform_min
  obtain ⟨C,_,hC⟩ := xiIntegralSquaredSeries_geometric_zero_count
  letI (n : ℕ) : Fintype {p : RiemannUpperZeroTag // ‖riemannUpperTagSquare p‖≤(16:ℝ)^n} :=
    riemannUpperTagSquareCutFintype ((16:ℝ)^n)
  have hc (n : ℕ) :
      (Fintype.card {p : RiemannUpperZeroTag // ‖riemannUpperTagSquare p‖≤(16:ℝ)^n}:ℝ) ≤ C*8^n := by
    have H := riemannUpperTagSquareCut_card_le_divisor ((16:ℝ)^n)
    refine le_trans ?_ (hC n)
    exact_mod_cast H
  have H := summable_inv_of_geometric_cut_count (fun p => ‖riemannUpperTagSquare p‖) hb hmin hc
  simpa only [norm_riemannUpperTagSquare,norm_riemannUpperTagVariable] using H

#print axioms summable_norm_riemannUpperTagVariable

end Nuttall
