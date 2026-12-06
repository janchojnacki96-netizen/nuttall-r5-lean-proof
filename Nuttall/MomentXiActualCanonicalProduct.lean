import Nuttall.MomentXiSquaredZerosComplete
import Nuttall.MomentXiUpperTagSummability
import Nuttall.MomentXiNormalizedNonpolynomial
import Nuttall.SectorGeometricCanonicalProduct

namespace Nuttall

open Complex Set
open scoped BigOperators

private theorem riemannUpperTagSquare_ne_zero (p : RiemannUpperZeroTag) :
    riemannUpperTagSquare p≠0 := by
  apply pow_ne_zero
  apply sub_ne_zero.mpr
  intro h
  have H := p.property.1.2.2.1
  rw [h] at H
  norm_num at H

private theorem xiNormalizedSquare_differentiable : Differentiable ℂ xiNormalizedSquare := by
  intro z
  have hc : AnalyticAt ℂ (fun _ : ℂ => ((riemannXiEvenCoefficient 0:ℝ):ℂ)⁻¹) z :=
    analyticAt_const
  exact (hc.mul (xiIntegralSquaredSeries_analytic z (mem_univ z))).differentiableAt

private theorem xiNormalizedSquare_zero_eq_one : xiNormalizedSquare 0=1 := by
  rw [xiNormalizedSquare,xiIntegralSquaredSeries_sum_zero]
  have h : (riemannXiEvenCoefficient 0:ℂ)≠0 := by
    rw [← xiIntegralSquaredSeries_sum_zero]
    exact xiIntegralSquaredSeries_at_zero_ne_zero
  exact inv_mul_cancel₀ h

private theorem xiNormalizedSquare_order_eq_squared (a : ℂ) :
    analyticOrderAt xiNormalizedSquare a = analyticOrderAt xiIntegralSquaredSeries.sum a := by
  let c : ℂ := ((riemannXiEvenCoefficient 0:ℝ):ℂ)⁻¹
  have hc : c≠0 := by
    apply inv_ne_zero
    rw [← xiIntegralSquaredSeries_sum_zero]
    exact xiIntegralSquaredSeries_at_zero_ne_zero
  have hAc : AnalyticAt ℂ (fun _ : ℂ => c) a := analyticAt_const
  have H := analyticOrderAt_mul hAc (xiIntegralSquaredSeries_analytic a (mem_univ a))
  change analyticOrderAt xiNormalizedSquare a =
    analyticOrderAt (fun _ : ℂ => c) a + analyticOrderAt xiIntegralSquaredSeries.sum a at H
  rw [hAc.analyticOrderAt_eq_zero.mpr hc,zero_add] at H
  exact H

private noncomputable def riemannUpperTagSquareFiber (a : ℂ) :
    Set RiemannUpperZeroTag := {p | riemannUpperTagSquare p=a}

private theorem finite_riemannUpperTagSquareFiber (a : ℂ) :
    (riemannUpperTagSquareFiber a).Finite :=
  (finite_riemannUpperTag_square_cut ‖a‖).subset (fun _ h => le_of_eq (congrArg norm h))

private noncomputable def riemannUpperTagSquareFiberFinset (a : ℂ) :
    Finset RiemannUpperZeroTag := (finite_riemannUpperTagSquareFiber a).toFinset

/-- At a zero there is exactly one upper point and there is exactly
one tag for each unit of its analytic multiplicity. -/
theorem xiNormalizedSquare_order_eq_tag_fiber_card (a : ℂ) :
    analyticOrderAt xiNormalizedSquare a =
      (riemannUpperTagSquareFiberFinset a).card := by
  classical
  rw [xiNormalizedSquare_order_eq_squared]
  by_cases ha : xiIntegralSquaredSeries.sum a=0
  · have H : a ∈ {z | xiIntegralSquaredSeries.sum z=0} := ha
    rw [xiIntegralSquaredSeries_zeros_eq_image] at H
    obtain ⟨s,hs,he⟩ := H
    let m := analyticOrderNatAt riemannZeta s
    let S := riemannUpperTagSquareFiberFinset a
    have Hm : ∀ p : RiemannUpperZeroTag, p∈S ↔ p.val.1=s := by
      intro p
      change p∈(finite_riemannUpperTagSquareFiber a).toFinset ↔ _
      rw [Set.Finite.mem_toFinset]
      change (p.val.1-1/2)^2=a ↔ _
      constructor
      · intro H
        exact centeredSquare_injOn_upper p.property.1.2.2.1 hs.2.2.1 (H.trans he.symm)
      · intro H
        simpa only [H] using he
    let e : ↥S ≃ Fin m :=
      { toFun := fun p => ⟨p.val.val.2,by simpa only [m,(Hm p.val).mp p.property] using p.val.property.2⟩
        invFun := fun j => ⟨⟨(s,j.val),hs,j.isLt⟩,(Hm _).mpr rfl⟩
        left_inv := fun p => Subtype.ext (Subtype.ext
          (Prod.ext ((Hm p.val).mp p.property).symm rfl))
        right_inv := fun j => Fin.ext rfl }
    have hCard := Fintype.card_congr e
    simp only [Fintype.card_coe,Fintype.card_fin] at hCard
    have hf := xiIntegralSquaredSeries_order_ne_top a
    have hsne : s≠1/2 := by
      intro H
      have hi := hs.2.2.1
      rw [H] at hi
      norm_num at hi
    have hO := analyticOrderAt_squareSeries_eq_riemannZeta hs.1 hs.2.1 hsne
    change (s-1/2)^2=a at he
    rw [he] at hO
    rw [hO] at hf
    change analyticOrderAt xiIntegralSquaredSeries.sum a = (S.card:ℕ∞)
    rw [hO,← Nat.cast_analyticOrderNatAt hf,hCard]
  · have hEmpty : riemannUpperTagSquareFiberFinset a=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := (Set.Finite.mem_toFinset _).mp hp
      change (p.val.1-1/2)^2=a at h
      rw [← h] at ha
      exact ha ((xiIntegralSquaredSeries_eq_zero_iff_riemannZeta
        p.property.1.1 p.property.1.2.1).mpr p.property.1.2.2.2)
    rw [hEmpty,Finset.card_empty,Nat.cast_zero]
    exact (xiIntegralSquaredSeries_analytic a (mem_univ _)).analyticOrderAt_eq_zero.mpr ha

/-- The actual canonical product over the upper zeta tags,
normalized at zero in the squared variable. -/
theorem xiNormalizedSquare_eq_actual_tag_tprod :
    xiNormalizedSquare = fun z : ℂ => ∏' p : RiemannUpperZeroTag,
      (1+riemannUpperTagVariable p*z) := by
  classical
  let w := riemannUpperTagSquare
  let S := fun n : ℕ => (finite_riemannUpperTag_square_cut ((16:ℝ)^(n+1))).toFinset
  obtain ⟨C,hC,hCount⟩ := xiIntegralSquaredSeries_geometric_zero_count
  obtain ⟨A,hA,hGrowth⟩ := xiNormalizedSquare_geometric_growth
  have hFactor (p : RiemannUpperZeroTag) (z : ℂ) :
      1-z/w p=1+riemannUpperTagVariable p*z := by
    have H : (⟨p.val.1.re-1/2,p.val.1.im⟩:ℂ)=p.val.1-1/2 := by
      apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
    rw [riemannUpperTagVariable,sectorZeroVariable,H,div_eq_mul_inv]
    dsimp [w,riemannUpperTagSquare]
    ring
  have hNorm (p : RiemannUpperZeroTag) : ‖(w p)⁻¹‖=‖riemannUpperTagVariable p‖ := by
    rw [norm_inv,norm_riemannUpperTagVariable,norm_riemannUpperTagSquare]
  have hs : Summable (fun p => ‖(w p)⁻¹‖) := by
    simpa only [hNorm] using summable_norm_riemannUpperTagVariable
  have hmem (n : ℕ) (p : RiemannUpperZeroTag) : p∈S n ↔ ‖w p‖≤(16:ℝ)^(n+1) :=
    Set.Finite.mem_toFinset _
  have hSize (n : ℕ) : ((S n).card:ℝ)≤(8*C)*8^n := by
    have H := riemannUpperTagSquareCut_card_le_divisor ((16:ℝ)^(n+1))
    letI : Fintype {p : RiemannUpperZeroTag // ‖w p‖≤(16:ℝ)^(n+1)} :=
      riemannUpperTagSquareCutFintype _
    have hF : (Fintype.card ↥(S n)) =
        @Fintype.card {p : RiemannUpperZeroTag // ‖w p‖≤(16:ℝ)^(n+1)}
          (riemannUpperTagSquareCutFintype _) := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivProp (funext fun p => propext (hmem n p))
    rw [Fintype.card_coe] at hF
    have HB : ((S n).card:ℝ)≤
        ((∑ᶠ u, MeromorphicOn.divisor xiIntegralSquaredSeries.sum
          (Metric.closedBall 0 ((16:ℝ)^(n+1))) u : ℤ):ℝ) := by
      rw [hF]
      exact_mod_cast H
    exact HB.trans ((hCount (n+1)).trans_eq (by rw [pow_succ]; ring))
  have H := entire_eq_canonical_product_of_geometric_counts
    w xiNormalizedSquare S riemannUpperTagSquareFiberFinset hA (by positivity : 0≤8*C)
    xiNormalizedSquare_differentiable xiNormalizedSquare_zero_eq_one
    riemannUpperTagSquare_ne_zero hs (fun a i => Set.Finite.mem_toFinset _)
    xiNormalizedSquare_order_eq_tag_fiber_card hmem hSize hGrowth
  simpa only [hFactor] using H

theorem infinite_riemannUpperZeroTag : Infinite RiemannUpperZeroTag := by
  classical
  by_contra! h
  letI : Finite RiemannUpperZeroTag := h
  letI := Fintype.ofFinite RiemannUpperZeroTag
  exact xiNormalizedSquare_ne_finset_linear_product Finset.univ riemannUpperTagVariable
    (by simpa only [tprod_fintype] using xiNormalizedSquare_eq_actual_tag_tprod)

#print axioms xiNormalizedSquare_eq_actual_tag_tprod
#print axioms infinite_riemannUpperZeroTag

end Nuttall
