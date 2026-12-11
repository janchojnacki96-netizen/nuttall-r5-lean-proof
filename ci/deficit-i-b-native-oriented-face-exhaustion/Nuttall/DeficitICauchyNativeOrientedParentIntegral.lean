import Nuttall.DeficitICauchyActualNativeShortRadialSources
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory
open scoped Interval BigOperators
noncomputable section

/-- The exact parent Cauchy integrand for one scalar row entry,
including the D operator's signed tangent and (2πi)⁻¹. -/
def nativeParentCauchyIntegrand (σ : ℂ) (γ v : ℝ→ℂ) (F : ℂ→ℂ) (z : ℂ)
    (t : ℝ) : ℂ :=
  (cauchyArcCauchyScale σ * (v t/(γ t-z))) * F (γ t)

/-- A genuine native D cell contributes the identical translated
parent integral, with no extra minus sign and no discrepancy from
choosing the L² representative. -/
theorem nativeCell_cauchy_apply_eq_parent_interval
    {A : CauchyAnalyticSource} {γ v : ℝ→ℂ} {L a κ m : ℝ}
    (W : CauchyNativeParentArcCell A γ v L a κ m)
    (σ : ℂ) (f : CauchyArcL2) (F : ℂ→ℂ) (z : ℂ)
    (hf : ∀ᵐ s ∂volume.restrict A.support, f s=F (A.point s)) :
    A.apply σ f z = ∫ t in Icc a (a+m), nativeParentCauchyIntegrand σ γ v F z t := by
  let g := nativeParentCauchyIntegrand σ γ v F z
  have hEq : A.apply σ f z = ∫ s in A.support, g (a+s) := by
    unfold CauchyAnalyticSource.apply
    apply integral_congr_ae
    filter_upwards [hf,ae_restrict_mem A.support_measurable] with s hfs hs
    rw [hfs,W.point hs,W.tangent hs]
    rfl
  rw [hEq,W.support,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le W.shortData.length_nonneg,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right W.shortData.length_nonneg)]
  simpa only [add_zero] using (intervalIntegral.integral_comp_add_left
    (f := g) (a := (0:ℝ)) (b := m) a)

/-- The true equal-grid arclength subcells from the fixed D parent
sum to its literal, oriented parent Cauchy integral. This is not a
set-equality substitution: each native support, point, tangent and
density representative has its exact previously verified role. -/
theorem nativeShortSubdivision_sum_cauchy_apply_eq_parent
    {γ v : ℝ→ℂ} {κ L : ℝ}
    (N : D8NativeShortSubdivision γ v κ L) (hL : 0 ≤ L) (σ : ℂ)
    (F : ℂ→ℂ) (z : ℂ) (f : Fin (cauchyArcSubdivision_count κ L) → CauchyArcL2)
    (hf : ∀ i, ∀ᵐ s ∂volume.restrict (N.source i).support, f i s=F ((N.source i).point s))
    (hInt : IntegrableOn (nativeParentCauchyIntegrand σ γ v F z) (Icc 0 L)) :
    (∑ i, (N.source i).apply σ (f i) z) =
      ∫ t in Icc 0 L, nativeParentCauchyIntegrand σ γ v F z t := by
  let g := nativeParentCauchyIntegrand σ γ v F z
  have hOne (i : Fin (cauchyArcSubdivision_count κ L)) :
      (N.source i).apply σ (f i) z = ∫ t in cauchyArcSubdivision_partition κ L i, g t := by
    rw [nativeCell_cauchy_apply_eq_parent_interval (N.cellChart i) σ (f i) F z (hf i),
      cauchyArcSubdivision_partition,cauchyArcSubdivision_end_eq,integral_Icc_eq_integral_Ioc]
  simp_rw [hOne]
  rw [← integral_iUnion_fintype]
  · exact setIntegral_congr_set (cauchyArcSubdivision_partition_ae_union κ hL)
  · intro i
    exact measurableSet_Ioc
  · intro i j hij
    exact cauchyArcSubdivision_partition_disjoint κ hL hij
  · intro i
    apply hInt.mono_set
    intro t ht
    exact cauchyArcSubdivision_closed_subset κ hL i ⟨ht.1.le,ht.2⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.nativeCell_cauchy_apply_eq_parent_interval
#print axioms Nuttall.DeficitI.nativeShortSubdivision_sum_cauchy_apply_eq_parent
