import Nuttall.LimitTwoJensenBudget

/-! Exact Jensen zero counts for the reciprocal product in §9, including repeated roots. -/

namespace Nuttall.LimitTwo

open Complex Metric MeromorphicOn
open scoped BigOperators

noncomputable section

def reciprocalRootProduct {ι : Type*} (S : Finset ι) (ρ : ι → ℂ) (w : ℂ) : ℂ :=
  ∏ i ∈ S, (1 + ρ i * w)

/-- Substitute into a monic split product and cancel the reciprocal powers. -/
theorem reciprocalRootProduct_eq_eval {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {w : ℂ} (hw : w ≠ 0) :
    reciprocalRootProduct S ρ w =
      (-w) ^ S.card * ∏ i ∈ S, (-w⁻¹ - ρ i) := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  field_simp
  ring

private theorem affine_factor_eq {ρ : ℂ} (hρ : ρ ≠ 0) :
    (fun w : ℂ => 1 + ρ * w) = ρ • (· - (-ρ⁻¹)) := by
  ext w
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [sub_neg_eq_add, mul_add, mul_inv_cancel₀ hρ]
  ring

private theorem affine_order_ne_top (ρ w : ℂ) :
    meromorphicOrderAt (fun z : ℂ => 1 + ρ * z) w ≠ ⊤ := by
  by_cases h : ρ = 0
  · simp [h, meromorphicOrderAt_const]
  rw [affine_factor_eq h, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt h]
  by_cases hw : w = -ρ⁻¹
  · subst w
    rw [meromorphicOrderAt_id_sub_const]
    simp
  · have h0 : meromorphicOrderAt (· - (-ρ⁻¹)) w = (0 : ℤ) := by
      exact (meromorphicOrderAt_eq_int_iff (by fun_prop)).mpr
        ⟨(· - (-ρ⁻¹)), by fun_prop, sub_ne_zero.mpr hw, by simp⟩
    rw [h0]
    simp

private theorem affine_divisor_apply (ρ w : ℂ) (x : ℝ) :
    divisor (fun z : ℂ => 1 + ρ * z) (closedBall 0 (1 / x)) w =
      if ρ ≠ 0 ∧ w = -ρ⁻¹ ∧ ‖w‖ ≤ 1 / x then (1 : ℤ) else 0 := by
  classical
  by_cases h : ρ = 0
  · simp [h, divisor_const]
  rw [affine_factor_eq h, divisor_const_smul h]
  by_cases hw : w = -ρ⁻¹
  · subst w
    by_cases hmem : ‖(-ρ⁻¹ : ℂ)‖ ≤ 1 / x
    · have hball : -ρ⁻¹ ∈ closedBall (0 : ℂ) (1 / x) := by
        simpa [mem_closedBall, dist_eq_norm] using hmem
      rw [divisor_sub_const_self hball, ite_eq_left ⟨h, rfl, hmem⟩]
    · have hball : -ρ⁻¹ ∉ closedBall (0 : ℂ) (1 / x) := by
        simpa [mem_closedBall, dist_eq_norm] using hmem
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hball]
      exact (ite_eq_right (fun hh => hmem hh.2.2)).symm
  · rw [divisor_sub_const_of_ne hw]
    simp [hw]

theorem reciprocalRootProduct_divisor_sum {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {x : ℝ} (hx : 0 < x) :
    (∑ᶠ w, divisor (reciprocalRootProduct S ρ) (closedBall 0 (1 / x)) w) =
      ((S.filter fun i => x ≤ ‖ρ i‖).card : ℤ) := by
  classical
  let T : Finset ℂ := S.image (fun i => -(ρ i)⁻¹)
  have hdiv :
      divisor (reciprocalRootProduct S ρ) (closedBall 0 (1 / x)) =
        ∑ i ∈ S, divisor (fun z : ℂ => 1 + ρ i * z) (closedBall 0 (1 / x)) := by
    exact divisor_fun_prod (fun i hi => by fun_prop) (fun i hi w hw => affine_order_ne_top _ _)
  have happly (w : ℂ) :
      divisor (reciprocalRootProduct S ρ) (closedBall 0 (1 / x)) w =
        ∑ i ∈ S, if ρ i ≠ 0 ∧ w = -(ρ i)⁻¹ ∧ ‖w‖ ≤ 1 / x then (1 : ℤ) else 0 := by
    rw [hdiv]
    simp [affine_divisor_apply]
  have hsupport : Function.support (fun w => divisor (reciprocalRootProduct S ρ)
      (closedBall 0 (1 / x)) w) ⊆ (T : Set ℂ) := by
    intro w hw
    by_contra hn
    apply hw
    change divisor (reciprocalRootProduct S ρ) (closedBall 0 (1 / x)) w = 0
    rw [happly]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : w ≠ -(ρ i)⁻¹ := fun ht => hn (by
      change w ∈ T
      exact Finset.mem_image.mpr ⟨i, hi, ht.symm⟩)
    simp [hne]
  rw [finsum_eq_finsetSum_of_support_subset _ hsupport]
  simp_rw [happly]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ S, if x ≤ ‖ρ i‖ then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hT : -(ρ i)⁻¹ ∈ T := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      rw [Finset.sum_eq_single_of_mem _ hT]
      · by_cases hρ : ρ i = 0
        · simp [hρ, hx.not_ge]
        · have habs : 0 < ‖ρ i‖ := norm_pos_iff.mpr hρ
          have hne' : ρ i ≠ 0 := hρ
          simp only [norm_neg, norm_inv, one_div, inv_le_inv₀ habs hx, true_and]
          by_cases hle : x ≤ ‖ρ i‖
          · rw [ite_eq_left ⟨hne', hle⟩, ite_eq_left hle]
          · rw [ite_eq_right (fun h => hle h.2), ite_eq_right hle]
      · intro w hw hne
        simp [hne]
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- Jensen's one-threshold mass bound for the reciprocal product itself, with no counting hypothesis. -/
theorem reciprocalRootProduct_mass_le {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {E K a x : ℝ} (ha : 0 < a) (hx : 0 < x) (hE : 1 ≤ E) (hK : 0 ≤ K)
    (hb : ∀ w ∈ sphere (0 : ℂ) (2 / x),
      ‖reciprocalRootProduct S ρ w‖ ≤ E * Real.exp (K * ‖w‖)) :
    ∑ i ∈ S, min 1 (‖ρ i‖ / a) ≤
      (S.card : ℝ) * (x / a) + (Real.log E + 2 * K / x) / Real.log 2 := by
  refine rootMass_le_jensen S ρ ha hx hE hK ?_ ?_ hb ?_
  · simp [reciprocalRootProduct]
  · unfold reciprocalRootProduct
    apply Finset.analyticOnNhd_fun_prod
    intro i hi
    fun_prop
  · rw [reciprocalRootProduct_divisor_sum S ρ hx, Int.cast_natCast]

end

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.reciprocalRootProduct_mass_le
