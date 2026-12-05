import Nuttall.SectorRadiusSeparation
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Nuttall

open scoped BigOperators

/-- Nearby factors on a separated circle are bounded below by
the inverse of an upper bound on the corresponding radii. -/
theorem near_product_norm_ge_of_separation {α : Type*} (S : Finset α)
    (w : α → ℂ) (z : ℂ) {B : ℝ} (hB : 0<B)
    (hnz : ∀ i∈S, w i≠0) (hcut : ∀ i∈S, ‖w i‖≤B)
    (hsep : ∀ i∈S, 1≤‖w i-z‖) :
    (1/B)^S.card ≤ ‖∏ i ∈ S,(1-z/w i)‖ := by
  rw [Complex.norm_prod,← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro i hi
  rw [show 1-z/w i=(w i-z)/w i by field_simp [hnz i hi],norm_div]
  have hw : 0<‖w i‖ := norm_pos_iff.mpr (hnz i hi)
  exact (div_le_div_of_nonneg_left zero_le_one hw (hcut i hi)).trans
    (div_le_div_of_nonneg_right (hsep i hi) hw.le)

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (h₀ : 0≤x) (h₁ : x≤1/2) :
    Real.exp (-2*x) ≤ 1-x := by
  have hp : 0<1-x := by linarith only [h₁]
  rw [← Real.exp_log hp]
  apply Real.exp_le_exp.mpr
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
  calc
    -2*x ≤ -x/(1-x) := by
      apply (le_div_iff₀ hp).mpr
      nlinarith only [mul_nonneg h₀ (show 0≤1-2*x by linarith only [h₁])]
    _ = 1-(1-x)⁻¹ := by field_simp; ring

/-- Far factors admit a uniform exponential lower bound from their
reciprocal radius mass. It applies to arbitrary finite truncations. -/
theorem far_product_norm_ge_of_small_ratio {α : Type*} (S : Finset α)
    (w : α → ℂ) (z : ℂ) (hfar : ∀ i∈S, ‖z/w i‖≤1/2) :
    Real.exp (-2*∑ i∈ S,‖z/w i‖) ≤ ‖∏ i ∈ S,(1-z/w i)‖ := by
  rw [Complex.norm_prod,Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_
  intro i hi
  refine (exp_neg_two_mul_le_one_sub (norm_nonneg _) (hfar i hi)).trans ?_
  simpa only [norm_one] using norm_sub_norm_le (1:ℂ) (z/w i)

#print axioms near_product_norm_ge_of_separation
#print axioms far_product_norm_ge_of_small_ratio

end Nuttall
