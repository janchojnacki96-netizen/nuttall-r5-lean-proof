import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

namespace Nuttall

open scoped BigOperators

/-- Product weights on a finite rectangle satisfy the lattice condition
with equality, since taking coordinatewise min and max permutes the
two factors in each coordinate. -/
theorem schur_product_weight_modular
    {ι κ : Type*} [Fintype ι] [LinearOrder κ]
    (w : ι → κ → ℝ) (x y : ι → κ) :
    (∏ i, w i (x i))*(∏ i, w i (y i)) =
      (∏ i, w i ((x ⊓ y) i))*(∏ i, w i ((x ⊔ y) i)) := by
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change w i (x i)*w i (y i) = w i (min (x i) (y i))*w i (max (x i) (y i))
  rcases le_total (x i) (y i) with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,mul_comm]

/-- An increasing statistic and a decreasing event have nonpositive
covariance under finite product weights. Here the event is written
as an antitone function between zero and one; unnormalized weights
avoid division by an event of zero weight. -/
theorem schur_product_antitone_covariance
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ]
    (w : ι → κ → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (F G : (ι → κ) → ℝ) (hF : Monotone F) (hF₀ : ∀ x, 0 ≤ F x)
    (hG : Antitone G) (hG₁ : ∀ x, G x ≤ 1) :
    let μ := fun x : ι → κ => ∏ i, w i (x i)
    (∑ x, μ x)*(∑ x, μ x*(F x*G x)) ≤
      (∑ x, μ x*F x)*(∑ x, μ x*G x) := by
  classical
  dsimp only
  let μ : (ι → κ) → ℝ := fun x => ∏ i, w i (x i)
  change (∑ x, μ x)*(∑ x, μ x*(F x*G x)) ≤
      (∑ x, μ x*F x)*(∑ x, μ x*G x)
  let C : (ι → κ) → ℝ := fun x => 1-G x
  have HC : Monotone C := fun _ _ h => sub_le_sub_left (hG h) _
  have HC₀ : 0 ≤ C := fun x => sub_nonneg.mpr (hG₁ x)
  have H := fkg (μ:=μ) (f:=F) (g:=C)
    (by intro x; exact Finset.prod_nonneg (fun i _ => hw i (x i)))
    hF₀ HC₀ hF HC (fun x y => (schur_product_weight_modular w x y).le)
  have hC : (∑ x, μ x*C x) = (∑ x, μ x)-(∑ x, μ x*G x) := by
    simp only [C,mul_sub,mul_one,Finset.sum_sub_distrib]
  have hFC : (∑ x, μ x*(F x*C x)) =
      (∑ x, μ x*F x)-(∑ x, μ x*(F x*G x)) := by
    simp only [C,mul_sub,mul_one,Finset.sum_sub_distrib]
  rw [hC,hFC,mul_sub,mul_sub] at H
  nlinarith only [H]

#print axioms schur_product_weight_modular
#print axioms schur_product_antitone_covariance

end Nuttall
