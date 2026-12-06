import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! One-dimensional tail estimates for the integral in §3.
The polynomial estimate and the identification of the integrand are
separate from the exponential comparison. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set

private theorem exp_tangent_tail {B u : ℝ} :
    Real.exp (4*B) * (1+4*(u-B)) ≤ Real.exp (4*u) := by
  calc
    _ ≤ Real.exp (4*B) * Real.exp (4*(u-B)) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4*(u-B))])
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Absorb the growth exp(D u) into a quarter of the decaying exponent. -/
theorem superexp_tail_pointwise {B u X D : ℝ} (hB : 1/4 ≤ B) (hu : B ≤ u)
    (hX : 0 ≤ X) (hD : 0 ≤ D) (hstart : 4*D*B ≤ X*Real.exp (4*B)) :
    Real.exp (D*u-X*Real.exp (4*u)) ≤
      Real.exp (-(3/4)*(X*Real.exp (4*B))) *
        Real.exp (-(3*(X*Real.exp (4*B)))*(u-B)) := by
  let K := X*Real.exp (4*B)
  have ht := mul_le_mul_of_nonneg_left (exp_tangent_tail (B := B) (u := u)) hX
  have ht' : K*(1+4*(u-B)) ≤ X*Real.exp (4*u) := by
    simpa [K, mul_assoc] using ht
  have hBu : u ≤ B*(1+4*(u-B)) := by
    nlinarith only [mul_nonneg (show 0 ≤ 4*B-1 by linarith) (sub_nonneg.mpr hu)]
  have hs : 4*D*u ≤ K*(1+4*(u-B)) := by
    calc
      _ ≤ (4*D)*(B*(1+4*(u-B))) := mul_le_mul_of_nonneg_left hBu (by positivity)
      _ = (4*D*B)*(1+4*(u-B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hstart (by positivity)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change _ ≤ -(3/4)*K + -(3*K)*(u-B)
  linarith only [ht', hs]

/-- Exact elementary integral of the affine exponential majorant. -/
theorem integral_exp_affine_tail (B k : ℝ) (hk : 0 < k) :
    (∫ u in Ioi B, Real.exp (-k*(u-B))) = 1/k := by
  have E (u : ℝ) : Real.exp (-k*(u-B)) = Real.exp (k*B) * Real.exp (-k*u) := by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [E]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -k < 0)]
  have H : Real.exp (k*B)*Real.exp (-k*B) = 1 := by rw [← Real.exp_add]; simp
  rw [show (-Real.exp (-k*B) / -k) = Real.exp (-k*B)/k by simp, ← mul_div_assoc, H]

/-- The uniform one-coordinate tail upper bound once the integrand
has been majorized by A exp(D u - X exp(4u)). -/
theorem integral_superexp_tail_le (f : ℝ → ℝ) {B X D A : ℝ}
    (hB : 1/4 ≤ B) (hX : 0 < X) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hstart : 4*D*B ≤ X*Real.exp (4*B))
    (hfi : IntegrableOn f (Ioi B))
    (hmajor : ∀ u ∈ Ioi B, f u ≤ A*Real.exp (D*u-X*Real.exp (4*u))) :
    (∫ u in Ioi B, f u) ≤
      A*Real.exp (-(3/4)*(X*Real.exp (4*B)))/(3*(X*Real.exp (4*B))) := by
  let K := X*Real.exp (4*B)
  let C := A*Real.exp (-(3/4)*K)
  have hK : 0 < K := by dsimp [K]; positivity
  have hk : 0 < 3*K := by positivity
  have E (u : ℝ) : Real.exp (-(3*K)*(u-B)) =
      Real.exp (3*K*B) * Real.exp (-(3*K)*u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hInt : IntegrableOn (fun u => C*Real.exp (-(3*K)*(u-B))) (Ioi B) := by
    simp_rw [E]
    exact ((integrableOn_exp_mul_Ioi (a := -(3*K)) (by linarith) B).const_mul _).const_mul _
  calc
    _ ≤ ∫ u in Ioi B, C*Real.exp (-(3*K)*(u-B)) := by
      apply setIntegral_mono_on hfi hInt measurableSet_Ioi
      intro u hu
      refine (hmajor u hu).trans ?_
      dsimp [C, K]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (superexp_tail_pointwise hB hu.le hX.le hD hstart) hA
    _ = _ := by rw [integral_const_mul, integral_exp_affine_tail _ _ hk]; dsimp [C, K]; ring

#print axioms superexp_tail_pointwise
#print axioms integral_superexp_tail_le
end Nuttall.LimitTwo
