import Nuttall.LimitTwoFirstModePositiveIntegral
import Nuttall.LimitTwoGammaPositivePart

/-! Explicit size of the signed part of Q below Y=u in §5. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set
open scoped BigOperators

noncomputable def firstModeFullIntegral (n k : ℕ) (u : ℝ) : ℝ :=
  (∫ y in Ioi (0:ℝ), (y-u)^k * y^n * Real.exp (-y)) / ((n+k).factorial : ℝ)

private theorem repeated_nodeGamma_integrand (n k : ℕ) (u y : ℝ) :
    y^n * (nodePolynomial (fun _ : Fin k => u)).eval y * Real.exp (-y) =
      (y-u)^k*y^n*Real.exp (-y) := by
  simp [nodePolynomial_eval, mul_comm, mul_assoc]

theorem firstModeFullIntegral_sub_positive (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    firstModeFullIntegral n k u - firstModePositiveIntegral n k u =
      polyGammaSmall u (nodePolynomial (fun _ : Fin k => u)) n / ((n+k).factorial : ℝ) := by
  have E := polyGammaIntegral_split (nodePolynomial (fun _ : Fin k => u)) n hu
  simp only [polyGammaIntegral, repeated_nodeGamma_integrand] at E
  unfold firstModeFullIntegral firstModePositiveIntegral
  rw [E, add_div, add_sub_cancel_right]

theorem abs_firstModeFullIntegral_sub_positive_le (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |firstModeFullIntegral n k u - firstModePositiveIntegral n k u| ≤
      u^(n+k+1)/((n+1 : ℝ)*((n+k).factorial:ℝ)) := by
  rw [firstModeFullIntegral_sub_positive n k hu, abs_div, abs_of_nonneg (show 0 ≤ ((n+k).factorial:ℝ) by positivity)]
  calc
    _ ≤ (u^(n+k+1)/(n+1:ℝ))/((n+k).factorial:ℝ) :=
      div_le_div_of_nonneg_right (abs_polyGammaSmall_le (fun _ : Fin k => u) hu
        (fun _ => hu) (fun _ => le_rfl) n) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem firstModePositiveIntegral_eq_polyGamma (n k : ℕ) (u : ℝ) :
    firstModePositiveIntegral n k u =
      polyGammaIntegral u (nodePolynomial (fun _ : Fin k => u)) n / ((n+k).factorial : ℝ) := by
  simp only [firstModePositiveIntegral, polyGammaIntegral, repeated_nodeGamma_integrand]

/-- At the explicit cut-off from §4, the signed part cannot cancel
even half of the positive gamma mass. -/
theorem firstModeFullIntegral_error_le_half (n k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hcut : u ≤ ((n+k+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    |firstModeFullIntegral n k u - firstModePositiveIntegral n k u| ≤
      firstModePositiveIntegral n k u/2 := by
  have E := abs_polyGammaSmall_le_half (fun _ : Fin k => u) hu (fun _ => hu) (fun _ => le_rfl) n hcut
  have hD : 0 < ((n+k).factorial:ℝ) := by positivity
  rw [firstModeFullIntegral_sub_positive n k hu, firstModePositiveIntegral_eq_polyGamma,
    abs_div, abs_of_pos hD]
  calc
    _ ≤ (polyGammaIntegral u (nodePolynomial (fun _ : Fin k => u)) n/2) / ((n+k).factorial : ℝ) :=
      div_le_div_of_nonneg_right E hD.le
    _ = _ := by simp only [div_eq_mul_inv]; ring

theorem firstModeFullIntegral_pos (n k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hcut : u ≤ ((n+k+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    0 < firstModeFullIntegral n k u := by
  have E := (abs_le.mp (firstModeFullIntegral_error_le_half n k hu hcut)).1
  linarith [firstModePositiveIntegral_pos n k hu]

#print axioms firstModeFullIntegral_pos
#print axioms firstModeFullIntegral_sub_positive
#print axioms abs_firstModeFullIntegral_sub_positive_le
end Nuttall.LimitTwo
