import Nuttall.LimitTwoModeFactorial
import Nuttall.LimitTwoPositiveMoment

/-! Conditional extrapolation of the cut-off first-mode model in §6.
The representation of the actual cut-off determinant by a common
positive moment and the bound on the remainder are separate inputs. -/
namespace Nuttall.LimitTwo
open MeasureTheory

noncomputable def normalizedModeMoment {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (X : α → ℝ) (p n : ℕ) : ℝ := powerMoment μ X n / modeNormalizer p n

theorem normalizedModeMoment_extrapolate_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (X : α → ℝ) (p n : ℕ) (hp : p ≤ 2*n+1)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ X x)
    (hi : ∀ j ≤ 2, Integrable (fun x => X x ^ (n+j)) μ)
    (hz : ∀ j ≤ 2, 0 < powerMoment μ X (n+j)) :
    normalizedModeMoment μ X p (n+1)^2 ≤
      3 * normalizedModeMoment μ X p n * normalizedModeMoment μ X p (n+2) := by
  let Z := powerMoment μ X
  let G := modeNormalizer p
  have h0 : 0 < Z n := by simpa [Z] using hz 0 (by decide)
  have hc : 0 ≤ Z n * Z (n+2) := mul_nonneg h0.le (hz 2 (by decide)).le
  have gPos (j : ℕ) : 0 < G j := modeNormalizer_pos _ _
  have E := powerMoment_logConvex μ X hnonneg n hi h0
  change (Z (n+1) / G (n+1))^2 ≤ 3 * (Z n / G n) * (Z (n+2) / G (n+2))
  rw [div_pow]
  calc
    _ ≤ (Z n * Z (n+2)) / G (n+1)^2 := div_le_div_of_nonneg_right E (sq_nonneg _)
    _ ≤ (3 * (Z n * Z (n+2))) / (G n * G (n+2)) := by
      apply (div_le_div_iff₀ (pow_pos (gPos _) _) (mul_pos (gPos _) (gPos _))).mpr
      calc
        _ ≤ (Z n * Z (n+2)) * (3 * G (n+1)^2) :=
          mul_le_mul_of_nonneg_left (modeNormalizer_two_le_three p n hp) hc
        _ = _ := by ring
    _ = _ := by ring

theorem normalizedModeMoment_extrapolate_two {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (X : α → ℝ) (p n : ℕ) (hp : p ≤ 2*n+1)
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ X x)
    (hi : ∀ j ≤ 3, Integrable (fun x => X x ^ (n+j)) μ)
    (hz : ∀ j ≤ 3, 0 < powerMoment μ X (n+j)) :
    normalizedModeMoment μ X p (n+2)^3 ≤
      27 * normalizedModeMoment μ X p n * normalizedModeMoment μ X p (n+3)^2 := by
  let Z := powerMoment μ X
  let G := modeNormalizer p
  have h0 : 0 < Z n := by simpa [Z] using hz 0 (by decide)
  have h1 : 0 < Z (n+1) := hz 1 (by decide)
  have h2 : 0 < Z (n+2) := hz 2 (by decide)
  have hc : 0 ≤ Z n * Z (n+3)^2 := mul_nonneg h0.le (sq_nonneg _)
  have gPos (j : ℕ) : 0 < G j := modeNormalizer_pos _ _
  have E₀ := powerMoment_logConvex μ X hnonneg n (fun j hj => hi j (by omega)) h0
  have E₁ := powerMoment_logConvex μ X hnonneg (n+1) (fun j hj => by
    rw [show n+1+j = n+(j+1) by omega]
    exact hi _ (by omega)) h1
  rw [show n+1+1 = n+2 by omega, show n+1+2 = n+3 by omega] at E₁
  have E := firstMode_moment_extrapolate_two h2 E₀ E₁
  change (Z (n+2) / G (n+2))^3 ≤ 27 * (Z n / G n) * (Z (n+3) / G (n+3))^2
  rw [div_pow, div_pow]
  calc
    _ ≤ (Z n * Z (n+3)^2) / G (n+2)^3 :=
      div_le_div_of_nonneg_right E (pow_pos (gPos _) _).le
    _ ≤ (27 * (Z n * Z (n+3)^2)) / (G n * G (n+3)^2) := by
      apply (div_le_div_iff₀ (pow_pos (gPos _) _)
        (mul_pos (gPos _) (pow_pos (gPos _) _))).mpr
      calc
        _ ≤ (Z n * Z (n+3)^2) * (27 * G (n+2)^3) :=
          mul_le_mul_of_nonneg_left (modeNormalizer_three_le_twentySeven p n hp) hc
        _ = _ := by ring
    _ = _ := by ring

/-- Two-sided multiplicative comparison between cut-off and true
quantities costs κ^(2h+2) in the order-h extrapolation. -/
theorem firstMode_extrapolation_transfer (h : ℕ) {a b d A B D C κ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hApos : 0 ≤ A) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hA : A ≤ κ*a) (hb : b ≤ κ*B) (ht : d ≤ κ*D)
    (hcut : a^(h+1) ≤ C*b*d^h) :
    A^(h+1) ≤ C*κ^(2*h+2)*B*D^h := by
  have hAp : A^(h+1) ≤ (κ*a)^(h+1) := pow_le_pow_left₀ hApos hA _
  calc
    _ ≤ (κ*a)^(h+1) := hAp
    _ ≤ κ^(h+1) * (C*b*d^h) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hcut (pow_nonneg hκ _)
    _ ≤ κ^(h+1) * (C*(κ*B)*(κ*D)^h) := by
      have hh := pow_le_pow_left₀ hd ht h
      gcongr
    _ = _ := by
      rw [mul_pow, show 2*h+2 = (h+1)+1+h by omega, pow_add, pow_add, pow_one]
      ring

/-- The final algebra of (6.1): full-theta concavity and first-mode
extrapolation need only upper comparison at the center and lower
comparison at the rightmost level. No comparison at the target low
level is assumed. -/
theorem firstMode_low_comparison (h : ℕ) {low center right a b d C κ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hc : 0 ≤ center) (hr : 0 < right)
    (hfull : low*right^h ≤ center^(h+1)) (hmodel : b^(h+1) ≤ C*a*d^h)
    (hCenter : center ≤ κ*b) (hRight : d ≤ κ*right) :
    low ≤ C*κ^(2*h+1)*a := by
  apply (mul_le_mul_iff_left₀ (pow_pos hr h)).mp
  calc
    _ ≤ center^(h+1) := hfull
    _ ≤ (κ*b)^(h+1) := pow_le_pow_left₀ hc hCenter _
    _ ≤ κ^(h+1) * (C*a*d^h) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hmodel (pow_nonneg hκ _)
    _ ≤ κ^(h+1) * (C*a*(κ*right)^h) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hRight _)
          (mul_nonneg hC ha)) (pow_nonneg hκ _)
    _ = _ := by
      rw [mul_pow, show 2*h+1 = (h+1)+h by omega, pow_add]
      ring

#print axioms firstMode_low_comparison
#print axioms normalizedModeMoment_extrapolate_one
#print axioms normalizedModeMoment_extrapolate_two
#print axioms firstMode_extrapolation_transfer
end Nuttall.LimitTwo
