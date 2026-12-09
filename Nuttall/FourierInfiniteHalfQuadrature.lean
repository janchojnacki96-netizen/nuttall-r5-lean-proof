import Nuttall.FourierHalfPeriodQuadrature
import Nuttall.FourierIntegralSummableModes

namespace Nuttall

open Set MeasureTheory
open scoped BigOperators

/-- Integrate the convergent, not truncated, Fourier series over the
first half of the period. -/
theorem integral_infinite_fourier_half {T : ℝ} (hT : 0 ≤ T) (c : ℤ → ℂ)
    (hc : Summable (fun k => ‖c k‖)) :
    (∫ x in (0:ℝ)..T/2, ∑' k : ℤ, c k*fourierHalfMode T k x) =
      ∑' k : ℤ, fourierHalfWeight T k*c k := by
  let S := Ioc (0:ℝ) (T/2)
  let μ : Measure ℝ := volume.restrict S
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    dsimp [S]
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top)
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ T/2)]
  calc
    _ = ∑' k : ℤ, (∫ x, fourierHalfMode T k x ∂μ)*c k :=
      integral_tsum_bounded_fourier_modes μ c (fun k => fourierHalfMode T k) hc
        (fun k => (show Continuous (fourierHalfMode T k) by unfold fourierHalfMode; fun_prop).aestronglyMeasurable)
        (fun k => Filter.Eventually.of_forall fun x => (norm_fourierHalfMode T k x).le)
    _ = _ := by
      apply tsum_congr
      intro k
      rw [fourierHalfWeight,intervalIntegral.integral_of_le (by positivity : 0 ≤ T/2)]

/-- Infinite omitted-mode bound for the actual half-period weights.
All discarded integer frequencies have index modulus at least L. -/
theorem norm_fourier_half_infinite_omitted_le {T : ℝ} (hT : 0 ≤ T)
    (K : Finset ℤ) (c : ℤ → ℂ) {q C : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hC : 0 ≤ C) (hc : ∀ k, ‖c k‖ ≤ C*q^k.natAbs) (L : ℕ)
    (hL : ∀ k ∉ K, L ≤ k.natAbs) :
    ‖(∑' k : ℤ, fourierHalfWeight T k*c k)-∑ k ∈ K,fourierHalfWeight T k*c k‖ ≤
      (T/2*C)*(2*q^L/(1-q)) := by
  classical
  let a (k : ℤ) := fourierHalfWeight T k*c k
  let D := T/2*C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hn (k : ℤ) : ‖a k‖ ≤ D*q^k.natAbs := by
    dsimp [a,D]
    rw [norm_mul,mul_assoc]
    exact mul_le_mul (norm_fourierHalfWeight_le hT k) (hc k) (norm_nonneg _) (by positivity)
  have hs : Summable (fun k : ℤ => q^k.natAbs) :=
    summable_of_sum_le (fun k => pow_nonneg hq k.natAbs)
      (fun F => finite_geometric_tail_int F hq hq' 0 (fun _ _ => Nat.zero_le _))
  have hsD := hs.mul_left D
  have has : Summable (fun k => ‖a k‖) := hsD.of_nonneg_of_le (fun _ => norm_nonneg _) hn
  change ‖(∑' k, a k)-∑ k∈K,a k‖ ≤ _
  rw [← has.of_norm.sum_add_tsum_subtype_compl K,add_sub_cancel_left]
  let g (k : ℤ) := if k ∈ K then 0 else a k
  have hts : (∑' k : {k // k ∉ K}, a k) = ∑' k : ℤ, g k := by
    let S : Set ℤ := {k | k ∉ K}
    calc
      _ = ∑' k : ℤ, S.indicator a k := by
        change (∑' k : S, a k) = ∑' k : ℤ, S.indicator a k
        exact tsum_subtype S a
      _ = _ := by
        apply tsum_congr
        intro k
        by_cases H : k∈K <;> simp [S,g,H,Set.indicator]
  rw [hts]
  have hg (k : ℤ) : ‖g k‖ ≤ D*q^k.natAbs := by
    by_cases H : k∈K
    · simp [g,H,mul_nonneg hD (pow_nonneg hq _)]
    · simpa only [g,ite_eq_right H] using hn k
  have hgS : Summable (fun k => ‖g k‖) := hsD.of_nonneg_of_le (fun _ => norm_nonneg _) hg
  refine (norm_tsum_le_tsum_norm hgS).trans (hgS.tsum_le_of_sum_le (fun F => ?_))
  let G := F.filter (fun k => k∉K)
  calc
    _ = ∑ k∈G, ‖g k‖ := by
      simp only [G,Finset.sum_filter,g]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    _ ≤ ∑ k∈G, D*q^k.natAbs := Finset.sum_le_sum fun k _ => hg k
    _ = D*(∑ k∈G,q^k.natAbs) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_geometric_tail_int G hq hq' L
      (fun k hk => hL k (Finset.mem_filter.mp (show k ∈ F.filter _ from hk)).2)) hD

#print axioms integral_infinite_fourier_half
#print axioms norm_fourier_half_infinite_omitted_le

end Nuttall
