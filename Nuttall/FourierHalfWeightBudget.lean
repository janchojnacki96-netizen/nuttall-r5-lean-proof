import Nuttall.FourierHalfPeriodError
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.Interval

namespace Nuttall

open scoped BigOperators

theorem norm_fourierHalfWeight_le_inverse_index {T : ℝ} (hT : 0 < T) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierHalfWeight T k‖ ≤ T/(Real.pi*|(k:ℝ)|) := by
  have hnum : ‖((-1:ℂ)^k)-1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_zpow,norm_neg,norm_one,one_zpow]
    norm_num
  have hab : |(k:ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hk)
  rw [fourierHalfWeight_eq_of_ne_zero hT hk,norm_div]
  have hden : ‖(((2:ℂ)*Real.pi*Complex.I*(k:ℂ))/(T:ℂ))‖ =
      2*Real.pi*|(k:ℝ)|/T := by
    rw [show (k:ℂ)=((k:ℝ):ℂ) by push_cast; rfl]
    simp only [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,abs_of_nonneg Real.pi_pos.le,abs_of_nonneg hT.le,mul_one]
  rw [hden]
  calc
    _ ≤ 2/(2*Real.pi*|(k:ℝ)|/T) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp <;> ring

/-- A coarse but sufficient bound for the sum of all retained
half-period weights of either witness mesh. The finite cardinality
split avoids any numerical harmonic-series evaluation. -/
theorem sum_norm_fourierHalfWeight_le_600 {T : ℝ} (hT : 0 < T)
    (K : Finset ℤ) (hK : ∀ k ∈ K, |k| ≤ 65536) :
    (∑ k∈K, ‖fourierHalfWeight T k‖) ≤ 600*T := by
  classical
  let A := K.filter (fun k : ℤ => |k| ≤ 512)
  let B := K.filter (fun k : ℤ => ¬|k| ≤ 512)
  have hA : A.card ≤ 1025 := by
    have H : A ⊆ Finset.Icc (-512:ℤ) 512 := by
      intro k hk
      exact Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hk).2)
    exact (Finset.card_le_card H).trans (by norm_num [Int.card_Icc])
  have hB : B.card ≤ 131073 := by
    have H : B ⊆ Finset.Icc (-65536:ℤ) 65536 := by
      intro k hk
      exact Finset.mem_Icc.mpr (abs_le.mp (hK k (Finset.mem_filter.mp hk).1))
    exact (Finset.card_le_card H).trans (by norm_num [Int.card_Icc])
  have hA' : (A.card:ℝ) ≤ 1025 := by exact_mod_cast hA
  have hB' : (B.card:ℝ) ≤ 131073 := by exact_mod_cast hB
  have hsA : (∑ k∈A, ‖fourierHalfWeight T k‖) ≤ 1025*(T/2) := by
    calc
      _ ≤ ∑ _k∈A, T/2 := Finset.sum_le_sum (fun k _ => norm_fourierHalfWeight_le hT.le k)
      _ = (A.card:ℝ)*(T/2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hA' (by positivity)
  have hsB : (∑ k∈B, ‖fourierHalfWeight T k‖) ≤ 131073*(T/1536) := by
    calc
      _ ≤ ∑ _k∈B, T/1536 := by
        apply Finset.sum_le_sum
        intro k hk
        have hka : (512:ℤ) < |k| := lt_of_not_ge (Finset.mem_filter.mp hk).2
        have hkn : k ≠ 0 := by intro H; simp [H] at hka
        have hl : (512:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast hka.le
        have hh := mul_le_mul Real.pi_gt_three.le hl (by norm_num : (0:ℝ) ≤ 512) Real.pi_pos.le
        refine (norm_fourierHalfWeight_le_inverse_index hT hkn).trans ?_
        apply div_le_div_of_nonneg_left hT.le (by norm_num)
        linarith only [hh]
      _ = (B.card:ℝ)*(T/1536) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hB' (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not K (fun k : ℤ => |k| ≤ 512)]
  change (∑ k∈A, ‖fourierHalfWeight T k‖)+(∑ k∈B, ‖fourierHalfWeight T k‖) ≤ _
  linarith only [hsA,hsB,hT]

#print axioms norm_fourierHalfWeight_le_inverse_index
#print axioms sum_norm_fourierHalfWeight_le_600

end Nuttall
