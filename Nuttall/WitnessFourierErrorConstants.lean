import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall

noncomputable def witnessQuarterRatio (T : ℝ) : ℝ := Real.exp (-Real.pi/(2*T))

/-- The two periods used in the paper (6 and 12) fit one simple bound
on the geometric alias denominator. -/
theorem witnessQuarterRatio_le {T : ℝ} (hT : 0 < T) (hT' : T ≤ 12) :
    witnessQuarterRatio T ≤ 8/9 := by
  have ha : (1/8:ℝ) ≤ Real.pi/(2*T) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hT',Real.pi_gt_three]
  have hb : (9/8:ℝ) ≤ Real.exp (Real.pi/(2*T)) := by
    linarith only [ha,Real.add_one_le_exp (Real.pi/(2*T))]
  unfold witnessQuarterRatio
  rw [neg_div,Real.exp_neg]
  calc
    _ ≤ ((9/8:ℝ))⁻¹ := inv_anti₀ (by norm_num) hb
    _ = _ := by norm_num

theorem two_div_one_sub_witnessQuarterRatio_le {T : ℝ} (hT : 0 < T) (hT' : T ≤ 12) :
    (2:ℝ)/(1-witnessQuarterRatio T) ≤ 18 := by
  have h := witnessQuarterRatio_le hT hT'
  apply (div_le_iff₀ (by linarith only [h])).mpr
  linarith only [h]

/-- At the half-grid cutoff of an even Fourier mesh the geometric
factor is exactly the exponential in the manuscript. -/
theorem witnessQuarterRatio_pow_half {T : ℝ} (N : ℕ) (hN : 2 ∣ N) :
    witnessQuarterRatio T^(N/2) = Real.exp (-Real.pi*(N:ℝ)/(4*T)) := by
  obtain ⟨m,hm⟩ := hN
  subst N
  rw [Nat.mul_comm 2 m,Nat.mul_div_cancel _ (by decide : 0 < (2:ℕ)),
    witnessQuarterRatio,← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

#print axioms witnessQuarterRatio_le
#print axioms witnessQuarterRatio_pow_half

end Nuttall
