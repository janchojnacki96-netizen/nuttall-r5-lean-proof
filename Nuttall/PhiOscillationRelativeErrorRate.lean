import Nuttall.PhiOscillationSeparation

namespace Nuttall

/-- The proposed competitor error vanishes uniformly throughout the
band range, with the explicit bound 1/k past a fixed logarithmic threshold. -/
theorem phiOscillation_relative_error_le_inv {c k n : ℝ}
    (hc : 0 < c) (hk : 0 < k) (hn : 0 < n) (hlog : 1 ≤ Real.log k)
    (hlog' : 2/c ≤ Real.log k) (hband : n ≤ Real.sqrt k/Real.log k) :
    n*Real.sqrt k*Real.exp (-c*(k/n^2)) ≤ k⁻¹ := by
  have hl : 0 < Real.log k := zero_lt_one.trans_le hlog
  have hnk : n*Real.log k ≤ Real.sqrt k := (le_div_iff₀ hl).mp hband
  have hs := pow_le_pow_left₀ (mul_nonneg hn.le hl.le) hnk 2
  rw [mul_pow, Real.sq_sqrt hk.le] at hs
  have hratio : (Real.log k)^2 ≤ k/n^2 :=
    (le_div_iff₀ (sq_pos_of_pos hn)).mpr (by simpa only [mul_comm] using hs)
  have hfactor : n*Real.sqrt k ≤ k := by
    have hsl : n ≤ Real.sqrt k := by
      exact (by simpa using mul_le_mul_of_nonneg_left hlog hn.le : n ≤ n*Real.log k).trans hnk
    simpa [← pow_two, Real.sq_sqrt hk.le] using
      mul_le_mul_of_nonneg_right hsl (Real.sqrt_nonneg k)
  have hpow : 2*Real.log k ≤ c*(k/n^2) := by
    have hcl : 2 ≤ c*Real.log k := by
      have h := (div_le_iff₀ hc).mp hlog'
      linarith only [h, mul_comm c (Real.log k)]
    calc
      _ ≤ (c*Real.log k)*Real.log k := mul_le_mul_of_nonneg_right hcl hl.le
      _ = c*(Real.log k)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio hc.le
  have he : Real.exp (-c*(k/n^2)) ≤ k⁻¹^2 := by
    calc
      _ ≤ Real.exp (-(2*Real.log k)) := Real.exp_le_exp.mpr (by linarith only [hpow])
      _ = k⁻¹^2 := by
        rw [Real.exp_neg, show 2*Real.log k = Real.log k+Real.log k by ring,
          Real.exp_add, Real.exp_log hk, ← pow_two, inv_pow]
  calc
    _ ≤ k*(k⁻¹^2) := mul_le_mul hfactor he (Real.exp_nonneg _) hk.le
    _ = k⁻¹ := by field_simp

#print axioms phiOscillation_relative_error_le_inv

end Nuttall
