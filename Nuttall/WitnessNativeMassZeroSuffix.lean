import Nuttall.PointWitnessZeroNodeTail
import Nuttall.PointWitnessFourierRecoveryActual

namespace Nuttall

/-- A prefix of checked samples plus the certified zero tail covers the
whole mass archive. No attempt is made to enclose a tiny tail sample
by multiplying a low-precision interval through a large polynomial. -/
theorem witnessNativeMass_zero_suffix
    {p M N : ℕ} (hp : p ≤ 16000) (hMN : M ≤ N)
    {t h a : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hcut : 3 ≤ t+(M:ℝ)*h) {e : ℤ} (he : 1 ≤ e) (mass : ℕ → ℤ)
    (hprefix : ∀ j < M,
      |(mass j:ℝ)/(2:ℝ)^p-a*W5.Phi (t+(j:ℝ)*h)| ≤ (e:ℝ)/(2:ℝ)^p)
    (hzero : ∀ j, M ≤ j → j < N → mass j = 0) :
    ∀ j < N, |(mass j:ℝ)/(2:ℝ)^p-a*W5.Phi (t+(j:ℝ)*h)| ≤ (e:ℝ)/(2:ℝ)^p := by
  intro j hj
  by_cases hm : j < M
  · exact hprefix j hm
  · have hM : M ≤ j := le_of_not_gt hm
    let x := t+(j:ℝ)*h
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hX : 3 ≤ |x| := by
      rw [abs_of_nonneg hx]
      have hMr : (M : ℝ) ≤ (j : ℝ) := by exact_mod_cast hM
      change 3 ≤ t + (j : ℝ) * h
      exact hcut.trans (add_le_add (le_refl t) (mul_le_mul_of_nonneg_right hMr hh))
    have H := witness_zero_node_tail_error phiWitnessComplex_even_realAxis_direct hX ha ha' hp
    rw [phiWitnessComplex_ofReal,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,
      zpow_neg,zpow_natCast] at H
    rw [hzero j hM hj,Int.cast_zero,zero_div,zero_sub,abs_neg]
    refine H.le.trans ?_
    have he' : (1:ℝ) ≤ (e:ℝ) := by exact_mod_cast he
    rw [← one_div]
    exact div_le_div_of_nonneg_right he' (by positivity)

#print axioms witnessNativeMass_zero_suffix

end Nuttall
