import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

namespace Nuttall

open scoped BigOperators

private theorem sum_sampling_roots {N : ℕ} {a : ℂ} (ha : a^N = 1) :
    (∑ j ∈ Finset.range N, a^j) = if a=1 then (N:ℂ) else 0 := by
  by_cases h : a = 1
  · simp [h]
  · have H := geom_sum_mul a N
    rw [ha,sub_self] at H
    simpa only [if_neg h] using (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr h)

private theorem dft_mode {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (m k : ℤ) (c : ℂ) :
    (∑ j ∈ Finset.range N, c*(ζ^(m-k))^j)/(N:ℂ) =
      if (N:ℤ) ∣ m-k then c else 0 := by
  have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← Finset.mul_sum]
  have H : (ζ^(m-k))^N = 1 := by
    calc
      _ = ζ^((m-k)*(N:ℤ)) := by rw [zpow_mul,zpow_natCast]
      _ = (ζ^N)^(m-k) := by rw [mul_comm,zpow_mul,zpow_natCast]
      _ = 1 := by rw [hζ.pow_eq_one,one_zpow]
  rw [sum_sampling_roots H]
  by_cases hh : (N:ℤ) ∣ m-k
  · rw [if_pos hh,if_pos ((hζ.zpow_eq_one_iff_dvd (m-k)).2 hh),mul_div_cancel_right₀ _ hN']
  · rw [if_neg hh,if_neg (mt (hζ.zpow_eq_one_iff_dvd (m-k)).1 hh),mul_zero,zero_div]

/-- The finite Fourier transform sees exactly the input frequencies
congruent to its output frequency, including negatively indexed modes. -/
theorem dft_sample_aliasing_finite {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (F : Finset ℤ) (c : ℤ → ℂ) (k : ℤ) :
    (∑ j ∈ Finset.range N, ∑ m ∈ F, c m*(ζ^(m-k))^j)/(N:ℂ) =
      ∑ m ∈ F, if (N:ℤ) ∣ m-k then c m else 0 := by
  rw [Finset.sum_comm,Finset.sum_div]
  exact Finset.sum_congr rfl fun m _ => dft_mode hN hζ m k (c m)

/-- The same identity for an absolutely convergent Fourier expression.
The grid dimension alone selects the aliases; no approximations are made. -/
theorem dft_sample_aliasing_tsum {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (c : ℤ → ℂ) (k : ℤ)
    (hS : ∀ j ∈ Finset.range N, Summable (fun m : ℤ => c m*(ζ^(m-k))^j)) :
    (∑ j ∈ Finset.range N, ∑' m : ℤ, c m*(ζ^(m-k))^j)/(N:ℂ) =
      ∑' m : ℤ, if (N:ℤ) ∣ m-k then c m else 0 := by
  rw [← Summable.tsum_finsetSum hS,← tsum_div_const]
  congr 1
  funext m
  simpa only [Finset.sum_apply] using dft_mode hN hζ m k (c m)

/-- Integrating one complex Fourier mode on the half-period gives an
explicit endpoint weight; the zeroth mode is handled separately. -/
theorem integral_fourierMode_half {T : ℝ} (hT : 0 < T) {k : ℤ} (hk : k ≠ 0) :
    (∫ x in (0:ℝ)..T/2,
       Complex.exp ((((2:ℂ)*Real.pi*Complex.I*(k:ℂ))/(T:ℂ))*(x:ℂ))) =
      (Complex.exp ((Real.pi:ℂ)*Complex.I*(k:ℂ))-1)/
        (((2:ℂ)*Real.pi*Complex.I*(k:ℂ))/(T:ℂ)) := by
  let c : ℂ := ((2:ℂ)*Real.pi*Complex.I*(k:ℂ))/(T:ℂ)
  have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) hk') hT'
  change (∫ x in (0:ℝ)..T/2, Complex.exp (c*(x:ℂ))) = _
  rw [integral_exp_mul_complex hc]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have h : c*((T/2:ℝ):ℂ) = (Real.pi:ℂ)*Complex.I*(k:ℂ) := by
    dsimp [c]
    push_cast
    field_simp [hT'] <;> ring
  rw [h]

#print axioms dft_sample_aliasing_finite
#print axioms dft_sample_aliasing_tsum
#print axioms integral_fourierMode_half

end Nuttall
