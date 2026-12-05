import Nuttall.FourierFactorialPropagation
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

namespace Nuttall

open scoped BigOperators

/-- Error of one rounded half-weighted mass in the fixed-point code.
The bounds on the actual mass and the root-derived node weight must
come from their own enclosures. -/
theorem witness_half_weighted_mass_error {m mh w wh z N δ : ℝ}
    (hN : 2 ≤ N) (hδ : 0 ≤ δ)
    (hm : |m| ≤ 4096) (hmh : |mh-m| ≤ 1024*δ)
    (hw : |w| ≤ N) (hwh₁ : |wh-w| ≤ 1) (hwh : |wh-w| ≤ 64*N^3*δ)
    (hz : |z-(1+wh)*mh/2| ≤ δ) :
    |z-(1+w)*m/2| ≤ 524288*N^3*δ := by
  have hn : 0 ≤ N := by linarith
  have hN3 : N ≤ N^3 := by
    have H : 1 ≤ N^2 := one_le_pow₀ (by linarith : 1 ≤ N)
    nlinarith only [mul_le_mul_of_nonneg_left H hn]
  have h1N3 : 1 ≤ N^3 := by linarith only [hN,hN3]
  have hw' : |1+wh| ≤ 2+N := by
    calc
      _ = |(1+w)+(wh-w)| := by congr 1; ring
      _ ≤ |1+w|+|wh-w| := abs_add_le ..
      _ ≤ (1+N)+1 := add_le_add
        ((abs_add_le ..).trans (by simpa using add_le_add_left hw 1)) hwh₁
      _ = _ := by ring
  have hkey : |(1+wh)*mh/2-(1+w)*m/2| ≤
      ((2+N)*(1024*δ)+(64*N^3*δ)*4096)/2 := by
    rw [show (1+wh)*mh/2-(1+w)*m/2 =
      (((1+wh)*(mh-m))+((wh-w)*m))/2 by ring,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (abs_add_le ..).trans (by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hw' hmh (abs_nonneg _) (by positivity))
        (mul_le_mul hwh hm (abs_nonneg _) (by positivity)))
  have hconst : δ+((2+N)*(1024*δ)+(64*N^3*δ)*4096)/2 ≤ 524288*N^3*δ := by
    have hsum : 2+N ≤ 3*N^3 := by linarith only [h1N3,hN3]
    have h1 := mul_le_mul_of_nonneg_right hsum (show 0 ≤ 1024*δ by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1N3 hδ
    nlinarith only [h1,h2,show 0≤N^3*δ by positivity]
  rw [show z-(1+w)*m/2 = (z-(1+wh)*mh/2)+((1+wh)*mh/2-(1+w)*m/2) by ring]
  exact (abs_add_le ..).trans ((add_le_add hz hkey).trans hconst)

/-- Combine the signed positive and negative node weights, and then
propagate both factorial-normalized recurrences. The multiplier here
is 2^20 N^3 per node before the exponential growth factor. -/
theorem witness_node_factorial_error {a N δ : ℝ} (ha : 0 ≤ a)
    (hN : 2 ≤ N) (hδ : 0 ≤ δ) (E : ℕ → ℝ)
    (h₀ : E 0 ≤ 1048576*N^3*δ)
    (h₁ : E 1 ≤ (1048576*N^3*δ)*a+δ)
    (hstep : ∀ k, E (k+2) ≤ a^2/(((k:ℝ)+1)*((k:ℝ)+2))*E k+δ) (k : ℕ) :
    E k ≤ (1048576*N^3*δ)*Real.exp a := by
  have hn : 1 ≤ N := by linarith
  have hN3 : 1 ≤ N^3 := one_le_pow₀ hn
  have hd : δ ≤ 1048576*N^3*δ := by
    have h := mul_le_mul_of_nonneg_right hN3 hδ
    nlinarith only [h,show 0≤N^3*δ by positivity]
  refine fourier_factorial_rounding_error_le ha (by positivity) E h₀
    (h₁.trans ?_) (fun j => (hstep j).trans (add_le_add le_rfl hd)) k
  nlinarith only [hd]

/-- Summing at most N node errors yields the stated single quadrature
rounding budget, still conditional on the actual node bounds. -/
theorem witness_all_nodes_rounding {N : ℕ} {a δ : ℝ}
    (hδ : 0 ≤ δ) {err : ℕ → ℝ}
    (h : ∀ j<N, |err j| ≤ (1048576*(N:ℝ)^3*δ)*Real.exp a) :
    |∑ j ∈ Finset.range N, err j| ≤ 1048576*(N:ℝ)^4*δ*Real.exp a := by
  calc
    _ ≤ ∑ j ∈ Finset.range N, |err j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ Finset.range N, (1048576*(N:ℝ)^3*δ)*Real.exp a :=
      Finset.sum_le_sum (fun j hj => h j (Finset.mem_range.mp hj))
    _ = _ := by simp; ring

#print axioms witness_half_weighted_mass_error
#print axioms witness_node_factorial_error
#print axioms witness_all_nodes_rounding

end Nuttall
