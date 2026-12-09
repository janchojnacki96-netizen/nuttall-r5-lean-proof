import Nuttall.WitnessOriginPairReduction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Nuttall

open scoped BigOperators

/-- After pairing the circular samples, replace the periodized values
by their central terms and drop the Nyquist endpoint. The latter is
charged separately, not assumed zero. -/
theorem witnessOrigin_folded_error (m : ℕ) (hm : 0<m) {A B I J : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hI : 0≤I)
    (F G W : ℕ → ℝ) (s : ℕ)
    (hF : ∀ j, 0<j → j<m → F (2*m-j) = if s%2=0 then F j else -F j)
    (hW : ∀ j, 0<j → j<m → W (2*m-j) = -W j) (h0 : W 0=0)
    (hw : ∀ j≤m, |W j|≤B) (he : ∀ j<m, |F j-G j|≤I) (hN : |F m|≤J) :
    |(∑ j ∈ Finset.range (2*m), A*(1+W j)*F j) -
       (A*G 0 + ∑ j ∈ Finset.range (m-1),
          2*A*(if s%2=0 then G (j+1) else W (j+1)*G (j+1)))| ≤
      ((2*(m:ℝ))*A*(1+B))*I + (A*(1+B))*J := by
  let c (j : ℕ) := if s%2=0 then 2*A else 2*A*W (j+1)
  have hc (j : ℕ) (hj : j+1<m) : |c j| ≤ 2*A*(1+B) := by
    by_cases hs : s%2=0
    · simp only [c,ite_eq_left hs, abs_of_nonneg (by positivity : 0≤2*A)]
      nlinarith only [mul_nonneg hA hB]
    · simp only [c,ite_eq_right hs, abs_mul, abs_of_nonneg (by positivity : 0≤2*A)]
      exact mul_le_mul_of_nonneg_left ((hw _ hj.le).trans (by linarith)) (by positivity)
  have hcm (j : ℕ) : 2*A*(if s%2=0 then F (j+1) else W (j+1)*F (j+1)) -
      2*A*(if s%2=0 then G (j+1) else W (j+1)*G (j+1)) =
      c j * (F (j+1)-G (j+1)) := by
    dsimp [c]
    split <;> ring
  have hn : |A*(1+W m)*F m| ≤ (A*(1+B))*J := by
    have H : |1+W m| ≤ 1+B := (abs_add_le ..).trans (by simpa using add_le_add_left (hw _ le_rfl) 1)
    rw [abs_mul,abs_mul,abs_of_nonneg hA]
    exact mul_le_mul (mul_le_mul_of_nonneg_right H hA |> fun h => by
      simpa only [mul_comm] using h) hN (abs_nonneg _) (by positivity)
  have hzero : |A*(F 0-G 0)| ≤ A*I := by
    rw [abs_mul,abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left (he 0 hm) hA
  have ht : |∑ j ∈ Finset.range (m-1), c j*(F (j+1)-G (j+1))| ≤
      ((m-1:ℕ):ℝ)*(2*A*(1+B)*I) := by
    have hs :
        (∑ j ∈ Finset.range (m-1), |c j*(F (j+1)-G (j+1))|) ≤
          ∑ _ ∈ Finset.range (m-1), 2*A*(1+B)*I := by
      apply Finset.sum_le_sum
      intro j hj
      have hjm : j+1<m := by have H := Finset.mem_range.mp hj; omega
      rw [abs_mul]
      exact mul_le_mul (hc j hjm) (he _ hjm) (abs_nonneg _) (by positivity)
    have hsum : (∑ _ ∈ Finset.range (m-1), 2*A*(1+B)*I) =
          ((m-1:ℕ):ℝ)*(2*A*(1+B)*I) := by simp
    exact (Finset.abs_sum_le_sum_abs ..).trans (hs.trans_eq hsum)
  rw [witnessOrigin_pair_quadrature m hm A F W s hF hW h0]
  have hsub :
      A*F 0 + A*(1+W m)*F m +
        (∑ j ∈ Finset.range (m-1), 2*A*(if s%2=0 then F (j+1) else W (j+1)*F (j+1))) -
      (A*G 0 + ∑ j ∈ Finset.range (m-1), 2*A*(if s%2=0 then G (j+1) else W (j+1)*G (j+1))) =
      (A*(F 0-G 0) + ∑ j ∈ Finset.range (m-1), c j*(F (j+1)-G (j+1))) + A*(1+W m)*F m := by
    simp_rw [← hcm]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hzero ht)) hn |>.trans ?_)
  have hmcast : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by exact_mod_cast Nat.cast_sub (show 1≤m by omega)
  rw [hmcast]
  have hbi : 0 ≤ A*B*I := by positivity
  have hai : 0 ≤ A*I := by positivity
  nlinarith only [hbi,hai]

#print axioms witnessOrigin_folded_error

end Nuttall
