import Nuttall.LimitTwoExpTails

/-! Finite factorial budget for the discarded differential part of (10.2).
The split at B uses the falling factorial for the first B factors and
a second factorial for the remaining l−B factors. -/
namespace Nuttall.LimitTwo
open scoped BigOperators

private theorem tail_factorial_product {a B v : ℕ} (hB : 2*B ≤ a) (hv : B+v ≤ a) :
    (((a-(B+v)).factorial:ℝ)*(v.factorial:ℝ))*((a:ℝ)/2)^B ≤ (a.factorial:ℝ) := by
  have hBA : B ≤ a := by omega
  have hvA : v ≤ a-B := by omega
  have hdesc : (v.factorial:ℝ) ≤ ((a-B).descFactorial v:ℝ) := by
    exact_mod_cast (Nat.descFactorial_self v ▸ Nat.descFactorial_le v hvA)
  have hp : ((a:ℝ)/2)^B ≤ (a.descFactorial B:ℝ) := by
    have H : (a:ℝ)/2 ≤ ((a+1-B:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : B ≤ a+1),Nat.cast_add,Nat.cast_one]
      have hBR : 2*(B:ℝ) ≤ (a:ℝ) := by exact_mod_cast hB
      linarith only [hBR]
    exact (pow_le_pow_left₀ (by positivity) H _).trans
      (by exact_mod_cast Nat.pow_sub_le_descFactorial a B)
  calc
    _ ≤ (((a-(B+v)).factorial:ℝ)*((a-B).descFactorial v:ℝ))*(a.descFactorial B:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdesc (by positivity)) hp (by positivity) (by positivity)
    _ = (a.factorial:ℝ) := by
      rw [show a-(B+v)=a-B-v by omega,
        ← Nat.cast_mul, Nat.factorial_mul_descFactorial hvA,
        ← Nat.cast_mul, Nat.factorial_mul_descFactorial hBA]

/-- Sum beyond the exact B threshold by writing l=B+v. There is no
need to bound the ratio (a−l)!/a! by a single geometric power. -/
theorem differential_tail_factorial_budget {a B : ℕ} (ha : 0 < a) (hB : 2*B ≤ a)
    {V : ℝ} (hV : 0 ≤ V) (S : Finset ℕ) (hS : ∀ v ∈ S, B+v ≤ a) :
    ∑ v ∈ S, (V^(B+v)/((B+v).factorial:ℝ)) *
      (((a-(B+v)).factorial:ℝ)/(a.factorial:ℝ)) ≤
      ((2*V/(a:ℝ))^B/(B.factorial:ℝ))*Real.exp (2*Real.sqrt V) := by
  let x := Real.sqrt V
  let F := (2*V/(a:ℝ))^B/(B.factorial:ℝ)
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hF : 0 ≤ F := by unfold F; positivity
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2=V := Real.sq_sqrt hV
  have E (v : ℕ) (hv : v ∈ S) :
      (V^(B+v)/((B+v).factorial:ℝ)) * (((a-(B+v)).factorial:ℝ)/(a.factorial:ℝ)) ≤
        F*(x^v/(v.factorial:ℝ))^2 := by
    have hL : (B.factorial:ℝ)*(v.factorial:ℝ) ≤ ((B+v).factorial:ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add B v)
    have hN : ((a-(B+v)).factorial:ℝ)/(a.factorial:ℝ) ≤
        1/((v.factorial:ℝ)*((a:ℝ)/2)^B) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul, ← mul_assoc]
      exact tail_factorial_product hB (hS v hv)
    calc
      _ ≤ (V^(B+v)/((B.factorial:ℝ)*(v.factorial:ℝ))) *
          (1/((v.factorial:ℝ)*((a:ℝ)/2)^B)) := by
        apply mul_le_mul _ hN (by positivity) (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hL
      _ = _ := by
        unfold F
        have EE : (x^v)^2 = V^v := by rw [← pow_mul,Nat.mul_comm v 2,pow_mul,hx2]
        simp only [pow_add,div_pow,EE,mul_pow]
        field_simp
        <;> ring
  calc
    _ ≤ ∑ v ∈ S, F*(x^v/(v.factorial:ℝ))^2 := Finset.sum_le_sum E
    _ = F*∑ v ∈ S, (x^v/(v.factorial:ℝ))^2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_ratio_diagonal_le_exp hx S) hF

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.differential_tail_factorial_budget
