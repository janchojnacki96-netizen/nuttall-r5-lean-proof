import Nuttall.ShiftedLegendreRecurrence
import Nuttall.LegendreRecurrenceError

namespace Nuttall

open Polynomial
open scoped Polynomial

private theorem shiftedLegendre_eval_zero (z : ℝ) :
    aeval z (shiftedLegendre 0) = 1 := by
  simp [shiftedLegendre]

private theorem shiftedLegendre_eval_one (z : ℝ) :
    aeval z (shiftedLegendre 1) = 1-2*z := by
  norm_num [shiftedLegendre,Finset.sum_range_succ,Nat.choose]
  simp only [map_ofNat]
  ring

/-- A signed nodal-value bound from a replay of approximate Legendre
steps. `ε` bounds the argument error and `ζ` the local arithmetic
error. The bound is valid throughout the closed unit interval. -/
theorem abs_shiftedLegendre_node_error {z xApprox ε ζ : ℝ}
    (hx : |1-2*z| ≤ 1) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ)
    (harg : |xApprox-(1-2*z)| ≤ ε)
    (v : ℕ → ℝ) (hv₀ : v 0 = 1) (hv₁ : v 1 = xApprox)
    (hV : ∀ j, |v j| ≤ 2)
    (hstep : ∀ j, |v (j+2) -
      (xApprox*v (j+1)+((j:ℝ)+1)/((j:ℝ)+2)*(xApprox*v (j+1)-v j))| ≤ ζ)
    (n : ℕ) :
    |v n-aeval z (shiftedLegendre n)| ≤
      (n:ℝ)*ε+(n:ℝ)*((n:ℝ)-1)/2*(ζ+4*ε) := by
  let x := 1-2*z
  let f (j : ℕ) := aeval z (shiftedLegendre j)
  let e (j : ℕ) := v j-f j
  let b (j : ℕ) := ((j:ℝ)+1)/((j:ℝ)+2)
  let δ₀ (j : ℕ) :=
    v (j+2)-(xApprox*v (j+1)+b j*(xApprox*v (j+1)-v j))
  let δ (j : ℕ) := δ₀ j+(1+b j)*(xApprox-x)*v (j+1)
  have he₀ : e 0 = 0 := by simp [e,f,hv₀,shiftedLegendre_eval_zero]
  have he₁ : |e 1| ≤ ε := by
    simpa [e,f,hv₁,shiftedLegendre_eval_one,x] using harg
  have hb (j : ℕ) : 0 ≤ b j ∧ b j ≤ 1 := by
    constructor
    · dsimp [b]; positivity
    · dsimp [b]
      exact (div_le_one (by positivity)).2 (by linarith)
  have hδ (j : ℕ) : |δ j| ≤ ζ+4*ε := by
    have H₀ : |δ₀ j| ≤ ζ := hstep j
    have H₁ : |(1+b j)*(xApprox-x)*v (j+1)| ≤ 4*ε := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [(hb j).1] : 0 ≤ 1+b j)]
      calc
        _ ≤ (2*ε)*2 := mul_le_mul
          (mul_le_mul (by linarith [(hb j).2]) harg (abs_nonneg _) (by norm_num))
          (hV _) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    exact (abs_add_le _ _).trans (add_le_add H₀ H₁)
  have hf (j : ℕ) : f (j+2) = x*f (j+1)+b j*(x*f (j+1)-f j) := by
    have H := shiftedLegendre_eval_recurrence j z
    change ((j:ℝ)+2)*f (j+2) = (2*(j:ℝ)+3)*x*f (j+1)-((j:ℝ)+1)*f j at H
    dsimp [b]
    field_simp [show ((j:ℝ)+2) ≠ 0 by positivity]
    linarith only [H]
  have hrec (j : ℕ) : e (j+2) = x*e (j+1)+b j*(x*e (j+1)-e j)+δ j := by
    dsimp only [e,δ,δ₀]
    rw [hf]
    ring
  exact abs_legendre_error_le_degree_bound hx hε (by positivity) e b δ he₀ he₁ hb hδ hrec n

/-- The nodal certificate checks only the values up to the desired degree. -/
theorem abs_shiftedLegendre_node_error_prefix {z xApprox ε ζ : ℝ}
    (hx : |1-2*z| ≤ 1) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ)
    (harg : |xApprox-(1-2*z)| ≤ ε)
    (v : ℕ → ℝ) (hv₀ : v 0 = 1) (hv₁ : v 1 = xApprox)
    (n : ℕ) (hV : ∀ j ≤ n, |v j| ≤ 2)
    (hstep : ∀ j, j+2 ≤ n → |v (j+2) -
      (xApprox*v (j+1)+((j:ℝ)+1)/((j:ℝ)+2)*(xApprox*v (j+1)-v j))| ≤ ζ)
    :
    |v n-aeval z (shiftedLegendre n)| ≤
      (n:ℝ)*ε+(n:ℝ)*((n:ℝ)-1)/2*(ζ+4*ε) := by
  let x := 1-2*z
  let f (j : ℕ) := aeval z (shiftedLegendre j)
  let e (j : ℕ) := v j-f j
  let b (j : ℕ) := ((j:ℝ)+1)/((j:ℝ)+2)
  let δ₀ (j : ℕ) :=
    v (j+2)-(xApprox*v (j+1)+b j*(xApprox*v (j+1)-v j))
  let δ (j : ℕ) := δ₀ j+(1+b j)*(xApprox-x)*v (j+1)
  have he₀ : e 0 = 0 := by simp [e,f,hv₀,shiftedLegendre_eval_zero]
  have he₁ : |e 1| ≤ ε := by
    simpa [e,f,hv₁,shiftedLegendre_eval_one,x] using harg
  have hb (j : ℕ) : 0 ≤ b j ∧ b j ≤ 1 := by
    constructor
    · dsimp [b]; positivity
    · dsimp [b]
      exact (div_le_one (by positivity)).2 (by linarith)
  have hδ (j : ℕ) (hj : j+2 ≤ n) : |δ j| ≤ ζ+4*ε := by
    have H₀ : |δ₀ j| ≤ ζ := hstep j hj
    have H₁ : |(1+b j)*(xApprox-x)*v (j+1)| ≤ 4*ε := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [(hb j).1] : 0 ≤ 1+b j)]
      calc
        _ ≤ (2*ε)*2 := mul_le_mul
          (mul_le_mul (by linarith [(hb j).2]) harg (abs_nonneg _) (by norm_num))
          (hV _ (by omega)) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    exact (abs_add_le _ _).trans (add_le_add H₀ H₁)
  have hf (j : ℕ) : f (j+2) = x*f (j+1)+b j*(x*f (j+1)-f j) := by
    have H := shiftedLegendre_eval_recurrence j z
    change ((j:ℝ)+2)*f (j+2) = (2*(j:ℝ)+3)*x*f (j+1)-((j:ℝ)+1)*f j at H
    dsimp [b]
    field_simp [show ((j:ℝ)+2) ≠ 0 by positivity]
    linarith only [H]
  have hrec (j : ℕ) : e (j+2) = x*e (j+1)+b j*(x*e (j+1)-e j)+δ j := by
    dsimp only [e,δ,δ₀]
    rw [hf]
    ring
  exact abs_legendre_error_le_degree_bound_prefix hx hε (by positivity) e b δ he₀ he₁ n
    (fun j _ => hb j) hδ (fun j _ => hrec j)

#print axioms abs_shiftedLegendre_node_error
#print axioms abs_shiftedLegendre_node_error_prefix

end Nuttall
