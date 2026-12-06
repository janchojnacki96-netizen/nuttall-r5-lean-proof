import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic

namespace Nuttall

open Polynomial
open scoped Polynomial

private noncomputable def legAbsCoeff (n j : ℕ) : ℝ :=
  (n.choose j:ℝ)*((n+j).choose j:ℝ)

private theorem legAbsCoeff_eq_zero {n j : ℕ} (h : n < j) : legAbsCoeff n j = 0 := by
  simp [legAbsCoeff, Nat.choose_eq_zero_of_lt h]

/-- Neighboring degrees of the unsigned rational coefficient array. -/
private theorem legAbsCoeff_next_degree {n j : ℕ} (hj : j ≤ n+1) :
    legAbsCoeff n j*((n:ℝ)+1+j) =
      legAbsCoeff (n+1) j*((n:ℝ)+1-j) := by
  have H := Nat.choose_mul_succ_eq n j
  have J := Nat.choose_mul_succ_eq (n+j) j
  rw [show n+j+1-j=n+1 by omega, show n+j+1=n+1+j by omega] at J
  have h₁ : (n.choose j:ℝ)*((n:ℝ)+1) =
      ((n+1).choose j:ℝ)*((n:ℝ)+1-j) := by
    have H' : (n.choose j:ℝ)*↑(n+1) =
      ((n+1).choose j:ℝ)*↑(n+1-j) := by exact_mod_cast H
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sub hj] using H'
  have h₂ : ((n+j).choose j:ℝ)*((n:ℝ)+1+j) =
      ((n+1+j).choose j:ℝ)*((n:ℝ)+1) := by
    exact_mod_cast J
  unfold legAbsCoeff
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  calc
    _ = ((n.choose j:ℝ)*((n:ℝ)+1))*(((n+j).choose j:ℝ)*((n:ℝ)+1+j)) := by ring
    _ = _ := by rw [h₁,h₂]; ring

/-- Neighboring coefficient indices of the unsigned rational array. -/
private theorem legAbsCoeff_next_index {n j : ℕ} (hj : j ≤ n) :
    legAbsCoeff n (j+1)*((j:ℝ)+1)^2 =
      legAbsCoeff n j*((n:ℝ)-j)*((n:ℝ)+j+1) := by
  have H := Nat.choose_succ_right_eq n j
  have J := Nat.add_one_mul_choose_eq (n+j) j
  have h₁ : (n.choose (j+1):ℝ)*((j:ℝ)+1) = (n.choose j:ℝ)*((n:ℝ)-j) := by
    have H' : (n.choose (j+1):ℝ)*↑(j+1) = (n.choose j:ℝ)*↑(n-j) := by exact_mod_cast H
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sub hj] using H'
  have h₂ : ((n+(j+1)).choose (j+1):ℝ)*((j:ℝ)+1) =
      ((n+j).choose j:ℝ)*((n:ℝ)+j+1) := by
    rw [← Nat.add_assoc]
    have J' : (((n+j)+1).choose (j+1):ℝ)*↑(j+1) = ↑((n+j)+1)*((n+j).choose j:ℝ) := by
      exact_mod_cast J.symm
    simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using J'
  unfold legAbsCoeff
  calc
    _ = ((n.choose (j+1):ℝ)*((j:ℝ)+1)) *
        (((n+(j+1)).choose (j+1):ℝ)*((j:ℝ)+1)) := by ring
    _ = _ := by rw [h₁,h₂]; ring

private theorem legAbsCoeff_diag_step (n : ℕ) :
    ((n:ℝ)+2)*legAbsCoeff (n+2) (n+2) =
      2*(2*(n:ℝ)+3)*legAbsCoeff (n+1) (n+1) := by
  let a := (n+1)+(n+1)
  have h₀ : a+1-(n+1)=n+2 := by dsimp [a]; omega
  have H := Nat.choose_mul_succ_eq a (n+1)
  rw [h₀] at H
  have J := Nat.add_one_mul_choose_eq (a+1) (n+1)
  have H' : (a.choose (n+1):ℝ)*((a:ℝ)+1) =
      ((a+1).choose (n+1):ℝ)*((n:ℝ)+2) := by exact_mod_cast H
  have J' : ((a:ℝ)+2)*((a+1).choose (n+1):ℝ) =
      ((a+2).choose (n+2):ℝ)*((n:ℝ)+2) := by exact_mod_cast J
  have ha : (a:ℝ)=2*(n:ℝ)+2 := by
    unfold a
    push_cast
    ring
  unfold legAbsCoeff
  simp only [Nat.choose_self,Nat.cast_one,one_mul]
  rw [show (n+2)+(n+2)=a+2 by dsimp [a]; omega]
  change ((n:ℝ)+2)*((a+2).choose (n+2):ℝ) =
    2*(2*(n:ℝ)+3)*(a.choose (n+1):ℝ)
  rw [mul_comm ((n:ℝ)+2), ← J', ha, show 2*(n:ℝ)+2+2=2*((n:ℝ)+2) by ring,
    mul_assoc, mul_comm ((n:ℝ)+2), ← H', ha]
  ring

private theorem legAbsCoeff_recur_succ (n q : ℕ) :
    ((n:ℝ)+2)*legAbsCoeff (n+2) (q+1) =
      (2*(n:ℝ)+3)*(legAbsCoeff (n+1) (q+1)+2*legAbsCoeff (n+1) q) -
        ((n:ℝ)+1)*legAbsCoeff n (q+1) := by
  by_cases h : q ≤ n
  · have H := legAbsCoeff_next_degree (n:=n+1) (j:=q+1) (by omega)
    have J := legAbsCoeff_next_degree (n:=n) (j:=q+1) (by omega)
    have K := legAbsCoeff_next_index (n:=n+1) (j:=q) (by omega)
    push_cast at H J K
    change legAbsCoeff (n+1) (q+1) * ((n:ℝ)+1+1+((q:ℝ)+1)) =
      legAbsCoeff (n+2) (q+1) * ((n:ℝ)+1+1-((q:ℝ)+1)) at H
    have H₀ : (n:ℝ)+1-q ≠ 0 := by
      have hh : (q:ℝ) ≤ n := by exact_mod_cast h
      linarith
    have J₀ : (n:ℝ)+q+2 ≠ 0 := by positivity
    apply mul_left_cancel₀ (mul_ne_zero H₀ J₀)
    linear_combination
      -((n:ℝ)+2)*((n:ℝ)+q+2)*H + ((n:ℝ)+1)*((n:ℝ)+1-q)*J +
        2*(2*(n:ℝ)+3)*K
  · by_cases hq : q = n+1
    · subst q
      rw [legAbsCoeff_eq_zero (by omega : n+1 < n+1+1),
        legAbsCoeff_eq_zero (by omega : n < n+1+1)]
      have H := legAbsCoeff_diag_step n
      simp only [show n+1+1=n+2 by omega, zero_add,mul_zero,sub_zero] at *
      linear_combination H
    · rw [legAbsCoeff_eq_zero (by omega : n+2 < q+1),
        legAbsCoeff_eq_zero (by omega : n+1 < q+1),
        legAbsCoeff_eq_zero (by omega : n+1 < q),
        legAbsCoeff_eq_zero (by omega : n < q+1)]
      ring

private noncomputable def legReal (n : ℕ) : ℝ[X] :=
  (shiftedLegendre n).map (Int.castRingHom ℝ)

private theorem legReal_coeff (n j : ℕ) :
    (legReal n).coeff j = (-1:ℝ)^j*legAbsCoeff n j := by
  unfold legReal legAbsCoeff
  rw [coeff_map, coeff_shiftedLegendre, Nat.choose_symm_add]
  simp only [Int.coe_castRingHom]
  push_cast
  ring

/-- Three-term recurrence for the signed central coefficient polynomials. -/
theorem shiftedLegendre_eval_recurrence (n : ℕ) (x : ℝ) :
    ((n:ℝ)+2)*aeval x (shiftedLegendre (n+2)) =
      (2*(n:ℝ)+3)*(1-2*x)*aeval x (shiftedLegendre (n+1)) -
        ((n:ℝ)+1)*aeval x (shiftedLegendre n) := by
  have HP : C ((n:ℝ)+2)*legReal (n+2) =
      C (2*(n:ℝ)+3)*(legReal (n+1)-C 2*(X*legReal (n+1))) -
        C ((n:ℝ)+1)*legReal n := by
    ext j
    cases j with
    | zero => simp [coeff_C_mul,legReal_coeff,legAbsCoeff]; ring
    | succ q =>
      simp only [coeff_sub,coeff_C_mul,coeff_X_mul,legReal_coeff,pow_succ]
      have HR := legAbsCoeff_recur_succ n q
      linear_combination -((-1:ℝ)^q)*HR
  have H := congrArg (fun P : ℝ[X] => P.eval x) HP
  simp only [legReal,eval_mul,eval_C,eval_sub,eval_X,eval_map] at H
  change _ * eval₂ (Int.castRingHom ℝ) x (shiftedLegendre (n+2)) = _
  rw [show (aeval x (shiftedLegendre (n+1)):ℝ) =
        eval₂ (Int.castRingHom ℝ) x (shiftedLegendre (n+1)) from rfl,
      show (aeval x (shiftedLegendre n):ℝ) =
        eval₂ (Int.castRingHom ℝ) x (shiftedLegendre n) from rfl]
  linear_combination H

#print axioms legAbsCoeff_next_degree
#print axioms legAbsCoeff_next_index
#print axioms shiftedLegendre_eval_recurrence

end Nuttall
