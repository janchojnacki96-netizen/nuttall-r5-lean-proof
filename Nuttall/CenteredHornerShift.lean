import Nuttall.CenteredIntegerPolynomial

namespace Nuttall

open Polynomial
open scoped Polynomial BigOperators

private def hornerEntry (H : Array ℤ) (i : ℕ) : ℤ := H[i]?.getD 0

private def translatedHornerStep (q : ℕ) (c a : ℤ) (H : Array ℤ) : Array ℤ :=
  Array.ofFn fun i : Fin (q+1) =>
    c*hornerEntry H i.val + if i.val=0 then a else hornerEntry H (i.val-1)

/-- Low coefficients of the polynomial after an integer shift, evaluated
by one Horner pass. The original matrix expansion uses the same translated
integer coefficients, but this pass only multiplies by the midpoint. -/
def centeredHorner (A : ℕ → ℤ) (c : ℤ) (m q : ℕ) : Array ℤ :=
  match m with
  | 0 => Array.ofFn fun i : Fin (q+1) => if i.val=0 then A 0 else 0
  | n+1 => translatedHornerStep q c (A 0) (centeredHorner (fun j => A (j+1)) c n q)

private noncomputable def hornerPolynomial (A : ℕ → ℤ) : ℕ → ℤ[X]
  | 0 => C (A 0)
  | n+1 => C (A 0) + X*hornerPolynomial (fun j => A (j+1)) n

private theorem hornerPolynomial_coeff (A : ℕ → ℤ) (n i : ℕ) :
    (hornerPolynomial A n).coeff i = if i ≤ n then A i else 0 := by
  induction n generalizing A i with
  | zero =>
    cases i with
    | zero => change (C (A 0)).coeff 0 = A 0; simp
    | succ i =>
      change (C (A 0)).coeff (i+1) = 0
      rw [coeff_C]
      simp
  | succ n ih =>
    cases i with
    | zero => simp [hornerPolynomial]
    | succ i =>
      simp only [hornerPolynomial,coeff_add,coeff_C, Nat.succ_ne_zero, if_false,zero_add]
      rw [coeff_X_mul,ih]
      simp only [Nat.succ_le_succ_iff]

private theorem hornerPolynomial_degree_le (A : ℕ → ℤ) (n : ℕ) :
    (hornerPolynomial A n).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [hornerPolynomial_coeff,not_le_of_gt hi]

private theorem hornerEntry_step (q : ℕ) (c a : ℤ) (H : Array ℤ) {i : ℕ} (hi : i ≤ q) :
    hornerEntry (translatedHornerStep q c a H) i =
      c*hornerEntry H i+(if i=0 then a else hornerEntry H (i-1)) := by
  simp only [hornerEntry,translatedHornerStep,Array.getElem?_ofFn,dite_eq_left
    (Nat.lt_succ_of_le hi),Option.getD_some]

private theorem centeredHorner_coeff (A : ℕ → ℤ) (c : ℤ) (m q i : ℕ) (hi : i ≤ q) :
    hornerEntry (centeredHorner A c m q) i = ((hornerPolynomial A m).taylor c).coeff i := by
  induction m generalizing A i with
  | zero =>
    simp only [hornerEntry,centeredHorner,Array.getElem?_ofFn,
      dite_eq_left (Nat.lt_succ_of_le hi),Option.getD_some,hornerPolynomial,taylor_C,coeff_C]
  | succ m ih =>
    rw [centeredHorner,hornerEntry_step _ _ _ _ hi,
      ih _ _ hi,hornerPolynomial,map_add,taylor_mul,taylor_X,taylor_C,add_mul,
      coeff_add,coeff_add,coeff_C_mul]
    cases i with
    | zero => simp [add_comm]
    | succ i =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
        coeff_C,zero_add,coeff_X_mul]
      rw [ih _ _ (by omega)]
      ring

theorem centeredHorner_eq_centeredIntegerCoeff (A : ℕ → ℤ) (c : ℤ)
    {m i : ℕ} (hi : i ≤ m) :
    (centeredHorner A c m m)[i]?.getD 0 = centeredIntegerCoeff A m c i := by
  change hornerEntry (centeredHorner A c m m) i = _
  rw [centeredHorner_coeff A c m m i hi,← centeredIntegerCoeff_eq_taylor
    (hornerPolynomial_degree_le A m) c]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hornerPolynomial_coeff,if_pos (by have := Finset.mem_range.mp hj; omega)]

#print axioms centeredHorner_eq_centeredIntegerCoeff

end Nuttall
