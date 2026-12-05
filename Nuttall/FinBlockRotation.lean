import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity

namespace Nuttall

open Equiv

def finBlockRotation (r n : ℕ) : Equiv.Perm (Fin (r+n)) := finRotate (r+n)^n

private theorem val_finRotate_pow (N k : ℕ) (i : Fin N) :
    (((finRotate N^k) i).val) = (i.val+k)%N := by
  cases N with
  | zero => exact i.elim0
  | succ N =>
    cases N with
    | zero => simp [Nat.mod_one]
    | succ N =>
      induction k with
      | zero =>
          simpa [pow_zero] using (Nat.mod_eq_of_lt i.isLt).symm
      | succ k ih =>
          rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,Fin.val_add,Fin.val_one,ih,
            Nat.mod_add_mod]
          congr 1

theorem finBlockRotation_left (r n : ℕ) (i : Fin r) :
    (finBlockRotation r n (Fin.castAdd n i)).val = n+i.val := by
  rw [finBlockRotation,val_finRotate_pow]
  simpa only [Fin.val_castAdd,Nat.add_comm i.val n] using
    (Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val+n < r+n))

theorem finBlockRotation_right (r n : ℕ) (j : Fin n) :
    (finBlockRotation r n (Fin.natAdd r j)).val = j.val := by
  have H := j.isLt
  rw [finBlockRotation,val_finRotate_pow,Fin.val_natAdd,
    show r+j.val+n=(r+n)+j.val by omega,Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem finBlockRotation_sign (r n : ℕ) (hn : 0 < n) :
    (((Equiv.Perm.sign (finBlockRotation r n) : ℤˣ) : ℤ) : ℝ) =
      (-1:ℝ)^(r*n) := by
  rw [finBlockRotation,map_pow,sign_finRotate,
    Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  push_cast
  norm_num only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one]
  rw [← pow_mul,show (r+n-1)*n = r*n+n*(n-1) by
    rw [show r+n-1=r+(n-1) by omega]
    ring,pow_add,(Nat.even_mul_pred_self n).neg_one_pow,mul_one]

#print axioms finBlockRotation_sign

end Nuttall
