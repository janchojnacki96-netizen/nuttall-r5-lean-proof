import Nuttall.CenteredTruncatedHorner

namespace Nuttall

open Polynomial
open scoped Polynomial BigOperators

/-- The formal polynomial evaluated by the descending low-coefficient
Horner pass. The variable is the displacement from the integer center. -/
noncomputable def centeredHornerPoly (A : ℕ → ℤ) (c : ℤ) (L : ℕ) : ℕ → ℤ[X]
  | 0 => C (A L)
  | t+1 => (X+C c)*centeredHornerPoly A c L t+C (A (L-(t+1)))

theorem centeredHornerPoly_eq_taylor (A : ℕ → ℤ) (c : ℤ) (L t : ℕ) (ht : t ≤ L) :
    centeredHornerPoly A c L t =
      (∑ j ∈ Finset.range (t+1),C (A (L-t+j))*X^j).taylor c := by
  induction t with
  | zero =>
    simp only [centeredHornerPoly,Finset.sum_range_one,Nat.sub_zero,zero_add,add_zero,
      pow_zero,mul_one,taylor_C]
  | succ t ih =>
    rw [centeredHornerPoly,ih (by omega),← taylor_X,← taylor_mul,← taylor_C c (A (L-(t+1))),
      ← map_add]
    apply congrArg (taylor c)
    rw [Finset.mul_sum,Finset.sum_range_succ' (fun j => C (A (L-(t+1)+j))*X^j) (t+1)]
    simp only [pow_zero,mul_one,add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [show L-(t+1)+(j+1)=L-t+j by omega,pow_succ]
    ring

def centeredTruncated (q : ℕ) (A : ℕ → ℤ) (c : ℤ)
    (radius L : ℕ) : ℕ → CenteredTruncatedState
  | 0 => ⟨#[A L],0⟩
  | t+1 => (centeredTruncated q A c radius L t).step q c (A (L-(t+1))) radius

theorem centeredTruncated_sound (q : ℕ) (A : ℕ → ℤ) (c : ℤ)
    (radius L t : ℕ) {z : ℝ} (hz : |z| ≤ radius) :
    |(centeredHornerPoly A c L t).eval₂ (Int.castRingHom ℝ) z -
      (centeredTruncated q A c radius L t).eval q z| ≤
      ((centeredTruncated q A c radius L t).tail:ℝ)*(radius:ℝ)^(q+1) := by
  induction t with
  | zero =>
    simp only [centeredTruncated,centeredHornerPoly,eval₂_C,Int.coe_castRingHom,
      CenteredTruncatedState.eval,Nat.cast_zero,zero_mul]
    have H : (∑ i ∈ Finset.range (q+1),
        ((CenteredTruncatedState.mk #[A L] 0).entry i:ℝ)*z^i) = (A L:ℝ) := by
      calc
        _ = ((CenteredTruncatedState.mk #[A L] 0).entry 0:ℝ)*z^0 := by
          apply Finset.sum_eq_single (0:ℕ)
          · intro i hi hin
            have hnone : (#[A L] : Array ℤ)[i]? = none := by
              apply Array.getElem?_eq_none
              change 1 ≤ i
              exact Nat.pos_of_ne_zero hin
            simp [CenteredTruncatedState.entry,hnone]
          · simp
        _ = _ := by simp [CenteredTruncatedState.entry]
    rw [H, sub_self,abs_zero]
  | succ t ih =>
    simp only [centeredTruncated,centeredHornerPoly,eval₂_add,eval₂_mul,eval₂_X,eval₂_C,
      Int.coe_castRingHom,add_comm z]
    exact (centeredTruncated q A c radius L t).error_step q c (A (L-(t+1))) radius hz ih

namespace CenteredTruncatedState

def radiusBound (q radius : ℕ) (H : CenteredTruncatedState) : ℕ :=
  (∑ i ∈ Finset.range q, (H.entry (i+1)).natAbs*radius^(i+1))+H.tail*radius^(q+1)

theorem abs_eval_sub_center_le (q radius : ℕ) (H : CenteredTruncatedState)
    {z y : ℝ} (hz : |z| ≤ radius) (hy : |y-H.eval q z| ≤ (H.tail:ℝ)*(radius:ℝ)^(q+1)) :
    |y-(H.entry 0:ℝ)| ≤ (H.radiusBound q radius:ℝ) := by
  have Hsub : H.eval q z-(H.entry 0:ℝ) =
      ∑ i ∈ Finset.range q,(H.entry (i+1):ℝ)*z^(i+1) := by
    rw [eval,Finset.sum_range_succ']
    simp
  rw [show y-(H.entry 0:ℝ) = (H.eval q z-(H.entry 0:ℝ))+(y-H.eval q z) by ring]
  refine (abs_add_le ..).trans ?_
  rw [Hsub, radiusBound, Nat.cast_add, Nat.cast_sum]
  push_cast
  apply add_le_add _ hy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,abs_pow, Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz _) (abs_nonneg _)

end CenteredTruncatedState

#print axioms centeredTruncated_sound
#print axioms CenteredTruncatedState.abs_eval_sub_center_le

end Nuttall
