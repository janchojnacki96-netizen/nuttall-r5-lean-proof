import Nuttall.CenteredHornerShift

namespace Nuttall

open Polynomial
open scoped Polynomial BigOperators

/-- Horner state retaining only the first q+1 translated coefficients.
The omitted terms at displacement z are bounded by tail*radius^(q+1). -/
structure CenteredTruncatedState where
  coeff : Array ℤ
  tail : ℕ

namespace CenteredTruncatedState

def entry (H : CenteredTruncatedState) (i : ℕ) : ℤ := H.coeff[i]?.getD 0

def step (q : ℕ) (c a : ℤ) (radius : ℕ) (H : CenteredTruncatedState) : CenteredTruncatedState :=
  ⟨Array.ofFn fun i : Fin (q+1) => c*H.entry i.val + (if i.val=0 then a else H.entry (i.val-1)),
    (c.natAbs+radius)*H.tail+(H.entry q).natAbs⟩

theorem step_at (q : ℕ) (c a : ℤ) (radius : ℕ) (H : CenteredTruncatedState) {i : ℕ}
    (hi : i ≤ q) :
    (H.step q c a radius).entry i = c*H.entry i + (if i=0 then a else H.entry (i-1)) := by
  simp only [entry,step,Array.getElem?_ofFn,dite_eq_left (show i<q+1 by omega),Option.getD_some]

noncomputable def eval (q : ℕ) (H : CenteredTruncatedState) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (q+1), (H.entry i:ℝ)*z^i

theorem eval_step (q : ℕ) (c a : ℤ) (radius : ℕ) (H : CenteredTruncatedState) (z : ℝ) :
    (H.step q c a radius).eval q z =
      ((c:ℝ)+z)*(H.eval q z)+(a:ℝ)-(H.entry q:ℝ)*z^(q+1) := by
  unfold eval
  have E : (∑ i ∈ Finset.range (q+1), ((H.step q c a radius).entry i:ℝ)*z^i) =
      ∑ i ∈ Finset.range (q+1),
        ((c:ℝ)*((H.entry i:ℝ)*z^i) + ((if i=0 then (a:ℝ) else (H.entry (i-1):ℝ))*z^i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [step_at q c a radius H (by simpa using hi)]
    push_cast
    split <;> ring
  rw [E,Finset.sum_add_distrib,← Finset.mul_sum]
  have F : (∑ i ∈ Finset.range (q+1),
        (if i=0 then (a:ℝ) else (H.entry (i-1):ℝ))*z^i) =
      (a:ℝ) + z*(∑ i ∈ Finset.range q, (H.entry i:ℝ)*z^i) := by
    rw [Finset.sum_range_succ',Finset.mul_sum]
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,pow_succ,if_true,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [F,Finset.sum_range_succ]
  ring

theorem error_step (q : ℕ) (c a : ℤ) (radius : ℕ) (H : CenteredTruncatedState)
    {z y : ℝ} (hz : |z| ≤ radius)
    (hy : |y-H.eval q z| ≤ (H.tail:ℝ)*(radius:ℝ)^(q+1)) :
    |((c:ℝ)+z)*y+(a:ℝ)-(H.step q c a radius).eval q z| ≤
      ((H.step q c a radius).tail:ℝ)*(radius:ℝ)^(q+1) := by
  rw [eval_step]
  rw [show ((c:ℝ)+z)*y+(a:ℝ)-(((c:ℝ)+z)*H.eval q z+(a:ℝ)-(H.entry q:ℝ)*z^(q+1)) =
    ((c:ℝ)+z)*(y-H.eval q z)+(H.entry q:ℝ)*z^(q+1) by ring]
  have hc : |(c:ℝ)+z| ≤ (c.natAbs:ℝ)+(radius:ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact (abs_add_le ..).trans (add_le_add le_rfl hz)
  have hzp : |z^(q+1)| ≤ (radius:ℝ)^(q+1) := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hz _
  calc
    _ ≤ |(c:ℝ)+z| * |y-H.eval q z| + |(H.entry q:ℝ)| * |z^(q+1)| := by
      simpa only [abs_mul] using abs_add_le (((c:ℝ)+z)*(y-H.eval q z)) ((H.entry q:ℝ)*z^(q+1))
    _ ≤ ((c.natAbs:ℝ)+(radius:ℝ))*((H.tail:ℝ)*(radius:ℝ)^(q+1)) +
        |(H.entry q:ℝ)| * (radius:ℝ)^(q+1) :=
      add_le_add (mul_le_mul hc hy (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hzp (abs_nonneg _))
    _ = _ := by
      simp only [step,Nat.cast_add,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
      ring

end CenteredTruncatedState

#print axioms CenteredTruncatedState.eval_step
#print axioms CenteredTruncatedState.error_step

end Nuttall
