import Nuttall.MomentSchurPairVariance
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

namespace Nuttall

open scoped BigOperators

private theorem phase_sum_prod_add {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) :
    (∑ p : α × β, (f p.1 + g p.2)) =
      (Fintype.card β:ℝ)*(∑ a, f a) + (Fintype.card α:ℝ)*(∑ b, g b) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [← Finset.mul_sum]

private theorem phase_sum_prod_sq {α β : Type*} [Fintype α] [Fintype β]
    (f : α → ℝ) (g : β → ℝ) (hf : ∑ a, f a=0) :
    (∑ p : α × β, (f p.1 + g p.2)^2) =
      (Fintype.card β:ℝ)*(∑ a, (f a)^2) +
      (Fintype.card α:ℝ)*(∑ b, (g b)^2) := by
  have H (a : α) (b : β) : (f a+g b)^2 = (f a)^2+(g b)^2+2*f a*g b := by ring
  simp_rw [H]
  rw [Finset.sum_add_distrib,phase_sum_prod_add (fun x : α => f x ^ 2) (fun x : β => g x ^ 2)]
  have E : (∑ p : α × β, 2*f p.1*g p.2) = 0 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ a : α, (2*f a)*(∑ b : β, g b) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
      _ = 0 := by rw [← Finset.sum_mul, ← Finset.mul_sum, hf, mul_zero, zero_mul]
  rw [E,add_zero]

noncomputable def phaseCutDifference (d : ℕ) (u : Fin (d+1)) : ℝ :=
  2*(u.val:ℝ)-(d:ℝ)

theorem phaseCutDifference_sum_zero (d : ℕ) :
    (∑ u : Fin (d+1), phaseCutDifference d u) = 0 := by
  have h (u : Fin (d+1)) : phaseCutDifference d (Fin.revPerm u) =
      -(phaseCutDifference d u) := by
    unfold phaseCutDifference
    simp only [Fin.revPerm_apply,Fin.val_rev]
    rw [show d+1-(u.val+1)=d-u.val by omega,
      Nat.cast_sub (Nat.le_of_lt_succ u.isLt)]
    ring
  have H := Fintype.sum_equiv (Fin.revPerm (n:=d+1)) (fun u => -(phaseCutDifference d u))
    (phaseCutDifference d) (fun u => (h u).symm)
  rw [Finset.sum_neg_distrib] at H
  linarith only [H]

theorem phaseCutDifference_sum_sq (d : ℕ) :
    (∑ u : Fin (d+1), (phaseCutDifference d u)^2) =
      ((d:ℝ)+1)*((d:ℝ)*((d:ℝ)+2)/3) := by
  have H := schur_pair_uniform_second_moment d
  unfold phaseCutDifference
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (2*(i:ℝ)-(d:ℝ))^2)]
  exact ((div_eq_iff (by positivity : (d:ℝ)+1 ≠0)).mp H).trans (mul_comm _ _)

noncomputable def phaseCutsTotal {n : ℕ} (d : Fin n → ℕ)
    (u : ∀ i, Fin (d i+1)) : ℝ :=
  ∑ i, phaseCutDifference (d i) (u i)

/-- The cut parameters are independent inside the fiber. Its total
difference is centered, and the sum of its squared differences is
the cardinality times the sum of the one-row variances. -/
theorem phaseCutsTotal_moments (n : ℕ) (d : Fin n → ℕ) :
    (∑ u : ∀ i, Fin (d i+1), phaseCutsTotal d u) = 0 ∧
    (∑ u : ∀ i, Fin (d i+1), (phaseCutsTotal d u)^2) =
      (Fintype.card (∀ i, Fin (d i+1)):ℝ)*
        (∑ i, (d i:ℝ)*((d i:ℝ)+2)/3) := by
  induction n with
  | zero => simp [phaseCutsTotal]
  | succ n ih =>
    let e := Fin.consEquiv (fun i : Fin (n+1) => Fin (d i+1))
    let g (u : ∀ i : Fin n, Fin (d i.succ+1)) := phaseCutsTotal (fun i => d i.succ) u
    have H (p : Fin (d 0+1) × (∀ i : Fin n, Fin (d i.succ+1))) :
        phaseCutsTotal d (e p) = phaseCutDifference (d 0) p.1 + g p.2 := by
      simp only [phaseCutsTotal, Fin.sum_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero,
        Fin.cons_succ, g]
    have hc := Fintype.card_congr e
    rw [Fintype.card_prod] at hc
    obtain ⟨hg,hg₂⟩ := ih (fun i => d i.succ)
    change (∑ u, g u)=0 at hg
    change (∑ u, (g u)^2)=_ at hg₂
    constructor
    · rw [← Fintype.sum_equiv e (fun p => phaseCutsTotal d (e p)) (phaseCutsTotal d) (fun _ => rfl)]
      simp_rw [H]
      rw [phase_sum_prod_add, phaseCutDifference_sum_zero,hg]
      ring
    · rw [← Fintype.sum_equiv e (fun p => (phaseCutsTotal d (e p))^2)
        (fun u => (phaseCutsTotal d u)^2) (fun _ => rfl)]
      simp_rw [H]
      rw [phase_sum_prod_sq _ _ (phaseCutDifference_sum_zero _),hg₂,
        phaseCutDifference_sum_sq,← hc,Fin.sum_univ_succ,Fintype.card_fin,
        Nat.cast_mul,Nat.cast_succ]
      ring

#print axioms phaseCutsTotal_moments

end Nuttall
