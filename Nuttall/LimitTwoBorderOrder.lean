import Nuttall.LimitTwoBorderConfluence
import Mathlib.Order.Fin.Tuple

/-! Ordering explicitly when one sample point stays fixed. -/
namespace Nuttall.LimitTwo

open Filter Set
open scoped Topology

def movingOnly (n : ℕ) : Fin n ≃ Fin n ⊕ Fin 0 := (finCongr (Nat.add_zero n).symm).trans finSumFinEquiv.symm

def fixedLast (n : ℕ) : Fin (n+1) ≃ Fin n ⊕ Fin 1 := finSumFinEquiv.symm

def fixedFirst (n : ℕ) : Fin (n+1) ≃ Fin n ⊕ Fin 1 :=
  (finCongr (Nat.add_comm n 1)).trans
    ((@finSumFinEquiv 1 n).symm.trans (Equiv.sumComm (Fin 1) (Fin n)))

@[simp] theorem movingOnly_apply (n : ℕ) (i : Fin n) : movingOnly n i = Sum.inl i := by
  apply finSumFinEquiv.injective
  rw [movingOnly, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact Fin.ext rfl

@[simp] theorem fixedLast_apply_castSucc (n : ℕ) (i : Fin n) :
    fixedLast n i.castSucc = Sum.inl i := finSumFinEquiv_symm_apply_castSucc i

@[simp] theorem fixedLast_apply_last (n : ℕ) :
    fixedLast n (Fin.last n) = Sum.inr 0 := finSumFinEquiv_symm_last

@[simp] theorem fixedFirst_apply_zero (n : ℕ) :
    fixedFirst n 0 = Sum.inr 0 := by
  change Equiv.sumComm (Fin 1) (Fin n)
    ((@finSumFinEquiv 1 n).symm (finCongr (Nat.add_comm n 1) 0)) = _
  rw [show finCongr (Nat.add_comm n 1) 0 = Fin.castAdd n (0 : Fin 1) by
    exact Fin.ext rfl, finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp] theorem fixedFirst_apply_succ (n : ℕ) (i : Fin n) :
    fixedFirst n i.succ = Sum.inl i := by
  change Equiv.sumComm (Fin 1) (Fin n)
    ((@finSumFinEquiv 1 n).symm (finCongr (Nat.add_comm n 1) i.succ)) = _
  rw [show finCongr (Nat.add_comm n 1) i.succ = Fin.natAdd 1 i by
    apply Fin.ext
    simp [Nat.add_comm], finSumFinEquiv_symm_apply_natAdd]
  rfl

private theorem grid_strictMono (n : ℕ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    StrictMono (fun i : Fin n => a / 2 + i.val • h) := by
  intro i j hij
  change i.val < j.val at hij
  have hc : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  simpa [nsmul_eq_mul] using mul_lt_mul_of_pos_right hc hh

theorem ordered_movingOnly {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (n : ℕ) :
    StrictMono (fun i => borderNode a h (Fin.elim0 : Fin 0 → ℝ) (movingOnly n i)) ∧
      ∀ i, 0 < borderNode a h (Fin.elim0 : Fin 0 → ℝ) (movingOnly n i) := by
  simp only [movingOnly_apply, borderNode, Sum.elim_inl]
  exact ⟨grid_strictMono n a hh, fun _ =>
    add_pos_of_pos_of_nonneg (by positivity) (nsmul_nonneg hh.le _)⟩

theorem ordered_fixedFirst {a h x : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hx : x < 0) (hax : -a/2 < x) (n : ℕ) :
    StrictMono (fun i => borderNode a h (fun _ => x) (fixedFirst n i)) ∧
      ∀ i, 0 < borderNode a h (fun _ => x) (fixedFirst n i) := by
  have he : (fun i => borderNode a h (fun _ => x) (fixedFirst n i)) =
      Fin.cons (a / 2+x) (fun i : Fin n => a/2+i.val • h) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [borderNode]
  rw [he, Fin.strictMono_cons]
  refine ⟨⟨fun j => ?_, grid_strictMono n a hh⟩, ?_⟩
  · have hhj := nsmul_nonneg hh.le j.val
    linarith
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [fixedFirst_apply_zero, borderNode, Sum.elim_inr]
      linarith
    · simp only [fixedFirst_apply_succ, borderNode, Sum.elim_inl]
      exact add_pos_of_pos_of_nonneg (by positivity) (nsmul_nonneg hh.le j.val)

theorem ordered_fixedLast {a h y : ℝ} (ha : 0 < a) (hh : 0 < h)
    {n : ℕ} (hy : 0 < y) (hny : (n : ℝ)*h < y) :
    StrictMono (fun i => borderNode a h (fun _ => y) (fixedLast n i)) ∧
      ∀ i, 0 < borderNode a h (fun _ => y) (fixedLast n i) := by
  have he : (fun i => borderNode a h (fun _ => y) (fixedLast n i)) =
      (Fin.last n).insertNth (α := fun _ => ℝ) (a / 2+y)
        (fun i : Fin n => a/2+i.val • h) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [borderNode]
    · rw [← Fin.succAbove_last_apply]
      simp [borderNode]
  rw [he, Fin.strictMono_insertNth_iff]
  refine ⟨⟨grid_strictMono n a hh, fun i _ => ?_, fun i hi => ?_⟩, ?_⟩
  · have hh' : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    simpa [nsmul_eq_mul] using (mul_le_mul_of_nonneg_right hh' hh.le).trans_lt hny
  · have : n ≤ i.val := hi
    omega
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [fixedLast_apply_last, borderNode, Sum.elim_inr]
      positivity
    · simp only [fixedLast_apply_castSucc, borderNode, Sum.elim_inl]
      exact add_pos_of_pos_of_nonneg (by positivity) (nsmul_nonneg hh.le j.val)

#print axioms ordered_fixedFirst
#print axioms ordered_fixedLast

end Nuttall.LimitTwo
