import Nuttall.MomentSchurAdjacentSymmetry
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fin.Rev

namespace Nuttall

open scoped BigOperators

/-- Symmetry under all variable permutations follows from the
adjacent transpositions proven by a tableau involution. -/
theorem schurTableauPolynomial_symm {R : Type*} [CommSemiring R]
    {n m : ℕ} {shape : Fin n → ℕ} (hs : Antitone shape) (x : Fin m → R)
    (σ : Equiv.Perm (Fin m)) :
    schurTableauPolynomial shape (fun a => x (σ a)) = schurTableauPolynomial shape x := by
  let S : Subgroup (Equiv.Perm (Fin m)) :=
    { carrier := {p | ∀ w : Fin m → R,
        schurTableauPolynomial shape (fun a => w (p a)) = schurTableauPolynomial shape w}
      one_mem' := by intro w; rfl
      mul_mem' := by
        intro a b ha hb w
        change schurTableauPolynomial shape (fun i => w (a (b i))) = _
        exact (hb (fun i => w (a i))).trans (ha w)
      inv_mem' := by
        intro a ha w
        have H := ha (fun i => w (a.symm i))
        simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using H.symm }
  have hadj {i j : Fin m} (h : j.val=i.val+1) : Equiv.swap i j ∈ S := by
    intro w
    have hj : i.val+1<m := by rw [← h]; exact j.isLt
    have H₁ : i=(⟨i.val, i.isLt⟩ : Fin m) := rfl
    have H₂ : j=(⟨i.val+1,hj⟩ : Fin m) := Fin.ext h
    simpa only [← H₁, ← H₂] using schurTableauPolynomial_adjacent_symm hs w hj
  have H (d : ℕ) : ∀ i j : Fin m, j.val=i.val+d → Equiv.swap i j ∈ S := by
    induction d with
    | zero =>
      intro i j h
      obtain rfl : j=i := Fin.ext (by simpa only [Nat.add_zero] using h)
      simpa only [Equiv.swap_self, Equiv.Perm.one_def] using S.one_mem
    | succ d ih =>
      intro i j h
      let k : Fin m := ⟨i.val+1,by have H := j.isLt; omega⟩
      have hk : k.val=i.val+1 := rfl
      exact SubmonoidClass.swap_mem_trans S (hadj hk) (ih k j (by omega))
  have hall (i j : Fin m) : Equiv.swap i j ∈ S := by
    rcases le_total i.val j.val with h|h
    · exact H (j.val-i.val) i j (by omega)
    · rw [Equiv.swap_comm]
      exact H (i.val-j.val) j i (by omega)
  have hσ : σ ∈ S := σ.swap_induction_on S.one_mem
    (fun p i j _ hp => S.mul_mem (hall i j) hp)
  exact hσ x

/-- A reversal is one of the variable permutations; this removes
the explicit reversal produced by the skew-rectangle rotation. -/
theorem schurTableauPolynomial_reverse {R : Type*} [CommSemiring R]
    {n m : ℕ} {shape : Fin n → ℕ} (hs : Antitone shape) (x : Fin m → R) :
    schurTableauPolynomial shape (fun i => x i.rev) = schurTableauPolynomial shape x :=
  schurTableauPolynomial_symm hs x Fin.revPerm

#print axioms schurTableauPolynomial_symm

end Nuttall
