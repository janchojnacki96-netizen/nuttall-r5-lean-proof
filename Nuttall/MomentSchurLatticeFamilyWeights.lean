import Nuttall.MomentSchurLatticeFamilies
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open scoped BigOperators
open private schurFamilySpliceSteps from Nuttall.MomentSchurLatticeFamilies

def schurFamilyWeight {R : Type*} [CommMonoid R] {m r n : ℕ}
    (x : Fin m → R) (F : SchurPathFamily m r n) : R :=
  ∏ k, schurPathWeight x (F.val.2 k)

def schurFamilySignedWeight {R : Type*} [CommRing R] {m r n : ℕ}
    (x : Fin m → R) (F : SchurPathFamily m r n) : R :=
  (((Equiv.Perm.sign F.val.1 : ℤˣ):ℤ):R)*schurFamilyWeight x F

private theorem schurFamilyWeight_split {R : Type*} [CommMonoid R] {m r n : ℕ}
    (x : Fin m → R) (F : SchurPathFamily m r n) {i j : Fin r} (h : i≠j) :
    schurFamilyWeight x F =
      (∏ k ∈ (Finset.univ.erase i).erase j, schurPathWeight x (F.val.2 k)) *
        (schurPathWeight x (F.val.2 i)*schurPathWeight x (F.val.2 j)) := by
  let f (k : Fin r) := schurPathWeight x (F.val.2 k)
  change (∏ k, f k) = (∏ k ∈ (Finset.univ.erase i).erase j, f k)*(f i*f j)
  have hj : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i),
      ← Finset.prod_erase_mul (Finset.univ.erase i) f hj]
  ac_rfl

/-- Only two paths change; the paired monomial is invariant. -/
theorem schurFamilyWeight_splice {R : Type*} [CommMonoid R] {m r n : ℕ}
    (x : Fin m → R) (F : SchurPathFamily m r n)
    {t : ℕ} {i j : Fin r} (h : schurFamilyCollision F t i j) :
    schurFamilyWeight x (schurFamilySplice F h)=schurFamilyWeight x F := by
  rw [schurFamilyWeight_split x (schurFamilySplice F h) h.1.ne,schurFamilyWeight_split x F h.1.ne]
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj := (Finset.mem_erase.mp hk).1
    simp [schurFamilySplice,schurFamilySpliceSteps,hki,hkj]
  · simp only [schurFamilySplice,schurFamilySpliceSteps,if_pos rfl,if_neg h.1.ne.symm]
    exact schurPathSplice_weight x (F.val.2 i) (F.val.2 j) t

/-- The signed weight is negated because the destinations are
transposed. This is the cancellation step for the determinant. -/
theorem schurFamilySignedWeight_splice {R : Type*} [CommRing R] {m r n : ℕ}
    (x : Fin m → R) (F : SchurPathFamily m r n)
    {t : ℕ} {i j : Fin r} (h : schurFamilyCollision F t i j) :
    schurFamilySignedWeight x (schurFamilySplice F h)= -schurFamilySignedWeight x F := by
  unfold schurFamilySignedWeight
  rw [schurFamilyWeight_splice x F h]
  change (((Equiv.Perm.sign (F.val.1*Equiv.swap i j) : ℤˣ):ℤ):R)*_ = _
  rw [map_mul,Equiv.Perm.sign_swap h.1.ne,Units.val_mul,Int.cast_mul]
  simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,mul_neg,mul_one,neg_mul]

#print axioms schurFamilySignedWeight_splice

end Nuttall
