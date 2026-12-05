import Nuttall.MomentSchurLatticeFirstCollision
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.CharZero.Defs

namespace Nuttall

open scoped BigOperators Classical

noncomputable instance schurPathFamilyFintype (m r n : ℕ) :
    Fintype (SchurPathFamily m r n) := by
  classical
  letI : Fintype (Equiv.Perm (Fin r) × (Fin r → Finset (Fin m))) := inferInstance
  haveI : Finite (SchurPathFamily m r n) :=
    Finite.of_injective (fun F : SchurPathFamily m r n => F.val) Subtype.val_injective
  exact Fintype.ofFinite _

noncomputable instance schurCollidingFamiliesFintype (m r n : ℕ) :
    Fintype (SchurCollidingFamilies m r n) := Fintype.ofFinite _

/-- All colliding terms of the path expansion cancel in characteristic
zero, paired by the first-collision splice. -/
theorem schurColliding_sum_eq_zero {K : Type*} [Field K] [CharZero K]
    {m r n : ℕ} (x : Fin m → K) :
    (∑ F : SchurCollidingFamilies m r n, schurFamilySignedWeight x F.val) = 0 := by
  classical
  let f (F : SchurCollidingFamilies m r n) := schurFamilySignedWeight x F.val
  let E : Equiv.Perm (SchurCollidingFamilies m r n) :=
    Function.Involutive.toPerm schurFirstCollisionSplice schurFirstCollisionSplice_involutive
  have H : (∑ F, f F) = ∑ F, -(f F) := by
    refine Fintype.sum_equiv E f (fun F => -(f F)) ?_
    intro F
    change f F = -schurFamilySignedWeight x
      (schurFamilySplice F.val (schurFirstCollision_spec F.property))
    rw [schurFamilySignedWeight_splice,neg_neg] <;> rfl
  rw [Finset.sum_neg_distrib] at H
  have J : (2:K)*(∑ F, f F)=0 := calc
    _ = (∑ F, f F)+(∑ F, f F) := two_mul _
    _ = (∑ F, f F)+(-(∑ F, f F)) := congrArg ((∑ F, f F)+·) H
    _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp J).resolve_left (OfNat.ofNat_ne_zero (R:=K) 2)

abbrev SchurNoncollidingFamilies (m r n : ℕ) :=
  {F : SchurPathFamily m r n // ¬SchurFamilyHasCollision F}

noncomputable instance schurNoncollidingFamiliesFintype (m r n : ℕ) :
    Fintype (SchurNoncollidingFamilies m r n) := Fintype.ofFinite _

/-- The whole signed sum reduces to the ordinary unsigned sum over
noncolliding families, whose sink permutation must be the identity. -/
theorem schurPathFamily_sum_eq_noncolliding {K : Type*} [Field K] [CharZero K]
    {m r n : ℕ} (x : Fin m → K) :
    (∑ F : SchurPathFamily m r n, schurFamilySignedWeight x F) =
      ∑ F : SchurNoncollidingFamilies m r n, schurFamilyWeight x F.val := by
  classical
  let f (F : SchurPathFamily m r n) := schurFamilySignedWeight x F
  have H₁ : (∑ F ∈ Finset.univ.filter (fun F : SchurPathFamily m r n => SchurFamilyHasCollision F), f F) =
      ∑ F : SchurCollidingFamilies m r n, f F.val :=
    Finset.sum_subtype _ (by intro F; simp) _
  have H₂ : (∑ F ∈ Finset.univ.filter (fun F : SchurPathFamily m r n => ¬SchurFamilyHasCollision F), f F) =
      ∑ F : SchurNoncollidingFamilies m r n, f F.val :=
    Finset.sum_subtype _ (by intro F; simp) _
  change (∑ F, f F) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ SchurFamilyHasCollision f,H₁,H₂]
  change ((∑ F : SchurCollidingFamilies m r n, schurFamilySignedWeight x F.val) +
    ∑ F : SchurNoncollidingFamilies m r n, schurFamilySignedWeight x F.val) = _
  rw [schurColliding_sum_eq_zero,zero_add]
  apply Finset.sum_congr rfl
  intro F _
  have H := schurFamily_perm_eq_one_of_no_collision F.val
    (fun t ht i j h => F.property ⟨t,ht,i,j,h⟩)
  simp [schurFamilySignedWeight,H]

#print axioms schurPathFamily_sum_eq_noncolliding

end Nuttall
