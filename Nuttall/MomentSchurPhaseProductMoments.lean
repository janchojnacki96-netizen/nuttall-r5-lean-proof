import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

noncomputable def phaseProductWeight {ι κ : Type*} [Fintype ι]
    (p : ι → κ → ℝ) (u : ι → κ) : ℝ :=
  ∏ i, p i (u i)

theorem phaseProductWeight_total {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (p : ι → κ → ℝ) (h : ∀ i, ∑ k, p i k=1) :
    (∑ u : ι → κ, phaseProductWeight p u) = 1 := by
  simp_rw [phaseProductWeight]
  rw [← Fintype.prod_sum]
  simp only [h,Finset.prod_const_one]

/-- One-coordinate expectation under independent finite weights. -/
theorem phaseProductWeight_mean {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (p : ι → κ → ℝ) (h : ∀ i, ∑ k, p i k=1) (i : ι) (f : κ → ℝ) :
    (∑ u : ι → κ, phaseProductWeight p u*f (u i)) = ∑ k, p i k*f k := by
  let q (j : ι) (k : κ) := p j k * (if j=i then f k else 1)
  have he (u : ι → κ) : (∏ j, q j (u j)) = phaseProductWeight p u*f (u i) := by
    unfold q phaseProductWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi]
    · simp
  simp_rw [← he]
  rw [← Fintype.prod_sum, Finset.prod_eq_single i]
  · simp [q]
  · intro j _ hj
    simpa only [q,if_neg hj,mul_one] using h j
  · simp

/-- Two distinct-coordinate expectations factor under the same law. -/
theorem phaseProductWeight_cross {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (p : ι → κ → ℝ) (h : ∀ i, ∑ k, p i k=1) {i j : ι} (hij : i≠j)
    (f g : κ → ℝ) :
    (∑ u : ι → κ, phaseProductWeight p u*(f (u i)*g (u j))) =
      (∑ k, p i k*f k)*(∑ k, p j k*g k) := by
  let q (a : ι) (k : κ) := p a k * (if a=i then f k else 1) * (if a=j then g k else 1)
  have he (u : ι → κ) :
      (∏ a, q a (u a)) = phaseProductWeight p u*(f (u i)*g (u j)) := by
    unfold q phaseProductWeight
    simp only [Finset.prod_mul_distrib,mul_assoc]
    have hi : (∏ a : ι, if a=i then f (u a) else 1) = f (u i) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hbi
        simp [hbi]
      · simp
    have hj : (∏ a : ι, if a=j then g (u a) else 1) = g (u j) := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro b _ hbj
        simp [hbj]
      · simp
    rw [hi,hj]
  simp_rw [← he]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hj : j ∈ (Finset.univ : Finset ι).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hj]
  have hrest : (∏ a ∈ ((Finset.univ : Finset ι).erase i).erase j, ∑ k, q a k) = 1 := by
    apply Finset.prod_eq_one
    intro a ha
    have h₀ := (Finset.mem_erase.mp ha).1
    have h₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    simpa only [q,if_neg h₀,if_neg h₁,mul_one] using h a
  rw [hrest,mul_one]
  simp [q,hij,hij.symm]

/-- The diagonal of the second moment and the off-diagonal terms
can be treated separately, before using truncation bounds. -/
theorem phaseProductWeight_sq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (p : ι → κ → ℝ) (h : ∀ i, ∑ k, p i k=1) (f : ι → κ → ℝ) :
    (∑ u : ι → κ, phaseProductWeight p u*(∑ i, f i (u i))^2) =
      ∑ i : ι, ∑ j : ι,
        if i=j then ∑ k, p i k*(f i k)^2
        else (∑ k, p i k*f i k)*(∑ k, p j k*f j k) := by
  classical
  calc
    _ = ∑ u : ι → κ, ∑ i : ι, ∑ j : ι,
        phaseProductWeight p u*(f i (u i)*f j (u j)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ i : ι, ∑ j : ι, ∑ u : ι → κ,
        phaseProductWeight p u*(f i (u i)*f j (u j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i=j
      · subst j
        simp only [if_pos rfl, ← pow_two]
        exact phaseProductWeight_mean p h i (fun k => (f i k)^2)
      · rw [if_neg hij,phaseProductWeight_cross p h hij]

#print axioms phaseProductWeight_cross
#print axioms phaseProductWeight_sq_sum

end Nuttall
