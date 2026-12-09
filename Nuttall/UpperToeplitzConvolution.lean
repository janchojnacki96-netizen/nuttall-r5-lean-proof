import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Intervals

namespace Nuttall

open scoped BigOperators

/-- Finite upper triangular Toeplitz section of a coefficient sequence. -/
def upperToeplitz {R : Type*} [Zero R] (N : ℕ) (a : ℕ → R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if i ≤ j then a (j.val-i.val) else 0

def upperToeplitzConvolution {R : Type*} [Semiring R] (a b : ℕ → R) (k : ℕ) : R :=
  ∑ p ∈ Finset.range (k+1), a p*b (k-p)

theorem upperToeplitz_mul {R : Type*} [Semiring R] (N : ℕ) (a b : ℕ → R) :
    upperToeplitz N a * upperToeplitz N b = upperToeplitz N (upperToeplitzConvolution a b) := by
  ext i j
  simp only [Matrix.mul_apply,upperToeplitz,Matrix.of_apply]
  by_cases hij : i ≤ j
  · rw [if_pos hij]
    let s := Finset.univ.filter (fun k : Fin N => i ≤ k ∧ k ≤ j)
    let f (k : Fin N) : R :=
      (if i ≤ k then a (k.val-i.val) else 0)*(if k ≤ j then b (j.val-k.val) else 0)
    have hsum : (∑ k, f k) = ∑ k ∈ s,f k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hks
      by_cases h₁ : i ≤ k
      · have h₂ : ¬ k ≤ j := fun hh => hks (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,hh⟩)
        simp [f,h₂]
      · simp [f,h₁]
    change (∑ k, f k) = _
    rw [hsum,upperToeplitzConvolution]
    have hs (k : Fin N) (hk : k ∈ s) : i.val ≤ k.val ∧ k.val ≤ j.val :=
      (Finset.mem_filter.mp hk).2
    refine Finset.sum_bij (fun k _ => k.val-i.val) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨h₁,h₂⟩ := hs k hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk l hl H
      obtain ⟨h₁,h₂⟩ := hs k hk
      obtain ⟨h₃,h₄⟩ := hs l hl
      apply Fin.ext
      omega
    · intro u hu
      have hu' := Finset.mem_range.mp hu
      have hN := j.isLt
      have hij' : i.val ≤ j.val := hij
      let k : Fin N := ⟨i.val+u,by omega⟩
      refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · change i.val ≤ i.val+u ∧ i.val+u ≤ j.val
        omega
      · dsimp [k]
        omega
    · intro k hk
      obtain ⟨h₁,h₂⟩ := hs k hk
      have h₁' : i ≤ k := h₁
      have h₂' : k ≤ j := h₂
      dsimp only [f]
      rw [if_pos h₁',if_pos h₂',show j.val-k.val = j.val-i.val-(k.val-i.val) by omega]
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h₁ : i ≤ k
    · have h₂ : ¬ k ≤ j := fun hh => hij (h₁.trans hh)
      simp [h₂]
    · simp [h₁]

/-- A coefficientwise inverse gives a right inverse of every finite
triangular Toeplitz section. -/
theorem upperToeplitz_mul_eq_one_of_convolution {R : Type*} [Semiring R]
    (N : ℕ) (a b : ℕ → R)
    (h : ∀ k, upperToeplitzConvolution a b k = if k=0 then 1 else 0) :
    upperToeplitz N a * upperToeplitz N b = 1 := by
  rw [upperToeplitz_mul]
  ext i j
  by_cases hij : i=j
  · subst j
    simp [upperToeplitz,h,Matrix.one_apply]
  · by_cases hle : i≤j
    · have H : 0 < j.val-i.val := by
        have hlt : i<j := lt_of_le_of_ne hle hij
        exact Nat.sub_pos_of_lt hlt
      simp [upperToeplitz,h,hle,H.ne',Matrix.one_apply,hij]
    · simp [upperToeplitz,hle,Matrix.one_apply,hij]

#print axioms upperToeplitz_mul_eq_one_of_convolution

end Nuttall
