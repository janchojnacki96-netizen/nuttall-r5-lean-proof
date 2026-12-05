import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Nuttall

open scoped BigOperators

/-- A cell is a row and a column present in that row. The convention
uses zero-based indices for both rows and columns. -/
abbrev SchurCell {n : ℕ} (shape : Fin n → ℕ) :=
  Σ i : Fin n, Fin (shape i)

/-- Weak increase along rows and strict increase down columns.
The predicate is useful for all row-length functions; a partition
will additionally require that the row lengths are antitone. -/
def SchurSemistandard {n m : ℕ} (shape : Fin n → ℕ)
    (F : SchurCell shape → Fin m) : Prop :=
  (∀ c d, c.1=d.1 → c.2.val≤d.2.val → F c≤F d) ∧
  (∀ c d, c.2.val=d.2.val → c.1<d.1 → F c<F d)

/-- An actual finite set of semistandard fillings, not a predicate
about an unspecified coefficient or determinant. -/
noncomputable def schurTableaux {n : ℕ} (shape : Fin n → ℕ) (m : ℕ) :
    Finset (SchurCell shape → Fin m) := by
  classical
  exact Finset.univ.filter (SchurSemistandard shape)

theorem mem_schurTableaux {n m : ℕ} (shape : Fin n → ℕ)
    (F : SchurCell shape → Fin m) : F ∈ schurTableaux shape m ↔ SchurSemistandard shape F := by
  classical
  simp [schurTableaux]

noncomputable def schurTableauPolynomial {R : Type*} [CommSemiring R] {n m : ℕ}
    (shape : Fin n → ℕ) (x : Fin m → R) : R :=
  ∑ F ∈ schurTableaux shape m, ∏ c : SchurCell shape, x (F c)

/-- Each filling of the same shape has exactly its number of cells
as total degree. This gives the scaling used in the Cauchy tail. -/
theorem schurTableauPolynomial_scale {R : Type*} [CommSemiring R] {n m : ℕ}
    (shape : Fin n → ℕ) (x : Fin m → R) (u : R) :
    schurTableauPolynomial shape (fun a => u*x a) =
      u^(∑ i, shape i)*schurTableauPolynomial shape x := by
  unfold schurTableauPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem schurTableauPolynomial_nonneg {n m : ℕ}
    (shape : Fin n → ℕ) (x : Fin m → ℝ) (hx : ∀ a, 0≤x a) :
    0 ≤ schurTableauPolynomial shape x := by
  exact Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => hx _))

/-- The nonnegative tableau sum at the moduli is a genuine majorant
for a complex specialization, including when variables coincide. -/
theorem schurTableauPolynomial_norm_le {n m : ℕ}
    (shape : Fin n → ℕ) (x : Fin m → ℂ) :
    ‖schurTableauPolynomial shape x‖ ≤ schurTableauPolynomial shape (fun a => ‖x a‖) := by
  unfold schurTableauPolynomial
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro F _
  rw [Complex.norm_prod]

#print axioms schurTableauPolynomial_scale
#print axioms schurTableauPolynomial_norm_le

end Nuttall
