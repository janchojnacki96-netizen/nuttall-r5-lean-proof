import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Units.Equiv

namespace Nuttall.DeficitII

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {n : ℕ}
variable {α : Type*} [MeasurableSpace α]

def c3Sign (σ : Equiv.Perm (Fin n)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ)

def c3EvalDet
    (f : Fin n → α → ℂ)
    (x : Fin n → α) : ℂ :=
  (Matrix.of fun i j => f i (x j)).det

def c3MomentMatrix
    (μ : Measure α)
    (f g : Fin n → α → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    ∫ y, f i y * g j y ∂μ

def c3PermTerm
    (f g : Fin n → α → ℂ)
    (σ τ : Equiv.Perm (Fin n))
    (x : Fin n → α) : ℂ :=
  (c3Sign σ * c3Sign τ) *
    (∏ i, f (σ i) (x i) * g (τ i) (x i))

/-- The signs combine under the relative permutation. -/
theorem c3_sign_mul_inv
    (σ τ : Equiv.Perm (Fin n)) :
    c3Sign σ * c3Sign τ =
      c3Sign (σ * τ⁻¹) := by
  simp only [c3Sign, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]

/-- Reindex the product using j = τ i. -/
theorem c3_prod_reindex
    (M : Matrix (Fin n) (Fin n) ℂ)
    (σ τ : Equiv.Perm (Fin n)) :
    (∏ i, M (σ i) (τ i)) =
      ∏ j, M ((σ * τ⁻¹) j) j := by
  apply Fintype.prod_equiv τ
  intro i
  change M (σ i) (τ i) =
    M (σ (τ.symm (τ i))) (τ i)
  rw [τ.symm_apply_apply]

/-- For each fixed τ the relative permutations
enumerate exactly one full determinant. -/
theorem c3_sum_fixed
    (M : Matrix (Fin n) (Fin n) ℂ)
    (τ : Equiv.Perm (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n),
      (c3Sign σ * c3Sign τ) *
        (∏ i, M (σ i) (τ i))) =
      M.det := by
  rw [Matrix.det_apply']
  apply Fintype.sum_equiv (Equiv.mulRight τ⁻¹)
  intro σ
  change
    (c3Sign σ * c3Sign τ) *
      (∏ i, M (σ i) (τ i)) =
    c3Sign (σ * τ⁻¹) *
      (∏ i, M ((σ * τ⁻¹) i) i)
  rw [c3_sign_mul_inv, c3_prod_reindex]

/-- Pointwise double Leibniz expansion. -/
theorem c3_expand
    (f g : Fin n → α → ℂ)
    (x : Fin n → α) :
    c3EvalDet f x * c3EvalDet g x =
      ∑ τ : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm (Fin n),
          c3PermTerm f g σ τ x := by
  rw [mul_comm (c3EvalDet f x) (c3EvalDet g x)]
  simp only [c3EvalDet, Matrix.det_apply',
    Matrix.of_apply]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  unfold c3PermTerm c3Sign
  rw [Finset.prod_mul_distrib]
  ac_rfl

section Integration

variable (μ : Measure α) [SigmaFinite μ]

/-- Each permutation term is integrable under
pairwise integrability alone. -/
theorem c3_integrable_term
    (f g : Fin n → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => f i y * g j y) μ)
    (σ τ : Equiv.Perm (Fin n)) :
    Integrable (c3PermTerm f g σ τ)
      (Measure.pi (fun _ : Fin n => μ)) := by
  have hp :
      Integrable
        (fun x : Fin n → α =>
          ∏ i, f (σ i) (x i) * g (τ i) (x i))
        (Measure.pi (fun _ : Fin n => μ)) :=
    Integrable.fintype_prod
      (fun i => h (σ i) (τ i))
  exact hp.const_mul (c3Sign σ * c3Sign τ)

/-- Finite-product Fubini for one pair of permutations. -/
theorem c3_integral_term
    (f g : Fin n → α → ℂ)
    (σ τ : Equiv.Perm (Fin n)) :
    (∫ x : Fin n → α, c3PermTerm f g σ τ x
      ∂(Measure.pi (fun _ : Fin n => μ))) =
    (c3Sign σ * c3Sign τ) *
      (∏ i, c3MomentMatrix μ f g (σ i) (τ i)) := by
  change
    (∫ x : Fin n → α,
      (c3Sign σ * c3Sign τ) *
        (∏ i, f (σ i) (x i) * g (τ i) (x i))
      ∂(Measure.pi (fun _ : Fin n => μ))) =
    (c3Sign σ * c3Sign τ) *
      (∏ i, ∫ y, f (σ i) y * g (τ i) y ∂μ)
  rw [integral_const_mul]
  exact congrArg
    (fun z : ℂ => (c3Sign σ * c3Sign τ) * z)
    (integral_fintype_prod_eq_prod
      (μ := fun _ : Fin n => μ)
      (fun i y => f (σ i) y * g (τ i) y))

/-- Integrability of the full product of determinants. -/
theorem c3_integrable_det_product
    (f g : Fin n → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => f i y * g j y) μ) :
    Integrable
      (fun x => c3EvalDet f x * c3EvalDet g x)
      (Measure.pi (fun _ : Fin n => μ)) := by
  have hs :
      Integrable
        (fun x : Fin n → α =>
          ∑ τ : Equiv.Perm (Fin n),
            ∑ σ : Equiv.Perm (Fin n),
              c3PermTerm f g σ τ x)
        (Measure.pi (fun _ : Fin n => μ)) :=
    integrable_finsetSum _
      (fun τ _ =>
        integrable_finsetSum _
          (fun σ _ =>
            c3_integrable_term μ f g h σ τ))
  simpa only [← c3_expand f g] using hs

/-- Complex Andréief, without an Andréief axiom. -/
theorem c3_andreief
    (f g : Fin n → α → ℂ)
    (h : ∀ i j,
      Integrable (fun y => f i y * g j y) μ) :
    (∫ x : Fin n → α,
      c3EvalDet f x * c3EvalDet g x
      ∂(Measure.pi (fun _ : Fin n => μ))) =
    (n.factorial : ℂ) *
      (c3MomentMatrix μ f g).det := by
  calc
    _ = ∫ x : Fin n → α,
        (∑ τ : Equiv.Perm (Fin n),
          ∑ σ : Equiv.Perm (Fin n),
            c3PermTerm f g σ τ x)
        ∂(Measure.pi (fun _ : Fin n => μ)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (c3_expand f g)
    _ = ∑ τ : Equiv.Perm (Fin n),
          ∫ x : Fin n → α,
            (∑ σ : Equiv.Perm (Fin n),
              c3PermTerm f g σ τ x)
            ∂(Measure.pi (fun _ : Fin n => μ)) :=
      integral_finsetSum _
        (fun τ _ =>
          integrable_finsetSum _
            (fun σ _ =>
              c3_integrable_term μ f g h σ τ))
    _ = ∑ τ : Equiv.Perm (Fin n),
          ∑ σ : Equiv.Perm (Fin n),
            ∫ x : Fin n → α, c3PermTerm f g σ τ x
              ∂(Measure.pi (fun _ : Fin n => μ)) := by
      apply Finset.sum_congr rfl
      intro τ _
      exact integral_finsetSum _
        (fun σ _ =>
          c3_integrable_term μ f g h σ τ)
    _ = ∑ τ : Equiv.Perm (Fin n),
          ∑ σ : Equiv.Perm (Fin n),
            (c3Sign σ * c3Sign τ) *
              (∏ i,
                c3MomentMatrix μ f g (σ i) (τ i)) := by
      simp only [c3_integral_term]
    _ = (n.factorial : ℂ) *
          (c3MomentMatrix μ f g).det := by
      simp_rw [c3_sum_fixed]
      simp [Fintype.card_perm, nsmul_eq_mul]

end Integration

/-- Absorb an arbitrary complex weight into columns. -/
theorem c3_evalDet_weight
    (g : Fin n → α → ℂ)
    (w : α → ℂ)
    (x : Fin n → α) :
    c3EvalDet (fun j y => w y * g j y) x =
      (∏ i, w (x i)) * c3EvalDet g x := by
  exact Matrix.det_mul_row
    (fun j => w (x j))
    (Matrix.of fun i j => g i (x j))

/-- Weighted complex Andréief with the weight
inside the integrand, not in the underlying measure. -/
theorem c3_andreief_weighted
    (μ : Measure α) [SigmaFinite μ]
    (f g : Fin n → α → ℂ)
    (w : α → ℂ)
    (h : ∀ i j,
      Integrable
        (fun y => f i y * g j y * w y) μ) :
    (∫ x : Fin n → α,
      c3EvalDet f x * c3EvalDet g x *
        (∏ i, w (x i))
      ∂(Measure.pi (fun _ : Fin n => μ))) =
    (n.factorial : ℂ) *
      (Matrix.of
        (fun i j : Fin n =>
          ∫ y, f i y * g j y * w y ∂μ)).det := by
  let gw : Fin n → α → ℂ :=
    fun j y => w y * g j y
  have he (i j : Fin n) :
      (fun y => f i y * gw j y) =
        (fun y => f i y * g j y * w y) := by
    funext y
    dsimp [gw]
    ac_rfl
  have hi : ∀ i j,
      Integrable (fun y => f i y * gw j y) μ := by
    intro i j
    rw [he i j]
    exact h i j
  have hM :
      c3MomentMatrix μ f gw =
        Matrix.of (fun i j : Fin n =>
          ∫ y, f i y * g j y * w y ∂μ) := by
    ext i j
    change
      (∫ y, f i y * gw j y ∂μ) =
      (∫ y, f i y * g j y * w y ∂μ)
    rw [he i j]
  have hD (x : Fin n → α) :
      c3EvalDet f x * c3EvalDet gw x =
        c3EvalDet f x * c3EvalDet g x *
          (∏ i, w (x i)) := by
    rw [show c3EvalDet gw x =
        (∏ i, w (x i)) * c3EvalDet g x from
      c3_evalDet_weight g w x]
    ac_rfl
  have H := c3_andreief μ f gw hi
  rw [hM] at H
  simpa only [hD] using H

end

end Nuttall.DeficitII
