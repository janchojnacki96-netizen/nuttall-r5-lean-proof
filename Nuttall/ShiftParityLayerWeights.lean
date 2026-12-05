import Nuttall.ShiftMatrixEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

/-- Group a square sum into layers indexed by the larger of its two indices.
For a parity block with weights `w i = x^i`, this is the exact layer
factor used in the intermediate-rank Frobenius estimate. -/
theorem sum_square_eq_sum_max_layers {R : Type*} [CommSemiring R]
    (w f : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, w i * w j * f (max i j)) =
      ∑ a ∈ Finset.range n, w a * (2 * (∑ j ∈ Finset.range a, w j) + w a) * f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun a =>
      w a * (2 * (∑ j ∈ Finset.range a, w j) + w a) * f a)]
    have hi (i : ℕ) (h : i ∈ Finset.range n) : max i n = n :=
      max_eq_right (Nat.le_of_lt (Finset.mem_range.mp h))
    have hj (j : ℕ) (h : j ∈ Finset.range n) : max n j = n :=
      max_eq_left (Nat.le_of_lt (Finset.mem_range.mp h))
    have hrow :
        (∑ j ∈ Finset.range (n+1), w n * w j * f (max n j)) =
          w n * (∑ j ∈ Finset.range n, w j) * f n + w n * w n * f n := by
      rw [Finset.sum_range_succ, max_self]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j h => by rw [hj j h]
    have hcols :
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n+1), w i * w j * f (max i j)) =
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, w i * w j * f (max i j)) +
            w n * (∑ i ∈ Finset.range n, w i) * f n := by
      simp_rw [Finset.sum_range_succ _ n]
      rw [Finset.sum_add_distrib]
      simp only [Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i h => by rw [hi i h, mul_comm (w i) (w n)]
    rw [hrow, hcols, ih]
    ring

private theorem geom_layer_prefix_le {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, x^j) ≤ 1/(1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx₁)).2
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx _)

/-- The unchecked part of a parity layer sum, using the contraction
bound 1 on all omitted entries of the reflection power. -/
theorem geom_parity_layer_tail_le {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) (m n : ℕ) :
    (∑ a ∈ Finset.range n, x^(m+a) *
      (2 * (∑ j ∈ Finset.range (m+a), x^j) + x^(m+a))) ≤
      2*x^m/(1-x)^2 := by
  have E (a : ℕ) : 2 * (∑ j ∈ Finset.range (m+a), x^j) + x^(m+a) ≤
      2/(1-x) := by
    have H := geom_layer_prefix_le hx hx₁ (m+a+1)
    rw [Finset.sum_range_succ] at H
    simp only [div_eq_mul_inv, one_mul] at H ⊢
    linarith only [H, pow_nonneg hx (m+a)]
  calc
    _ ≤ ∑ a ∈ Finset.range n, x^(m+a) * (2/(1-x)) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (E a) (pow_nonneg hx _)
    _ = (x^m * (∑ a ∈ Finset.range n, x^a)) * (2/(1-x)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [pow_add]
    _ ≤ (x^m * (1/(1-x))) * (2/(1-x)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (geom_layer_prefix_le hx hx₁ n) (pow_nonneg hx _))
        (div_nonneg (by norm_num) (sub_nonneg.mpr hx₁.le))
    _ = _ := by
      field_simp [ne_of_gt (sub_pos.mpr hx₁)]

/-- Bound the finite layer sum by a fixed prefix and an explicit tail.
This is valid even when the matrix has fewer than `m` layers. -/
theorem sum_geom_max_layers_le_prefix {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1)
    (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) (htail : ∀ a, m ≤ a → f a ≤ 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x^i * x^j * f (max i j)) ≤
      (∑ a ∈ Finset.range m, x^a * (2 * (∑ j ∈ Finset.range a, x^j) + x^a) * f a) +
        2*x^m/(1-x)^2 := by
  rw [sum_square_eq_sum_max_layers (fun a => x^a) f n]
  let L (a : ℕ) := x^a * (2 * (∑ j ∈ Finset.range a, x^j) + x^a)
  have hL (a : ℕ) : 0 ≤ L a := by
    dsimp [L]
    positivity
  change (∑ a ∈ Finset.range n, L a * f a) ≤
    (∑ a ∈ Finset.range m, L a * f a) + _
  calc
    _ ≤ ∑ a ∈ Finset.range (m+n), L a * f a := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun a _ _ => mul_nonneg (hL a) (hf a))
    _ = (∑ a ∈ Finset.range m, L a * f a) +
          ∑ a ∈ Finset.range n, L (m+a) * f (m+a) := by
      rw [Finset.sum_range_add]
    _ ≤ _ := by
      apply add_le_add_right
      refine le_trans (Finset.sum_le_sum (g := fun a => L (m+a)) fun a _ => ?_) ?_
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left (htail (m+a) (by omega)) (hL _)
      · exact geom_parity_layer_tail_le hx hx₁ m n

open scoped Matrix.Norms.L2Operator

/-- The layer estimate also applies to a block embedded by zero in a
larger matrix. Indices of its support are mapped injectively to layer indices. -/
theorem norm_le_of_geom_max_layers_on {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n m : ℕ} (A : Matrix ι ι ℝ) (S : Finset ι) (e : ι → ℕ)
    (he : Set.InjOn e S) (hrange : S.image e ⊆ Finset.range n)
    (hzero : ∀ i j, i ∉ S ∨ j ∉ S → A i j = 0)
    {x q : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) (hq : 0 ≤ q)
    (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) (htail : ∀ a, m ≤ a → f a ≤ 1)
    (hentry : ∀ i ∈ S, ∀ j ∈ S, (A i j)^2 ≤ q^2 * (x^(e i) * x^(e j) * f (max (e i) (e j)))) :
    ‖A‖ ≤ q * Real.sqrt
      ((∑ a ∈ Finset.range m, x^a * (2 * (∑ j ∈ Finset.range a, x^j) + x^a) * f a) +
        2*x^m/(1-x)^2) := by
  apply (norm_matrix_le_sqrt_sum_sq A).trans
  have H (T : ℝ) : q * Real.sqrt T = Real.sqrt (q^2 * T) := by
    rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]
  rw [H]
  apply Real.sqrt_le_sqrt
  let G (i j : ℕ) := q^2 * (x^i * x^j * f (max i j))
  have hG (i j : ℕ) : 0 ≤ G i j := by
    exact mul_nonneg (sq_nonneg q)
      (mul_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg hx _)) (hf _))
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, (A i j)^2 := by
      calc
        _ = ∑ i ∈ S, ∑ j : ι, (A i j)^2 := by
          symm
          apply Finset.sum_subset (Finset.subset_univ S)
          intro i _ hi
          exact Finset.sum_eq_zero fun j _ => by rw [hzero i j (Or.inl hi)]; norm_num
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          symm
          apply Finset.sum_subset (Finset.subset_univ S)
          intro j _ hj
          rw [hzero i j (Or.inr hj)]
          norm_num
    _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, G i j := by
      apply Finset.sum_le_sum_of_injOn e he hrange
      · intro i hi
        exact Finset.sum_le_sum_of_injOn e he hrange
          (fun j hj => hentry i hi j hj) (fun j _ _ => hG (e i) j)
      · intro i _ _
        exact Finset.sum_nonneg fun j _ => hG i j
    _ = q^2 * (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x^i * x^j * f (max i j)) := by
      simp only [G, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_geom_max_layers_le_prefix hx hx₁ f hf htail n)
      (sq_nonneg q)

#print axioms sum_square_eq_sum_max_layers
#print axioms geom_parity_layer_tail_le
#print axioms sum_geom_max_layers_le_prefix
#print axioms norm_le_of_geom_max_layers_on

end Nuttall
