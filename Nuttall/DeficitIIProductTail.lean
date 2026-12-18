import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitII

open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ### Counting reduced, far and representative rows -/

theorem c6_row_count
    {j : ℕ}
    (s f a : Finset (Fin j))
    (ha : a.card ≤ 2)
    (hcover : ∀ i, i ∈ s ∨ i ∈ f ∨ i ∈ a) :
    j ≤ s.card + f.card + 2 := by
  have hsub :
      (Finset.univ : Finset (Fin j)) ⊆
        (s ∪ f) ∪ a := by
    intro i hi
    rcases hcover i with hs | hf | ha
    · simp [hs]
    · simp [hf]
    · simp [ha]
  have h₁ : j ≤ ((s ∪ f) ∪ a).card := by
    simpa using Finset.card_le_card hsub
  have h₂ := Finset.card_union_le s f
  have h₃ := Finset.card_union_le (s ∪ f) a
  omega

/-- Absorb every far row into a factor δ⁻¹. -/
theorem c6_row_factor_le
    {j : ℕ}
    (s f : Finset (Fin j))
    (δ : ℝ)
    (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1)
    (hcount : j ≤ s.card + f.card + 2) :
    δ ^ s.card ≤
      δ ^ (j - 2) *
        (∏ i : Fin j, if i ∈ f then δ⁻¹ else 1) := by
  have hp :
      (∏ i : Fin j, if i ∈ f then δ⁻¹ else 1) =
        (δ⁻¹) ^ f.card := by
    rw [Finset.prod_ite_mem_eq, Finset.prod_const]
  have hc : j - 2 ≤ s.card + f.card := by
    omega
  calc
    δ ^ s.card =
        δ ^ (s.card + f.card) * (δ⁻¹) ^ f.card := by
      rw [pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hδ.ne', one_pow, mul_one]
    _ ≤ δ ^ (j - 2) * (δ⁻¹) ^ f.card :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hδ.le hδ₁ hc)
        (pow_nonneg (inv_nonneg.mpr hδ.le) _)
    _ = _ := by rw [hp]

/-- Cancel the factorial supplied by C5. -/
theorem c6_normalized_row_bound
    {j : ℕ}
    (s f : Finset (Fin j))
    (C δ D : ℝ)
    (hC : 0 ≤ C)
    (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1)
    (hcount : j ≤ s.card + f.card + 2)
    (hD : D ≤ (j.factorial : ℝ) *
      (C ^ j * δ ^ s.card)) :
    D / (j.factorial : ℝ) ≤
      C ^ j * δ ^ (j - 2) *
        (∏ i : Fin j, if i ∈ f then δ⁻¹ else 1) := by
  have hf : 0 < (j.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos j)
  calc
    _ ≤ C ^ j * δ ^ s.card := by
      apply (div_le_iff₀ hf).mpr
      simpa only [mul_comm (C ^ j * δ ^ s.card)]
        using hD
    _ ≤ C ^ j *
        (δ ^ (j - 2) *
          (∏ i : Fin j, if i ∈ f then δ⁻¹ else 1)) :=
      mul_le_mul_of_nonneg_left
        (c6_row_factor_le s f δ hδ hδ₁ hcount)
        (pow_nonneg hC _)
    _ = _ := by simp only [mul_assoc]

/-! ### Product density -/

variable {α : Type*} [MeasurableSpace α]

def c6FarIndices {j : ℕ}
    (far : Set α) (x : Fin j → α) :
    Finset (Fin j) := by
  classical
  exact Finset.univ.filter (fun i => x i ∈ far)

def c6Density
    (δ : ℝ) (far : Set α)
    (m : α → ℝ) : α → ℝ :=
  fun x =>
    (farᶜ).indicator m x +
      δ⁻¹ * far.indicator m x

/-- Product weight is exactly the product of
the modified one-dimensional densities. -/
theorem c6_product_density
    {j : ℕ}
    (δ : ℝ) (far : Set α)
    (m : α → ℝ) (x : Fin j → α) :
    (∏ i, m (x i)) *
      (∏ i : Fin j,
        if i ∈ c6FarIndices far x then δ⁻¹ else 1) =
      ∏ i, c6Density δ far m (x i) := by
  classical
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hx : x i ∈ far
  · simp [c6FarIndices, c6Density, hx, mul_comm]
  · simp [c6FarIndices, c6Density, hx]

/-- The modified density has total mass at most 2M. -/
theorem c6_density_receipt
    (μ : Measure α)
    (δ M : ℝ)
    (far : Set α)
    (hfar : MeasurableSet far)
    (m : α → ℝ)
    (hm : Integrable m μ)
    (hm₀ : ∀ x, 0 ≤ m x)
    (hδ : 0 < δ)
    (hM : (∫ x, m x ∂μ) ≤ M)
    (hF : (∫ x in far, m x ∂μ) ≤ δ * M) :
    Integrable (c6Density δ far m) μ ∧
      (∀ x, 0 ≤ c6Density δ far m x) ∧
      (∫ x, c6Density δ far m x ∂μ) ≤ 2 * M := by
  classical
  have hn := hm.indicator hfar.compl
  have hf := hm.indicator hfar
  have hi : Integrable (c6Density δ far m) μ :=
    hn.add (hf.const_mul δ⁻¹)
  have hg₀ : ∀ x, 0 ≤ c6Density δ far m x := by
    intro x
    by_cases hx : x ∈ far
    · simpa [c6Density, hx] using
        mul_nonneg (inv_nonneg.mpr hδ.le) (hm₀ x)
    · simpa [c6Density, hx] using hm₀ x
  have hnear :
      (∫ x, (farᶜ).indicator m x ∂μ) ≤ M := by
    apply le_trans (integral_mono hn hm ?_) hM
    intro x
    by_cases hx : x ∈ far
    · simpa [hx] using hm₀ x
    · simp [hx]
  have hfar' :
      δ⁻¹ * (∫ x in far, m x ∂μ) ≤ M := by
    calc
      _ ≤ δ⁻¹ * (δ * M) :=
        mul_le_mul_of_nonneg_left hF
          (inv_nonneg.mpr hδ.le)
      _ = M := by
        rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
  refine ⟨hi, hg₀, ?_⟩
  unfold c6Density
  rw [integral_add hn (hf.const_mul δ⁻¹),
    integral_const_mul, integral_indicator hfar]
  linarith

/-! ### Finite-product integration -/

/-- Integrate a pointwise product majorant. -/
theorem c6_integral_product_bound
    {j : ℕ}
    (μ : Measure α) [SigmaFinite μ]
    (C δ M : ℝ)
    (hC : 0 ≤ C)
    (hδ : 0 ≤ δ)
    (g : α → ℝ)
    (G : (Fin j → α) → ℝ)
    (hg : Integrable g μ)
    (hg₀ : ∀ x, 0 ≤ g x)
    (hmass : (∫ x, g x ∂μ) ≤ 2 * M)
    (hG : Integrable G
      (Measure.pi (fun _ : Fin j => μ)))
    (hpoint : ∀ x,
      G x ≤ C ^ j * δ ^ (j - 2) *
        ∏ i, g (x i)) :
    (∫ x, G x ∂(Measure.pi (fun _ : Fin j => μ))) ≤
      (2 * C * M) ^ j * δ ^ (j - 2) := by
  have hp :
      Integrable (fun x : Fin j → α => ∏ i, g (x i))
        (Measure.pi (fun _ : Fin j => μ)) :=
    Integrable.fintype_prod (fun _ : Fin j => hg)
  calc
    _ ≤ ∫ x : Fin j → α,
          (C ^ j * δ ^ (j - 2)) *
            (∏ i, g (x i))
          ∂(Measure.pi (fun _ : Fin j => μ)) :=
      integral_mono hG (hp.const_mul _) hpoint
    _ = (C ^ j * δ ^ (j - 2)) *
          (∫ x, g x ∂μ) ^ j := by
      rw [integral_const_mul,
        integral_fintype_prod_eq_pow, Fintype.card_fin]
    _ ≤ (C ^ j * δ ^ (j - 2)) * (2 * M) ^ j :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (integral_nonneg hg₀) hmass j)
        (mul_nonneg (pow_nonneg hC _) (pow_nonneg hδ _))
    _ = _ := by
      simp only [mul_pow]
      ring

/-! ### Uniform finite geometric tail -/

/-- Sum every order j ≥ 3 up to an arbitrary cutoff p. -/
theorem c6_tail_bound
    (p : ℕ)
    (H δ : ℝ)
    (hH : 0 ≤ H)
    (hδ : 0 ≤ δ)
    (hsmall : H * δ ≤ 1 / 2)
    (T : ℕ → ℝ)
    (hT : ∀ j ∈ Finset.Ico 3 (p + 1),
      T j ≤ H ^ j * δ ^ (j - 2)) :
    (∑ j ∈ Finset.Ico 3 (p + 1), T j) ≤
      2 * H ^ 3 * δ := by
  let N := p + 1 - 3
  have hx₀ : 0 ≤ H * δ := mul_nonneg hH hδ
  have hx₁ : H * δ < 1 := by linarith
  have hg :
      (∑ i ∈ Finset.range N, (H * δ) ^ i) ≤ 2 := by
    calc
      _ ≤ 1 / (1 - H * δ) := by
        simpa only [Nat.Ico_zero_eq_range, pow_zero] using
          (geom_sum_Ico_le_of_lt_one
            (m := 0) (n := N) hx₀ hx₁)
      _ ≤ 2 := by
        apply (div_le_iff₀ (sub_pos.mpr hx₁)).mpr
        linarith
  rw [Finset.sum_Ico_eq_sum_range]
  change (∑ i ∈ Finset.range N, T (3 + i)) ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.range N,
          (H ^ 3 * δ) * (H * δ) ^ i := by
      apply Finset.sum_le_sum
      intro i hi
      have him : 3 + i ∈ Finset.Ico 3 (p + 1) := by
        have hh := Finset.mem_range.mp hi
        dsimp [N] at hh
        exact Finset.mem_Ico.mpr (by omega)
      have he : 3 + i - 2 = 1 + i := by omega
      calc
        _ ≤ H ^ (3 + i) * δ ^ (3 + i - 2) :=
          hT _ him
        _ = _ := by
          rw [he]
          simp only [pow_add, mul_pow, pow_one]
          ring
    _ = (H ^ 3 * δ) *
          (∑ i ∈ Finset.range N, (H * δ) ^ i) := by
      rw [Finset.mul_sum]
    _ ≤ (H ^ 3 * δ) * 2 :=
      mul_le_mul_of_nonneg_left hg
        (mul_nonneg (pow_nonneg hH _) hδ)
    _ = _ := by ring

end

end Nuttall.DeficitII
