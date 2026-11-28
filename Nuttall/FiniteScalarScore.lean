import Nuttall.FiniteScalarGeometry
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Nat

namespace Nuttall

open scoped BigOperators

/-- Integer score for one group of K values in the scalar replay.
Weights, norm bounds, and the first-term error use the same scale D. -/
def scalarNormScore (D E last : ℕ) (weights norms : ℕ → ℕ) : ℕ :=
  E + ((∑ n ∈ Finset.Icc 2 last, weights n * norms n) ⌈/⌉ D)

/-- The integer weight bound can be checked by squaring, without
evaluating a square root numerically. -/
theorem scalarWeight_sound {D n W : ℕ} (hD : 0 < D) (hn : 0 < n)
    (hcheck : D^2 ≤ n*W^2) :
    1/Real.sqrt (n:ℝ) ≤ (W:ℝ)/(D:ℝ) := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn'
  have h : (D:ℝ)^2 ≤ (n:ℝ)*(W:ℝ)^2 := by exact_mod_cast hcheck
  apply (div_le_div_iff₀ hs hD').2
  rw [one_mul]
  apply (sq_le_sq₀ hD'.le (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hn'.le]
  simpa only [mul_comm] using h

/-- A score bounds the sum for every K in the group, using the maximum
group endpoint to include all potentially active positive shifts. -/
theorem scalarNormScore_sound {D E K last : ℕ} {weights norms : ℕ → ℕ}
    {e : ℝ} {weight norm : ℕ → ℝ}
    (hD : 0 < D) (hK : K ≤ last) (he : e ≤ (E:ℝ)/(D:ℝ))
    (hw : ∀ n ∈ Finset.Icc 2 K, 0 ≤ weight n ∧ weight n ≤ (weights n:ℝ)/(D:ℝ))
    (hn : ∀ n ∈ Finset.Icc 2 K, 0 ≤ norm n ∧ norm n ≤ (norms n:ℝ)/(D:ℝ)) :
    e + (∑ n ∈ Finset.Icc 2 K, weight n * norm n) ≤
      (scalarNormScore D E last weights norms : ℝ)/(D:ℝ) := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  let raw := ∑ n ∈ Finset.Icc 2 last, weights n * norms n
  have hr : (raw:ℝ) ≤ (D:ℝ)*((raw ⌈/⌉ D : ℕ):ℝ) := by
    exact_mod_cast (ceilDiv_le_iff_le_mul hD).mp (le_refl (raw ⌈/⌉ D))
  have hs :
      (∑ n ∈ Finset.Icc 2 K, weight n * norm n) ≤ (raw:ℝ)/(D:ℝ)^2 := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 2 K, (weights n:ℝ)/(D:ℝ) * ((norms n:ℝ)/(D:ℝ)) := by
        apply Finset.sum_le_sum
        intro n hnm
        exact mul_le_mul (hw n hnm).2 (hn n hnm).2 (hn n hnm).1 (by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 2 last, (weights n:ℝ)/(D:ℝ) * ((norms n:ℝ)/(D:ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro n hnm
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnm).1, (Finset.mem_Icc.mp hnm).2.trans hK⟩
      _ = _ := by
        unfold raw
        push_cast
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro n _
        ring
  have hrounded : (raw:ℝ)/(D:ℝ)^2 ≤ ((raw ⌈/⌉ D : ℕ):ℝ)/(D:ℝ) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hD') hD').mpr
    calc
      (raw:ℝ)*(D:ℝ) ≤ ((D:ℝ)*((raw ⌈/⌉ D : ℕ):ℝ))*(D:ℝ) :=
        mul_le_mul_of_nonneg_right hr hD'.le
      _ = _ := by ring
  calc
    _ ≤ (E:ℝ)/(D:ℝ) + ((raw ⌈/⌉ D : ℕ):ℝ)/(D:ℝ) := add_le_add he (hs.trans hrounded)
    _ = _ := by
      unfold scalarNormScore
      push_cast
      rw [add_div]

/-- A score strictly below its scale implies the strict central
perturbation inequality once the termwise bounds are established. -/
theorem scalarNormScore_lt_one {D E K last : ℕ} {weights norms : ℕ → ℕ}
    {e : ℝ} {weight norm : ℕ → ℝ}
    (hD : 0 < D) (hK : K ≤ last) (he : e ≤ (E:ℝ)/(D:ℝ))
    (hw : ∀ n ∈ Finset.Icc 2 K, 0 ≤ weight n ∧ weight n ≤ (weights n:ℝ)/(D:ℝ))
    (hn : ∀ n ∈ Finset.Icc 2 K, 0 ≤ norm n ∧ norm n ≤ (norms n:ℝ)/(D:ℝ))
    (hscore : scalarNormScore D E last weights norms < D) :
    e + (∑ n ∈ Finset.Icc 2 K, weight n * norm n) < 1 :=
  (scalarNormScore_sound hD hK he hw hn).trans_lt
    ((div_lt_one (by exact_mod_cast hD)).2 (by exact_mod_cast hscore))

/-- The integer lower endpoint used for d²(1-d²) on a norm-table bin. -/
def scalarNormBinProduct (H j : ℕ) : ℕ :=
  min (j^2*(H^2-j^2)) ((j+1)^2*(H^2-(j+1)^2))

private theorem quadratic_min_endpoints {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (a*(1-a)) (b*(1-b)) ≤ x*(1-x) := by
  by_cases h : a+b ≤ 1
  · apply (min_le_left _ _).trans
    have hm := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1-x-a by linarith)
    nlinarith only [hm]
  · apply (min_le_right _ _).trans
    have hm := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ x+b-1 by linarith)
    nlinarith only [hm]

/-- The normalized kernel factor dominates the integer minimum of the two
endpoints used by the certificate generator. -/
theorem scalarNormBinProduct_bound {H j : ℕ} {d : ℝ} (hH : 0 < H) (hj : j < H)
    (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ)) :
    (scalarNormBinProduct H j:ℝ)/(H:ℝ)^4 ≤ d^2*(1-d^2) := by
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hq (k : ℕ) (hk : k ≤ H) :
      ((k^2*(H^2-k^2):ℕ):ℝ)/(H:ℝ)^4 =
        ((k:ℝ)/(H:ℝ))^2*(1-((k:ℝ)/(H:ℝ))^2) := by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left hk 2)]
    push_cast
    field_simp
  have ha : ((j:ℝ)/(H:ℝ))^2 ≤ d^2 :=
    pow_le_pow_left₀ (by positivity) hlo _
  have hb : d^2 ≤ (((j:ℝ)+1)/(H:ℝ))^2 :=
    pow_le_pow_left₀ ((by positivity : 0 ≤ (j:ℝ)/(H:ℝ)).trans hlo) hhi _
  unfold scalarNormBinProduct
  rw [Nat.cast_min, ← min_div_div_right (by positivity : 0 ≤ (H:ℝ)^4),
    hq j hj.le, hq (j+1) (by omega), Nat.cast_add, Nat.cast_one]
  exact quadratic_min_endpoints ha hb

/-- The rounded upper bound on s² used for the powers in the norm table. -/
theorem scalarNormBin_scale_bound {D H j : ℕ} {d : ℝ} (hD : 0 < D) (hH : 0 < H)
    (hj : j ≤ H) (hlo : (j:ℝ)/(H:ℝ) ≤ d) :
    (1-d)/(1+d) ≤ (((D*(H-j) : ℕ) ⌈/⌉ (H+j) : ℕ):ℝ)/(D:ℝ) := by
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hHd : 0 ≤ (H:ℝ)*d-(j:ℝ) := by
    have := (div_le_iff₀ hH').1 hlo
    nlinarith only [this]
  have hd : 0 ≤ d := (by positivity : 0 ≤ (j:ℝ)/(H:ℝ)).trans hlo
  have hpos : 0 < H+j := by omega
  have hr : (D*(H-j) : ℕ) ≤ (H+j)*((D*(H-j)) ⌈/⌉ (H+j)) :=
    (ceilDiv_le_iff_le_mul hpos).mp le_rfl
  have hc : (D:ℝ)*((H:ℝ)-(j:ℝ)) ≤
      ((H:ℝ)+(j:ℝ))*(((D*(H-j) : ℕ) ⌈/⌉ (H+j) : ℕ):ℝ) := by
    have h : ((D*(H-j):ℕ):ℝ) ≤ ((H+j:ℕ):ℝ)*
        (((D*(H-j) : ℕ) ⌈/⌉ (H+j) : ℕ):ℝ) := by exact_mod_cast hr
    simpa only [Nat.cast_mul, Nat.cast_sub hj, Nat.cast_add] using h
  calc
    _ ≤ ((H:ℝ)-(j:ℝ))/((H:ℝ)+(j:ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [hHd]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) hD').2
      linarith only [hc]

#print axioms scalarWeight_sound
#print axioms scalarNormScore_lt_one
#print axioms scalarNormBinProduct_bound
#print axioms scalarNormBin_scale_bound

end Nuttall
