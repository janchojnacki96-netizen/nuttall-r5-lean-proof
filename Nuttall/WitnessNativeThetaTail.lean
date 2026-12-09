import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Nuttall

/-- Single real theta-series mass term before multiplying by exp(t). -/
noncomputable def witnessThetaMassTerm (X : ℝ) (n : ℕ) : ℝ :=
  let v := X*(n:ℝ)^2
  v*(2*v-3)*Real.exp (-v)

private theorem abs_witnessThetaMassTerm_point {v : ℝ} (hv : 0 ≤ v) :
    |v*(2*v-3)*Real.exp (-v)| ≤ 100*Real.exp (-v/2) := by
  have hv₂ : v/2 ≤ Real.exp (v/2) := by
    have H := Real.add_one_le_exp (v/2)
    linarith
  have hvq : (v/2)^2/2 ≤ Real.exp (v/2) := by
    have H := Real.sum_le_exp_of_nonneg (show 0 ≤ v/2 by positivity) 3
    norm_num [Finset.sum_range_succ] at H
    nlinarith only [H,hv]
  have hpoly : 2*v^2+3*v ≤ 100*Real.exp (v/2) := by
    nlinarith only [hv₂,hvq,Real.exp_pos (v/2)]
  have htri : |2*v-3| ≤ 2*v+3 := by
    simpa [abs_of_nonneg (by positivity : 0≤2*v)] using
      abs_sub_le (2*v) (0:ℝ) 3
  rw [abs_mul,abs_mul,abs_of_nonneg hv,abs_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ (v*(2*v+3))*Real.exp (-v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hv) (Real.exp_nonneg _)
    _ = (2*v^2+3*v)*Real.exp (-v) := by ring
    _ ≤ (100*Real.exp (v/2))*Real.exp (-v) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = 100*Real.exp (-v/2) := by rw [mul_assoc,← Real.exp_add]; congr 2; ring

/-- The first omitted Gaussian sample controls the full tail by a
geometric series, for any real mesh coordinate X at least three. -/
theorem witness_native_theta_tail_le {X : ℝ} (hX : 3 ≤ X) {n : ℕ} (hn : 1 ≤ n) :
    |∑' k : ℕ, witnessThetaMassTerm X (n+k)| ≤
      300*Real.exp (-X*(n:ℝ)^2/2) := by
  let C := (100:ℝ)*Real.exp (-X*(n:ℝ)^2/2)
  have hX₀ : 0 ≤ X := by linarith
  have hsub : Real.exp (-(3:ℝ)/2) ≤ 2/3 := by
    rw [neg_div,Real.exp_neg]
    have H := Real.add_one_le_exp (3/2:ℝ)
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith only [H])
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3)
    (by norm_num : (2/3:ℝ)<1)
  have hS : HasSum (fun k : ℕ => C*(2/3:ℝ)^k) (C*3) := by
    have H := hg.hasSum.mul_left C
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)<1)] at H
    convert H using 1 <;> norm_num
  have hb (k : ℕ) : ‖witnessThetaMassTerm X (n+k)‖ ≤ C*(2/3:ℝ)^k := by
    rw [Real.norm_eq_abs]
    refine (abs_witnessThetaMassTerm_point (by positivity : 0 ≤ X*((n+k:ℕ):ℝ)^2)).trans ?_
    have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
    have hk : 0≤(k:ℝ) := by positivity
    have hdiff : (n:ℝ)^2+k ≤ ((n+k:ℕ):ℝ)^2 := by
      push_cast
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn') hk,sq_nonneg (k:ℝ),hk]
    have H := mul_le_mul_of_nonneg_left hdiff hX₀
    have H' := mul_le_mul_of_nonneg_right hX hk
    have hE : -X*((n+k:ℕ):ℝ)^2/2 ≤ -X*(n:ℝ)^2/2+(k:ℝ)*(-(3:ℝ)/2) := by
      nlinarith only [H,H']
    calc
      _ = 100*Real.exp (-X*((n+k:ℕ):ℝ)^2/2) := by congr 2; ring
      _ ≤ 100*Real.exp (-X*(n:ℝ)^2/2+(k:ℝ)*(-(3:ℝ)/2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (by norm_num)
      _ = C*(Real.exp (-(3:ℝ)/2))^k := by
        dsimp [C]
        rw [Real.exp_add,Real.exp_nat_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_nonneg _) hsub _) (by dsimp [C]; positivity)
  have H := tsum_of_norm_bounded hS hb
  rw [Real.norm_eq_abs] at H
  exact H.trans_eq (by dsimp [C]; ring)

#print axioms witness_native_theta_tail_le

end Nuttall
