import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Nuttall

open scoped BigOperators

/-- Scalar losses in the Cauchy majorant in Appendix C, independent of
the Schur identity and of the source of the strict gap. -/
theorem cauchy_factor_log_le {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hx : 0 ≤ x) (hxq : x ≤ q) :
    Real.log ((1+x)/(1-(1+(1-q)/2)*x)) ≤ 4*x/(1-q) := by
  let δ : ℝ := 1-q
  let v : ℝ := 1+δ/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ ≤ 1 := by dsimp [δ]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hD : δ/2 ≤ 1-v*x := by
    calc
      δ/2 ≤ 1-v*q := by dsimp [v,δ]; nlinarith
      _ ≤ 1-v*x := by linarith [mul_le_mul_of_nonneg_left hxq hv.le]
  have hD' : 0 < 1-v*x := by linarith
  have hnum : 0 < 1+x := by linarith
  have ha := Real.log_le_sub_one_of_pos hnum
  have hb := Real.one_sub_inv_le_log_of_pos hD'
  have hvx : 0 ≤ v*x := mul_nonneg hv.le hx
  have hscale : v*x/(1-v*x) ≤ v*x/(δ/2) :=
    div_le_div_of_nonneg_left hvx (by linarith) hD
  have hrat : (1 - (1-v*x)⁻¹) = -(v*x/(1-v*x)) := by
    field_simp
    ring
  change Real.log ((1+x)/(1-v*x)) ≤ 4*x/δ
  rw [Real.log_div hnum.ne' hD'.ne']
  rw [hrat] at hb
  calc
    _ ≤ x+v*x/(1-v*x) := by linarith
    _ ≤ x+v*x/(δ/2) := add_le_add_right hscale _
    _ ≤ 4*x/δ := by
      apply (le_div_iff₀ hd).2
      have hterm : v*x/(δ/2)*δ = 2*v*x := by field_simp <;> ring
      rw [add_mul,hterm]
      dsimp [v]
      nlinarith [mul_le_mul_of_nonneg_right hd' hx]

theorem cauchy_aux_log_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (1-q)/3 ≤ Real.log (1+(1-q)/2) := by
  let δ : ℝ := 1-q
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ ≤ 1 := by dsimp [δ]; linarith
  have hp : 0 < 1+δ/2 := by linarith
  have hb := Real.one_sub_inv_le_log_of_pos hp
  change δ/3 ≤ Real.log (1+δ/2)
  apply le_trans _ hb
  calc
    δ/3 ≤ (δ/2)/(1+δ/2) := by
      apply (le_div_iff₀ hp).2
      nlinarith [mul_le_mul_of_nonneg_left hd' hd.le]
    _ = 1-(1+δ/2)⁻¹ := by field_simp <;> ring

/-- The exponentially small Cauchy error bound for arbitrary finite
collections; this is the quantitative scalar step, not the Schur identity. -/
theorem cauchy_finite_relative_majorant_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hxq : ∀ i ∈ s, x i ≤ q)
    (hM : ∑ i ∈ s, x i ≤ M) (l : ℕ) :
    ((1+(1-q)/2)^l)⁻¹*(∏ i ∈ s, (1+x i)/(1-(1+(1-q)/2)*x i)) ≤
      Real.exp (-(l:ℝ)*(1-q)/3+4*M/(1-q)) := by
  let δ : ℝ := 1-q
  let v : ℝ := 1+δ/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hvpow : 0 < v^l := pow_pos hv _
  have hxD (i) (hi : i ∈ s) : 0 < 1-v*x i := by
    have H := mul_le_mul_of_nonneg_left (hxq i hi) hv.le
    have J : δ/2 ≤ 1-v*q := by dsimp [v,δ]; nlinarith
    linarith
  have ha (i) (hi : i ∈ s) : (1+x i)/(1-v*x i) ≤ Real.exp (4*x i/δ) := by
    have H : 0 < (1+x i)/(1-v*x i) := div_pos (by linarith [hx i hi]) (hxD i hi)
    have E := Real.exp_le_exp.mpr (cauchy_factor_log_le hq0 hq1 (hx i hi) (hxq i hi))
    rwa [Real.exp_log H] at E
  have hprod : (∏ i ∈ s, (1+x i)/(1-v*x i)) ≤ ∏ i ∈ s, Real.exp (4*x i/δ) :=
    Finset.prod_le_prod₀ (fun i hi => (div_pos (by linarith [hx i hi]) (hxD i hi)).le) ha
  have hsum : ∑ i ∈ s, 4*x i/δ ≤ 4*M/δ := by
    calc
      _ = (4/δ)*(∑ i ∈ s, x i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ (4/δ)*M := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by ring
  have hvlog : δ/3 ≤ Real.log v := cauchy_aux_log_ge hq0 hq1
  have hpref : (v^l)⁻¹ ≤ Real.exp (-(l:ℝ)*δ/3) := by
    have he : v^l = Real.exp ((l:ℝ)*Real.log v) := by
      rw [Real.exp_nat_mul,Real.exp_log hv]
    rw [he, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hvlog (show 0 ≤ (l:ℝ) by positivity)]
  change (v^l)⁻¹*(∏ i ∈ s, (1+x i)/(1-v*x i)) ≤ _
  calc
    _ ≤ (v^l)⁻¹*(Real.exp (∑ i ∈ s, 4*x i/δ)) := by
      rw [Real.exp_sum]
      exact mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hvpow.le)
    _ ≤ Real.exp (-(l:ℝ)*δ/3)*Real.exp (4*M/δ) :=
      mul_le_mul hpref (Real.exp_le_exp.mpr hsum) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]

/-- At the strict Cauchy threshold the scalar error factor is below one. -/
theorem cauchy_threshold_exp_lt_one {q M L : ℝ} (hq : q < 1)
    (h : 12*M/(1-q)^2 < L) :
    Real.exp (-L*(1-q)/3+4*M/(1-q)) < 1 := by
  have hd : 0 < 1-q := by linarith
  have H := (div_lt_iff₀ (pow_pos hd 2)).mp h
  calc
    _ < Real.exp 0 := Real.exp_lt_exp.mpr ?_
    _ = 1 := Real.exp_zero
  have hP : 0 < 3*(1-q) := by positivity
  have E : (-L*(1-q)/3+4*M/(1-q))*(3*(1-q)) = -L*(1-q)^2+12*M := by
    field_simp
    <;> ring
  by_contra! hnon
  have hcontr := mul_nonneg hnon hP.le
  rw [E] at hcontr
  linarith

#print axioms cauchy_finite_relative_majorant_le
#print axioms cauchy_threshold_exp_lt_one

end Nuttall
