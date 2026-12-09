import Nuttall.PointWitnessComplexStrip
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace Nuttall

open Set

noncomputable def phiWitnessComplex (z : ℂ) : ℂ :=
  ∑' n : ℕ, phiComplexSummand n z

private noncomputable def stripWeight (a b : ℝ) (n : ℕ) : ℝ :=
  (76*Real.exp b)*(Real.exp (-(Real.pi*Real.exp (4*a)/4)))^n

private theorem stripWeight_summable (a b : ℝ) : Summable (stripWeight a b) := by
  let A := Real.pi*Real.exp (4*a)/4
  have hA : 0 < A := by dsimp [A]; positivity
  have hq : Real.exp (-A) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hA)
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left (76*Real.exp b)

private theorem norm_summand_le_stripWeight (a b : ℝ) (n : ℕ) {z : ℂ}
    (hlo : a ≤ z.re) (hhi : z.re ≤ b) (hi : |z.im| ≤ 1/4) :
    ‖phiComplexSummand n z‖ ≤ stripWeight a b n := by
  let A := Real.pi*Real.exp (4*a)/4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have ha : A ≤ Real.pi*Real.exp (4*z.re)/4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hlo])) Real.pi_pos.le) (by norm_num)
  have hn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by
    cases n with
    | zero => simp
    | succ n => rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hM : (n:ℝ)*A ≤ (n:ℝ)^2*(Real.pi*Real.exp (4*z.re)/4) :=
    (mul_le_mul_of_nonneg_right hn hA).trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  calc
    _ ≤ 76*Real.exp (z.re-(n:ℝ)^2*Real.pi*Real.exp (4*z.re)/4) :=
      pointWitness_complexSummand_norm_le_strip n hi
    _ ≤ 76*Real.exp (b+(n:ℝ)*(-A)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hhi,hM])) (by norm_num)
    _ = _ := by
      change _ = (76*Real.exp b)*Real.exp (-A)^n
      rw [Real.exp_add,Real.exp_nat_mul,mul_assoc]

theorem summable_norm_phiComplexSummand {z : ℂ} (hz : |z.im| ≤ 1/4) :
    Summable (fun n : ℕ => ‖phiComplexSummand n z‖) :=
  (stripWeight_summable z.re z.re).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_summand_le_stripWeight _ _ n le_rfl le_rfl hz)

theorem continuousOn_phiWitnessComplex_rect (a b : ℝ) :
    ContinuousOn phiWitnessComplex {z | a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ 1/4} := by
  exact continuousOn_tsum (fun n => by unfold phiComplexSummand phiComplexCoordinate; fun_prop)
    (stripWeight_summable a b)
    (fun n z hz => norm_summand_le_stripWeight a b n hz.1 hz.2.1 hz.2.2)

theorem analyticOnNhd_phiWitnessComplex :
    AnalyticOnNhd ℂ phiWitnessComplex {z | |z.im| < 1/4} := by
  intro z hz
  let a := z.re-1
  let b := z.re+1
  let S : Set ℂ := {w | a < w.re ∧ w.re < b ∧ |w.im| < 1/4}
  have hS : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))
  have hmem : z ∈ S := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith,hz⟩
  have hd : DifferentiableOn ℂ phiWitnessComplex S :=
    Complex.differentiableOn_tsum_of_summable_norm (stripWeight_summable a b)
      (fun n => by unfold phiComplexSummand phiComplexCoordinate; fun_prop) hS
      (fun n w hw => norm_summand_le_stripWeight a b n hw.1.le hw.2.1.le hw.2.2.le)
  exact hd.analyticAt (hS.mem_nhds hmem)

#print axioms summable_norm_phiComplexSummand
#print axioms analyticOnNhd_phiWitnessComplex

end Nuttall
