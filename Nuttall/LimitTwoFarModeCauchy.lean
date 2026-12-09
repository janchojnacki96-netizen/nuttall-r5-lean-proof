import Nuttall.LimitTwoFarModeSum
import Nuttall.PhiOscillationNonlocalBound

/-!
The distant-mode estimate in (10.3) for the actual theta summands.
Both radii and their losses come from the already verified fixed contours;
only modes outside the specified logarithmic window are counted here.
-/

namespace Nuttall.LimitTwo

open Complex

private theorem scale_le_or_ge_of_abs_log {a ν δ : ℝ} (ha : 0 < a) (hν : 0 < ν)
    (hfar : δ ≤ |Real.log (a / ν)|) :
    a ≤ ν * Real.exp (-δ) ∨ ν * Real.exp δ ≤ a := by
  rcases le_abs.mp hfar with h | h
  · right
    have hexp := Real.exp_le_exp.mpr h
    rw [Real.exp_log (div_pos ha hν)] at hexp
    simpa [mul_comm] using (le_div_iff₀ hν).mp hexp
  · left
    have hexp := Real.exp_le_exp.mpr (show Real.log (a / ν) ≤ -δ by linarith)
    rw [Real.exp_log (div_pos ha hν)] at hexp
    simpa [mul_comm] using (div_le_iff₀ hν).mp hexp

private theorem exp_neg_log_mul_nat (h : ℕ) {R : ℝ} (hR : 0 < R) (γ : ℝ) :
    Real.exp ((h : ℝ) * (-Real.log R - γ)) =
      (R⁻¹) ^ h * Real.exp (-(h : ℝ) * γ) := by
  rw [mul_sub, Real.exp_sub, mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hR,
    ← inv_pow, div_eq_mul_inv, neg_mul, Real.exp_neg]

/-- Summation of the exact Cauchy coefficients of only the distant positive modes.
The explicit Gaussian coordinate scale coefficient `b` can range in the
fixed compact interval `[lo, hi]`. -/
theorem exists_far_theta_coefficients_tsum_le {lo hi δ : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {h : ℕ}, 0 < h → ∀ {b : ℝ},
      lo ≤ b → b ≤ hi →
      let X (j : ℕ) := b * (j : ℝ)^2
      let g (j : ℕ) := if 0 < j ∧ δ ≤ |Real.log (X j / (h * (2 / Real.pi)))| then
        ‖phiOscillationCoefficient h (X j : ℂ)‖ else 0
      Summable g ∧ (∑' j, g j) ≤ C * ((h : ℝ)^2 * Real.sqrt h) *
        ((Real.pi / 2)⁻¹ ^ h * Real.exp (-(h : ℝ) * γ)) := by
  let R : ℝ := Real.pi / 2
  let ν : ℝ := 2 / Real.pi
  let L : ℝ := ν * Real.exp (-δ)
  let H : ℝ := ν * Real.exp (δ / 2)
  have hR : 0 < R := Real.pi_div_two_pos
  have hν : 0 < ν := by unfold ν; positivity
  have hνR : ν = 1 / R := by dsimp [ν, R]; field_simp [Real.pi_ne_zero]
  have hL0 : 0 < L := mul_pos hν (Real.exp_pos _)
  have hH0 : 0 < H := mul_pos hν (Real.exp_pos _)
  have hL : L < 1 / R := by
    rw [← hνR]
    exact (mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)) hν).trans_eq
      (mul_one ν)
  have hH : 1 / R < H := by
    rw [← hνR]
    exact (mul_one ν).symm.trans_lt
      (mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr (half_pos hδ)) hν)
  have hhighGap : H < ν * Real.exp δ :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (half_lt_self hδ)) hν
  obtain ⟨D, γ, β, hD, hγ, hβ, hlow, hhigh⟩ :=
    exists_phiOscillation_nonlocal_bounds (aLo := L) (aHi := H) hL hH
  obtain ⟨S, hS, hsum⟩ := exists_far_theta_derivatives_tsum_le (Ahi := H) hlo hhi hβ
  let A := D * (1 + L)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hDA : D ≤ A := by
    have hsq : 1 ≤ (1 + L)^2 := by nlinarith [sq_nonneg L]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hD.le
  refine ⟨S * A, γ, by dsimp [A]; positivity, hγ, ?_⟩
  intro h hh b hb hb' X g
  let P := R⁻¹ ^ h * Real.exp (-(h : ℝ) * γ)
  let a (j : ℕ) := X j / h
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hb0 := hlo.trans_le hb
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have ha (j : ℕ) (hj : 0 < j) : 0 < a j := by
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    exact div_pos (mul_pos hb0 (sq_pos_of_pos hj')) hh'
  have haEq (j : ℕ) : a j = b * (j : ℝ)^2 / h := rfl
  have hcoord (j : ℕ) : (h : ℂ) * (a j : ℂ) = (X j : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    dsimp [a]
    field_simp
  have hg (j : ℕ) : 0 ≤ g j := by
    dsimp [g]
    split <;> positivity
  have hgap (j : ℕ) (hj : 0 < j)
      (hf : δ ≤ |Real.log (X j / (h * ν))|) : a j ≤ L ∨ ν * Real.exp δ ≤ a j := by
    have he : a j / ν = X j / (h * ν) := by simp [a, div_div]
    exact scale_le_or_ge_of_abs_log (ha j hj) hν (by rwa [he])
  have hlo' (j : ℕ) (hj : b * (j : ℝ)^2 / h ≤ H) :
      g j ≤ A * (h : ℝ)^2 * P := by
    dsimp only [g]
    split
    next hfar =>
      have hal : a j ≤ L := (hgap j hfar.1 hfar.2).resolve_right
        (fun hh => (not_lt_of_ge ((haEq j).symm ▸ hj)) (hhighGap.trans_le hh))
      have hc := hlow h hh.ne' (a j) (ha j hfar.1) hal
      rw [hcoord, exp_neg_log_mul_nat h hR γ] at hc
      calc
        _ ≤ D * (h : ℝ)^2 * (1 + L)^2 * P := hc.trans
          (by gcongr)
        _ = _ := by dsimp [A]; ring
    next _ => positivity
  have hhi' (j : ℕ) (hj : H < b * (j : ℝ)^2 / h) :
      g j ≤ A * (h : ℝ)^2 * P *
        ((1 + b * (j : ℝ)^2 / h)^2 * Real.exp (-(h : ℝ) * β * (b * (j : ℝ)^2 / h - H))) := by
    dsimp only [g]
    split
    next hfar =>
      have hc := hhigh h hh.ne' (a j) (ha j hfar.1) ((haEq j).symm ▸ hj).le
      rw [hcoord, mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
        exp_neg_log_mul_nat h hR γ] at hc
      calc
        _ ≤ D * (h : ℝ)^2 * P *
            ((1 + a j)^2 * Real.exp (-(h : ℝ) * β * (a j - H))) := hc.trans_eq (by
              change _ = _ * (R⁻¹ ^ h * Real.exp (-(h : ℝ) * γ)) * _
              rw [show -((h : ℝ) * (β * (a j - H))) = -(h : ℝ) * β * (a j - H) by ring]
              ring)
        _ ≤ _ := by rw [← haEq j]; gcongr
    next _ => positivity
  obtain ⟨hsg, ht⟩ := hsum hh hb hb' hA hP g hg hlo' hhi'
  exact ⟨hsg, ht⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exists_far_theta_coefficients_tsum_le
