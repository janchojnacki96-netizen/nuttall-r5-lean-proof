import Nuttall.PhiOscillationThetaSumBound
import Nuttall.LimitTwoExpTails

/-! Summation and change of scale for the distant-mode estimates in §10. -/

namespace Nuttall.LimitTwo

theorem far_log_gap_of_scale_shift {x a h ν δ : ℝ} (hx : 0 < x)
    (hh : 0 < h) (hν : 0 < ν) (hha : h ≤ a)
    (hshift : a * Real.exp (-(δ / 2)) ≤ h)
    (hfar : δ ≤ |Real.log (x / (a * ν))|) :
    δ / 2 ≤ |Real.log (x / (h * ν))| := by
  have ha := hh.trans_le hha
  have hp : a / h ≤ Real.exp (δ / 2) := by
    have H := (le_div_iff₀ (Real.exp_pos (-(δ/2)))).mpr hshift
    rw [Real.exp_neg, div_inv_eq_mul] at H
    exact (div_le_iff₀ hh).mpr (by linarith)
  have hlo : 0 ≤ Real.log (a/h) := Real.log_nonneg ((one_le_div hh).mpr hha)
  have hhi : Real.log (a/h) ≤ δ / 2 := by
    simpa only [Real.log_exp] using Real.log_le_log (div_pos ha hh) hp
  have hlog : Real.log (x / (h * ν)) =
      Real.log (x / (a * ν)) + Real.log (a/h) := by
    rw [← Real.log_mul (div_ne_zero hx.ne' (mul_ne_zero ha.ne' hν.ne'))
      (div_ne_zero ha.ne' hh.ne')]
    congr 1
    field_simp
  have hTri := abs_add_le (Real.log (x / (h * ν))) (-Real.log (a/h))
  rw [abs_neg, abs_of_nonneg hlo, show Real.log (x / (h * ν)) + -Real.log (a/h) =
    Real.log (x / (a * ν)) by linarith only [hlog]] at hTri
  linarith

/-- After pointwise Cauchy bounds, count the low modes and sum the high
ones at the exact scale X_j/h. The common nonnegative factor P may
include h! r₀^(-h) exp(-γh). -/
theorem exists_far_theta_derivatives_tsum_le {lo hi β Ahi : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ}, 0 < h → ∀ {b A P : ℝ},
      lo ≤ b → b ≤ hi → 0 ≤ A → 0 ≤ P →
      ∀ g : ℕ → ℝ, (∀ j, 0 ≤ g j) →
      (let X (j : ℕ) := b * (j : ℝ)^2 / h
       (∀ j, X j ≤ Ahi → g j ≤ A * (h : ℝ)^2 * P) →
       (∀ j, Ahi < X j → g j ≤ A * (h : ℝ)^2 * P *
         ((1 + X j)^2 * Real.exp (-(h : ℝ) * β * (X j - Ahi)))) →
       Summable g ∧ (∑' j, g j) ≤ C * A * ((h : ℝ) ^ 2 * Real.sqrt h) * P) := by
  obtain ⟨C, hC, hsum⟩ :=
    exists_phiOscillation_theta_sum_le (aHi := Ahi) hlo hhi hβ
  refine ⟨2 * C, by positivity, ?_⟩
  intro h hh b A P hb hbh hA hP g hg X hlow hhigh
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhn : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
  have hsqrt : 1 ≤ Real.sqrt (h : ℝ) := by
    simpa using Real.sqrt_le_sqrt hh1
  have hscale (j : ℕ) : b * ((j : ℝ) / Real.sqrt (h : ℝ)) ^ 2 = X j := by
    dsimp [X]
    rw [div_pow, Real.sq_sqrt hhn, mul_div_assoc]
  have hnon : 0 ≤ A * (h : ℝ)^2 * P := by positivity
  obtain ⟨hs, hsum'⟩ := hsum hsqrt hb hbh hnon hnon hh.ne' g hg
    (by simpa only [hscale] using hlow) (by simpa only [hscale] using hhigh)
  exact ⟨hs, hsum'.trans_eq (by ring)⟩

/-- Finite series bound left after extracting the common term in §10.4. -/
theorem far_weighted_terms_le_exp {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V)
    (S : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ l ∈ S, g l ≤ B * (V ^ l / (l.factorial : ℝ))) :
    ∑ l ∈ S, g l ≤ B * Real.exp V := by
  have hsub : S ⊆ Finset.range (S.sup id + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc
    _ ≤ ∑ l ∈ S, B * (V ^ l / (l.factorial : ℝ)) := Finset.sum_le_sum hg
    _ = _ * (∑ l ∈ S, V ^ l / (l.factorial : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => by positivity)).trans (Real.sum_le_exp_of_nonneg hV _)) hB

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.far_log_gap_of_scale_shift
#print axioms Nuttall.LimitTwo.exists_far_theta_derivatives_tsum_le
#print axioms Nuttall.LimitTwo.far_weighted_terms_le_exp
