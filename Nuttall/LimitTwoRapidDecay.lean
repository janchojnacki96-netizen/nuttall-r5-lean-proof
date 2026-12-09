import Nuttall.FirstWronskian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Arbitrary exponential decay of the positive integration levels used in §2. -/

namespace Nuttall.LimitTwo

open Set MeasureTheory

/-- Each theta summand decays at any prescribed rate once its left endpoint
is sufficiently far to the right, with a threshold independent of n. -/
theorem auxiliarySummand_le_shifted_exp (n : ℕ) {B T u : ℝ} (hu : 0 ≤ u)
    (hT : B + 5 ≤ 4 * (Real.pi * Real.exp (4*T))) :
    auxiliarySummand n (T + u) ≤ auxiliarySummand n T * Real.exp (-(B*u)) := by
  by_cases hn : n = 0
  · subst n
    simp [auxiliarySummand]
  let a := (n : ℝ)^2 * Real.pi * Real.exp (4*T)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have ha : Real.pi * Real.exp (4*T) ≤ a := by
    dsimp [a]
    have hn2 : (1 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_right hn2 (show 0 ≤ Real.pi * Real.exp (4*T) by positivity)
  have h4a : B + 5 ≤ 4*a := hT.trans (by linarith)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4*u)) ha0
  have h₂ := mul_le_mul_of_nonneg_right h4a hu
  have haexp : 5*u - a * (Real.exp (4*u) - 1) ≤ -(B*u) := by linarith
  have heq : auxiliarySummand n (T+u) =
      auxiliarySummand n T * Real.exp (5*u - a * (Real.exp (4*u) - 1)) := by
    unfold auxiliarySummand
    rw [show 5 * (T+u) = 5*T+5*u by ring, show 4 * (T+u) = 4*T+4*u by ring]
    rw [show 5*u - a * (Real.exp (4*u) - 1) = 5*u + (a - a * Real.exp (4*u)) by ring]
    simp only [Real.exp_add]
    have hnexp : -(n : ℝ)^2 * Real.pi * (Real.exp (4*T) * Real.exp (4*u)) =
        (-(n : ℝ)^2 * Real.pi * Real.exp (4*T)) + (a - a * Real.exp (4*u)) := by
      dsimp [a]
      ring
    rw [hnexp, Real.exp_add]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr haexp) (by unfold auxiliarySummand; positivity)

theorem auxiliaryTheta_le_shifted_exp {B T u : ℝ} (hu : 0 ≤ u)
    (hT : B + 5 ≤ 4 * (Real.pi * Real.exp (4*T))) :
    auxiliaryTheta (T+u) ≤ auxiliaryTheta T * Real.exp (-(B*u)) := by
  unfold auxiliaryTheta
  rw [← tsum_mul_right]
  exact (auxiliarySummand_summable (T+u)).tsum_le_tsum
    (fun n => auxiliarySummand_le_shifted_exp n hu hT)
    ((auxiliarySummand_summable T).mul_right _)

/-- Every positive integration level admits a tail bound at each prescribed
positive exponential rate. No estimates of derivatives of Phi are used. -/
theorem psi_succ_le_arbitrary_exp (m : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ T C : ℝ, 0 ≤ T ∧ 0 ≤ C ∧ ∀ t ≥ T, psi (m+1) t ≤ C * Real.exp ((-B)*t) := by
  induction m with
  | zero =>
    let T := B+2
    have hT0 : 0 ≤ T := by dsimp [T]; linarith
    have hx : 1 + 4*T ≤ Real.exp (4*T) := by
      simpa [add_comm] using Real.add_one_le_exp (4*T)
    have hpi : (1 : ℝ) ≤ Real.pi := (show (1 : ℝ) ≤ 3 by norm_num).trans Real.pi_gt_three.le
    have hx' : Real.exp (4*T) ≤ Real.pi * Real.exp (4*T) := by
      simpa using mul_le_mul_of_nonneg_right hpi (Real.exp_pos (4*T)).le
    have hT : B + 5 ≤ 4 * (Real.pi * Real.exp (4*T)) := by dsimp [T] at *; linarith
    refine ⟨T, auxiliaryTheta T * Real.exp (B*T), hT0,
      mul_nonneg (auxiliaryTheta_nonneg _) (Real.exp_pos _).le, ?_⟩
    intro t ht
    have haux := auxiliaryTheta_le_shifted_exp (sub_nonneg.mpr ht) hT
    rw [show T+(t-T)=t by ring] at haux
    rw [show -(B*(t-T)) = B*T + (-B)*t by ring, Real.exp_add, ← mul_assoc] at haux
    have hl := twice_psi_one_eq_auxiliary_sub_tail t (hT0.trans ht)
    have hnn : 0 ≤ tailIntegral auxiliaryTheta t :=
      integral_nonneg (fun s => auxiliaryTheta_nonneg s)
    have hpos := psi_pos 1 t (hT0.trans ht)
    exact (by linarith [hl, hnn, hpos] : psi 1 t ≤ auxiliaryTheta t).trans haux
  | succ m ih =>
    obtain ⟨T, C, hT, hC, hbound⟩ := ih
    refine ⟨T, C/B, hT, div_nonneg hC hB.le, ?_⟩
    intro t ht
    change (∫ x in Ici t, psi (m+1) x) ≤ _
    rw [integral_Ici_eq_integral_Ioi]
    have hex := integrableOn_exp_mul_Ioi (a := -B) (neg_lt_zero.mpr hB) t
    have hmono := setIntegral_mono_on
      ((psi_integrableOn (m+1) t).mono_set Ioi_subset_Ici_self)
      (hex.const_mul C) measurableSet_Ioi (fun s hs => hbound s (ht.trans hs.le))
    calc
      _ ≤ ∫ x in Ioi t, C * Real.exp ((-B)*x) := hmono
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hB)]
        ring

#print axioms auxiliarySummand_le_shifted_exp
#print axioms auxiliaryTheta_le_shifted_exp
#print axioms psi_succ_le_arbitrary_exp

end Nuttall.LimitTwo
