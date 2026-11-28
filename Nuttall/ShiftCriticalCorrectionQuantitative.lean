import Nuttall.ShiftCriticalCutoffQuantitative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds

namespace Nuttall

/-- The correction budget E = B (1/r + √(π/r)) decreases from the
explicit threshold in §4.2. -/
theorem shiftCriticalCorrection_strictAntiOn :
    StrictAntiOn (fun r : ℝ =>
      shiftCriticalCutoff r * (1 / r + Real.sqrt (Real.pi / r)))
      (Set.Ici (10^11)) := by
  let B := shiftCriticalCutoff
  have hdata (r : ℝ) (hr : (10:ℝ)^11 ≤ r) :
      ∃ b : ℝ, HasDerivAt B b r ∧ r * b < 13/50 ∧ 7 < B r := by
    obtain ⟨hB, hb, hdb⟩ := shiftCriticalCutoff_large_rank_bounds hr
    exact ⟨_, hb, by rwa [hb.deriv] at hdb, hB⟩
  have h₁ : StrictAntiOn (fun r : ℝ => B r / r) (Set.Ici (10^11)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · intro r hr
      obtain ⟨b, hb, _, _⟩ := hdata r hr
      have hr₀ : 0 < r := (by norm_num : 0 < (10:ℝ)^11).trans_le hr
      exact (hb.div (hasDerivAt_id r) hr₀.ne').continuousAt.continuousWithinAt
    · intro r hr
      have hr' : (10:ℝ)^11 ≤ r := interior_subset hr
      obtain ⟨b, hb, hbr, hB⟩ := hdata r hr'
      have hr₀ : 0 < r := (by norm_num : 0 < (10:ℝ)^11).trans_le hr'
      have hd : HasDerivAt (fun x => B x / x) ((b*r-B r)/r^2) r := by
        convert hb.div (hasDerivAt_id r) hr₀.ne' using 1
        all_goals first | rfl | simp only [id_eq, mul_one]
      rw [hd.deriv]
      exact div_neg_of_neg_of_pos (by linarith only [hbr,hB]) (sq_pos_of_pos hr₀)
  have h₂ : StrictAntiOn (fun r : ℝ => B r / Real.sqrt r) (Set.Ici (10^11)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · intro r hr
      obtain ⟨b, hb, _, _⟩ := hdata r hr
      have hr₀ : 0 < r := (by norm_num : 0 < (10:ℝ)^11).trans_le hr
      exact (hb.div ((hasDerivAt_id r).sqrt hr₀.ne') (Real.sqrt_pos.2 hr₀).ne').continuousAt.continuousWithinAt
    · intro r hr
      have hr' : (10:ℝ)^11 ≤ r := interior_subset hr
      obtain ⟨b, hb, hbr, hB⟩ := hdata r hr'
      have hr₀ : 0 < r := (by norm_num : 0 < (10:ℝ)^11).trans_le hr'
      have hs := Real.sqrt_pos.2 hr₀
      have hd : HasDerivAt (fun x => B x / Real.sqrt x)
          ((b*Real.sqrt r-B r*(1/(2*Real.sqrt r)))/(Real.sqrt r)^2) r := by
        convert hb.div ((hasDerivAt_id r).sqrt hr₀.ne') hs.ne' using 1 <;> rfl
      rw [hd.deriv]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hs)
      rw [sub_lt_zero, mul_one_div]
      apply (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt r)).2
      calc
        b * Real.sqrt r * (2 * Real.sqrt r) = 2 * (r * b) := by
          linear_combination (2*b) * (Real.mul_self_sqrt hr₀.le)
        _ < B r := by linarith only [hbr,hB]
  have hE (r : ℝ) : B r * (1 / r + Real.sqrt (Real.pi / r)) =
      B r / r + Real.sqrt Real.pi * (B r / Real.sqrt r) := by
    rw [Real.sqrt_div Real.pi_nonneg]
    ring
  intro x hx y hy hxy
  change B y * (1 / y + Real.sqrt (Real.pi / y)) <
    B x * (1 / x + Real.sqrt (Real.pi / x))
  rw [hE x, hE y]
  exact add_lt_add (h₁ hx hy hxy)
    (mul_lt_mul_of_pos_left (h₂ hx hy hxy) (Real.sqrt_pos.2 Real.pi_pos))

/-- The strict correction-budget estimate used at every rank from the threshold. -/
theorem shiftCriticalCorrection_large_rank_lt {r : ℝ} (hr : 10^11 ≤ r) :
    shiftCriticalCutoff r * (1 / r + Real.sqrt (Real.pi / r)) < 44 / 1000000 := by
  let r₀ : ℝ := 10^11
  let E := fun x : ℝ => shiftCriticalCutoff x * (1 / x + Real.sqrt (Real.pi / x))
  have hmono : E r ≤ E r₀ :=
    shiftCriticalCorrection_strictAntiOn.antitoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hr) hr
  have hroot : Real.sqrt (Real.pi / r₀) ≤ 566 / 100000000 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    calc
      _ ≤ (3.15:ℝ) / r₀ := div_le_div_of_nonneg_right Real.pi_lt_d2.le (by norm_num [r₀])
      _ ≤ _ := by norm_num [r₀]
  refine hmono.trans_lt ?_
  have hB : shiftCriticalCutoff r₀ ≤ 193/25 := shiftCriticalCutoff_large_rank_start_le.le
  have hsum : 1 / r₀ + Real.sqrt (Real.pi / r₀) ≤ 1 / r₀ + 566 / 100000000 :=
    add_le_add le_rfl hroot
  calc
    E r₀ ≤ (193/25)*(1 / r₀ + 566 / 100000000) :=
      mul_le_mul hB hsum (by dsimp [r₀]; positivity) (by norm_num)
    _ < _ := by norm_num [r₀]

#print axioms shiftCriticalCorrection_strictAntiOn
#print axioms shiftCriticalCorrection_large_rank_lt

end Nuttall
