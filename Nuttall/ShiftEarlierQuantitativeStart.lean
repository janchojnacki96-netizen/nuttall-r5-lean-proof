import Nuttall.ShiftEarlierQuantitative

namespace Nuttall

private theorem exp_nat_eq_pow (n : ℕ) : Real.exp (n:ℝ) = (Real.exp 1)^n := by
  simpa only [mul_one] using Real.exp_nat_mul 1 n

private theorem start_sqrt_lower : (316000:ℝ) ≤ Real.sqrt ((10:ℝ)^11-1) :=
  (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)

private theorem exp_start_cutoff_le :
    Real.exp (shiftCriticalCutoff ((10:ℝ)^11)) ≤ 2250 := by
  let r₀ : ℝ := 10^11
  have hlog : Real.log (384*r₀) < 32 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num [r₀])).2
    calc
      _ < (27/10:ℝ)^32 := by norm_num [r₀]
      _ ≤ Real.exp 32 := by
        rw [show Real.exp 32 = (Real.exp 1)^32 from exp_nat_eq_pow 32]
        exact pow_le_pow_left₀ (by norm_num) (by
          linarith only [Real.exp_one_gt_d9]) _
  have hpos : 0 < 8*r₀*Real.log (384*r₀) := by
    have h : 0 < Real.log (384*r₀) := Real.log_pos (by norm_num [r₀])
    positivity
  have hpow : Real.exp (shiftCriticalCutoff r₀)^4 = 8*r₀*Real.log (384*r₀) := by
    rw [← Real.exp_nat_mul, shiftCriticalCutoff,
      show ((4:ℕ):ℝ)*(Real.log (8*r₀*Real.log (384*r₀))/4) =
        Real.log (8*r₀*Real.log (384*r₀)) by ring, Real.exp_log hpos]
  change Real.exp (shiftCriticalCutoff r₀) ≤ 2250
  apply (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num : (0:ℝ) ≤ 2250)
    (by norm_num : (4:ℕ) ≠ 0)).1
  rw [hpow]
  have h := mul_le_mul_of_nonneg_left hlog.le (show 0 ≤ 8*r₀ by norm_num [r₀])
  norm_num [r₀] at h ⊢
  linarith only [h]

private theorem exp_half_start_cutoff_le :
    Real.exp (shiftCriticalCutoff ((10:ℝ)^11)/2) ≤ 48 := by
  apply (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num : (0:ℝ) ≤ 48)
    (by norm_num : (2:ℕ) ≠ 0)).1
  rw [← Real.exp_nat_mul, show (↑(2:ℕ):ℝ)*(shiftCriticalCutoff ((10:ℝ)^11)/2) =
    shiftCriticalCutoff ((10:ℝ)^11) by ring]
  exact exp_start_cutoff_le.trans (by norm_num)

private theorem start_thetaKnot_two_positive : 0 < thetaKnot 2 :=
  (by norm_num : (0:ℝ) < 346/1000).trans shiftEarlier_thetaKnot_two_lower

private theorem earlierP_start_le {b b₀ c : ℝ}
    (hb : 0 ≤ b) (hb₀ : b ≤ b₀) (he : Real.exp (b/2) ≤ c) :
    shiftEarlierP (10^11) b ≤ 4 * (b₀/(346/1000))^2*c/316000 := by
  have hdiv : b/thetaKnot 2 ≤ b₀/(346/1000) :=
    (div_le_div_of_nonneg_left hb (by norm_num) shiftEarlier_thetaKnot_two_lower.le).trans
      (div_le_div_of_nonneg_right hb₀ (by norm_num))
  have hnum : 4*(b/thetaKnot 2)^2*Real.exp (b/2) ≤ 4*(b₀/(346/1000))^2*c :=
    mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hb start_thetaKnot_two_positive.le) hdiv _) (by norm_num))
      he (Real.exp_nonneg _) (by positivity)
  unfold shiftEarlierP
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) start_sqrt_lower).trans
    (div_le_div_of_nonneg_right hnum (by norm_num))

private theorem earlierQ_start_le {b s c : ℝ}
    (hs : Real.sqrt (2*b) ≤ s) (he : Real.exp b ≤ c) :
    shiftEarlierQ (10^11) b ≤ 24*s*c/316000 := by
  have hnum : 24*Real.sqrt (2*b)*Real.exp b ≤ 24*s*c :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) he
      (Real.exp_nonneg _) (by have := (Real.sqrt_nonneg (2*b)).trans hs; positivity)
  unfold shiftEarlierQ
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) start_sqrt_lower).trans
    (div_le_div_of_nonneg_right hnum (by norm_num))

private theorem earlierD_start_lt {b : ℝ} (hb : 0 < b) (hb₈ : b ≤ 8) :
    shiftEarlierD (10^11) b < 1/1000 := by
  have h : (346/1000:ℝ)*316000 ≤ thetaKnot 2*Real.sqrt ((10:ℝ)^11-1) :=
    mul_le_mul shiftEarlier_thetaKnot_two_lower.le start_sqrt_lower (by norm_num) start_thetaKnot_two_positive.le
  have hlambda : 80 ≤ shiftEarlierLambda (10^11) b := by
    unfold shiftEarlierLambda
    apply (le_div_iff₀ (by positivity)).2
    calc
      80*(16*b) ≤ 80*(16*(8:ℝ)) := by linarith only [hb₈]
      _ ≤ (346/1000:ℝ)*316000 := by norm_num
      _ ≤ _ := h
  have hexp₈ : Real.exp b ≤ (3:ℝ)^8 := by
    calc
      _ ≤ Real.exp 8 := Real.exp_le_exp.2 hb₈
      _ = (Real.exp 1)^8 := exp_nat_eq_pow 8
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  have hexp₈₀ : (2:ℝ)^80 ≤ Real.exp 80 := by
    calc
      _ ≤ (Real.exp 1)^80 := pow_le_pow_left₀ (by norm_num) (by
        linarith only [Real.exp_one_gt_d9]) _
      _ = _ := (exp_nat_eq_pow 80).symm
  have hsmall : Real.exp (-shiftEarlierLambda (10^11) b) ≤ ((2:ℝ)^80)⁻¹ := by
    apply (Real.exp_le_exp.2 (neg_le_neg hlambda)).trans
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp₈₀
  calc
    shiftEarlierD (10^11) b ≤ (4:ℝ)*10^11*((3:ℝ)^8)*(((2:ℝ)^80)⁻¹) := by
      unfold shiftEarlierD
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp₈ (by positivity))
        hsmall (Real.exp_nonneg _) (by positivity)
    _ < _ := by norm_num

/-- Explicit bounds for the smaller window, valid over all ranks from the threshold. -/
theorem shiftEarlier_four_bounds {r : ℝ} (hr : 10^11 ≤ r) :
    shiftEarlierP r 4 < 13/1000 ∧ shiftEarlierQ r 4 < 13/1000 ∧
      shiftEarlierD r 4 < 1/1000 := by
  have he₂ : Real.exp 2 ≤ 15/2 := by
    rw [show Real.exp 2 = (Real.exp 1)^2 from exp_nat_eq_pow 2]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) (show Real.exp 1 ≤ (2719:ℝ)/1000 by
      linarith only [Real.exp_one_lt_d9]) 2).trans (by norm_num)
  have he₄ : Real.exp 4 ≤ 55 := by
    rw [show Real.exp 4 = (Real.exp 1)^4 from exp_nat_eq_pow 4]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) (show Real.exp 1 ≤ (2719:ℝ)/1000 by
      linarith only [Real.exp_one_lt_d9]) 4).trans (by norm_num)
  have hs : Real.sqrt (2*4) ≤ 283/100 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hP := earlierP_start_le (b := 4) (b₀ := 4) (c := 15/2) (by norm_num) le_rfl
    (by norm_num; exact he₂)
  have hQ := earlierQ_start_le hs he₄
  refine ⟨?_, ?_, ?_⟩
  · exact (shiftEarlierP_four_strictAntiOn.antitoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr).trans_lt
      (hP.trans_lt (by norm_num))
  · exact (shiftEarlierQ_four_strictAntiOn.antitoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr).trans_lt
      (hQ.trans_lt (by norm_num))
  · exact (shiftEarlierD_four_strictAntiOn.antitoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr).trans_lt
      (earlierD_start_lt (by norm_num) (by norm_num))

/-- Explicit bounds for the full central window, valid over all ranks from the threshold. -/
theorem shiftEarlier_cutoff_bounds {r : ℝ} (hr : 10^11 ≤ r) :
    shiftEarlierP r (shiftCriticalCutoff r) < 303/1000 ∧
      shiftEarlierQ r (shiftCriticalCutoff r) < 672/1000 ∧
      shiftEarlierD r (shiftCriticalCutoff r) < 1/1000 := by
  have hB : 0 < shiftCriticalCutoff ((10:ℝ)^11) :=
    (by norm_num : (0:ℝ) < 7).trans (shiftCriticalCutoff_large_rank_bounds le_rfl).1
  have hb := shiftCriticalCutoff_large_rank_start_le.le
  have hs : Real.sqrt (2*shiftCriticalCutoff ((10:ℝ)^11)) ≤ 393/100 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, by linarith only [hb]⟩
  have hP := earlierP_start_le hB.le hb exp_half_start_cutoff_le
  have hQ := earlierQ_start_le hs exp_start_cutoff_le
  refine ⟨?_, ?_, ?_⟩
  · exact (shiftEarlierP_cutoff_strictAntiOn.antitoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr).trans_lt
      (hP.trans_lt (by norm_num))
  · exact (shiftEarlierQ_cutoff_strictAntiOn.antitoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr).trans_lt
      (hQ.trans_lt (by norm_num))
  · exact (shiftEarlierD_cutoff_strictAntiOn.antitoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr).trans_lt
      (earlierD_start_lt hB (hb.trans (by norm_num)))

#print axioms shiftEarlier_four_bounds
#print axioms shiftEarlier_cutoff_bounds

end Nuttall
