import Nuttall.ThetaKnot
import Nuttall.ShiftCriticalCutoffQuantitative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Nuttall

/-- The two central parts of the earlier-shift sum, for d ≤ 1/2 and d > 1/2. -/
noncomputable def shiftEarlierP (r b : ℝ) : ℝ :=
  4 * (b / thetaKnot 2)^2 * Real.exp (b/2) / Real.sqrt (r-1)

noncomputable def shiftEarlierQ (r b : ℝ) : ℝ :=
  24 * Real.sqrt (2*b) * Real.exp b / Real.sqrt (r-1)

noncomputable def shiftEarlierLambda (r b : ℝ) : ℝ :=
  thetaKnot 2 * Real.sqrt (r-1) / (16*b)

noncomputable def shiftEarlierD (r b : ℝ) : ℝ :=
  4 * r * Real.exp b * Real.exp (-shiftEarlierLambda r b)

theorem shiftEarlier_thetaKnot_two_lower : (346/1000:ℝ) < thetaKnot 2 := by
  unfold thetaKnot
  linarith only [Real.log_two_gt_d9]

private theorem thetaKnot_two_positive : 0 < thetaKnot 2 :=
  (by norm_num : (0:ℝ) < 346/1000).trans shiftEarlier_thetaKnot_two_lower

private theorem earlier_log_envelope_strictAntiOn {b : ℝ → ℝ}
    (hb : ∀ r : ℝ, 10^11 ≤ r → ∃ s : ℝ, HasDerivAt b s r ∧
      4 ≤ b r ∧ r*s ≤ 13/50)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c/4+d ≤ 3/2) :
    StrictAntiOn (fun r => c * Real.log (b r) + d * b r - Real.log (r-1)/2)
      (Set.Ici (10^11)) := by
  have hDeriv (r : ℝ) (hr : 10^11 ≤ r) :
      ∃ s : ℝ, r*s ≤ 13/50 ∧ HasDerivAt
        (fun x => c * Real.log (b x) + d * b x - Real.log (x-1)/2)
        ((c/b r+d)*s-1/(2*(r-1))) r ∧ 4 ≤ b r := by
    obtain ⟨s, hs, hb₀, hsr⟩ := hb r hr
    have hbr : 0 < b r := by linarith
    have hr₁ : 0 < r-1 := by linarith
    have hx : HasDerivAt (fun x : ℝ => x-1) 1 r := (hasDerivAt_id r).sub_const 1
    refine ⟨s, hsr, ?_, hb₀⟩
    have h := (((hs.log hbr.ne').const_mul c).add (hs.const_mul d)).sub
      ((hx.log hr₁.ne').div_const 2)
    convert h using 1
    field_simp
    <;> ring
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro r hr
    obtain ⟨s, _, hs, _⟩ := hDeriv r hr
    exact hs.continuousAt.continuousWithinAt
  · intro r hr
    have hr' : 10^11 ≤ r := interior_subset hr
    have hr₀ : 0 < r := by linarith
    have hr₁ : 0 < r-1 := by linarith
    obtain ⟨s, hsr, hs, hb₀⟩ := hDeriv r hr'
    have ha : 0 ≤ c/b r+d := add_nonneg (div_nonneg hc (by linarith)) hd
    have ha' : c/b r+d ≤ 3/2 :=
      (add_le_add (div_le_div_of_nonneg_left hc (by norm_num) hb₀) le_rfl).trans hcd
    rw [hs.deriv, sub_lt_zero]
    apply (lt_div_iff₀ (by positivity : 0 < 2*(r-1))).2
    have h₁ : (c/b r+d)*(r*s) ≤ (3/2)*(13/50) :=
      (mul_le_mul_of_nonneg_left hsr ha).trans
        (mul_le_mul_of_nonneg_right ha' (by norm_num))
    have h₂ : (c/b r+d)*s ≤ (39/100)/r := by
      apply (le_div_iff₀ hr₀).2
      nlinarith only [h₁]
    have h₃ : (c/b r+d)*s*(2*(r-1)) ≤ ((39/100)/r)*(2*(r-1)) :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    have h₄ : ((39/100)/r)*(2*(r-1)) < 1 := by
      field_simp
      linarith
    exact h₃.trans_lt h₄

private theorem cutoff_derivative_data (r : ℝ) (hr : 10^11 ≤ r) :
    ∃ s : ℝ, HasDerivAt shiftCriticalCutoff s r ∧
      4 ≤ shiftCriticalCutoff r ∧ r*s ≤ 13/50 := by
  obtain ⟨hb, hs, hdr⟩ := shiftCriticalCutoff_large_rank_bounds hr
  exact ⟨_, hs, by linarith, by rw [hs.deriv] at hdr; exact hdr.le⟩

private theorem const_four_derivative_data (r : ℝ) (_ : 10^11 ≤ r) :
    ∃ s : ℝ, HasDerivAt (fun _ : ℝ => (4:ℝ)) s r ∧
      4 ≤ (4:ℝ) ∧ r*s ≤ 13/50 :=
  ⟨0, hasDerivAt_const r 4, le_rfl, by norm_num⟩

private theorem exp_log_half {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log x/2) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1
  ring

private theorem earlierP_strictAntiOn {b : ℝ → ℝ}
    (hb : ∀ r : ℝ, 10^11 ≤ r → ∃ s : ℝ, HasDerivAt b s r ∧
      4 ≤ b r ∧ r*s ≤ 13/50) :
    StrictAntiOn (fun r => shiftEarlierP r (b r)) (Set.Ici (10^11)) := by
  have hmono := earlier_log_envelope_strictAntiOn hb (c := 2) (d := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  have heq (r : ℝ) (hr : (10:ℝ)^11 ≤ r) :
      shiftEarlierP r (b r) = 4/(thetaKnot 2)^2 *
        Real.exp (2 * Real.log (b r) + (1/2) * b r - Real.log (r-1)/2) := by
    have hp : 0 < b r := by obtain ⟨_, _, hh, _⟩ := hb r hr; linarith
    have hr₁ : 0 < r-1 := by linarith
    rw [Real.exp_sub, Real.exp_add, show (2:ℝ) * Real.log (b r) = (↑(2:ℕ):ℝ)*Real.log (b r) by norm_num,
      Real.exp_nat_mul, Real.exp_log hp, exp_log_half hr₁]
    unfold shiftEarlierP
    rw [show (1/2:ℝ)*b r = b r/2 by ring]
    ring
  intro x hx y hy hxy
  change shiftEarlierP y (b y) < shiftEarlierP x (b x)
  rw [heq x hx, heq y hy]
  have h := hmono hx hy hxy
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h)
    (div_pos (by norm_num) (pow_pos thetaKnot_two_positive _))

private theorem earlierQ_strictAntiOn {b : ℝ → ℝ}
    (hb : ∀ r : ℝ, 10^11 ≤ r → ∃ s : ℝ, HasDerivAt b s r ∧
      4 ≤ b r ∧ r*s ≤ 13/50) :
    StrictAntiOn (fun r => shiftEarlierQ r (b r)) (Set.Ici (10^11)) := by
  have hmono := earlier_log_envelope_strictAntiOn hb (c := 1/2) (d := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have heq (r : ℝ) (hr : (10:ℝ)^11 ≤ r) :
      shiftEarlierQ r (b r) = (24*Real.sqrt 2) *
        Real.exp ((1/2) * Real.log (b r) + 1 * b r - Real.log (r-1)/2) := by
    have hp : 0 < b r := by obtain ⟨_, _, hh, _⟩ := hb r hr; linarith
    have hr₁ : 0 < r-1 := by linarith
    rw [Real.exp_sub, Real.exp_add, one_mul,
      show (1/2:ℝ)*Real.log (b r) = Real.log (b r)/2 by ring,
      exp_log_half hp, exp_log_half hr₁]
    unfold shiftEarlierQ
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
    ring
  intro x hx y hy hxy
  change shiftEarlierQ y (b y) < shiftEarlierQ x (b x)
  rw [heq x hx, heq y hy]
  have h := hmono hx hy hxy
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) (by positivity)

theorem shiftEarlierP_cutoff_strictAntiOn :
    StrictAntiOn (fun r => shiftEarlierP r (shiftCriticalCutoff r)) (Set.Ici (10^11)) :=
  earlierP_strictAntiOn cutoff_derivative_data

theorem shiftEarlierQ_cutoff_strictAntiOn :
    StrictAntiOn (fun r => shiftEarlierQ r (shiftCriticalCutoff r)) (Set.Ici (10^11)) :=
  earlierQ_strictAntiOn cutoff_derivative_data

theorem shiftEarlierP_four_strictAntiOn :
    StrictAntiOn (fun r => shiftEarlierP r 4) (Set.Ici (10^11)) :=
  earlierP_strictAntiOn const_four_derivative_data

theorem shiftEarlierQ_four_strictAntiOn :
    StrictAntiOn (fun r => shiftEarlierQ r 4) (Set.Ici (10^11)) :=
  earlierQ_strictAntiOn const_four_derivative_data

private theorem earlierLambda_start_gt {b : ℝ} (hb : 0 < b) (hb₈ : b ≤ 8) :
    800 < shiftEarlierLambda (10^11) b := by
  have hs : (316000:ℝ) ≤ Real.sqrt ((10:ℝ)^11-1) := (Real.le_sqrt (by norm_num)
    (by norm_num)).2 (by norm_num)
  have h := mul_le_mul shiftEarlier_thetaKnot_two_lower.le hs (by norm_num) thetaKnot_two_positive.le
  unfold shiftEarlierLambda
  apply (lt_div_iff₀ (by positivity)).2
  calc
    800*(16*b) ≤ 800*(16*(8:ℝ)) := by linarith only [hb₈]
    _ < (346/1000:ℝ)*316000 := by norm_num
    _ ≤ _ := h

private theorem earlierD_strictAntiOn {b : ℝ → ℝ}
    (hb : ∀ r : ℝ, 10^11 ≤ r → ∃ s : ℝ, HasDerivAt b s r ∧
      4 ≤ b r ∧ r*s ≤ 13/50)
    (hb₈ : b (10^11) ≤ 8) :
    StrictAntiOn (fun r => shiftEarlierD r (b r)) (Set.Ici (10^11)) := by
  let L (r : ℝ) := Real.log (thetaKnot 2) - Real.log 16 + Real.log (r-1)/2 - Real.log (b r)
  have hL (r : ℝ) (hr : (10:ℝ)^11 ≤ r) :
      ∃ s : ℝ, HasDerivAt b s r ∧ r*s ≤ 13/50 ∧ ∃ l : ℝ, HasDerivAt L l r ∧
        43/100 < r*l := by
    obtain ⟨s, hs, hb₀, hsr⟩ := hb r hr
    have hr₀ : 0 < r := by linarith
    have hr₁ : 0 < r-1 := by linarith
    have hbr : 0 < b r := by linarith
    have hx : HasDerivAt (fun x : ℝ => x-1) 1 r := (hasDerivAt_id r).sub_const 1
    let l := 1/(2*(r-1))-s/b r
    refine ⟨s, hs, hsr, l, ?_, ?_⟩
    · have h := (((hx.log hr₁.ne').div_const 2).const_add
        (Real.log (thetaKnot 2) - Real.log 16)).sub (hs.log hbr.ne')
      convert h using 1
      dsimp [l]
      field_simp
      <;> ring
    · have hbnd : (r*s)/b r ≤ (13/50)/4 :=
        (div_le_div_of_nonneg_right hsr hbr.le).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb₀)
      have hrb : (1/2:ℝ) < r/(2*(r-1)) := by
        apply (lt_div_iff₀ (by positivity)).2
        linarith
      have hlr : r*l = r/(2*(r-1))-(r*s)/b r := by
        dsimp [l]
        ring
      rw [hlr]
      linarith only [hbnd,hrb]
  have hlambda (r : ℝ) (hr : (10:ℝ)^11 ≤ r) :
      Real.exp (L r) = shiftEarlierLambda r (b r) := by
    obtain ⟨_, _, hb₀, _⟩ := hb r hr
    have hbr : 0 < b r := by linarith
    have hr₁ : 0 < r-1 := by linarith
    dsimp only [L]
    rw [Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_log hbr,
      Real.exp_log thetaKnot_two_positive, Real.exp_log (by norm_num : 0 < (16:ℝ)), exp_log_half hr₁]
    unfold shiftEarlierLambda
    ring
  have hLmono : StrictMonoOn L (Set.Ici (10^11)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro r hr
      obtain ⟨_, _, _, _, hl, _⟩ := hL r hr
      exact hl.continuousAt.continuousWithinAt
    · intro r hr
      have hr' : (10:ℝ)^11 ≤ r := interior_subset hr
      obtain ⟨_, _, _, l, hl, hp⟩ := hL r hr'
      rw [hl.deriv]
      exact pos_of_mul_pos_left (b := r) (by
        rw [mul_comm]; linarith only [hp]) (by linarith)
  have hLlarge (r : ℝ) (hr : (10:ℝ)^11 ≤ r) : 800 < Real.exp (L r) := by
    obtain ⟨_, _, hb₀, _⟩ := hb (10^11) le_rfl
    have hstart := earlierLambda_start_gt (by linarith only [hb₀]) hb₈
    rw [← hlambda _ le_rfl] at hstart
    exact hstart.trans_le (Real.exp_le_exp.2 (hLmono.monotoneOn
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr) hr))
  let F (r : ℝ) := Real.log 4 + Real.log r + b r - Real.exp (L r)
  have hF (r : ℝ) (hr : (10:ℝ)^11 ≤ r) :
      ∃ t : ℝ, HasDerivAt F t r ∧ t < 0 := by
    have hr₀ : 0 < r := by linarith
    obtain ⟨s, hs, hsr, l, hl, hrl⟩ := hL r hr
    have hder := ((((Real.hasDerivAt_log hr₀.ne').const_add (Real.log 4)).add hs).sub hl.exp)
    refine ⟨_, hder, ?_⟩
    apply neg_of_mul_neg_left _ hr₀.le
    have ha : (Real.exp (L r))*(r*l) ≥ 800*(43/100) :=
      mul_le_mul (hLlarge r hr).le hrl.le (by norm_num) (Real.exp_nonneg _)
    calc
      (r⁻¹+s-Real.exp (L r)*l)*r = 1+r*s-Real.exp (L r)*(r*l) := by
        rw [mul_comm _ r, mul_sub, mul_add, mul_inv_cancel₀ hr₀.ne']
        ring
      _ < 0 := by linarith only [ha,hsr]
  have hFmono : StrictAntiOn F (Set.Ici (10^11)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · intro r hr
      obtain ⟨_, ht, _⟩ := hF r hr
      exact ht.continuousAt.continuousWithinAt
    · intro r hr
      obtain ⟨_, ht, hneg⟩ := hF r (interior_subset hr)
      rwa [ht.deriv]
  have heq (r : ℝ) (hr : (10:ℝ)^11 ≤ r) :
      Real.exp (F r) = shiftEarlierD r (b r) := by
    have hr₀ : 0 < r := by linarith
    dsimp only [F]
    rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hr₀, Real.exp_log (by norm_num : 0 < (4:ℝ)),
      hlambda r hr, div_eq_mul_inv, ← Real.exp_neg]
    rfl
  intro x hx y hy hxy
  change shiftEarlierD y (b y) < shiftEarlierD x (b x)
  rw [← heq x hx, ← heq y hy]
  exact Real.exp_lt_exp.2 (hFmono hx hy hxy)

theorem shiftEarlierD_cutoff_strictAntiOn :
    StrictAntiOn (fun r => shiftEarlierD r (shiftCriticalCutoff r)) (Set.Ici (10^11)) :=
  earlierD_strictAntiOn cutoff_derivative_data
    (shiftCriticalCutoff_large_rank_start_le.le.trans (by norm_num))

theorem shiftEarlierD_four_strictAntiOn :
    StrictAntiOn (fun r => shiftEarlierD r 4) (Set.Ici (10^11)) :=
  earlierD_strictAntiOn const_four_derivative_data (by norm_num)

#print axioms shiftEarlierP_cutoff_strictAntiOn
#print axioms shiftEarlierQ_cutoff_strictAntiOn
#print axioms shiftEarlierP_four_strictAntiOn
#print axioms shiftEarlierQ_four_strictAntiOn
#print axioms shiftEarlierD_cutoff_strictAntiOn
#print axioms shiftEarlierD_four_strictAntiOn

end Nuttall
