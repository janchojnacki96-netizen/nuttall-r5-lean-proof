import Nuttall.LimitTwoFarModeDerivatives

/-!
The finite convolution in (10.4), under the explicit coefficient bound of
(7.4). The mask of distant modes is fixed at the original order a.
-/

namespace Nuttall.LimitTwo

private noncomputable def farThetaCoordinate (t : ℝ) (j : ℕ) : ℝ :=
  Real.pi * Real.exp (4 * t) * (j : ℝ)^2

/-- Absolute derivative of order h, with the distant modes selected at
order a rather than at order h. The zero index is excluded. -/
noncomputable def farThetaDerivativeAbs (a h : ℕ) (t δ : ℝ) (j : ℕ) : ℝ :=
  if 0 < j ∧ δ ≤ |Real.log (farThetaCoordinate t j / ((a : ℝ) * (2 / Real.pi)))| then
    |iteratedDeriv h (W5.phiSummand j) t| else 0

/-- The signed version of the distant-mode contribution of one theta term. -/
noncomputable def farThetaDerivativeSigned (a h : ℕ) (t δ : ℝ) (j : ℕ) : ℝ :=
  if 0 < j ∧ δ ≤ |Real.log (farThetaCoordinate t j / ((a : ℝ) * (2 / Real.pi)))| then
    iteratedDeriv h (W5.phiSummand j) t else 0

@[simp] theorem abs_farThetaDerivativeSigned (a h : ℕ) (t δ : ℝ) (j : ℕ) :
    |farThetaDerivativeSigned a h t δ j| = farThetaDerivativeAbs a h t δ j := by
  unfold farThetaDerivativeSigned farThetaDerivativeAbs
  split <;> simp_all

/-- Pass from the absolute majorant to the actual signed weighted sum. -/
theorem abs_farThetaDerivativeSigned_weighted_sum_le (a : ℕ) (t δ : ℝ)
    (S : Finset ℕ) (c : ℕ → ℝ)
    (hs : ∀ l ∈ S, Summable (farThetaDerivativeAbs a (a - l) t δ)) :
    |∑ l ∈ S, c l * (∑' j, farThetaDerivativeSigned a (a - l) t δ j)| ≤
      ∑ l ∈ S, |c l| * (∑' j, farThetaDerivativeAbs a (a - l) t δ j) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hn : Summable (fun j => ‖farThetaDerivativeSigned a (a - l) t δ j‖) := by
    simpa only [Real.norm_eq_abs, abs_farThetaDerivativeSigned] using hs l hl
  simpa only [Real.norm_eq_abs, abs_farThetaDerivativeSigned] using norm_tsum_le_tsum_norm hn

private theorem farThetaDerivativeAbs_nonneg (a h : ℕ) (t δ : ℝ) (j : ℕ) :
    0 ≤ farThetaDerivativeAbs a h t δ j := by
  unfold farThetaDerivativeAbs
  split <;> positivity

private theorem farThetaDerivativeAbs_le_shift {a h : ℕ} (hh : 0 < h) (hha : h ≤ a)
    {t δ : ℝ} (hshift : (a : ℝ) * Real.exp (-(δ / 2)) ≤ h) (j : ℕ) :
    farThetaDerivativeAbs a h t δ j ≤ farThetaDerivativeAbs h h t (δ / 2) j := by
  unfold farThetaDerivativeAbs
  split
  next hfar =>
    have hj : 0 < (j : ℝ) := by exact_mod_cast hfar.1
    have hx : 0 < farThetaCoordinate t j := by unfold farThetaCoordinate; positivity
    have hs := far_log_gap_of_scale_shift hx
      (show 0 < (h : ℝ) by exact_mod_cast hh) (show 0 < 2 / Real.pi by positivity)
      (show (h : ℝ) ≤ a by exact_mod_cast hha) hshift hfar.2
    rw [if_pos ⟨hfar.1, hs⟩]
  next _ =>
    split <;> positivity

private theorem factorial_sub_mul_half_pow_le {a l : ℕ} (hl : 2 * l ≤ a) :
    ((a - l).factorial : ℝ) * ((a : ℝ) / 2) ^ l ≤ (a.factorial : ℝ) := by
  have hla : l ≤ a := by omega
  have h₀ : (a - l).factorial * (a - l + 1)^l ≤ a.factorial := by
    simpa only [Nat.sub_add_cancel hla] using
      (@Nat.factorial_mul_pow_le_factorial (a - l) l)
  have h₁ : ((a - l).factorial : ℝ) * ((↑(a - l) : ℝ) + 1)^l ≤ (a.factorial : ℝ) := by
    exact_mod_cast h₀
  have hsub : ((↑(a - l) : ℝ) + 1) = (a : ℝ) - l + 1 := by rw [Nat.cast_sub hla]
  have hl' : 2 * (l : ℝ) ≤ a := by exact_mod_cast hl
  have hbase : (a : ℝ) / 2 ≤ (↑(a - l) : ℝ) + 1 := by rw [hsub]; linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase l)
    (by positivity)).trans h₁

private theorem factorial_sub_radius_bound {R : ℝ} (hR : 0 < R)
    {a l : ℕ} (ha : 0 < a) (hl : 2 * l ≤ a) :
    ((a - l).factorial : ℝ) * R⁻¹ ^ (a - l) ≤
      (a.factorial : ℝ) * R⁻¹ ^ a * (R / ((a : ℝ) / 2)) ^ l := by
  have hab : l ≤ a := by omega
  have hd : 0 < ((a : ℝ) / 2) := by
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    positivity
  have hf := factorial_sub_mul_half_pow_le hl
  have he : R⁻¹ ^ a = R⁻¹ ^ (a - l) * R⁻¹ ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  have hcancel : R⁻¹ * (R / ((a : ℝ) / 2)) * ((a : ℝ) / 2) = 1 := by
    field_simp [hR.ne', hd.ne']
  apply (mul_le_mul_iff_right₀ (pow_pos hd l)).mp
  calc
    _ = (((a - l).factorial : ℝ) * ((a : ℝ) / 2) ^ l) * R⁻¹ ^ (a - l) := by ring
    _ ≤ (a.factorial : ℝ) * R⁻¹ ^ (a - l) :=
      mul_le_mul_of_nonneg_right hf (by positivity)
    _ = (a.factorial : ℝ) * R⁻¹ ^ (a - l) *
        (R⁻¹ * (R / ((a : ℝ) / 2)) * ((a : ℝ) / 2)) ^ l := by
      rw [hcancel, one_pow, mul_one]
    _ = _ := by rw [he, mul_pow, mul_pow]; ring

/-- A uniform finite convolution bound for the distant-mode portion of the
operator. The only coefficient input is the stated factorial envelope.
The cutoff condition describes when the mask at a is still distant at every
h = a − l used in the operator. -/
theorem exists_far_theta_weighted_sum_le {t₀ t₁ δ : ℝ}
    (ht : t₀ ≤ t₁) (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {a B : ℕ}, 0 < a → 2 * B ≤ a →
      (a : ℝ) * Real.exp (-(δ / 2)) ≤ (↑(a - B) : ℝ) →
      ∀ {t E K : ℝ}, t₀ ≤ t → t ≤ t₁ → 0 ≤ E → 0 ≤ K →
      ∀ (S : Finset ℕ) (c : ℕ → ℝ),
      (∀ l ∈ S, l ≤ B) →
      (∀ l ∈ S, |c l| ≤ E * K^l / (l.factorial : ℝ)) →
      (∀ l ∈ S, Summable (farThetaDerivativeAbs a (a - l) t δ)) ∧
      (∑ l ∈ S, |c l| * (∑' j, farThetaDerivativeAbs a (a - l) t δ j)) ≤
        C * E * ((a : ℝ)^2 * Real.sqrt a) * (a.factorial : ℝ) *
          (Real.pi / 8)⁻¹ ^ a *
          Real.exp (-(↑(a - B) : ℝ) * γ + 2 * (Real.pi / 8) * K / a) := by
  let R : ℝ := Real.pi / 8
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨C, γ, hC, hγ, hbase⟩ := exists_far_theta_derivative_abs_tsum_le ht (half_pos hδ)
  refine ⟨C, γ, hC, hγ, ?_⟩
  intro a B ha hB hshift t E K ht₀ ht₁ hE hK S c hS hc
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd : 0 < ((a : ℝ) / 2) := by positivity
  let P := C * ((a : ℝ)^2 * Real.sqrt a) * (a.factorial : ℝ) *
    R⁻¹ ^ a * Real.exp (-(↑(a - B) : ℝ) * γ)
  let V := (R / ((a : ℝ) / 2)) * K
  have hP : 0 ≤ P := by unfold P; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hmode (l : ℕ) (hl : l ∈ S) :
      Summable (farThetaDerivativeAbs a (a - l) t δ) ∧
        (∑' j, farThetaDerivativeAbs a (a - l) t δ j) ≤
          P * (R / ((a : ℝ) / 2)) ^ l := by
    let h := a - l
    have hlB := hS l hl
    have hl₂ : 2 * l ≤ a := by omega
    have hh : 0 < h := by dsimp [h]; omega
    have hlo : a - B ≤ h := by dsimp [h]; omega
    have hhi : h ≤ a := Nat.sub_le _ _
    have hlo' : (↑(a - B) : ℝ) ≤ h := by exact_mod_cast hlo
    have hhi' : (h : ℝ) ≤ a := by exact_mod_cast hhi
    have hdata : Summable (farThetaDerivativeAbs h h t (δ / 2)) ∧
        (∑' j, farThetaDerivativeAbs h h t (δ / 2) j) ≤
          C * ((h : ℝ)^2 * Real.sqrt h) *
            (h.factorial * R⁻¹ ^ h * Real.exp (-(h : ℝ) * γ)) :=
      hbase hh ht₀ ht₁
    have hdom := farThetaDerivativeAbs_le_shift hh hhi (t := t) (hshift.trans hlo')
    have hs := Summable.of_nonneg_of_le (farThetaDerivativeAbs_nonneg a h t δ) hdom hdata.1
    refine ⟨hs, (hs.tsum_le_tsum hdom hdata.1).trans (hdata.2.trans ?_)⟩
    have hfact := factorial_sub_radius_bound hR ha hl₂
    change (h.factorial : ℝ) * R⁻¹ ^ h ≤ _ at hfact
    have hpow : (h : ℝ)^2 * Real.sqrt h ≤ (a : ℝ)^2 * Real.sqrt a := by
      gcongr
    have hexp : Real.exp (-(h : ℝ) * γ) ≤ Real.exp (-(↑(a - B) : ℝ) * γ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlo') hγ.le)
    calc
      _ = C * ((h : ℝ)^2 * Real.sqrt h) *
          ((h.factorial : ℝ) * R⁻¹ ^ h) * Real.exp (-(h : ℝ) * γ) := by ring
      _ ≤ C * ((a : ℝ)^2 * Real.sqrt a) *
          ((a.factorial : ℝ) * R⁻¹ ^ a * (R / ((a : ℝ) / 2))^l) *
            Real.exp (-(↑(a - B) : ℝ) * γ) := by gcongr
      _ = _ := by dsimp [P]; ring
  refine ⟨fun l hl => (hmode l hl).1, ?_⟩
  have hmajor (l : ℕ) (hl : l ∈ S) :
      |c l| * (∑' j, farThetaDerivativeAbs a (a - l) t δ j) ≤
        (P * E) * (V^l / (l.factorial : ℝ)) := by
    calc
      _ ≤ (E * K^l / (l.factorial : ℝ)) * (P * (R / ((a : ℝ) / 2))^l) :=
        mul_le_mul (hc l hl) (hmode l hl).2
          (tsum_nonneg (farThetaDerivativeAbs_nonneg a (a - l) t δ))
          (by positivity)
      _ = _ := by dsimp [V]; rw [mul_pow]; ring
  have hfin := far_weighted_terms_le_exp (mul_nonneg hP hE) hV S
    (fun l => |c l| * (∑' j, farThetaDerivativeAbs a (a - l) t δ j)) hmajor
  have hVe : V = 2 * R * K / a := by unfold V; field_simp [ha'.ne']
  exact hfin.trans_eq (by rw [hVe, Real.exp_add]; dsimp [P, R]; ring)

/-- Conditional normalized exponential loss in (10.4). The three quantitative
size assumptions are the eventual consequences needed from the cutoff and
from the scales E and K in (7.4). The positive decay rate is uniform in t. -/
theorem exists_far_theta_weighted_sum_le_exp_decay {t₀ t₁ δ : ℝ}
    (ht : t₀ ≤ t₁) (hδ : 0 < δ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {a B : ℕ}, 0 < a → (B : ℝ) ≤ a / 4 →
      (a : ℝ) * Real.exp (-(δ / 2)) ≤ (↑(a - B) : ℝ) →
      ∀ {t E K : ℝ}, t₀ ≤ t → t ≤ t₁ → 0 ≤ E → 0 ≤ K →
      E ≤ Real.exp (η * a / 2) → 2 * (Real.pi / 8) * K / a ≤ η * a / 2 →
      ∀ (S : Finset ℕ) (c : ℕ → ℝ),
      (∀ l ∈ S, l ≤ B) →
      (∀ l ∈ S, |c l| ≤ E * K^l / (l.factorial : ℝ)) →
      (∀ l ∈ S, Summable (farThetaDerivativeAbs a (a - l) t δ)) ∧
      (∑ l ∈ S, |c l| * (∑' j, farThetaDerivativeAbs a (a - l) t δ j)) ≤
        C * ((a : ℝ) * Real.sqrt a) * (a.factorial : ℝ) *
          (Real.pi / 8)⁻¹ ^ a * Real.exp (-η * a) := by
  let R : ℝ := Real.pi / 8
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨C, γ, hC, hγ, hbase⟩ := exists_far_theta_weighted_sum_le ht hδ
  let η := γ / 4
  have hη : 0 < η := by unfold η; positivity
  refine ⟨C * η⁻¹, η, by positivity, hη, ?_⟩
  intro a B ha hB hshift t E K ht₀ ht₁ hE hK hEmax hKmax S c hS hc
  have hB₂' : (↑(2 * B : ℕ) : ℝ) ≤ a := by
    push_cast
    linarith [show (0 : ℝ) ≤ a by positivity]
  have hB₂ : 2 * B ≤ a := by exact_mod_cast hB₂'
  obtain ⟨hs, hb⟩ := hbase ha hB₂ hshift ht₀ ht₁ hE hK S c hS hc
  refine ⟨hs, hb.trans ?_⟩
  let b := -(↑(a - B) : ℝ) * γ + 2 * R * K / a
  change 2 * R * K / a ≤ η * a / 2 at hKmax
  have hγa : -(↑(a - B) : ℝ) * γ ≤ -(3 * η) * a := by
    rw [Nat.cast_sub (by omega : B ≤ a)]
    dsimp [η]
    nlinarith only [mul_le_mul_of_nonneg_right hB hγ.le]
  have hb' : b ≤ -(5 * η * a / 2) := by dsimp [b]; linarith only [hγa, hKmax]
  have hEexp : E * Real.exp b ≤ Real.exp (-(2 * η * a)) := by
    calc
      _ ≤ Real.exp (η * a / 2) * Real.exp (-(5 * η * a / 2)) :=
        mul_le_mul hEmax (Real.exp_le_exp.mpr hb') (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hpoly : (a : ℝ) ≤ η⁻¹ * Real.exp (η * a) := by
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hη]
    linarith only [Real.add_one_le_exp (η * a)]
  let A := (a : ℝ) * Real.sqrt a * (a.factorial : ℝ) * R⁻¹ ^ a
  have hA : 0 ≤ A := by unfold A; positivity
  change C * E * ((a : ℝ)^2 * Real.sqrt a) * (a.factorial : ℝ) * R⁻¹ ^ a *
    Real.exp b ≤ (C * η⁻¹) * ((a : ℝ) * Real.sqrt a) * (a.factorial : ℝ) *
      R⁻¹ ^ a * Real.exp (-η * a)
  have he : Real.exp (η * a) * Real.exp (-(2 * η * a)) = Real.exp (-η * a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (C * A) * ((a : ℝ) * (E * Real.exp b)) := by dsimp [A]; ring
    _ ≤ (C * A) * ((η⁻¹ * Real.exp (η * a)) * Real.exp (-(2 * η * a))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hpoly hEexp (mul_nonneg hE (Real.exp_pos _).le) (by positivity))
        (mul_nonneg hC.le hA)
    _ = _ := by rw [mul_assoc η⁻¹, he]; dsimp [A]; ring


end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exists_far_theta_weighted_sum_le
#print axioms Nuttall.LimitTwo.exists_far_theta_weighted_sum_le_exp_decay
