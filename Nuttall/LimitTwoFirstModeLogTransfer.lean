import Nuttall.LimitTwoFirstModeSignedPart
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Transfer from the positive gamma part to the full gamma moment.
The error is explicit, rather than silently dropping the signed part. -/
namespace Nuttall.LimitTwo
open Filter

private theorem abs_log_sub_le_of_half {a b : ℝ} (hb : 0 < b)
    (h : |a-b| ≤ b/2) : |Real.log a-Real.log b| ≤ 2*(|a-b|/b) := by
  have ha : 0 < a := by linarith [(abs_le.mp h).1]
  have log_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      Real.log y - Real.log x ≤ (y-x)/x := by
    rw [← Real.log_div hy.ne' hx.ne', sub_div, div_self hx.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy hx)
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact (log_diff hb ha).trans (by linarith [div_nonneg (sub_nonneg.mpr hba) hb.le])
  · rw [abs_sub_comm a b, abs_sub_comm (Real.log a) (Real.log b),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    have hba : b/2 ≤ a := by linarith [(abs_le.mp h).1]
    calc
      _ ≤ (b-a)/a := log_diff ha hb
      _ ≤ (b-a)/(b/2) := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity) hba
      _ = _ := by ring

/-- Error majorant after dividing the signed small-Y mass by the
explicit positive mass on [T,2T]. -/
noncomputable def firstModeRelativeError (n k : ℕ) (u : ℝ) : ℝ :=
  let T : ℝ := ((n+k+1 : ℕ):ℝ)
  u^(n+k+1)/((n+1 : ℝ)*(T^(n+1)*(T-u)^k*Real.exp (-2*T)))

theorem firstModeFullIntegral_log_error (n k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hcut : u ≤ ((n+k+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    |Real.log (firstModeFullIntegral n k u)-Real.log (firstModePositiveIntegral n k u)| ≤
      2*firstModeRelativeError n k u := by
  let T : ℝ := ((n+k+1 : ℕ):ℝ)
  let N := ((n+k).factorial:ℝ)
  let M := T^(n+1)*(T-u)^k*Real.exp (-2*T)
  have ht : 0 < T := by dsimp [T]; positivity
  have huT : u < T := by
    have H := hcut.trans (mul_le_mul_of_nonneg_left
      (show Real.exp (-2) ≤ 1 by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num))
      (show 0 ≤ T/4 by positivity))
    change u ≤ T/4*1 at H
    linarith
  have hM : 0 < M := by dsimp [M]; exact mul_pos (mul_pos (pow_pos ht _) (pow_pos (sub_pos.mpr huT) _)) (Real.exp_pos _)
  have hN : 0 < N := by dsimp [N]; positivity
  have hP : M/N ≤ firstModePositiveIntegral n k u := by
    rw [firstModePositiveIntegral_eq_polyGamma]
    exact div_le_div_of_nonneg_right
      (polyGammaIntegral_lower_on_double_interval (fun _ : Fin k => u) hu huT (fun _ => le_rfl) n) hN.le
  have H := abs_log_sub_le_of_half (firstModePositiveIntegral_pos n k hu)
    (firstModeFullIntegral_error_le_half n k hu hcut)
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ (u^(n+k+1)/((n+1 : ℝ)*N))/firstModePositiveIntegral n k u :=
      div_le_div_of_nonneg_right (abs_firstModeFullIntegral_sub_positive_le n k hu)
        (firstModePositiveIntegral_pos n k hu).le
    _ ≤ (u^(n+k+1)/((n+1 : ℝ)*N))/(M/N) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos hM hN) hP
    _ = _ := by
      change _ = u^(n+k+1)/((n+1 : ℝ)*M)
      have h : (0:ℝ) < n+1 := by positivity
      field_simp [h.ne', hN.ne', hM.ne']

/-- The full-integral version of (5.4) with explicit signed-part
errors. In particular no nonnegative second difference is claimed
for the full integral without the error allowance. -/
theorem firstModeFullIntegral_log_differences (n k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (huN : u ≤ (n+1 : ℝ)/2) (hcut : u ≤ ((n+k+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    let F (i : ℕ) := Real.log (firstModeFullIntegral n i u)
    let e (i : ℕ) := firstModeRelativeError n i u
    let E := 2*(e k+2*e (k+1)+e (k+2))
    |F (k+1)-F k| ≤ 2*u/(n+1 : ℝ) + 2*(e k+e (k+1)) ∧
      -E ≤ (F (k+2)-F (k+1))-(F (k+1)-F k) ∧
      (F (k+2)-F (k+1))-(F (k+1)-F k) ≤ 6*u/(n+1 : ℝ)^2 + E := by
  dsimp only
  have hc' (i : ℕ) (hi : k ≤ i) : u ≤ ((n+i+1 : ℕ):ℝ)/4 * Real.exp (-2) := by
    refine hcut.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show n+k+1 ≤ n+i+1 by omega)) (by norm_num)
  have ⟨hl₀, hu₀⟩ := abs_le.mp (firstModeFullIntegral_log_error n k hu hcut)
  have ⟨hl₁, hu₁⟩ := abs_le.mp (firstModeFullIntegral_log_error n (k+1) hu (hc' _ (by omega)))
  have ⟨hl₂, hu₂⟩ := abs_le.mp (firstModeFullIntegral_log_error n (k+2) hu (hc' _ (by omega)))
  have ⟨hP₁,hP₂,hP₃⟩ := firstModePositiveIntegral_log_differences n k hu huN
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hP₁
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith only [hl₁, hu₀, hd₁]
  · linarith only [hu₁, hl₀, hd₂]
  · linarith only [hl₂, hu₁, hl₀, hP₂]
  · linarith only [hu₂, hl₁, hu₀, hP₃]

/-- A simpler geometric envelope for the explicit relative error. -/
theorem firstModeRelativeError_le_power (n k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (huT : u ≤ ((n+k+1 : ℕ):ℝ)/2) :
    firstModeRelativeError n k u ≤
      (2*Real.exp 2*u/((n+k+1 : ℕ):ℝ))^(n+k+1) := by
  let N := n+k+1
  let T : ℝ := N
  let K := T/2*Real.exp (-2)
  let M := T^(n+1)*(T-u)^k*Real.exp (-2*T)
  have ht : 0 < T := by dsimp [T,N]; positivity
  have hk : 0 < K := by dsimp [K]; positivity
  have htu : 0 < T-u := by change u ≤ T/2 at huT; linarith
  have hm : 0 < M := by dsimp [M]; positivity
  have E : Real.exp (-2)^N = Real.exp (-2*T) := by rw [← Real.exp_nat_mul]; congr 1; dsimp [T]; ring
  have H : K^N ≤ M := by
    calc
      _ = (T/2)^N*Real.exp (-2*T) := by dsimp only [K]; rw [mul_pow, E]
      _ = ((T/2)^(n+1)*(T/2)^k)*Real.exp (-2*T) := by
        rw [show N = (n+1)+k by dsimp [N]; omega, pow_add]
      _ ≤ _ := by
        dsimp only [M]
        have h1 : (T/2)^(n+1) ≤ T^(n+1) := pow_le_pow_left₀ (by positivity) (by linarith) _
        have h2 : (T/2)^k ≤ (T-u)^k := pow_le_pow_left₀ (by positivity) (by
          change u ≤ T/2 at huT
          linarith) _
        gcongr
  have H' : M ≤ (n+1 : ℝ)*M := by
    have Hn : (1:ℝ) ≤ n+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    simpa using mul_le_mul_of_nonneg_right Hn hm.le
  change u^N/((n+1 : ℝ)*M) ≤ (2*Real.exp 2*u/T)^N
  calc
    _ ≤ u^N/K^N := div_le_div_of_nonneg_left (pow_nonneg hu _) (pow_pos hk _) (H.trans H')
    _ = _ := by
      rw [← div_pow]
      congr 1
      dsimp [K]
      rw [Real.exp_neg]
      field_simp [ht.ne', (Real.exp_pos 2).ne']

/-- At square-root scale the error is bounded by the promised
superexponential envelope exp(-N log N / 2), with N=L+k. -/
theorem firstModeRelativeError_le_superexp (n k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (huT : u ≤ ((n+k+1 : ℕ):ℝ)/2)
    (hsmall : u ≤ Real.sqrt ((n+k+1 : ℕ):ℝ)/(2*Real.exp 2)) :
    firstModeRelativeError n k u ≤
      Real.exp (-(((n+k+1 : ℕ):ℝ)/2)*Real.log ((n+k+1 : ℕ):ℝ)) := by
  let N := n+k+1
  let T : ℝ := N
  have ht : 0 < T := by dsimp [T,N]; positivity
  have hsq : 0 < Real.sqrt T := Real.sqrt_pos.mpr ht
  have ha : 2*Real.exp 2*u ≤ Real.sqrt T := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hsmall
  refine (firstModeRelativeError_le_power n k hu huT).trans ?_
  change (2*Real.exp 2*u/T)^N ≤ Real.exp (-(T/2)*Real.log T)
  calc
    _ ≤ (Real.sqrt T/T)^N := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right ha ht.le) _
    _ = (Real.sqrt T)⁻¹^N := by
      congr 1
      have K := Real.sq_sqrt ht.le
      field_simp [hsq.ne', ht.ne']
      nlinarith
    _ = _ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, ← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1
      dsimp [T]
      ring

/-- The sufficient square-root constraint holds eventually for
any fixed logarithmic window. -/
theorem firstMode_log_window_below_sqrt_eventually (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ u ≤ C*Real.log T, u ≤ Real.sqrt T/(2*Real.exp 2) := by
  have H := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).const_mul_left C
  have E := H.def (c := (2*Real.exp 2)⁻¹) (by positivity)
  filter_upwards [E, eventually_ge_atTop (0:ℝ)] with T ht hT
  intro u hu
  refine hu.trans ((le_abs_self _).trans ?_)
  change |C*Real.log T| ≤ (2*Real.exp 2)⁻¹ * |T^(1/2 : ℝ)| at ht
  rw [← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _), ← div_eq_inv_mul] at ht
  exact ht

#print axioms firstMode_log_window_below_sqrt_eventually
#print axioms firstModeRelativeError_le_superexp
#print axioms firstModeFullIntegral_log_differences
#print axioms firstModeFullIntegral_log_error
end Nuttall.LimitTwo
