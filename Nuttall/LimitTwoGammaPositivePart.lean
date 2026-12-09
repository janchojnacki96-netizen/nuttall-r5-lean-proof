import Nuttall.LimitTwoGammaSmallPart
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A direct positive reference interval for the truncated gamma moments.
The lower bound suffices to compare the signed small-Y error without
a probabilistic gamma concentration estimate. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set Filter
open scoped Topology
open scoped BigOperators

theorem polyGammaIntegral_lower_on_double_interval {p : ℕ} (v : Fin p → ℝ)
    {B T : ℝ} (hB : 0 ≤ B) (hT : B < T) (hv : ∀ i, v i ≤ B) (n : ℕ) :
    T^(n+1)*(T-B)^p*Real.exp (-2*T) ≤ polyGammaIntegral B (nodePolynomial v) n := by
  let f (y : ℝ) := y^n * (nodePolynomial v).eval y * Real.exp (-y)
  let c := T^n*(T-B)^p*Real.exp (-2*T)
  have ht : 0 < T := hB.trans_lt hT
  have hsub : Icc T (2*T) ⊆ Ioi B := fun _ h => hT.trans_le h.1
  have hfin : volume (Icc T (2*T)) ≠ ⊤ := by simp [Real.volume_Icc]
  have hi := polyGamma_integrable (nodePolynomial v) n hB
  have hn : ∀ y ∈ Ioi B, 0 ≤ f y := by
    intro y hy
    dsimp [f]
    rw [nodePolynomial_eval]
    exact mul_nonneg (mul_nonneg (pow_nonneg (hB.trans hy.le) _)
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((hv i).trans hy.le))) (Real.exp_pos _).le
  have H (y : ℝ) (hy : y ∈ Icc T (2*T)) : c ≤ f y := by
    have H₁ : T^n ≤ y^n := pow_le_pow_left₀ ht.le hy.1 _
    have H₂ : (T-B)^p ≤ (nodePolynomial v).eval y := by
      rw [nodePolynomial_eval]
      have E : (∏ _i : Fin p, (T-B)) ≤ ∏ i : Fin p, (y-v i) :=
        Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hT.le) (fun i _ =>
          sub_le_sub hy.1 (hv i))
      simpa using E
    have H₃ : Real.exp (-2*T) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith [hy.2])
    have hYn : 0 ≤ y^n := pow_nonneg (ht.le.trans hy.1) _
    have hP : 0 ≤ (nodePolynomial v).eval y := (pow_nonneg (sub_nonneg.mpr hT.le) _).trans H₂
    dsimp [c,f]
    gcongr
  calc
    _ = ∫ _y in Icc T (2*T), c := by
      rw [setIntegral_const, smul_eq_mul]
      change _ = (volume (Icc T (2*T))).toReal * c
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), pow_succ]
      dsimp [c]
      ring
    _ ≤ ∫ y in Icc T (2*T), f y :=
      setIntegral_mono_on (integrableOn_const hfin) (hi.mono_set hsub) measurableSet_Icc H
    _ ≤ _ := setIntegral_mono_set hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hn y hy)
      hsub.eventuallySubset

theorem polyGammaIntegral_pos_of_nodes_le {p : ℕ} (v : Fin p → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i, v i ≤ B) (n : ℕ) :
    0 < polyGammaIntegral B (nodePolynomial v) n := by
  apply lt_of_lt_of_le _ (polyGammaIntegral_lower_on_double_interval v hB
    (show B < B+1 by linarith) hv n)
  have hT : 0 < B+1 := by linarith
  have hS : 0 < B+1-B := by linarith
  positivity

/-- The signed small-Y part is at most half the positive part under
an explicit cutoff. In the intended logarithmic-cutoff regime this
linear sufficient condition is much weaker than the chosen scale. -/
theorem abs_polyGammaSmall_le_half {p : ℕ} (v : Fin p → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hv0 : ∀ i, 0 ≤ v i) (hvB : ∀ i, v i ≤ B)
    (n : ℕ) (hcut : B ≤ ((n+p+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    |polyGammaSmall B (nodePolynomial v) n| ≤ polyGammaIntegral B (nodePolynomial v) n / 2 := by
  let N := n+p+1
  let T : ℝ := N
  let K := T/2 * Real.exp (-2)
  have hN : 1 ≤ N := by dsimp [N]; omega
  have ht : 0 < T := by dsimp [T, N]; positivity
  have he : Real.exp (-2) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  have hBT : B ≤ T/4 := hcut.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_one _))
  have hT : B < T := by linarith
  have hBK : B ≤ K/2 := by dsimp [K,T,N]; linarith only [hcut]
  have hKlower : K^N ≤ polyGammaIntegral B (nodePolynomial v) n := by
    refine le_trans ?_ (polyGammaIntegral_lower_on_double_interval v hB hT hvB n)
    have E : Real.exp (-2)^N = Real.exp (-2*T) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp [T]
      ring
    rw [show K^N = (T/2)^N * Real.exp (-2*T) by dsimp only [K]; rw [mul_pow, E],
      show N = (n+1)+p by dsimp [N]; omega, pow_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
  have htwo : (2:ℝ) ≤ 2^N := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hN
  have hn : (1:ℝ) ≤ n+1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  calc
    _ ≤ B^N/(n+1 : ℝ) := abs_polyGammaSmall_le v hB hv0 hvB n
    _ ≤ B^N := div_le_self (pow_nonneg hB _) hn
    _ ≤ (K/2)^N := pow_le_pow_left₀ hB hBK _
    _ ≤ K^N/2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (pow_nonneg hk _) (by norm_num) htwo
    _ ≤ _ := div_le_div_of_nonneg_right hKlower (by norm_num)

/-- A concrete full-moment form of the inverse gamma ratio (4.3). -/
theorem fullGammaInverseMoment_ratio {p : ℕ} (v : Fin p → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hv0 : ∀ i, 0 ≤ v i) (hvB : ∀ i, v i ≤ B)
    (n : ℕ) (hcut : B ≤ ((n+p+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    0 < polyGammaIntegral 0 (nodePolynomial v) (n+1) ∧
    0 < polyGammaIntegral 0 (nodePolynomial v) n ∧
    polyGammaIntegral 0 (nodePolynomial v) n /
        polyGammaIntegral 0 (nodePolynomial v) (n+1) ≤ 3/(n+1 : ℝ) := by
  have hcut' : B ≤ (((n+1)+p+1 : ℕ):ℝ)/4 * Real.exp (-2) := by
    refine hcut.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    push_cast
    linarith
  apply gammaInverseMoment_ratio_with_errors (Apos := polyGammaIntegral B (nodePolynomial v) (n+1))
    (Hpos := polyGammaIntegral B (nodePolynomial v) n)
    (Aerr := polyGammaSmall B (nodePolynomial v) (n+1)) (Herr := polyGammaSmall B (nodePolynomial v) n)
    (by positivity)
    (polyGammaIntegral_pos_of_nodes_le v hB hvB (n+1))
    (polyGammaIntegral_pos_of_nodes_le v hB hvB n)
  · rw [polyGammaIntegral_split _ _ hB, add_comm]
  · rw [polyGammaIntegral_split _ _ hB, add_comm]
  · exact polyGammaInverseMoment_mul_le v hB hvB n
  · exact abs_polyGammaSmall_le_half v hB hv0 hvB (n+1) hcut'
  · exact abs_polyGammaSmall_le_half v hB hv0 hvB n hcut

/-- The factor left by the last node differs from its value at zero
by at most a fraction 3B/L on the entire cut-off cube. -/
theorem fullGamma_snoc_sandwich {p : ℕ} (v : Fin p → ℝ)
    {B u : ℝ} (hB : 0 ≤ B) (hu : 0 ≤ u) (huB : u ≤ B)
    (hv0 : ∀ i, 0 ≤ v i) (hvB : ∀ i, v i ≤ B) (n : ℕ)
    (hcut : B ≤ ((n+p+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    let A := polyGammaIntegral 0 (nodePolynomial v) (n+1)
    A*(1-3*B/(n+1 : ℝ)) ≤ polyGammaIntegral 0 (nodePolynomial (Fin.snoc v u)) n ∧
      polyGammaIntegral 0 (nodePolynomial (Fin.snoc v u)) n ≤ A := by
  dsimp only
  obtain ⟨hA,hH,hR⟩ := fullGammaInverseMoment_ratio v hB hv0 hvB n hcut
  rw [polyGammaIntegral_snoc_affine v u le_rfl]
  refine ⟨?_, by linarith [mul_nonneg hu hH.le]⟩
  let A := polyGammaIntegral 0 (nodePolynomial v) (n+1)
  let H := polyGammaIntegral 0 (nodePolynomial v) n
  have E : H ≤ (3/(n+1 : ℝ))*A := (div_le_iff₀ hA).mp hR
  change A*(1-3*B/(n+1 : ℝ)) ≤ A-u*H
  have E₁ : u*H ≤ B*H := mul_le_mul_of_nonneg_right huB hH.le
  have E₂ : B*H ≤ B*((3/(n+1 : ℝ))*A) := mul_le_mul_of_nonneg_left E hB
  have E₃ : A*(1-3*B/(n+1 : ℝ)) = A-B*((3/(n+1 : ℝ))*A) := by ring
  rw [E₃]
  linarith

/-- Logarithmic cutoffs eventually satisfy the explicit linear
condition in the full inverse gamma ratio. -/
theorem logarithmic_gamma_cutoff_eventually (C : ℝ) :
    ∀ᶠ m : ℝ in atTop, ∀ B ≤ C * Real.log m, B ≤ m/4 * Real.exp (-2) := by
  have H := Real.isLittleO_log_id_atTop.const_mul_left C
  have E := H.def (c := Real.exp (-2)/4) (by positivity)
  filter_upwards [E, eventually_ge_atTop (0:ℝ)] with m hm hm0
  intro B hB
  apply hB.trans
  change |C * Real.log m| ≤ (Real.exp (-2)/4) * |m| at hm
  rw [abs_of_nonneg hm0] at hm
  linarith [le_abs_self (C * Real.log m)]

#print axioms logarithmic_gamma_cutoff_eventually
#print axioms fullGamma_snoc_sandwich
#print axioms fullGammaInverseMoment_ratio
#print axioms polyGammaIntegral_lower_on_double_interval
#print axioms polyGammaIntegral_pos_of_nodes_le
end Nuttall.LimitTwo
