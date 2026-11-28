import Nuttall.PhiOscillationSaddleCurvature
import Nuttall.PhiOscillationCoefficients
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp

namespace Nuttall

open Complex Metric
open scoped BigOperators

private theorem norm_tsum_tail_le_of_geometric {u : ℕ → ℂ} {z : ℂ} {M r : ℝ}
    (hs : HasSum u z) (hM : 0 ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hu : ∀ n, ‖u n‖ ≤ M*r^n) :
    ‖z-(u 0+u 1+u 2)‖ ≤ 2*M*r^3 := by
  have hlt : r < 1 := by linarith
  have hsum := hs.summable.sum_add_tsum_nat_add 3
  rw [hs.tsum_eq] at hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  have heq : z-(u 0+u 1+u 2) = ∑' n : ℕ, u (n+3) := by
    rw [← hsum, add_sub_cancel_left]
  rw [heq]
  have hgeo := (summable_geometric_of_lt_one hr hlt).mul_left (M*r^3)
  have hdom (n : ℕ) : ‖u (n+3)‖ ≤ (M*r^3)*r^n := by
    simpa only [pow_add, mul_left_comm, mul_comm, mul_assoc] using hu (n+3)
  have habs : Summable (fun n : ℕ => ‖u (n+3)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hgeo
  calc
    _ ≤ ∑' n : ℕ, ‖u (n+3)‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' n : ℕ, (M*r^3)*r^n := habs.tsum_le_tsum hdom hgeo
    _ = (M*r^3)*(1-r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr hlt]
    _ ≤ (M*r^3)*2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← one_div]
      exact (div_le_iff₀ (by linarith)).2 (by linarith)
    _ = 2*M*r^3 := by ring

/-- The Cauchy bound on a unit circle controls the quadratic Taylor error
uniformly for displacements of norm at most one half. -/
theorem norm_sub_quadratic_le_of_unit_circle_bound {f : ℂ → ℂ} {M : ℝ}
    (hd : Differentiable ℂ f) (hM : 0 ≤ M)
    (hB : ∀ θ : ℝ, ‖f (circleMap 0 1 θ)‖ ≤ M)
    {v : ℂ} (hv : ‖v‖ ≤ 1/2) :
    ‖f v-(f 0+deriv f 0*v+(deriv (deriv f) 0)*v^2/2)‖ ≤ 2*M*‖v‖^3 := by
  let p := cauchyPowerSeries f 0 1
  have hp : HasFPowerSeriesOnBall f p 0 ⊤ := hd.hasFPowerSeriesOnBall 0 (R := 1) (by norm_num)
  let u (n : ℕ) := p n (fun _ => v)
  have hs : HasSum u (f v) := by
    have hmem : v ∈ eball (0:ℂ) ⊤ := by simp
    simpa only [u, zero_add] using hp.hasSum hmem
  have hpM (n : ℕ) : ‖p n‖ ≤ M := by
    have h := norm_cauchyPowerSeries_le f 0 1 n
    simp only [p, abs_one, inv_one, one_pow, mul_one] at h ⊢
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 2*Real.pi) (f := fun θ => ‖f (circleMap 0 1 θ)‖) (fun θ _ => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB θ)
    have hπ : 0 < 2*Real.pi := by positivity
    rw [sub_zero, abs_of_pos hπ] at hi
    refine h.trans ((mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hi))
      (by positivity)).trans_eq ?_)
    field_simp
  have hu (n : ℕ) : ‖u n‖ ≤ M*‖v‖^n := by
    calc
      _ ≤ ‖p n‖ * ∏ _ : Fin n, ‖v‖ := (p n).le_opNorm _
      _ ≤ _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_right (hpM n) (pow_nonneg (norm_nonneg v) n)
  have h := norm_tsum_tail_le_of_geometric hs hM (norm_nonneg _) hv hu
  have he (n : ℕ) : (n.factorial:ℂ)*u n = v^n*iteratedDeriv n f 0 := by
    have h' := hp.factorial_smul v n
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h'
    simpa only [u, nsmul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h'
  have h₀ : u 0 = f 0 := by simpa using he 0
  have h₁ : u 1 = deriv f 0*v := by simpa [mul_comm] using he 1
  have h₂ : u 2 = (deriv (deriv f) 0)*v^2/2 := by
    apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).2
    simpa [Nat.factorial, iteratedDeriv_succ, mul_comm] using he 2
  simpa only [h₀, h₁, h₂] using h

/-- Uniform cubic remainder in the angular phase with a bound depending
only on bounds for the saddle parameters. No choice of their local branch
enters the bound. -/
theorem phiOscillationSaddle_uniform_local_quadratic {a w v : ℂ} {A W : ℝ}
    (ha : ‖a‖ ≤ A) (hw : ‖w‖ ≤ W) (hv : ‖v‖ ≤ 1/2) (hs : a*w*exp w = -1) :
    ‖phiOscillationAngularPhase a w v -
      (phiOscillationAngularPhase a w 0-(1+w)*v^2/2)‖ ≤
        2*(A*Real.exp (W*Real.exp 1)+1)*‖v‖^3 := by
  have hA := (norm_nonneg a).trans ha
  have hW := (norm_nonneg w).trans hw
  let f := phiOscillationAngularPhase a w
  have hd : Differentiable ℂ f := by
    unfold f phiOscillationAngularPhase
    fun_prop
  have hB (θ : ℝ) : ‖f (circleMap 0 1 θ)‖ ≤ A*Real.exp (W*Real.exp 1)+1 := by
    let z := circleMap 0 1 θ
    have hz : ‖z‖ = 1 := by simp [z, norm_circleMap_zero]
    have hr : ‖exp (I*z)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp, Complex.mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
      exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ((abs_im_le_norm z).trans_eq hz)).1])
    have hz' : ‖w*exp (I*z)‖ ≤ W*Real.exp 1 := by
      rw [norm_mul]
      exact mul_le_mul hw hr (norm_nonneg _) hW
    have he : ‖exp (w*exp (I*z))‖ ≤ Real.exp (W*Real.exp 1) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_re_le_norm _).trans hz'))
    change ‖-a*exp (w*exp (I*z))-I*z‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_neg, norm_mul, norm_I, one_mul, hz]
    exact add_le_add (mul_le_mul ha he (norm_nonneg _) hA) le_rfl
  have herr := norm_sub_quadratic_le_of_unit_circle_bound hd (by positivity) hB hv
  obtain ⟨h₁,h₂⟩ := phiOscillationAngularPhase_derivatives_at_saddle hs
  dsimp only [f] at herr
  simpa only [h₁, h₂, zero_mul, add_zero, neg_mul, neg_div, sub_eq_add_neg] using herr

/-- Compact portions of the critical disc that exclude the two saddle
points have a strict uniform positive gap in the real exponential. -/
theorem exists_phiOscillation_uniform_gap_on_compact {K : Set ℂ}
    (hK : IsCompact K)
    (hdisk : ∀ w ∈ K, ‖w‖ ≤ Real.pi/2)
    (havoid : ∀ w ∈ K, ¬(w.re = 0 ∧ (w.im = -(Real.pi/2) ∨ w.im = Real.pi/2))) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ K, c ≤ (exp w).re := by
  by_cases hn : K.Nonempty
  · have hc : Continuous (fun w : ℂ => (exp w).re) := continuous_re.comp continuous_exp
    obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hn hc.continuousOn
    obtain ⟨hge, hzero⟩ := phiOscillation_exp_re_nonneg_and_zeros (hdisk w hw)
    have hp : 0 < (exp w).re := lt_of_le_of_ne hge fun h =>
      havoid w hw (hzero.mp h.symm)
    exact ⟨(exp w).re, hp, fun z hz => hmin hz⟩
  · exact ⟨1, by norm_num, fun w hw => (hn ⟨w, hw⟩).elim⟩

#print axioms norm_sub_quadratic_le_of_unit_circle_bound
#print axioms phiOscillationSaddle_uniform_local_quadratic
#print axioms exists_phiOscillation_uniform_gap_on_compact

end Nuttall
