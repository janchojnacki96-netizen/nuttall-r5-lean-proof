import Nuttall.LimitTwoThetaActualFarModes
import Nuttall.LimitTwoIntegratedThetaBound
import Nuttall.LimitTwoIntegratedScales

/-! The actual positive-integration part of (7.1) and its bound in
(10.1), with the index k=l-a and no differentiation of coefficients. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped Topology BigOperators

noncomputable def thetaIntegratedCoefficient (q a : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  -((-1 : ℝ)^a) * ((-1 : ℝ)^(a+k+1) * thetaDifferentialCoefficient q t (a+k))

theorem abs_thetaIntegratedCoefficient (q a : ℕ) (t : ℝ) (k : ℕ) :
    |thetaIntegratedCoefficient q a t k| = |thetaDifferentialCoefficient q t (a+k)| := by
  simp [thetaIntegratedCoefficient, abs_mul, abs_pow]

/-- An exact reindex-free equality with the integrated terms in
the critical family decomposition. In particular l=a belongs
to the differential part, since only k>0 is integrated. -/
theorem thetaIntegratedCoefficient_apply {q a k : ℕ} {t : ℝ}
    (hk : 0 < k) (h : a+k ≤ q) :
    thetaIntegratedCoefficient q a t k * psi k t =
      -(borderVector (thetaMoment t) q ⟨a+k-1, by omega⟩ *
        iteratedDeriv a (psi (a+k)) t) := by
  rw [iteratedDeriv_psi (by omega), Nat.add_sub_cancel_left]
  unfold thetaIntegratedCoefficient thetaDifferentialCoefficient
  rw [dite_eq_right (by omega), dite_eq_left h]
  have H : ((-1 : ℝ)^(a+k+1))*((-1 : ℝ)^(a+k+1)) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (((-1 : ℝ)^(a+k+1))*((-1 : ℝ)^(a+k+1))) *
        (-(borderVector (thetaMoment t) q ⟨a+k-1,by omega⟩*((-1 : ℝ)^a*psi k t))) := by ring
    _ = _ := by rw [H, one_mul]

/-- The sum of the absolute values of all the actual integrated
correction terms, at k=1,...,q-a (empty when q≤a). -/
noncomputable def thetaIntegratedCorrectionAbs (q a : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (q-a), |thetaIntegratedCoefficient q a t k * psi k t|

/-- The first bound in (10.1), now for the actual correction and
not a freely chosen coefficient sequence. It also holds at general
integration cut indices a; no asymptotic relation to q is used here. -/
theorem thetaIntegratedCorrectionAbs_le_eventually_of_RR (T : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ r : ℕ, q+1 < r → reverseSignRegular (psi (2*q)) r →
      ∀ t ∈ Ioc (0:ℝ) T, ∀ a : ℕ,
      let E := thetaBorderAmplitude q
      let K := 2*thetaColumnScale q
      thetaIntegratedCorrectionAbs q a t ≤
        64*E*K^a/(a.factorial:ℝ)*Real.exp (2*Real.sqrt (K*Real.log q)) := by
  have hqTop : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hxTop := Real.tendsto_log_atTop.comp hqTop
  filter_upwards [thetaBorderVector_7_4_eventually_compact_of_RR T,
    hxTop.eventually (eventually_ge_atTop (1:ℝ))] with q hQ hl r hr hRR t ht a
  intro E K
  have hl' : 1 ≤ Real.log q := hl
  have hShape : 0 < modeCofactorShapeConst := zero_lt_one.trans_le (le_max_left ..)
  have hK : 0 ≤ K := by
    have hx : 0 < Real.log q := zero_lt_one.trans_le hl'
    unfold K thetaColumnScale
    positivity
  have hE : 1 ≤ E := hQ.1
  unfold thetaIntegratedCorrectionAbs
  apply integrated_theta_terms_le_exp (zero_le_one.trans hE) hK a q _ ht.1.le hl'
  · intro k hk
    have H := Finset.mem_Icc.mp hk
    exact ⟨by omega,by omega⟩
  · intro k _
    rw [abs_thetaIntegratedCoefficient]
    exact thetaDifferentialCoefficient_factorial_bound_of_border
      hE hK (hQ.2.2 r hr hRR t ht) (a+k)

/-- Actual (10.1) at the critical sampled derivative orders. This
bounds the sum of absolute integrated terms, so also bounds any
signed sum of those terms. The RR assumption is exactly that of (7.4). -/
theorem thetaIntegratedCorrectionAbs_superexp_eventually_of_RR (T : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ r : ℕ, q+1 < r → reverseSignRegular (psi (2*q)) r →
      ∀ t ∈ Ioc (0:ℝ) T,
      let a := criticalWindowRadius q
      thetaIntegratedCorrectionAbs q a t ≤
        criticalDerivativeAmplitude a * Real.exp (-(q:ℝ)*criticalLogScale q/8) := by
  have hShape : 0 < modeCofactorShapeConst := zero_lt_one.trans_le (le_max_left ..)
  filter_upwards [thetaIntegratedCorrectionAbs_le_eventually_of_RR T,
    thetaBorderVector_7_4_eventually_compact_of_RR T,
    eventually_integrated_envelope_superexp (show 0 < 8*modeCofactorShapeConst by positivity),
    eventually_criticalFloor_bounds] with q H h7 hSc hF
  intro r hr hRR t ht a
  let K := 2*thetaColumnScale q
  have hL : 0 < Real.log q := zero_lt_one.trans_le hF.1
  have hK : 0 ≤ K := by
    unfold K thetaColumnScale
    positivity
  have E : K=8*modeCofactorShapeConst*(q:ℝ)^2/Real.log q := by
    unfold K thetaColumnScale
    ring
  refine (H r hr hRR t ht a).trans ?_
  calc
    _ ≤ 64*(q:ℝ)^3*K^a/(a.factorial:ℝ)*Real.exp (2*Real.sqrt (K*Real.log q)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7.2.1 (by norm_num))
          (by positivity)) (by positivity)) (by positivity)
    _ ≤ _ := by rw [E]; exact hSc

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.thetaIntegratedCoefficient_apply
#print axioms Nuttall.LimitTwo.thetaIntegratedCorrectionAbs_le_eventually_of_RR

#print axioms Nuttall.LimitTwo.thetaIntegratedCorrectionAbs_superexp_eventually_of_RR
