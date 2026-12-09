import Nuttall.LimitTwoJacobiAxis

/-! Actual inverse-symbol envelope off a fixed scaled disk about zero.
This is the subexponential factor used on the full bent contour. -/
namespace Nuttall.LimitTwo

open Complex Filter Set
open scoped Topology

/-- The full frozen physical inverse symbol is exp(o(a)) uniformly
in scaled spectral position bounded away from zero and compact time. -/
theorem eventually_frozenThetaInverseSymbol_exp_small_of_RR (T b ε : ℝ)
    (hb : 0<b) (hε : 0<ε) :
    ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T, ∀ z : ℂ, b≤‖z‖ →
          let a := criticalWindowRadius q
          ‖frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*z)‖ ≤
            Real.exp (ε*(a:ℝ)) := by
  let D := 32*modeCofactorShapeConst/b
  have hK₀ : 0 < modeCofactorShapeConst := zero_lt_one.trans_le (le_max_left ..)
  have hD : 0<D := by unfold D; positivity
  have hQ := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hQ
  have H0 : Tendsto (fun q : ℕ => (Real.log (q:ℝ))^2/(q:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hQ
  have H1 : Tendsto (fun q : ℕ => Real.log (Real.log (q:ℝ))/Real.log (q:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  filter_upwards [thetaBorderVector_7_4_eventually_compact_of_RR T, eventually_criticalFloor_bounds,
    (tendsto_order.1 H0).2 (ε/12) (by positivity),
    (tendsto_order.1 H1).2 (ε/(2*D)) (by positivity)]
    with q HQ HF hsmall0 hsmall1 r hr hRR t ht z hz a
  let L : ℝ := Real.log (q:ℝ)
  let S : ℝ := criticalLogScale q
  let K : ℝ := 2*thetaColumnScale q
  let E : ℝ := thetaBorderAmplitude q
  obtain ⟨hL₁,hS₁,ha₁,hqa,hfloor⟩ := HF
  have hL₀ : 0<L := zero_lt_one.trans_le hL₁
  have ha : 0<(a:ℝ) := by exact_mod_cast (show 0<a from zero_lt_one.trans_le ha₁)
  have hq : 0<(q:ℝ) := (mul_pos ha (zero_lt_one.trans_le hS₁)).trans_le hfloor
  have Hs : S^2=Real.log L := Real.sq_sqrt (Real.log_nonneg hL₁)
  have hSL : S≤L := by
    have H : S≤Real.log L := by
      rw [← Hs]
      nlinarith only [mul_nonneg (zero_le_one.trans hS₁) (sub_nonneg.mpr hS₁)]
    exact H.trans (by linarith only [Real.log_le_sub_one_of_pos hL₀])
  have hRa : (q:ℝ)/(a:ℝ)≤2*S := (div_le_iff₀ ha).mpr (by linarith only [hqa])
  have hLa : L/(a:ℝ)≤2*(L^2/(q:ℝ)) := calc
    _ = L*((q:ℝ)/(a:ℝ))/(q:ℝ) := by field_simp
    _ ≤ L*(2*S)/(q:ℝ) := by gcongr
    _ ≤ L*(2*L)/(q:ℝ) := by gcongr
    _ = _ := by ring
  have hRa₂ : ((q:ℝ)/(a:ℝ))^2≤4*Real.log L := by
    exact (pow_le_pow_left₀ (by positivity) hRa 2).trans_eq (by rw [← Hs]; ring)
  have hK : 0≤K := by unfold K thetaColumnScale; positivity
  have hE : 0<E := zero_lt_one.trans_le HQ.1
  have hAz : 0<‖(a:ℂ)*z‖ := by
    rw [norm_mul,Complex.norm_natCast]
    exact mul_pos ha (hb.trans_le hz)
  have hAzB : (a:ℝ)*b≤‖(a:ℂ)*z‖ := by
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hz ha.le
  have hInv : ‖((a:ℂ)*z)⁻¹‖ ≤ ((a:ℝ)*b)⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ hAz (mul_pos ha hb)).mpr hAzB
  have H := frozenThetaInverseSymbol_norm_le_exp hE.le hK
    (thetaDifferentialCoefficient_factorial_bound_of_border HQ.1 hK (HQ.2.2 r hr hRR t ht))
      ((a:ℂ)*z)
  apply H.trans
  rw [← Real.exp_log hE,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ ha).mp
  apply le_of_lt
  have hLog : Real.log E≤3*L :=
    (Real.log_le_log hE HQ.2.1).trans_eq (by rw [Real.log_pow]; rfl)
  calc
    _ ≤ (3*L+K*((a:ℝ)*b)⁻¹)/(a:ℝ) := div_le_div_of_nonneg_right
      (add_le_add hLog (mul_le_mul_of_nonneg_left hInv hK)) ha.le
    _ = 3*(L/(a:ℝ))+(8*modeCofactorShapeConst/b)*((((q:ℝ)/(a:ℝ))^2)/L) := by
      unfold K thetaColumnScale L
      ring
    _ ≤ 3*(2*(L^2/(q:ℝ)))+(8*modeCofactorShapeConst/b)*((4*Real.log L)/L) := by gcongr
    _ = 6*(L^2/(q:ℝ))+D*(Real.log L/L) := by unfold D; ring
    _ < ε := by
      change L^2/(q:ℝ)<ε/12 at hsmall0
      change Real.log L/L<ε/(2*D) at hsmall1
      have HH := (lt_div_iff₀ (mul_pos (by norm_num) hD)).mp hsmall1
      linarith only [hsmall0,HH]


/-- The axial normalization of the actual symbol is bounded below by
exp(-o(a)); it cannot erase a fixed exponential contour loss. -/
theorem eventually_frozenThetaInverseSymbol_axis_exp_lower_of_RR (T v ε : ℝ)
    (hv : 0<v) (hε : 0<ε) :
    ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T,
          let a := criticalWindowRadius q
          Real.exp (-ε*(a:ℝ)) ≤
            ‖frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*((v:ℂ)*Complex.I))‖ := by
  obtain ⟨C,hC,H⟩ := eventually_thetaMellinSymbol_axis_modulus_of_RR T v hv
  let K : ℝ := 16*C/v
  have hK : 0<K := by unfold K; positivity
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have H1 : Tendsto (fun q : ℕ => Real.log (Real.log (q:ℝ))/Real.log (q:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  filter_upwards [H,eventually_criticalFloor_bounds,(tendsto_order.1 H1).2 (ε/K) (by positivity)]
    with q HQ HF hRate r hr hRR t ht a
  let L := Real.log (q:ℝ)
  let S := criticalLogScale q
  obtain ⟨hL₁,hS₁,ha₁,hqa,_⟩ := HF
  have hL₀ : 0<L := zero_lt_one.trans_le hL₁
  have ha : 0<(a:ℝ) := by exact_mod_cast (show 0<a from zero_lt_one.trans_le ha₁)
  have hRat : (q:ℝ)/(a:ℝ)≤2*S := (div_le_iff₀ ha).mpr (by linarith only [hqa])
  have hS : S^2=Real.log L := Real.sq_sqrt (Real.log_nonneg hL₁)
  have hRat₂ : ((q:ℝ)/(a:ℝ))^2≤4*Real.log L :=
    (pow_le_pow_left₀ (by positivity) hRat 2).trans_eq (by rw [← hS]; ring)
  have hB : (q:ℝ)*(4*(C*(q:ℝ)/L)/((a:ℝ)*v))≤ε*(a:ℝ) := by
    apply (div_le_iff₀ ha).mp
    calc
      _ = (4*C/v)*(((q:ℝ)/(a:ℝ))^2/L) := by ring
      _ ≤ (4*C/v)*((4*Real.log L)/L) := by gcongr
      _ = (Real.log L/L)*K := by unfold K; ring
      _ ≤ ε := (le_div_iff₀ hK).mp (le_of_lt hRate)
  have HAxis := (HQ r hr hRR t ht).1
  change Real.exp (-(q:ℝ)*(4*(C*(q:ℝ)/L)/((a:ℝ)*v))) ≤
    ‖frozenThetaInverseSymbol (Finset.range (q+1)) q t ((((a:ℝ)*v:ℝ):ℂ)*Complex.I)‖ at HAxis
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc] at HAxis
  exact (Real.exp_le_exp.mpr (by linarith only [hB])).trans HAxis

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_frozenThetaInverseSymbol_exp_small_of_RR
#print axioms Nuttall.LimitTwo.eventually_frozenThetaInverseSymbol_axis_exp_lower_of_RR
