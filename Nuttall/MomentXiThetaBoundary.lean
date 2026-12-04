import Nuttall.MomentXiThetaParts
import Nuttall.MomentXiGaussianEnvelope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Nuttall

open Filter MeasureTheory Set
open scoped Topology

private theorem xi_cosh_abs_le (x : ℝ) : |Real.cosh x| ≤ Real.exp |x| := by
  have H₁ := Real.exp_le_exp.mpr (le_abs_self x)
  have H₂ := Real.exp_le_exp.mpr (neg_le_abs x)
  rw [Real.cosh_eq,abs_of_nonneg (by positivity)]
  linarith only [H₁,H₂]

private theorem xi_sinh_abs_le (x : ℝ) : |Real.sinh x| ≤ Real.exp |x| := by
  have H₁ := Real.exp_le_exp.mpr (le_abs_self x)
  have H₂ := Real.exp_le_exp.mpr (neg_le_abs x)
  rw [Real.sinh_eq]
  apply abs_le.mpr
  constructor <;> linarith only [H₁,H₂,Real.exp_pos x,Real.exp_pos (-x)]

/-- Eventual comparison with one integrable exponential suffices
for integrability and a vanishing boundary when the function is continuous. -/
theorem momentXi_integrable_and_tendsto_of_tail_le {f : ℝ → ℝ} {M : ℝ}
    (hf : Continuous f) (h : ∀ᶠ t:ℝ in atTop, ‖f t‖≤M*Real.exp (-t)) :
    IntegrableOn f (Ioi 0) ∧ Tendsto f atTop (𝓝 0) := by
  have hu : Tendsto (fun t:ℝ => M*Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul M
  refine ⟨?_,squeeze_zero_norm' h hu⟩
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  let B := max T 0
  have hTail : IntegrableOn f (Ioi B) := by
    apply ((integrableOn_exp_neg_Ioi B).const_mul M).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hT t ((le_max_left _ _).trans (mem_Ioi.mp ht).le)
  have hComp : IntegrableOn f (Icc 0 B) := hf.integrableOn_Icc
  apply (integrableOn_union.mpr ⟨hComp,hTail⟩).mono_set
  intro t ht
  by_cases H : t≤B
  · exact Or.inl ⟨(mem_Ioi.mp ht).le,H⟩
  · exact Or.inr (mem_Ioi.mpr (lt_of_not_ge H))

theorem momentXi_weighted_superexp_tail {f g : ℝ → ℝ} {K M w : ℝ}
    (hK : 0≤K) (hM : 0≤M)
    (hf : ∀ t≥0, ‖f t‖≤K*Real.exp (t-Real.exp (4*t)))
    (hg : ∀ t≥0, ‖g t‖≤M*Real.exp (|w| *t)) :
    ∀ᶠ t:ℝ in atTop, ‖g t*f t‖≤(M*K)*Real.exp (-t) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),momentXi_superexp_eventually_le
    (1 + |w|) 1 le_rfl] with t h₀ h₁
  rw [norm_mul]
  calc
    _ ≤ (M*Real.exp (|w| *t))*(K*Real.exp (t-Real.exp (4*t))) :=
      mul_le_mul (hg t h₀) (hf t h₀) (norm_nonneg _) (by positivity)
    _ = (M*K)*Real.exp ((1 + |w|)*t-Real.exp (4*t)) := by
      rw [show (1 + |w|)*t-Real.exp (4*t)=|w| *t+(t-Real.exp (4*t)) by ring,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [one_mul] using h₁) (by positivity)

/-- The real xi integration by parts follows from three explicit
bounds on the kernel and derivatives, all using the same envelope. -/
theorem momentXiTheta_integral_of_superexp_bounds (w K : ℝ) (hK : 0≤K)
    (hPhiCont : Continuous W5.Phi)
    (hJ : ∀ t≥0, ‖momentXiTheta t‖≤K*Real.exp (t-Real.exp (4*t)))
    (hJ' : ∀ t≥0, ‖deriv momentXiTheta t‖≤K*Real.exp (t-Real.exp (4*t)))
    (hPhi : ∀ t≥0, ‖W5.Phi t‖≤K*Real.exp (t-Real.exp (4*t))) :
    8*(∫ t in Ioi (0:ℝ), momentXiCosh w t*W5.Phi t) =
      1/2+(w^2-1)*(∫ t in Ioi (0:ℝ), momentXiCosh w t*momentXiTheta t) := by
  have hC : ∀ t≥0, ‖momentXiCosh w t‖≤1*Real.exp (|w| *t) := by
    intro t ht
    simpa [momentXiCosh,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht] using xi_cosh_abs_le (w*t)
  have hS : ∀ t≥0, ‖momentXiCoshDeriv w t‖≤|w| *Real.exp (|w| *t) := by
    intro t ht
    rw [momentXiCoshDeriv,Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa [abs_mul,abs_of_nonneg ht] using xi_sinh_abs_le (w*t)
  have HC : Continuous (momentXiCosh w) :=
    (show Differentiable ℝ (momentXiCosh w) from
      fun t => (momentXiCosh_hasDerivAt w t).differentiableAt).continuous
  have HS : Continuous (momentXiCoshDeriv w) :=
    (show Differentiable ℝ (momentXiCoshDeriv w) from
      fun t => (momentXiCoshDeriv_hasDerivAt w t).differentiableAt).continuous
  have HJ : Continuous momentXiTheta :=
    (show Differentiable ℝ momentXiTheta from
      fun t => (momentXiTheta_hasDerivAt t).differentiableAt).continuous
  have HJ' : Continuous (deriv momentXiTheta) :=
    (show Differentiable ℝ (deriv momentXiTheta) from
      fun t => (momentXiTheta_deriv_hasDerivAt t).differentiableAt).continuous
  have Jc := momentXi_integrable_and_tendsto_of_tail_le (HC.mul HJ)
    (momentXi_weighted_superexp_tail hK zero_le_one hJ hC)
  have Pc := momentXi_integrable_and_tendsto_of_tail_le (HC.mul hPhiCont)
    (momentXi_weighted_superexp_tail hK zero_le_one hPhi hC)
  have Js := momentXi_integrable_and_tendsto_of_tail_le (HS.mul HJ')
    (momentXi_weighted_superexp_tail hK (abs_nonneg _) hJ' hS)
  have Jc' := momentXi_integrable_and_tendsto_of_tail_le (HC.mul HJ')
    (momentXi_weighted_superexp_tail hK zero_le_one hJ' hC)
  have Js' := momentXi_integrable_and_tendsto_of_tail_le (HS.mul HJ)
    (momentXi_weighted_superexp_tail hK (abs_nonneg _) hJ hS)
  exact momentXiTheta_integral_parts w Jc.1 Pc.1 Js.1 Jc'.2 Js'.2

#print axioms momentXiTheta_integral_of_superexp_bounds

end Nuttall
