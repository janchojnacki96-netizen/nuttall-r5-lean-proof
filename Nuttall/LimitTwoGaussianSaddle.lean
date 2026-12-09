import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Local complex saddle asymptotic once the actual uniform Taylor and
curvature data have been supplied. Uses the real vertical parameter,
so no rotation or separate choice of a Gaussian square root. -/
namespace Nuttall.LimitTwo

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable def scaledLocalSaddle (a δ : ℝ) (phase amplitude : ℝ → ℂ) (u : ℝ) : ℂ :=
  if |u|≤δ*Real.sqrt a then
    amplitude (u/Real.sqrt a)*Complex.exp ((a:ℂ)*phase (u/Real.sqrt a))
  else 0

/-- Generic Gaussian limit on a fixed local interval after the usual
square-root scaling. For the actual Mellin use, the inputs are the
normalized quadratic expansion, real curvature, and amplitude bound. -/
theorem tendsto_scaledLocalSaddle_integral_of_pointwise_amp {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a : ι → ℝ} (ha : Tendsto a l atTop) {δ c M : ℝ} (hδ : 0<δ) (hc : 0<c) (hM : 0≤M)
    {phase amp err : ι → ℝ → ℂ} {d : ι → ℂ} {D A : ℂ} (hD : 0<D.re)
    (hd : Tendsto d l (𝓝 D))
    (hA0 : ∀ u : ℝ, Tendsto (fun i => amp i (u/Real.sqrt (a i))) l (𝓝 A))
    (hMeas : ∀ᶠ i in l, Measurable (phase i) ∧ Measurable (amp i))
    (hEst : ∀ᶠ i in l, ∀ y : ℝ, |y|≤δ →
      phase i y = -(d i)*(y:ℂ)^2+err i y ∧ ‖err i y‖≤M*|y|^3 ∧
      (phase i y).re≤-c*y^2 ∧ ‖amp i y‖≤M) :
    Tendsto (fun i => ∫ u : ℝ, scaledLocalSaddle (a i) δ (phase i) (amp i) u) l
      (𝓝 (A*(Real.pi/D)^(1/2:ℂ))) := by
  have hAS := Real.tendsto_sqrt_atTop.comp ha
  have hAI : Tendsto (fun i => (Real.sqrt (a i))⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hAS
  have hPos : ∀ᶠ i in l, 0<a i := ha.eventually (eventually_gt_atTop (0:ℝ))
  have hMemb (u : ℝ) : ∀ᶠ i in l, |u|≤δ*Real.sqrt (a i) := by
    filter_upwards [hAS.eventually (eventually_ge_atTop (|u|/δ))] with i hi
    exact ((div_le_iff₀ hδ).mp hi).trans_eq (mul_comm _ _)
  have hErr : ∀ u : ℝ, Tendsto (fun i => (a i:ℂ)*err i (u/Real.sqrt (a i))) l (𝓝 0) := by
    intro u
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by
      simpa only [mul_zero] using hAI.const_mul (M*|u|^3))
    filter_upwards [hPos,hMemb u,hEst] with i hi hIn hE
    let b := Real.sqrt (a i)
    have hb : 0<b := Real.sqrt_pos.mpr hi
    have hbs : b^2=a i := Real.sq_sqrt hi.le
    have hSmall : |u/b|≤δ := by rw [abs_div,abs_of_pos hb]; exact (div_le_iff₀ hb).mpr hIn
    change ‖(a i:ℂ)*err i (u/b)‖ ≤ (M*|u|^3)*b⁻¹
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi]
    apply (mul_le_mul_of_nonneg_left (hE _ hSmall).2.1 hi.le).trans_eq
    rw [abs_div,abs_of_pos hb,← hbs]
    field_simp
  have hPh : ∀ u : ℝ, Tendsto (fun i => (a i:ℂ)*phase i (u/Real.sqrt (a i))) l
      (𝓝 (-(D)*(u:ℂ)^2)) := by
    intro u
    have H := (hd.neg.mul_const ((u:ℂ)^2)).add (hErr u)
    rw [add_zero] at H
    apply H.congr'
    filter_upwards [hPos,hMemb u,hEst] with i hi hIn hE
    let b := Real.sqrt (a i)
    have hb : 0<b := Real.sqrt_pos.mpr hi
    have hbs : (b:ℂ)^2=(a i:ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt hi.le]
    have hSmall : |u/b|≤δ := by rw [abs_div,abs_of_pos hb]; exact (div_le_iff₀ hb).mpr hIn
    change -(d i)*(u:ℂ)^2+(a i:ℂ)*err i (u/b) = (a i:ℂ)*phase i (u/b)
    rw [(hE _ hSmall).1,Complex.ofReal_div,← hbs]
    have hbc : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    field_simp
    <;> ring
  have hPoint : ∀ u : ℝ, Tendsto (fun i => scaledLocalSaddle (a i) δ (phase i) (amp i) u) l
      (𝓝 (A*Complex.exp (-(D)*(u:ℂ)^2))) := by
    intro u
    apply ((hA0 u).mul ((Complex.continuous_exp.tendsto _).comp (hPh u))).congr'
    filter_upwards [hMemb u] with i hi
    rw [scaledLocalSaddle,ite_eq_left hi]
    rfl
  have hFmeas : ∀ᶠ i in l, AEStronglyMeasurable (scaledLocalSaddle (a i) δ (phase i) (amp i)) volume := by
    filter_upwards [hMeas] with i hi
    apply Measurable.aestronglyMeasurable
    have HP : MeasurableSet {u : ℝ | |u|≤δ*Real.sqrt (a i)} := measurableSet_le (by fun_prop) measurable_const
    have hDiv : Measurable (fun u : ℝ => u/Real.sqrt (a i)) := by fun_prop
    have he : Measurable (fun u : ℝ => Complex.exp ((a i:ℂ)*phase i (u/Real.sqrt (a i)))) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul (hi.1.comp hDiv))
    exact Measurable.ite HP ((hi.2.comp hDiv).mul he) measurable_const
  have hBound : ∀ᶠ i in l, ∀ᵐ u : ℝ, ‖scaledLocalSaddle (a i) δ (phase i) (amp i) u‖ ≤
      M*Real.exp (-c*u^2) := by
    filter_upwards [hPos,hEst] with i hi hE
    refine Eventually.of_forall fun u => ?_
    by_cases hIn : |u|≤δ*Real.sqrt (a i)
    · let b := Real.sqrt (a i)
      have hb : 0<b := Real.sqrt_pos.mpr hi
      have hbs : b^2=a i := Real.sq_sqrt hi.le
      have hSmall : |u/b|≤δ := by rw [abs_div,abs_of_pos hb]; exact (div_le_iff₀ hb).mpr hIn
      rw [scaledLocalSaddle,ite_eq_left hIn,norm_mul,Complex.norm_exp]
      apply mul_le_mul (hE _ hSmall).2.2.2 _ (Real.exp_pos _).le hM
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact (mul_le_mul_of_nonneg_left (hE _ hSmall).2.2.1 hi.le).trans_eq
        (by rw [← hbs]; field_simp)
    · rw [scaledLocalSaddle,ite_eq_right hIn,norm_zero]
      positivity
  have H := tendsto_integral_filter_of_dominated_convergence _
    hFmeas hBound ((integrable_exp_neg_mul_sq hc).const_mul M)
    (Eventually.of_forall hPoint)
  rw [integral_const_mul,integral_gaussian_complex hD] at H
  exact H


/-- Convenient Lipschitz-amplitude version of the pointwise theorem. -/
theorem tendsto_scaledLocalSaddle_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {a : ι → ℝ} (ha : Tendsto a l atTop) {δ c M : ℝ} (hδ : 0<δ) (hc : 0<c) (hM : 0≤M)
    {phase amp err : ι → ℝ → ℂ} {d : ι → ℂ} {D A : ℂ} (hD : 0<D.re)
    (hd : Tendsto d l (𝓝 D)) (hA : Tendsto (fun i => amp i 0) l (𝓝 A))
    (hMeas : ∀ᶠ i in l, Measurable (phase i) ∧ Measurable (amp i))
    (hEst : ∀ᶠ i in l, ∀ y : ℝ, |y|≤δ →
      phase i y = -(d i)*(y:ℂ)^2+err i y ∧ ‖err i y‖≤M*|y|^3 ∧
      (phase i y).re≤-c*y^2 ∧ ‖amp i y‖≤M ∧ ‖amp i y-amp i 0‖≤M*|y|) :
    Tendsto (fun i => ∫ u : ℝ, scaledLocalSaddle (a i) δ (phase i) (amp i) u) l
      (𝓝 (A*(Real.pi/D)^(1/2:ℂ))) := by
  have hAS := Real.tendsto_sqrt_atTop.comp ha
  have hAI : Tendsto (fun i => (Real.sqrt (a i))⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hAS
  have hPos : ∀ᶠ i in l, 0<a i := ha.eventually (eventually_gt_atTop (0:ℝ))
  have hMemb (u : ℝ) : ∀ᶠ i in l, |u|≤δ*Real.sqrt (a i) := by
    filter_upwards [hAS.eventually (eventually_ge_atTop (|u|/δ))] with i hi
    exact ((div_le_iff₀ hδ).mp hi).trans_eq (mul_comm _ _)
  have hA0 : ∀ u : ℝ, Tendsto (fun i => amp i (u/Real.sqrt (a i))) l (𝓝 A) := by
    intro u
    have HH : Tendsto (fun i => ‖amp i (u/Real.sqrt (a i))-amp i 0‖) l (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by
        simpa only [mul_zero] using hAI.const_mul (M*|u|))
      filter_upwards [hPos,hMemb u,hEst] with i hi hIn hE
      have hr := Real.sqrt_pos.mpr hi
      have hSmall : |u/Real.sqrt (a i)|≤δ := by
        rw [abs_div,abs_of_pos hr]
        exact (div_le_iff₀ hr).mpr hIn
      exact (hE _ hSmall).2.2.2.2.trans_eq (by rw [abs_div,abs_of_pos hr]; ring)
    have HT := (tendsto_zero_iff_norm_tendsto_zero.mpr HH).add hA
    simpa only [sub_add_cancel,zero_add] using HT
  apply tendsto_scaledLocalSaddle_integral_of_pointwise_amp ha hδ hc hM hD hd hA0 hMeas
  filter_upwards [hEst] with i hi y hy
  obtain ⟨H1,H2,H3,H4,_⟩ := hi y hy
  exact ⟨H1,H2,H3,H4⟩

/-- Exact normalization of the finite physical integral under the
square-root saddle coordinate. -/
theorem integral_scaledLocalSaddle_eq {a δ : ℝ} (ha : 0<a) (hδ : 0≤δ)
    (phase amplitude : ℝ → ℂ) :
    (∫ u : ℝ, scaledLocalSaddle a δ phase amplitude u) =
      Real.sqrt a • (∫ y : ℝ in -δ..δ, amplitude y * Complex.exp ((a:ℂ)*phase y)) := by
  let b := Real.sqrt a
  have hb : 0<b := Real.sqrt_pos.mpr ha
  let F (y : ℝ) := amplitude y*Complex.exp ((a:ℂ)*phase y)
  have hδb : 0≤δ*b := mul_nonneg hδ hb.le
  have hI : scaledLocalSaddle a δ phase amplitude =
      (Icc (-(δ*b)) (δ*b)).indicator (fun u => F (u/b)) := by
    funext u
    have E : |u|≤δ*b ↔ u∈Icc (-(δ*b)) (δ*b) := abs_le
    unfold scaledLocalSaddle F
    by_cases hu : |u|≤δ*b
    · rw [indicator_of_mem (E.mp hu),ite_eq_left hu]
    · rw [indicator_of_notMem (mt E.mpr hu),ite_eq_right hu]
  rw [hI,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -(δ*b)≤δ*b by linarith),
    intervalIntegral.integral_comp_div F hb.ne']
  rw [neg_div,mul_div_cancel_right₀ _ hb.ne']

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.tendsto_scaledLocalSaddle_integral
#print axioms Nuttall.LimitTwo.integral_scaledLocalSaddle_eq
#print axioms Nuttall.LimitTwo.tendsto_scaledLocalSaddle_integral_of_pointwise_amp
