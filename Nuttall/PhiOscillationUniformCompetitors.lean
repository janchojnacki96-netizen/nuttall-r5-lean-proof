import Nuttall.PhiOscillationCompetitorSum
import Nuttall.PhiOscillationRelativeErrorRate
import Nuttall.PhiOscillationCriticalHeight
import Nuttall.PhiOscillationAngularSymmetry

namespace Nuttall

open Complex Filter

/-- Normalize the sum of competing coefficients on the logarithmic band
range. A single order threshold works for every band and displacement. -/
theorem phiOscillation_competitor_uniform_le_inv
    {H : ℝ → ℝ} {τ h b₁ b₂ B : ℝ}
    (hτ : 0 < τ) (hh : 0 < h) (hh₁ : h < 1)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hB : 0 ≤ B) (hgap : 0 < b₁-b₂*h^2)
    (hzero : H 0 = -Real.log (Real.pi/2))
    (hquad : ∀ x : ℝ, |x| ≤ τ → b₁*x^2 ≤ H 0-H x ∧ H 0-H x ≤ b₂*x^2)
    (hlocal : ∀ᶠ k : ℕ in atTop, ∀ y : ℝ, |y| ≤ τ →
      ‖phiOscillationCoefficient k ((k:ℂ)*(((1/(Real.pi/2))*Real.exp y:ℝ):ℂ))‖ ≤
        B*(k:ℝ)^2*Real.exp ((k:ℝ)*H y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (x : ℝ),
      Real.log (k:ℝ) ≤ n → (n:ℝ) ≤ Real.sqrt (k:ℝ)/Real.log (k:ℝ) →
      |x| ≤ h/(n:ℝ) →
      let s := Real.log ((k:ℝ)*(1/(Real.pi/2))/(Real.pi*(n:ℝ)^2))
      (∑' j : ℕ, if j = n then 0 else
        ‖phiOscillationCoefficient k (phiComplexCoordinate j (((s+x)/4:ℝ):ℂ))‖) /
        ((k:ℝ)^(3/2:ℝ)*Real.exp ((k:ℝ)*H x)) ≤ C/(k:ℝ) := by
  obtain ⟨C,γ,hC,hγ,hbound⟩ :=
    phiOscillation_competitor_sum_le hτ hb₁ hb₂ hB hgap hzero hquad
  let c := b₁-b₂*h^2
  let N := max (max 1 (2/c)) (max (h/τ) (max ((1+h)/(1-h))
    (max (2*c/γ) (2*(b₂*h^2)/γ))))
  have hlogs := (Real.tendsto_log_atTop.comp
     (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop)).eventually_ge_atTop N
  refine ⟨C,hC,?_⟩
  filter_upwards [hlogs,hlocal,eventually_gt_atTop (0:ℕ)] with k hlogK hloc hk
  intro n x hlogn hrange hx
  have hNn := hlogK.trans hlogn
  have hlog₁ : 1 ≤ Real.log (k:ℝ) :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hlogK)
  have hlog₂ : 2/c ≤ Real.log (k:ℝ) :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlogK)
  have hn₁ : 1 ≤ (n:ℝ) := hlog₁.trans hlogn
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans_le hn₁
  have hn : 0 < n := by exact_mod_cast hn'
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hτn : h/τ ≤ (n:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hNn)
  have hxn : h/(n:ℝ) ≤ τ := by
    exact (div_le_iff₀ hn').mpr (by simpa only [mul_comm] using (div_le_iff₀ hτ).mp hτn)
  have hxτ := hx.trans hxn
  have hsepN : (1+h)/(1-h) ≤ (n:ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hNn))
  have hsep : 1+h ≤ 2*(n:ℝ)/((n:ℝ)+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := (div_le_iff₀ (sub_pos.mpr hh₁)).mp hsepN
    nlinarith only [h]
  have hn2 : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg hn'.le (sub_nonneg.mpr hn₁)]
  have hcn : 2*c/γ ≤ (n:ℝ)^2 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (hNn.trans hn2))))
  have hbn : 2*(b₂*h^2)/γ ≤ (n:ℝ)^2 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (hNn.trans hn2))))
  have hsmall : c/(n:ℝ)^2 ≤ γ/2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hn')).mpr
    have h := (div_le_iff₀ hγ).mp hcn
    nlinarith only [h]
  have hnear : H 0-H x ≤ γ/2 := by
    have hb : (b₂*h^2)/(n:ℝ)^2 ≤ γ/2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hn')).mpr
      have h := (div_le_iff₀ hγ).mp hbn
      nlinarith only [h]
    calc
      _ ≤ b₂*x^2 := (hquad x hxτ).2
      _ ≤ b₂*(h/(n:ℝ))^2 := mul_le_mul_of_nonneg_left
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2) hb₂
      _ = (b₂*h^2)/(n:ℝ)^2 := by rw [div_pow, mul_div_assoc]
      _ ≤ _ := hb
  have hsum := hbound hk hn hloc hxτ hx hsep hnear hsmall
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans ?_
  have hr : (C*(n:ℝ)*(k:ℝ)^2*Real.exp ((k:ℝ)*(H x-c/(n:ℝ)^2))) /
      ((k:ℝ)^(3/2:ℝ)*Real.exp ((k:ℝ)*H x)) =
      C*((n:ℝ)*Real.sqrt (k:ℝ)*Real.exp (-c*((k:ℝ)/(n:ℝ)^2))) := by
    rw [← phiOscillation_gaussian_order_scale hk', mul_sub, Real.exp_sub,
      neg_mul, Real.exp_neg]
    rw [show (k:ℝ)*(c/(n:ℝ)^2) = c*((k:ℝ)/(n:ℝ)^2) by ring]
    push_cast
    field_simp [hk'.ne', (Real.sqrt_pos.2 hk').ne', Real.exp_ne_zero]
  rw [hr, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (phiOscillation_relative_error_le_inv hgap hk' hn' hlog₁ hlog₂ hrange) hC.le

#print axioms phiOscillation_competitor_uniform_le_inv

end Nuttall
