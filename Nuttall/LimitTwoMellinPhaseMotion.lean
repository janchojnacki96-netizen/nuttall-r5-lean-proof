import Nuttall.LimitTwoMellinDominance
import Mathlib.Analysis.Asymptotics.Arith

/-! Analytic tools for following the phase in real time. The key is
that a Lipschitz, rather than differentiable, stationary path suffices. -/
namespace Nuttall.LimitTwo

open Complex Set Filter Asymptotics Metric
open scoped Topology

/-- A uniform quadratic stationary remainder makes a moving path
invisible to the first real-time derivative. -/
theorem hasDerivAt_of_stationary_path {S : ℝ → ℂ → ℂ} {w : ℝ → ℂ}
    {t C L : ℝ} {P : ℂ} (hC : 0≤C) (hL : 0≤L)
    (hTime : HasDerivAt (fun v => S v (w t)) P t)
    (hLip : ∀ᶠ v in 𝓝 t, ‖w v-w t‖≤L*|v-t|)
    (hQuad : ∀ᶠ v in 𝓝 t, ‖S v (w v)-S v (w t)‖≤C*‖w v-w t‖^2) :
    HasDerivAt (fun v => S v (w v)) P t := by
  have HE : (fun v => S v (w v)-S v (w t)) =o[𝓝 t] fun v => v-t := by
    rw [isLittleO_iff]
    intro ε hε
    let d := ε/(C*L^2+1)
    have hd : 0<d := by unfold d; positivity
    have Hnear : ∀ᶠ v in 𝓝 t, |v-t|≤d := by
      have H : ∀ᶠ v in 𝓝 t, v∈closedBall t d := closedBall_mem_nhds t hd
      simpa [mem_closedBall,dist_eq_norm,Real.norm_eq_abs] using H
    filter_upwards [Hnear,hLip,hQuad] with v hv hW hQ
    rw [Real.norm_eq_abs]
    have hS := pow_le_pow_left₀ (norm_nonneg _) hW 2
    have hDiv := (le_div_iff₀ (by positivity : 0<C*L^2+1)).mp hv
    have H : C*L^2*|v-t|≤ε := by
      nlinarith only [hDiv,abs_nonneg (v-t)]
    calc
      _ ≤ C*(L*|v-t|)^2 := hQ.trans (mul_le_mul_of_nonneg_left hS hC)
      _ = (C*L^2*|v-t|)*|v-t| := by ring
      _ ≤ ε*|v-t| := mul_le_mul_of_nonneg_right H (abs_nonneg _)
  have H := HE.add hTime.isLittleO
  apply HasDerivAt.of_isLittleO
  apply H.congr_left
  intro v
  abel

/-- Lower Lipschitz estimate for a holomorphic saddle equation on a
convex domain, from a uniform positive real part of its derivative.
This argument uses the real slope along a straight complex chord. -/
theorem norm_image_sub_ge_of_re_deriv_ge {F : ℂ → ℂ} {A : Set ℂ} {z w : ℂ} {κ : ℝ}
    (hA : Convex ℝ A) (hz : z∈A) (hw : w∈A)
    (HD : ∀ v∈A, DifferentiableAt ℂ F v ∧ κ≤(deriv F v).re) :
    κ*‖w-z‖≤‖F w-F z‖ := by
  by_cases hzw : w=z
  · simp [hzw]
  let δ := w-z
  have hδ₀ : δ≠0 := sub_ne_zero.mpr hzw
  let p (v : ℝ) := z+(v:ℂ)*δ
  let G (v : ℝ) := ((F (p v)-F z)/δ).re
  have hp (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : p v∈A := by
    have H := hA hz hw (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v)
    have E : (1-v) • z+v • w=p v := by
      simp only [p,δ,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
      ring
    rw [← E]
    exact H
  have HG (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : HasDerivAt G ((deriv F (p v)).re) v := by
    have hP := (((hasDerivAt_id (v:ℂ)).mul_const δ).const_add z)
    have hB := ((HD (p v) (hp v hv)).1.hasDerivAt.comp (v:ℂ) hP).comp_ofReal
    have HH := Complex.reCLM.hasFDerivAt.comp_hasDerivAt v ((hB.sub_const (F z)).div_const δ)
    convert HH using 1
    · funext u
      rfl
    · change _ = ((deriv F (p v)*(1*δ))/δ).re
      rw [one_mul,mul_div_cancel_right₀ _ hδ₀]
  have HS := real_diff_ge_of_deriv_ge (zero_lt_one : (0:ℝ)<1)
    (fun v hv => ⟨_,HG v hv,(HD (p v) (hp v hv)).2⟩)
  have E0 : p 0=z := by simp [p]
  have E1 : p 1=w := by simp [p,δ]
  unfold G at HS
  rw [E0,E1,sub_self,zero_div,Complex.zero_re,sub_zero,sub_zero,mul_one] at HS
  have H := HS.trans ((le_abs_self _).trans (Complex.abs_re_le_norm ((F w-F z)/δ)))
  rw [norm_div] at H
  exact (le_div_iff₀ (norm_pos_iff.mpr hδ₀)).mp H

/-- Taylor remainder at a stationary point via two mean-value
bounds over the same convex complex neighborhood. -/
theorem norm_image_sub_le_quadratic_of_deriv_zero {F : ℂ → ℂ} {A : Set ℂ}
    {z w : ℂ} {K : ℝ} (hK : 0≤K) (hA : Convex ℝ A) (hz : z∈A) (hw : w∈A)
    (hF : ∀ v∈A, DifferentiableAt ℂ F v)
    (hD : ∀ v∈A, DifferentiableAt ℂ (deriv F) v ∧ ‖deriv (deriv F) v‖≤K)
    (hZero : deriv F z=0) :
    ‖F w-F z‖≤K*‖w-z‖^2 := by
  let B := A∩closedBall z ‖w-z‖
  have hBc : Convex ℝ B := hA.inter (convex_closedBall ..)
  have hzB : z∈B := ⟨hz,mem_closedBall_self (norm_nonneg _)⟩
  have hwB : w∈B := ⟨hw,by rw [mem_closedBall,dist_eq_norm]⟩
  have Hbound (v : ℂ) (hv : v∈B) : ‖deriv F v‖≤K*‖w-z‖ := by
    have H := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hD u hu).1) (fun u hu => (hD u hu).2) hA hz hv.1
    rw [hZero,sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hv.2) hK)
  exact (Convex.norm_image_sub_le_of_norm_deriv_le (fun v hv => hF v hv.1) Hbound hBc hzB hwB).trans_eq
    (by ring)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.hasDerivAt_of_stationary_path
#print axioms Nuttall.LimitTwo.norm_image_sub_ge_of_re_deriv_ge
#print axioms Nuttall.LimitTwo.norm_image_sub_le_quadratic_of_deriv_zero
