import Nuttall.PhiOscillationGaussianRescale

namespace Nuttall

open Complex MeasureTheory Set
open scoped Interval

/-- The integral over the two strips between the Gaussian cutoff and the edge
of a fixed saddle neighborhood has exponentially small modulus. -/
theorem phiOscillationSaddle_outer_integral_le {a w : ℂ} {A W c k δ B : ℝ}
    {amp : ℝ → ℂ} (ha : ‖a‖ ≤ A) (hw : ‖w‖ ≤ W) (hk : 0 < k)
    (hc : 0 ≤ c) (hq : c ≤ (1+w).re) (hs : a*w*exp w = -1)
    (hδ : δ ≤ 1/2) (hsmall : (2*(A*Real.exp (W*Real.exp 1)+1))*δ ≤ c/4)
    (htδ : k^(-2/5:ℝ) ≤ δ) (hamp : Continuous amp)
    (hB : ∀ v : ℝ, |v| ≤ δ → ‖amp v‖ ≤ B) :
    let t := k^(-2/5:ℝ)
    let f (v : ℝ) := amp v*exp ((k:ℂ)*
      (phiOscillationAngularPhase a w (v:ℂ)-phiOscillationAngularPhase a w 0))
    ‖(∫ v in -δ..δ, f v)-(∫ v in -t..t, f v)‖ ≤
      2*(δ-t)*(B*Real.exp (-(c/4)*k^(1/5:ℝ))) := by
  let t := k^(-2/5:ℝ)
  let f (v : ℝ) := amp v*exp ((k:ℂ)*
    (phiOscillationAngularPhase a w (v:ℂ)-phiOscillationAngularPhase a w 0))
  let M := B*Real.exp (-(c/4)*k^(1/5:ℝ))
  change ‖(∫ v in -δ..δ, f v)-(∫ v in -t..t, f v)‖ ≤ 2*(δ-t)*M
  have ht0 : 0 ≤ t := Real.rpow_nonneg hk.le _
  have hδ0 : 0 ≤ δ := ht0.trans htδ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simpa using hδ0))
  have hC : 0 ≤ 2*(A*Real.exp (W*Real.exp 1)+1) := by
    have hA := (norm_nonneg a).trans ha
    positivity
  have hf : Continuous f := by dsimp [f, phiOscillationAngularPhase]; fun_prop
  have hbound (v : ℝ) (hv₁ : t ≤ |v|) (hv₂ : |v| ≤ δ) : ‖f v‖ ≤ M := by
    rw [show f v = _ by rfl, norm_mul]
    exact mul_le_mul (hB v hv₂) (phiOscillationSaddle_outer_local_decay ha hw hk hc
      (hv₂.trans hδ) hv₁ hs hq ((mul_le_mul_of_nonneg_left hv₂ hC).trans hsmall))
      (norm_nonneg _) hB0
  have hl : ‖∫ v in -δ..-t, f v‖ ≤ M*(δ-t) := by
    have hle : -δ ≤ -t := neg_le_neg htδ
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := -δ) (b := -t) (C := M) (fun x hx => by
        rw [uIoc_of_le hle] at hx
        have hx0 : x ≤ 0 := hx.2.trans (neg_nonpos.mpr ht0)
        apply hbound
        · rw [abs_of_nonpos hx0]; linarith [hx.2]
        · rw [abs_of_nonpos hx0]; linarith [hx.1])
    convert h using 2
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    ring
  have hr : ‖∫ v in t..δ, f v‖ ≤ M*(δ-t) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr htδ)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le htδ] at hx
    have hx0 : 0 ≤ x := ht0.trans hx.1.le
    apply hbound <;> rw [abs_of_nonneg hx0]
    · exact hx.1.le
    · exact hx.2
  have hsum : (∫ v in -δ..δ, f v)-(∫ v in -t..t, f v) =
      (∫ v in -δ..-t, f v)+(∫ v in t..δ, f v) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
      (hf.intervalIntegrable (-δ) t) (hf.intervalIntegrable t δ),
      ← intervalIntegral.integral_add_adjacent_intervals (a := -δ) (b := -t) (c := t)
        (hf.intervalIntegrable (-δ) (-t)) (hf.intervalIntegrable (-t) t)]
    abel
  rw [hsum]
  exact (norm_add_le _ _).trans (by linarith)

#print axioms phiOscillationSaddle_outer_integral_le

end Nuttall
