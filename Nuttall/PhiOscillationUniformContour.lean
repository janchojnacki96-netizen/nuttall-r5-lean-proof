import Nuttall.PhiOscillationAngularCompactGap
import Nuttall.PhiOscillationCriticalSaddle

namespace Nuttall

open Complex Filter Set
open scoped Topology

/-- Choose one angular window and one strict phase margin valid
throughout a fixed real neighborhood of the critical parameter. -/
theorem exists_phiOscillation_uniform_contour :
    let a (x : ℝ) := (1/(Real.pi/2))*Real.exp x
    ∃ (w : ℂ → ℂ) (A W c δ γ τ : ℝ),
      AnalyticAt ℂ w 0 ∧ w 0 = ((Real.pi/2:ℝ):ℂ)*I ∧
      (deriv (phiOscillationSaddleValue w) 0).re = 0 ∧
      (deriv (phiOscillationSaddleValue w) 0).im = -1/(Real.pi/2) ∧
      (deriv (deriv (phiOscillationSaddleValue w)) 0).re = -1/(1+(Real.pi/2)^2) ∧
      0 ≤ A ∧ 0 ≤ W ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1/2 ∧
      (2*(A*Real.exp (W*Real.exp 1)+1))*δ ≤ c/4 ∧ 0 < γ ∧ 0 < τ ∧
      ∀ x : ℝ, |x| ≤ τ →
        0 < a x ∧ a x ≤ A ∧ ‖w x‖ ≤ W ∧ c ≤ (1+w x).re ∧
        (a x:ℂ)*w x*exp (w x) = -1 ∧ δ < (w x).arg ∧ (w x).arg+δ ≤ Real.pi ∧
        ∀ θ ∈ Icc (-Real.pi) Real.pi \
          (Icc ((w x).arg-δ) ((w x).arg+δ) ∪
            Icc (-((w x).arg+δ)) (-((w x).arg-δ))),
          -a x*(exp (circleMap 0 ‖w x‖ θ)).re ≤ -a x*(exp (w x)).re-γ := by
  let R : ℝ := Real.pi/2
  let a (x : ℂ) := (1/R)*Real.exp x.re
  let A := 1/R + 1
  let W := R+1
  let c : ℝ := 1/2
  let C := 2*(A*Real.exp (W*Real.exp 1)+1)
  let δ := min (min (1/2:ℝ) (Real.pi/8)) (c/(4*C))
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδπ : δ ≤ Real.pi/8 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall : C*δ ≤ c/4 := by
    have hh : δ ≤ c/(4*C) := min_le_right _ _
    have hh' := (le_div_iff₀ (show 0 < 4*C by positivity)).mp hh
    calc
      C*δ = (δ*(4*C))/4 := by ring
      _ ≤ c/4 := div_le_div_of_nonneg_right hh' (by norm_num)
  obtain ⟨w, hw, hw0, heq, hPRe, hPIm, hPRe₂⟩ := exists_phiOscillationCriticalSaddle
  have hw0' : w 0 = (R:ℂ)*I := hw0
  have hwR : ‖w 0‖ = R := by rw [hw0', norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR, norm_I, mul_one]
  have harg0 : (w 0).arg = R := by rw [hw0', arg_real_mul I hR, arg_I]
  have hcurv0 : (1+w 0).re = 1 := by simp [hw0', Complex.mul_re]
  have hslit : w 0 ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    rw [hw0']
    simpa [Complex.mul_im] using hR.ne'
  have ha : ContinuousAt a 0 := by unfold a; fun_prop
  have ha0 : a 0 = 1/R := by simp [a]
  have hapos : 0 < a 0 := by rw [ha0]; positivity
  obtain ⟨γ, hγ, hgap⟩ := phiOscillationSaddle_moving_phase_gap
    (isCompact_phiOscillationComplementAngles δ) hw.continuousAt hw0 ha hapos
    (fun _ hθ => phiOscillationComplementAngles_avoid hδ hθ)
  have hAb : ∀ᶠ x in 𝓝 (0:ℂ), a x < A := ha.eventually
    (eventually_lt_nhds (by rw [ha0]; dsimp [A]; linarith))
  have hWb : ∀ᶠ x in 𝓝 (0:ℂ), ‖w x‖ < W := hw.continuousAt.norm.eventually
    (eventually_lt_nhds (by change ‖w 0‖ < W; rw [hwR]; dsimp [W]; linarith))
  have hc' : ∀ᶠ x in 𝓝 (0:ℂ), c < (1+w x).re := by
    have hcont : ContinuousAt (fun x => (1+w x).re) (0:ℂ) :=
      (continuous_re.continuousAt.comp (continuousAt_const.add hw.continuousAt))
    exact hcont.eventually (eventually_gt_nhds (by change c < (1+w 0).re; rw [hcurv0]; dsimp [c]; norm_num))
  have hangle : ∀ᶠ x in 𝓝 (0:ℂ), |(w x).arg-Real.pi/2| < δ/2 := by
    have hcont : ContinuousAt (fun x : ℂ => |(w x).arg-Real.pi/2|) 0 :=
      ((continuousAt_arg hslit).comp hw.continuousAt |>.sub continuousAt_const).abs
    exact hcont.eventually (eventually_lt_nhds (by change |(w 0).arg-Real.pi/2| < δ/2; rw [harg0]; simp [R, half_pos hδ]))
  have hdata := hAb.and (hWb.and (hc'.and (hangle.and (heq.and hgap))))
  obtain ⟨u, hu, hu₁⟩ := Metric.eventually_nhds_iff.mp hdata
  refine ⟨w, A, W, c, δ, γ, u/2, hw, hw0, hPRe, hPIm, hPRe₂, hA.le, hW.le, hc, hδ, hδ', hsmall, hγ,
    half_pos hu, fun x hx => ?_⟩
  have hx' : dist (x:ℂ) 0 < u := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hx.trans_lt (by linarith)
  obtain ⟨haA, hwW, hcw, hang, he, hg⟩ := hu₁ hx'
  have hape : 0 < a (x:ℂ) := by unfold a; positivity
  have hsep : δ < (w x).arg := by linarith [(abs_lt.mp hang).1, Real.pi_pos]
  have hinside : (w x).arg+δ ≤ Real.pi := by linarith [(abs_lt.mp hang).2, Real.pi_pos]
  have hs : (a (x:ℂ):ℂ)*w x*exp (w x) = -1 := by
    rw [mul_assoc, he]
    simp only [a, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_re, Complex.ofReal_exp, exp_neg]
    have hn : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp [hn, Complex.exp_ne_zero]
    simp [R, Complex.ofReal_div]
  refine ⟨hape, haA.le, hwW.le, hcw.le, hs, hsep, hinside, ?_⟩
  exact fun θ hθ => hg θ (phiOscillation_movingComplement_subset hang.le hθ)

#print axioms exists_phiOscillation_uniform_contour

end Nuttall
