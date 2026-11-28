import Nuttall.PhiOscillationCubicError

namespace Nuttall

open Complex Filter
open scoped Topology

/-- A compact set of angles separated from both critical saddles keeps
a uniform positive real exponential gap on nearby concentric circles. -/
theorem phiOscillationSaddle_contour_complement_gap {K : Set ℝ}
    (hK : IsCompact K)
    (havoid : ∀ θ ∈ K, let z := circleMap 0 (Real.pi/2) θ; ¬(z.re = 0 ∧ (z.im = -(Real.pi/2) ∨ z.im = Real.pi/2))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ρ : ℝ in 𝓝 (Real.pi/2),
      ∀ θ ∈ K, c ≤ (exp (circleMap 0 ρ θ)).re := by
  let R : ℝ := Real.pi/2
  let S := (circleMap 0 R) '' K
  have hc : Continuous (circleMap 0 R) := by unfold circleMap; fun_prop
  have hS : IsCompact S := hK.image hc
  have hdisk : ∀ z ∈ S, ‖z‖ ≤ Real.pi/2 := by
    rintro z ⟨θ, _, rfl⟩
    rw [norm_circleMap_zero, abs_of_nonneg (by positivity : 0 ≤ R)]
  have hav : ∀ z ∈ S, ¬(z.re = 0 ∧ (z.im = -(Real.pi/2) ∨ z.im = Real.pi/2)) := by
    rintro z ⟨θ, hθ, rfl⟩
    exact havoid θ hθ
  obtain ⟨c, hpos, hgap⟩ := exists_phiOscillation_uniform_gap_on_compact hS hdisk hav
  let G (z : ℝ × ℝ) := (exp (circleMap 0 z.1 z.2)).re
  have hG : Continuous G := by unfold G circleMap; fun_prop
  refine ⟨c/2, by positivity, hK.eventually_forall_of_forall_eventually ?_⟩
  intro θ hθ
  have hg : c/2 < G (R,θ) :=
    (by linarith : c/2 < c).trans_le (hgap _ ⟨θ,hθ,rfl⟩)
  exact (hG.continuousAt.eventually (eventually_gt_nhds hg)).mono (fun _ h => h.le)

/-- Substitute the radius of a continuous moving saddle in the uniform gap. -/
theorem phiOscillationSaddle_moving_contour_complement_gap {K : Set ℝ} {w : ℂ → ℂ}
    (hK : IsCompact K) (hw : ContinuousAt w 0) (hR : ‖w 0‖ = Real.pi/2)
    (havoid : ∀ θ ∈ K, let z := circleMap 0 (Real.pi/2) θ; ¬(z.re = 0 ∧ (z.im = -(Real.pi/2) ∨ z.im = Real.pi/2))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℂ in 𝓝 0,
      ∀ θ ∈ K, c ≤ (exp (circleMap 0 ‖w x‖ θ)).re := by
  obtain ⟨c, hp, h⟩ := phiOscillationSaddle_contour_complement_gap hK havoid
  have ht : Tendsto (fun x => ‖w x‖) (𝓝 0) (𝓝 (Real.pi/2)) := by
    rw [← hR]
    exact hw.norm
  exact ⟨c, hp, ht.eventually h⟩

/-- The real part of the phase on the contour complement loses a
uniform positive margin relative to the moving upper saddle. The common
logarithm of the contour radius cancels in this comparison. -/
theorem phiOscillationSaddle_moving_phase_gap {K : Set ℝ} {w : ℂ → ℂ} {a : ℂ → ℝ}
    (hK : IsCompact K) (hw : ContinuousAt w 0)
    (hw₀ : w 0 = ((Real.pi/2:ℝ):ℂ)*I) (ha : ContinuousAt a 0) (ha₀ : 0 < a 0)
    (havoid : ∀ θ ∈ K, let z := circleMap 0 (Real.pi/2) θ;
      ¬(z.re = 0 ∧ (z.im = -(Real.pi/2) ∨ z.im = Real.pi/2))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℂ in 𝓝 0, ∀ θ ∈ K,
      -(a x)*(exp (circleMap 0 ‖w x‖ θ)).re ≤
        -(a x)*(exp (w x)).re - δ := by
  have hR : ‖w 0‖ = Real.pi/2 := by
    rw [hw₀, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one,
      abs_of_nonneg (by positivity)]
  obtain ⟨c, hc, hg⟩ := phiOscillationSaddle_moving_contour_complement_gap hK hw hR havoid
  let δ := a 0*c/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let H (x : ℂ) := -(a x)*(exp (w x)).re
  have hH : ContinuousAt H 0 := by unfold H; fun_prop
  have hH₀ : H 0 = 0 := by
    simp only [H, hw₀, Complex.ofReal_div, Complex.ofReal_ofNat,
      exp_pi_div_two_mul_I, I_re, mul_zero]
  have hclose : ∀ᶠ x in 𝓝 (0:ℂ), -δ < H x :=
    hH.eventually (eventually_gt_nhds (by rw [hH₀]; linarith only [hδ]))
  have hac : ∀ᶠ x in 𝓝 (0:ℂ), a 0/2 < a x :=
    ha.eventually (eventually_gt_nhds (by linarith only [ha₀]))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hg, hclose, hac] with x hx hHx hax
  intro θ hθ
  have hapos : 0 ≤ a x := by linarith only [ha₀,hax]
  have hb := mul_le_mul_of_nonneg_left (hx θ hθ) hapos
  have hb' := mul_le_mul_of_nonneg_right hax.le hc.le
  change _ ≤ H x - δ
  dsimp [δ] at hHx ⊢
  linarith only [hb, hb', hHx]

/-- The cubic error leaves a uniform quadratic drop in the real phase
when the angular curvature has a positive real lower bound. -/
theorem phiOscillationSaddle_local_real_phase_loss {a w : ℂ} {A W c v : ℝ}
    (ha : ‖a‖ ≤ A) (hw : ‖w‖ ≤ W) (hv : |v| ≤ 1/2)
    (hs : a*w*exp w = -1) (hcurv : c ≤ (1+w).re)
    (hsmall : (2*(A*Real.exp (W*Real.exp 1)+1))*|v| ≤ c/4) :
    (phiOscillationAngularPhase a w (v:ℂ)).re ≤
      (phiOscillationAngularPhase a w 0).re - (c/4)*v^2 := by
  let C := 2*(A*Real.exp (W*Real.exp 1)+1)
  have hnorm : ‖(v:ℂ)‖ = |v| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have herr := phiOscillationSaddle_uniform_local_quadratic ha hw
    (show ‖(v:ℂ)‖ ≤ 1/2 by rwa [hnorm]) hs
  let E := phiOscillationAngularPhase a w (v:ℂ) -
    (phiOscillationAngularPhase a w 0-(1+w)*(v:ℂ)^2/2)
  have hE : E.re ≤ C*|v|^3 :=
    (le_abs_self _).trans ((abs_re_le_norm E).trans (by rwa [hnorm] at herr))
  have hsmall' : C*|v|^3 ≤ (c/4)*v^2 := by
    calc
      _ = (C*|v|)*v^2 := by
        rw [show |v|^3 = |v| * v^2 by rw [← sq_abs v]; ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg v)
  have hquad := mul_le_mul_of_nonneg_right hcurv (sq_nonneg v)
  have he : E.re = (phiOscillationAngularPhase a w (v:ℂ)).re -
      ((phiOscillationAngularPhase a w 0).re - (1+w).re*v^2/2) := by
    simp only [E, Complex.sub_re, Complex.div_ofNat_re, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [he] at hE
  linarith only [hE, hsmall', hquad]

#print axioms phiOscillationSaddle_moving_contour_complement_gap
#print axioms phiOscillationSaddle_moving_phase_gap
#print axioms phiOscillationSaddle_local_real_phase_loss

end Nuttall
