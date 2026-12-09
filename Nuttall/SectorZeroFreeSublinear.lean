import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.AbsMax
import Nuttall.SectorNormalizedEntireLog

namespace Nuttall

open Complex Metric Set

/-- A one-sided sublinear disk bound forces an entire function
vanishing at the origin to be identically zero. -/
theorem entire_eq_zero_of_sublinear_real_part {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hg₀ : g 0=0)
    (hGrowth : ∀ ε : ℝ, 0<ε → ∀ T : ℝ, ∃ R>T,
      ∀ z : ℂ, ‖z‖<R → (g z).re≤ε*R) :
    ∀ z, g z=0 := by
  intro z
  by_contra hNZ
  let a := ‖z‖
  let b := ‖g z‖
  have ha : 0≤a := norm_nonneg _
  have hb : 0<b := norm_pos_iff.mpr hNZ
  let ε := b/(8*(a+1))
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨R,hR,hB⟩ := hGrowth ε hε (2*a+1)
  have hR₀ : 0<R := by linarith only [ha,hR]
  have hza : a<R := by linarith only [ha,hR]
  have hBall : z∈ball (0:ℂ) R := by simpa only [mem_ball,dist_zero_right] using hza
  have hBound : MapsTo g (ball (0:ℂ) R) {x | x.re≤ε*R} := by
    intro w hw
    exact hB w (by simpa only [mem_ball,dist_zero_right] using hw)
  have H := Complex.borelCaratheodory_zero (mul_pos hε hR₀)
    hg.differentiableOn hBound hR₀ hBall hg₀
  change b≤2*(ε*R)*a/(R-a) at H
  have hε₁ : ε*(8*(a+1))=b := div_mul_cancel₀ _ (by positivity)
  have H' := (le_div_iff₀ (sub_pos.mpr hza)).mp H
  have HR' : R≤2*(R-a) := by linarith only [hR]
  have H'' := mul_le_mul_of_nonneg_right HR' (show 0≤2*ε*a by positivity)
  have H₀ : b≤4*ε*a := by
    apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hza)).mp
    nlinarith only [H',H'']
  nlinarith only [H₀,hε₁,mul_nonneg hε.le ha,hε]

/-- A zero-free entire function with sublinear logarithmic growth
on arbitrarily large disks is constant. -/
theorem entire_eq_const_of_zero_free_sublinear_log {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : ∀ z, f z≠0)
    (hGrowth : ∀ ε : ℝ, 0<ε → ∀ T : ℝ, ∃ R>T,
      ∀ z : ℂ, ‖z‖<R → ‖f z/f 0‖≤Real.exp (ε*R)) :
    ∀ z, f z=f 0 := by
  obtain ⟨g,hg,hg₀,hgE⟩ := exists_normalized_entire_log hf hn
  have hB (ε : ℝ) (hε : 0<ε) (T : ℝ) :
      ∃ R>T, ∀ z : ℂ, ‖z‖<R → (g z).re≤ε*R := by
    obtain ⟨R,hR,h⟩ := hGrowth ε hε T
    refine ⟨R,hR,?_⟩
    intro z hz
    have H := h z hz
    rw [← hgE z,Complex.norm_exp] at H
    exact Real.exp_le_exp.mp H
  have hzero := entire_eq_zero_of_sublinear_real_part hg hg₀ hB
  intro z
  have H := hgE z
  rw [hzero z,Complex.exp_zero] at H
  exact (div_eq_iff (hn 0)).mp H.symm |>.trans (one_mul _)

/-- It suffices to find large circles on which the entire zero-free
quotient has a sublinear logarithmic bound. The maximum-modulus
principle fills the disks needed by the logarithm argument. -/
theorem entire_eq_const_of_zero_free_sublinear_log_on_circles {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : ∀ z, f z≠0)
    (hGrowth : ∀ ε : ℝ, 0<ε → ∀ T : ℝ, ∃ R>T,
      ∀ z : ℂ, ‖z‖=R → ‖f z/f 0‖≤Real.exp (ε*R)) :
    ∀ z, f z=f 0 := by
  refine entire_eq_const_of_zero_free_sublinear_log hf hn ?_
  intro ε hε T
  obtain ⟨R,hR,hF⟩ := hGrowth ε hε T
  refine ⟨R,hR,?_⟩
  let F : ℂ → ℂ := fun z => f z/f 0
  have hFD : Differentiable ℂ F := hf.div_const _
  intro z hz
  change ‖F z‖≤_
  have hz' : z∈ball (0:ℂ) R := by simpa only [mem_ball,dist_zero_right] using hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hFD.diffContOnCl ?_ (subset_closure hz')
  intro w hw
  have hw' : ‖w‖=R := by
    simpa only [mem_sphere,dist_zero_right] using frontier_ball_subset_sphere hw
  exact hF w hw'

#print axioms entire_eq_const_of_zero_free_sublinear_log_on_circles
#print axioms entire_eq_const_of_zero_free_sublinear_log

end Nuttall
