import Nuttall.DeficitIPhysicalY2RegularCutSplit

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation
open scoped Topology
noncomputable section

/-- At a regular source point the three replacement paths have positive
clearance on one neighborhood. The outer graph is shifted to the right,
while the two horizontal edges are separated by height. -/
theorem physicalY2_regular_cut_detour_clearance
    {c η δ : ℝ} {χ : ℝ → ℝ}
    (hη : 0 < η) (hδ : 0 < δ)
    (hSmall : ∀ y ∈ Icc (c-η) (c+η), |χ y-χ c| < δ/4) :
    ∀ᶠ w : ℂ in 𝓝 (cartPoint (χ c) c),
      |w.im-c| < η/2 ∧ w.re < χ w.im+δ ∧
      (∀ x : ℝ, η/2 ≤ ‖cartPoint x (c-η)-w‖) ∧
      (∀ x : ℝ, η/2 ≤ ‖cartPoint x (c+η)-w‖) ∧
      (∀ y ∈ Icc (c-η) (c+η), δ/2 ≤ ‖cartPoint (χ y+δ) y-w‖) := by
  let w₀ := cartPoint (χ c) c
  have hIm : Tendsto (fun w : ℂ => |w.im-c|) (𝓝 w₀) (𝓝 (0:ℝ)) := by
    have hc : Continuous (fun w : ℂ => |w.im-c|) := by fun_prop
    simpa only [w₀,cartPoint_im,sub_self,abs_zero] using (hc.continuousAt (x := w₀)).tendsto
  have hRe : Tendsto (fun w : ℂ => |w.re-χ c|) (𝓝 w₀) (𝓝 (0:ℝ)) := by
    have hc : Continuous (fun w : ℂ => |w.re-χ c|) := by fun_prop
    simpa only [w₀,cartPoint_re,sub_self,abs_zero] using hc.continuousAt.tendsto (x := w₀)
  have hImNear := hIm.eventually (Iio_mem_nhds (show (0:ℝ) < η/2 by positivity))
  have hReNear := hRe.eventually (Iio_mem_nhds (show (0:ℝ) < δ/4 by positivity))
  filter_upwards [hImNear,hReNear] with w hwI hwR
  change |w.im-c| < η/2 at hwI
  change |w.re-χ c| < δ/4 at hwR
  obtain ⟨hIl,hIr⟩ := abs_lt.mp hwI
  have hMem : w.im ∈ Icc (c-η) (c+η) := ⟨by linarith,by linarith⟩
  refine ⟨hwI,?_,?_,?_,?_⟩
  · linarith [(abs_lt.mp hwR).2,(abs_lt.mp (hSmall _ hMem)).1]
  · intro x
    have H := Complex.abs_im_le_norm (cartPoint x (c-η)-w)
    rw [Complex.sub_im,cartPoint_im,abs_of_nonpos (by linarith : c-η-w.im ≤ 0)] at H
    linarith
  · intro x
    have H := Complex.abs_im_le_norm (cartPoint x (c+η)-w)
    rw [Complex.sub_im,cartPoint_im,abs_of_nonneg (by linarith : 0 ≤ c+η-w.im)] at H
    linarith
  · intro y hy
    have H := Complex.abs_re_le_norm (cartPoint (χ y+δ) y-w)
    rw [Complex.sub_re,cartPoint_re,
      abs_of_nonneg (by linarith [(abs_lt.mp hwR).2,(abs_lt.mp (hSmall _ hy)).1] :
        0 ≤ χ y+δ-w.re)] at H
    linarith [(abs_lt.mp hwR).2,(abs_lt.mp (hSmall _ hy)).1]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_regular_cut_detour_clearance
