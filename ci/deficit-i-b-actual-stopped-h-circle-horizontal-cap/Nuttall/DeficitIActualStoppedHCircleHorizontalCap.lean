import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyFiniteFaceFlux

namespace Nuttall.DeficitI
open Complex Filter Set Metric MeasureTheory TruncatedDeformation
open LensCommonCollar
open scoped Topology Matrix Interval
noncomputable section

/-- Every horizontal line meets the actual original Mellin source in
at most one point. In particular no artificial horizontal cap is
allowed to discard a positive measure piece of that source. -/
theorem physical_horizontal_ae_off_original_source (a b y : ℝ) (χ : ℝ → ℝ) :
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ), (x:ℂ)+(y:ℂ)*I∉range (physicalMomentPoint a b χ) := by
  let g := physicalMomentPoint a b χ
  have hg (t : ℝ) : (g t).im=t := by
    unfold g physicalMomentPoint
    split <;> exact cartPoint_im _ _
  have hf : ({x : ℝ | (x:ℂ)+(y:ℂ)*I∈range g}).Finite := by
    apply (finite_singleton (g y).re).subset
    intro x hx
    obtain ⟨t,ht⟩ := hx
    have he := congrArg Complex.im ht
    rw [hg] at he
    have hty : t=y := by simpa [Complex.add_im,Complex.mul_im] using he
    subst t
    have hr := congrArg Complex.re ht
    have hxy : (g y).re=x := by simpa [Complex.add_re,Complex.mul_re] using hr
    exact mem_singleton_iff.mpr hxy.symm
  rw [ae_iff]
  simp only [not_not]
  change volume ({x : ℝ | (x:ℂ)+(y:ℂ)*I∈range g})=0
  exact hf.measure_zero (volume : Measure ℝ)

/-- The shrinking horizontal cap at a true circle contact contributes
zero when the checked ambient-bank estimate bounds the same literal
stopped H off its original source. Exact contact values are excluded
only by the proved horizontal one-point null set, not by a false
pointwise bound on a totalized H. -/
theorem actual_stopped_H_circle_horizontal_cap_tendsto_zero
    {ι : Type*} {l : Filter ι}
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    {z₀ w : ℂ} (hPole : z₀≠w) (j : Fin 2)
    {xL xR y : ι→ℝ}
    (hl : Tendsto xL l (𝓝 z₀.re)) (hr : Tendsto xR l (𝓝 z₀.re))
    (hy : Tendsto y l (𝓝 z₀.im)) :
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    (∃ C≥0, ∀ᶠ z in 𝓝 z₀, z∉range (physicalMomentPoint a b χ) → ‖(H z).ofLp j‖≤C) →
    Tendsto (fun i => graphHorizontal (fun z => (H z).ofLp j/(z-w)) (y i) (xL i) (xR i))
      l (𝓝 0) := by
  intro H hCap
  obtain ⟨C,hC,hBound⟩ := hCap
  let d₀ := ‖z₀-w‖/2
  have hd₀ : 0<d₀ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hPole)) (by norm_num)
  have hn : ∀ᶠ z in 𝓝 z₀, d₀≤‖z-w‖ := by
    have hx : d₀ < ‖z₀-w‖ := by
      dsimp only [d₀]
      exact half_lt_self (norm_pos_iff.mpr (sub_ne_zero.mpr hPole))
    have hc : ContinuousAt (fun z : ℂ => ‖z-w‖) z₀ :=
      (continuous_id.sub continuous_const).norm.continuousAt
    exact (hc.tendsto.eventually (Ioi_mem_nhds hx)).mono (fun _ h => h.le)
  obtain ⟨e,he,hBox⟩ := Metric.eventually_nhds_iff_ball.mp (hBound.and hn)
  have hl' : ∀ᶠ i in l, xL i∈Ioo (z₀.re-e/3) (z₀.re+e/3) :=
    hl.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hr' : ∀ᶠ i in l, xR i∈Ioo (z₀.re-e/3) (z₀.re+e/3) :=
    hr.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hy' : ∀ᶠ i in l, y i∈Ioo (z₀.im-e/3) (z₀.im+e/3) :=
    hy.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hFit : ∀ᶠ i in l, ∀ x∈uIoc (xL i) (xR i), (x:ℂ)+(y i:ℂ)*I∈ball z₀ e := by
    filter_upwards [hl',hr',hy'] with i hiL hiR hiY
    intro x hx
    have hx' := uIcc_subset_Icc (Ioo_subset_Icc_self hiL) (Ioo_subset_Icc_self hiR)
      (uIoc_subset_uIcc hx)
    have hRe : |x-z₀.re|≤e/3 := abs_le.mpr ⟨by linarith only [hx'.1],by linarith only [hx'.2]⟩
    have hIm : |y i-z₀.im|≤e/3 := abs_le.mpr ⟨by linarith only [hiY.1],by linarith only [hiY.2]⟩
    have hEq : (x:ℂ)+(y i:ℂ)*I-z₀ =
       ((x-z₀.re:ℝ):ℂ)+((y i-z₀.im:ℝ):ℂ)*I := by
      push_cast
      linear_combination Complex.re_add_im z₀
    rw [mem_ball,dist_eq_norm,hEq]
    apply (norm_add_le _ _).trans_lt
    simpa only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one]
      using (show |x-z₀.re|+|y i-z₀.im|<e by linarith only [hRe,hIm,he])
  have hI : ∀ᶠ i in l,
      ‖graphHorizontal (fun z => (H z).ofLp j/(z-w)) (y i) (xL i) (xR i)‖
        ≤ (C/d₀)*|xR i-xL i| := by
    filter_upwards [hFit] with i hi
    unfold graphHorizontal
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [physical_horizontal_ae_off_original_source a b (y i) χ] with x hx hMem
    obtain ⟨hB,hDen⟩ := hBox ((x:ℂ)+(y i:ℂ)*I) (hi x hMem)
    rw [norm_div]
    exact (div_le_div_of_nonneg_right (hB hx) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left hC hd₀ hDen)
  have hW : Tendsto (fun i => (C/d₀)*|xR i-xL i|) l (𝓝 (0:ℝ)) := by
    simpa only [sub_self,abs_zero,mul_zero] using tendsto_const_nhds.mul (hr.sub hl).abs
  apply Metric.tendsto_nhds.mpr
  intro e' he'
  filter_upwards [hI,hW.eventually (Iio_mem_nhds he')] with i hi hi'
  rw [dist_zero_right]
  exact hi.trans_lt hi'

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_horizontal_ae_off_original_source
#print axioms Nuttall.DeficitI.actual_stopped_H_circle_horizontal_cap_tendsto_zero
