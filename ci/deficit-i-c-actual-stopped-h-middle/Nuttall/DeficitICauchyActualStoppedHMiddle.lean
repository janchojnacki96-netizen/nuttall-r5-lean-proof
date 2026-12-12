import Nuttall.DeficitICauchyActualStoppedH

/-! Literal stopped-H selection on strict middle heights.
The chart anchors already used for the circle selection imply
ambient clearance from both disks; no additional center choice. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open LensCommonCollar
open scoped Topology

set_option autoImplicit false

theorem d8ActualStoppedH_eventually_eq_middleRaw_of_axis_width
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (hρ : ∀ tip, (E tip).ρ=ρ) (hWidth : ρ<d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im≤((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im≤(E true).chart.tip.im)
    {v : ℂ}
    (hv : v.im∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true)) :
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell =ᶠ[𝓝 v]
      fun w => d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
        (openedGraphLipRegion (G false) (G true) χ w) w := by
  intro G
  have hSlo : (E false).chart.tip.im+ρ<d8ActualStoppedLensSeam E Q false := by
    change (E false).chart.tip.im+ρ<((E false).chart.Z (-(Q.t₀:ℂ))).im+d8AxisFixedWidth Q
    linarith only [hLower,hWidth]
  have hShi : d8ActualStoppedLensSeam E Q true<(E true).chart.tip.im-ρ := by
    change -(((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im)-
      d8AxisFixedWidth Q<(E true).chart.tip.im-ρ
    rw [d8ConjChart_negativeAxis,Complex.conj_im,neg_neg]
    linarith only [hUpper,hWidth]
  have hY := Complex.continuous_im.continuousAt.tendsto.eventually (Ioo_mem_nhds hv.1 hv.2)
  filter_upwards [hY] with w hw
  have hNo (tip : Bool) : (E tip).ρ≤‖w-(E tip).chart.tip‖ := by
    rw [hρ]
    cases tip
    · have hN := Complex.im_le_norm (w-(E false).chart.tip)
      rw [Complex.sub_im] at hN
      have hm : d8ActualStoppedLensSeam E Q false<w.im := hw.1
      linarith only [hN,hSlo,hm]
    · have hN := Complex.im_le_norm ((E true).chart.tip-w)
      rw [Complex.sub_im,norm_sub_rev] at hN
      have hm : w.im<d8ActualStoppedLensSeam E Q true := hw.2
      linarith only [hN,hShi,hm]
  rw [d8ActualStoppedH_outer E Q F n p a b u h R lam d ε ρ χ c ell hNo,
    d8ActualStoppedOuterLensLabel_middle E Q F ρ χ (Ioo_subset_Icc_self hw)]

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_eventually_eq_middleRaw_of_axis_width
