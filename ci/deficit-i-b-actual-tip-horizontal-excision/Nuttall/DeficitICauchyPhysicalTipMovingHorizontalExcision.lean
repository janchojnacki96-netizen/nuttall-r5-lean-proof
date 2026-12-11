import Nuttall.DeficitICauchyPhysicalHorizontalTipHalfcapFlux
import Nuttall.DeficitITruncatedDeformation

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation
open scoped Topology Interval
noncomputable section

/-- Actual horizontal event excisions at either physical cut tip.
The endpoint of a half-cap can shrink at any rate relative to the
vertical height shift. The Cauchy target clearance follows from
convergence to the physical tip; it is not a separate premise.
No compatibility of different H banks at the tip is required. -/
theorem physical_tip_horizontal_halfcap_weighted_flux_tendsto_zero
    {ι : Type*} {l : Filter ι} {H : ι→ℂ→ℂ} {a b : ℝ}
    (upper right : Bool) {w : ℂ} {η r : ι→ℝ} {C : ℝ}
    (hw : cartPoint a (if upper then b else -b)≠w)
    (hη : Tendsto η l (𝓝 0)) (hr : Tendsto r l (𝓝 0))
    (hR : ∀ᶠ i in l, 0≤r i) (hC : 0≤C) :
    let A := cartPoint a (if upper then b else -b)
    let point := fun i (s : ℝ) => A+(if right then (s:ℂ) else -(s:ℂ))+(η i:ℂ)*I
    let F := fun i s => H i (point i s)/(point i s-w)
    (∀ᶠ i in l, IntervalIntegrable (F i) volume 0 (r i)) →
    (∀ᶠ i in l, ∀ s∈Ioo 0 (r i),
      ‖H i (point i s)‖≤C*‖point i s-A‖^(-(1/2):ℝ)) →
    Tendsto (fun i => ∫ s in 0..r i, F i s) l (𝓝 0) := by
  intro A point F hInt hPhys
  let d := ‖A-w‖/2
  have hd : 0<d := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw)) (by norm_num)
  have hFit : Tendsto (fun i => r i+|η i|) l (𝓝 (0:ℝ)) := by
    simpa only [abs_zero,add_zero] using hr.add hη.abs
  have hSmall : ∀ᶠ i in l, r i+|η i|<d := hFit.eventually (Iio_mem_nhds hd)
  have hBound : ∀ᶠ i in l,
      ‖∫ s in 0..r i, F i s‖≤(2*C/d)*(r i)^(1/2:ℝ) := by
    filter_upwards [hSmall,hR,hInt,hPhys] with i hi hiR hFi hHi
    have hSep (s : ℝ) (hs : s∈Ioo 0 (r i)) : d≤‖point i s-w‖ := by
      have hEq : point i s-A = (if right then (s:ℂ) else -(s:ℂ))+(η i:ℂ)*I := by
        unfold point
        ring
      have hδ : ‖point i s-A‖≤s+|η i| := by
        rw [hEq]
        apply (norm_add_le _ _).trans_eq
        cases right <;> simp [Complex.norm_mul,Complex.norm_real,abs_of_pos hs.1]
      have htri : ‖A-w‖≤‖point i s-A‖+‖point i s-w‖ := by
        calc
          ‖A-w‖ = ‖(A-point i s)+(point i s-w)‖ := by congr 1; ring
          _ ≤ ‖(A-point i s)‖+‖point i s-w‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev A (point i s)]
      change ‖A-w‖/2 ≤ ‖point i s-w‖
      dsimp [d] at hi
      linarith only [hδ,htri,hi,hs.2]
    exact physical_horizontal_tip_halfcap_weighted_flux_bound A w (H i) (η i) (r i)
      C d right hiR hC hd hFi hSep hHi
  have hRoot : Tendsto (fun i => (r i)^(1/2:ℝ)) l (𝓝 0) := by
    have hSqrt : Tendsto (fun i => Real.sqrt (r i)) l (𝓝 (0:ℝ)) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hr)
    simpa only [Real.sqrt_eq_rpow] using hSqrt
  have hTo : Tendsto (fun i => (2*C/d)*(r i)^(1/2:ℝ)) l (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hRoot
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [hBound,hTo.eventually (Iio_mem_nhds he)] with i hbi hei
  rw [dist_zero_right]
  exact hbi.trans_lt hei

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_tip_horizontal_halfcap_weighted_flux_tendsto_zero
