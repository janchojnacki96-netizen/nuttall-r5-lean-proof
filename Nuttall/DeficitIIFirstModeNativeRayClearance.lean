import Nuttall.DeficitIIFirstModeFullForcing
import Nuttall.DeficitIActualStoppedAtlasNativeCircleAndRayRows
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI
noncomputable section

/-- Both exact native rays, including their attachment points in the
closure, have constant real coordinate. The clearance uses the saddle's
horizontal shift, so it remains valid at the height of the upper ray. -/
theorem c101_native_ray_closed_source_gap
    (stop : D10ActualStoppedContour)
    (tip : Bool) (c : ℂ) {a g : ℝ}
    (hTip : (stop.E tip).chart.tip.re = a)
    (hOut : (stop.E tip).o = if tip then I else -I)
    (hShift : g ≤ c.re-a) :
    ∀ v ∈ (d10StoppedSource stop.E stop.N stop.R
      (c61RayIndex stop tip)).closedSource, g ≤ ‖v-c‖ := by
  let j := c61RayIndex stop tip
  intro v hv
  change v ∈ (CauchyPhysicalNativeCells.physicalSource
    (d8StoppedArcParents stop.E stop.N stop.R) j).closedSource at hv
  have hs := (d8StoppedArcParents stop.E stop.N stop.R j.1).source_subset_parent j.2 hv
  have hMem : v ∈ ((stop.E tip).analyticSource (Sum.inr none)).closedSource := hs
  rw [(stop.E tip).ray_closedSource] at hMem
  obtain ⟨t,_,hEq⟩ := hMem
  have hx := congrArg Complex.re hEq
  unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay at hx
  rw [hOut] at hx
  have hRe : v.re=a := by
    cases tip <;>
      simpa [hTip,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.neg_re,Complex.I_re,Complex.I_im] using hx.symm
  have hr := (abs_le.mp (Complex.abs_re_le_norm (v-c))).1
  rw [Complex.sub_re,hRe] at hr
  linarith only [hShift,hr]

end
end Nuttall.DeficitII
