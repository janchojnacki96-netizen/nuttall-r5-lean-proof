import Nuttall.DeficitIIFirstModeD9NativeRayExactProbe

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Bounded physical radius on the literal native ray places its true
arclength parameter in the corresponding compact initial panel. -/
theorem firstMode_native_ray_mem_compact_panel_of_norm_lt
    (G : D10ActualStoppedContour) (tip : Bool)
    {a b ρ s T : ℝ} (hb : 0<b) (hρ : 0<ρ) (hs : 0<s)
    (hTip : (G.E tip).chart.tip=cartPoint a (if tip then b else -b))
    (hRad : (G.E tip).ρ=ρ)
    (hOut : (G.E tip).o=if tip then I else -I)
    (hNear : ‖(d10StoppedSource G.E G.N G.R (c61RayIndex G tip)).point s‖ < T) :
    s∈Icc 0 T := by
  let A := d10StoppedSource G.E G.N G.R (c61RayIndex G tip)
  have he : A = (G.E tip).analyticSource (.inr none) := rfl
  have hS : s∈(G.E tip).support (.inr none) := hs
  have hPt : A.point s = (G.E tip).outRay s := by
    rw [he]
    exact (G.E tip).analyticSource_point (.inr none) hS
  have hRay : (G.E tip).outRay s =
      cartPoint a (if tip then b+(ρ+s) else -b-(ρ+s)) := by
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
    rw [hTip,hRad,hOut]
    cases tip <;> simp [cartPoint] <;> push_cast <;> ring
  have hI : |(A.point s).im| < T :=
    (Complex.abs_im_le_norm (A.point s)).trans_lt hNear
  have hPos : 0≤b+(ρ+s) := by positivity
  have hz : |(A.point s).im| = b+(ρ+s) := by
    rw [hPt,hRay,cartPoint_im]
    cases tip
    · simp only [Bool.false_eq_true,if_false]
      rw [show -b-(ρ+s)=-(b+(ρ+s)) by ring,abs_neg,abs_of_nonneg hPos]
    · simp only [if_true,abs_of_nonneg hPos]
  rw [hz] at hI
  exact ⟨hs.le,by linarith only [hI,hb,hρ]⟩

end
end Nuttall.DeficitII
