import Nuttall.DeficitIIFirstModeNativeRayClearance
import Nuttall.DeficitIPhysicalMomentSourceGeometry

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Literal upper and lower vertical probes have the same horizontal
displacement. The lower ray reverses both the tangent and orientation.
The parameter s is measured from the circle, not the old endpoint. -/
theorem firstMode_native_ray_probe_cartPoint
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (tip : Bool) {a b ρ s : ℝ} (hs : 0<s)
    (hTip : (G.E tip).chart.tip=cartPoint a (if tip then b else -b))
    (hRad : (G.E tip).ρ=ρ)
    (hOut : (G.E tip).o=if tip then I else -I)
    (τ v : ℝ) :
    d10StoppedProbe circle kind τ v (c61RayIndex G tip) s =
      cartPoint (a-τ*v) (if tip then b+(ρ+s) else -b-(ρ+s)) := by
  let A := (G.E tip).analyticSource (.inr none)
  have he : d10StoppedSource G.E G.N G.R (c61RayIndex G tip) = A := rfl
  have hS : s∈(G.E tip).support (.inr none) := hs
  have hp := (G.E tip).analyticSource_point (.inr none) hS
  have ht := (G.E tip).analyticSource_tangent (.inr none) hS
  change A.point s = (G.E tip).outRay s at hp
  change A.tangent s = (G.E tip).o at ht
  have ho : d10StoppedOrientation circle kind (c61RayIndex G tip) =
      (if tip then (1:ℝ) else -1) := by cases tip <;> rfl
  simp only [d10StoppedProbe,he,hp,ht,ho]
  unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay
  rw [hTip,hRad,hOut]
  cases tip <;>
    simp [cartPoint] <;>
    push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Both genuine positive normal displacements leave the original
source at any positive arclength point of either vertical ray. They
are nonreal, independently of any exceptional-set representation. -/
theorem firstMode_native_ray_probe_off_original_source_and_real
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (tip : Bool) {a b ρ s v τ : ℝ} {χ : ℝ → ℝ}
    (hs : 0<s) (hb : 0<b) (hρ : 0<ρ) (hv : 0<v) (hτ : τ ≠ 0)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hTip : (G.E tip).chart.tip=cartPoint a (if tip then b else -b))
    (hRad : (G.E tip).ρ=ρ)
    (hOut : (G.E tip).o=if tip then I else -I) :
    let w := d10StoppedProbe circle kind τ v (c61RayIndex G tip) s
    w ∉ range (physicalMomentPoint a b χ) ∧ w.im ≠ 0 := by
  intro w
  have hw : w = cartPoint (a-τ*v) (if tip then b+(ρ+s) else -b-(ρ+s)) :=
    firstMode_native_ray_probe_cartPoint G circle kind tip hs hTip hRad hOut τ v
  constructor
  · rw [physicalMomentPoint_range_eq hEnds]
    rintro (hc|hRay)
    · have hI := hc.1
      rw [hw,cartPoint_im] at hI
      cases tip
      · simp only [Bool.false_eq_true,if_false] at hI
        linarith only [hI.1,hρ,hs]
      · simp only [if_true] at hI
        linarith only [hI.2,hρ,hs]
    · have hRe := hRay.1
      rw [hw,cartPoint_re] at hRe
      have hh : τ*v = 0 := by linarith only [hRe]
      exact (mul_ne_zero hτ hv.ne') hh
  · rw [hw,cartPoint_im]
    cases tip <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      linarith only [hb,hρ,hs]

end
end Nuttall.DeficitII
