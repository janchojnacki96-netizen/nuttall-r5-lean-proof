import Nuttall.DeficitIEndpointPolarLipArgRegion

/-! The two model lips of one actual endpoint prescribe one
angular lens classifier. Near either regular lip the other
inequality is inactive by the true angular separation. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Both lips at one tip in the same model chart. Upper/lower
are in the model plane; the Option label is that of the true
upward physical opening. -/
def endpointTwoLipAngularRegion (tipUpper : Bool) (angle : ℝ→ℝ) (z : ℂ) :
    Option Bool :=
  if angle (‖z‖^2)<z.arg then some tipUpper
  else if z.arg< -angle (‖z‖^2) then some (!tipUpper)
  else none

def endpointSignedLipAngle (tipUpper right : Bool) (angle : ℝ→ℝ) (x : ℝ) : ℝ :=
  if endpointLensUpper tipUpper right then angle x else -angle x

/-- Exact identification of the actual two-lip angular region
near the regular chosen bank with the conformal polar gap.
The closed cut, the opposite lip, and the tip are not put in
this open local chart. -/
theorem endpointTwoLipAngularRegion_eventually_eq_gap
    (tipUpper right : Bool) (angle : ℝ→ℝ) (r : ℝ) (z₀ : ℂ)
    (hSlit : z₀∈Complex.slitPlane)
    (hA : ContinuousAt angle (‖z₀‖^2)) (hPos : 0<angle (‖z₀‖^2))
    (hArg : z₀.arg=endpointSignedLipAngle tipUpper right angle (‖z₀‖^2)) :
    let Θ := endpointSignedLipAngle tipUpper right angle
    (fun z => endpointTwoLipAngularRegion tipUpper angle z) =ᶠ[𝓝 z₀]
      (fun z => endpointPolarLipRegion tipUpper right
        (rotatedPolarLipGap Θ r (Complex.exp (((-Θ (r^2):ℝ):ℂ)*Complex.I)*z))) := by
  intro Θ
  have hAng : ContinuousAt Θ (‖z₀‖^2) := by
    by_cases hs : endpointLensUpper tipUpper right = true
    · have hEq : Θ=angle := by
        funext x
        simp only [Θ,endpointSignedLipAngle,if_pos hs]
      rw [hEq]
      exact hA
    · have hEq : Θ=-angle := by
        funext x
        change Θ x= -(angle x)
        simp only [Θ,endpointSignedLipAngle,if_neg hs]
      rw [hEq]
      exact hA.neg
  have hGap := endpointArgLipRegion_eventually_eq_gap tipUpper right Θ r z₀ hSlit hAng hArg
  have hT : Tendsto (fun z : ℂ => angle (‖z‖^2)) (𝓝 z₀) (𝓝 (angle (‖z₀‖^2))) :=
    hA.tendsto.comp ((continuous_norm.pow 2).continuousAt.tendsto)
  have ha : ∀ᶠ z : ℂ in 𝓝 z₀, 0<angle (‖z‖^2) := hT.eventually (Ioi_mem_nhds hPos)
  have hArgT := (Complex.continuousAt_arg hSlit).tendsto
  have hUp (H : 0<z₀.arg) : ∀ᶠ z : ℂ in 𝓝 z₀, 0<z.arg :=
    hArgT.eventually (Ioi_mem_nhds H)
  have hDown (H : z₀.arg<0) : ∀ᶠ z : ℂ in 𝓝 z₀, z.arg<0 :=
    hArgT.eventually (Iio_mem_nhds H)
  apply Filter.EventuallyEq.trans _ hGap
  cases tipUpper <;> cases right
  · have hb : z₀.arg<0 := by simpa [hArg,endpointSignedLipAngle,endpointLensUpper] using (neg_lt_zero.mpr hPos)
    filter_upwards [ha,hDown hb] with z hz hz'
    have hx : ¬ angle (‖z‖^2)<z.arg := not_lt_of_ge (hz'.le.trans hz.le)
    simp [endpointTwoLipAngularRegion,endpointArgLipRegion,Θ,endpointSignedLipAngle,endpointLensUpper,hx]
  · have hb : 0<z₀.arg := by simpa [hArg,endpointSignedLipAngle,endpointLensUpper] using hPos
    filter_upwards [ha,hUp hb] with z hz hz'
    have hx : ¬ z.arg< -angle (‖z‖^2) := not_lt_of_ge ((neg_nonpos.mpr hz.le).trans hz'.le)
    simp [endpointTwoLipAngularRegion,endpointArgLipRegion,Θ,endpointSignedLipAngle,endpointLensUpper,hx]
  · have hb : 0<z₀.arg := by simpa [hArg,endpointSignedLipAngle,endpointLensUpper] using hPos
    filter_upwards [ha,hUp hb] with z hz hz'
    have hx : ¬ z.arg< -angle (‖z‖^2) := not_lt_of_ge ((neg_nonpos.mpr hz.le).trans hz'.le)
    simp [endpointTwoLipAngularRegion,endpointArgLipRegion,Θ,endpointSignedLipAngle,endpointLensUpper,hx]
  · have hb : z₀.arg<0 := by simpa [hArg,endpointSignedLipAngle,endpointLensUpper] using (neg_lt_zero.mpr hPos)
    filter_upwards [ha,hDown hb] with z hz hz'
    have hx : ¬ angle (‖z‖^2)<z.arg := not_lt_of_ge (hz'.le.trans hz.le)
    simp [endpointTwoLipAngularRegion,endpointArgLipRegion,Θ,endpointSignedLipAngle,endpointLensUpper,hx]

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.endpointTwoLipAngularRegion_eventually_eq_gap
