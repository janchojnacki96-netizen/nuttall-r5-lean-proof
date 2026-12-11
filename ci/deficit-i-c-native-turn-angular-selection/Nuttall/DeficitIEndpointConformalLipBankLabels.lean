import Nuttall.DeficitIConformalPolarLipNormalGap
import Nuttall.DeficitIOpenedLipGraphNormalSides
import Nuttall.DeficitILensPhysicalOrientation
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Endpoint charts preserve the directed normal sign without
assuming the physical ordinate is monotone. The actual model
tangent and the true radial speed are read in the same chart. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Chain rule for the true physical normal in a rotated
holomorphic chart. The derivative input is the rotated tangent
of the actual model polar lip at the same parameter. -/
theorem conformalPolarLipNormal_hasDerivAt
    {F : ℂ→ℂ} {w v derF ω : ℂ} {σ speed r β : ℝ}
    (hF : HasDerivAt F derF w)
    (hTan : ω*(derF*v)=(speed:ℂ)*(1+((2*r^2*β:ℝ):ℂ)*Complex.I)) :
    HasDerivAt (fun t : ℝ => ω*F (openedLipPhysicalNormal w v σ t))
      (((σ*speed:ℝ):ℂ)*(Complex.I-((2*r^2*β:ℝ):ℂ))) 0 := by
  have hMul : HasDerivAt (fun t : ℝ => ((σ*t:ℝ):ℂ)) (σ:ℂ) 0 :=
    (hasDerivAt_const_mul σ).ofReal_comp
  have hN : HasDerivAt (openedLipPhysicalNormal w v σ) (((σ:ℂ)*Complex.I)*v) 0 :=
    ((hMul.mul_const Complex.I).mul_const v).const_add w
  have h0 : w=openedLipPhysicalNormal w v σ 0 := by simp [openedLipPhysicalNormal]
  have hC := (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hN h0
  change HasDerivAt (fun t : ℝ => F (openedLipPhysicalNormal w v σ t))
    ((((σ:ℂ)*Complex.I)*v)*derF) 0 at hC
  have hDer : ω*((((σ:ℂ)*Complex.I)*v)*derF)=
      (((σ*speed:ℝ):ℂ)*(Complex.I-((2*r^2*β:ℝ):ℂ))) := by
    calc
      ω*((((σ:ℂ)*Complex.I)*v)*derF)=((σ:ℂ)*Complex.I)*(ω*(derF*v)) := by ring
      _ = _ := by
        rw [hTan]
        simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
        linear_combination ((σ:ℂ)*(speed:ℂ)*(2*(r:ℂ)^2*(β:ℂ)))*Complex.I_sq
  simpa only [hDer] using hC.const_mul ω

/-- Local model label relative to a particular opened endpoint
lip. Inside is toward the negative axis: counterclockwise of
the upper model lip, clockwise of the lower model lip. This
local sector test is only used on the regular lip's open face. -/
def endpointPolarLipRegion (tipUpper right : Bool) (gap : ℝ) : Option Bool :=
  if (if endpointLensUpper tipUpper right then 0<gap else gap<0)
  then some (!right) else none

/-- Directed physical plus/minus labels for the actual
conformal endpoint normal. The native radial tangent points
away from its tip. Its physical upward orientation is
therefore reversed at the upper tip, and preserved below. -/
theorem endpointPolarLipRegion_eventually_upward_banks
    {F : ℂ→ℂ} {w v derF ω : ℂ} {Θ : ℝ→ℝ} {speed r β : ℝ}
    (tipUpper right : Bool)
    (hF : HasDerivAt F derF w) (h0 : ω*F w=(r:ℂ))
    (hTan : ω*(derF*v)=(speed:ℂ)*(1+((2*r^2*β:ℝ):ℂ)*Complex.I))
    (hsp : 0<speed) (hr : 0<r) (hΘ : HasDerivAt Θ β (r^2)) :
    let ε : ℝ := if tipUpper then -1 else 1
    let gap (τ t : ℝ) := rotatedPolarLipGap Θ r
      (ω*F (openedLipPhysicalNormal w v (ε*τ) t))
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right (gap 1 t)=
      (if right then some false else none)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right (gap (-1) t)=
      (if right then none else some true)) := by
  intro ε gap
  have hSign (σ : ℝ) :
      (σ=1 → ∀ᶠ t in 𝓝[>] (0:ℝ), 0<rotatedPolarLipGap Θ r
        (ω*F (openedLipPhysicalNormal w v σ t))) ∧
      (σ= -1 → ∀ᶠ t in 𝓝[>] (0:ℝ), rotatedPolarLipGap Θ r
        (ω*F (openedLipPhysicalNormal w v σ t))<0) := by
    apply rotatedPolarLipGap_eventually_oriented_sign
      (conformalPolarLipNormal_hasDerivAt (σ:=σ) hF hTan) ?_ hr hΘ hsp
    simpa only [openedLipPhysicalNormal, mul_zero,Complex.ofReal_zero,zero_mul,add_zero] using h0
  cases tipUpper <;> cases right
  · constructor
    · filter_upwards [(hSign 1).1 rfl] with t ht
      simp [endpointPolarLipRegion,endpointLensUpper,gap,ε,ht.not_gt]
    · filter_upwards [(hSign (-1)).2 rfl] with t ht
      simp [endpointPolarLipRegion,endpointLensUpper,gap,ε,ht]
  · constructor
    · filter_upwards [(hSign 1).1 rfl] with t ht
      simp [endpointPolarLipRegion,endpointLensUpper,gap,ε,ht]
    · filter_upwards [(hSign (-1)).2 rfl] with t ht
      simp [endpointPolarLipRegion,endpointLensUpper,gap,ε,ht.not_gt]
  · constructor
    · filter_upwards [(hSign (-1)).2 rfl] with t ht
      simp [endpointPolarLipRegion,endpointLensUpper,gap,ε,ht.not_gt]
    · filter_upwards [(hSign 1).1 rfl] with t ht
      simp [endpointPolarLipRegion,endpointLensUpper,gap,ε,ht]
  · constructor
    · filter_upwards [(hSign (-1)).2 rfl] with t ht
      simp [endpointPolarLipRegion,endpointLensUpper,gap,ε,ht]
    · filter_upwards [(hSign 1).1 rfl] with t ht
      simp [endpointPolarLipRegion,endpointLensUpper,gap,ε,ht.not_gt]

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.conformalPolarLipNormal_hasDerivAt
#print axioms Nuttall.DeficitI.endpointPolarLipRegion_eventually_upward_banks
