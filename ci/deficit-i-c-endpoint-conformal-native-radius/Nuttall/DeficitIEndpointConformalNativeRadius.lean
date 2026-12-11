import Nuttall.DeficitIEndpointConformalLipBankLabels

/-! Exact tangent of the same physical W through its actual
model arclength identity. Positive radial speed is the checked
native arclength-inverse derivative, not physical Im monotonicity. -/
namespace Nuttall.DeficitI

open Complex Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

private theorem complex_comp_real_hasDerivAt
    {F : ℂ→ℂ} {g : ℝ→ℂ} {L v : ℂ} {s : ℝ}
    (hF : HasDerivAt F L (g s)) (hg : HasDerivAt g v s) :
    HasDerivAt (fun t : ℝ => F (g t)) (L*v) s := by
  have H := (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hg
  change HasDerivAt (fun t : ℝ => F (g t)) (v*L) s at H
  simpa only [mul_comm] using H

/-- Differentiate the literal local model identity of the
same native physical W. After rotation to put the basepoint
on the positive axis the tangent has an exact real radial
part and the exact angular derivative part. -/
theorem conformalPolarLip_tangent_of_native_radius
    {F : ℂ→ℂ} {W : ℝ→ℂ} {rad Θ : ℝ→ℝ} {s speed β : ℝ} {v derF : ℂ}
    (hW : HasDerivAt W v s) (hF : HasDerivAt F derF (W s))
    (hr : HasDerivAt rad speed s) (hΘ : HasDerivAt Θ β ((rad s)^2))
    (hModel : (fun t : ℝ => F (W t)) =ᶠ[𝓝 s]
      (fun t : ℝ => (rad t:ℂ)*Complex.exp (((Θ ((rad t)^2):ℝ):ℂ)*Complex.I))) :
    let angle := ((Θ ((rad s)^2):ℝ):ℂ)*Complex.I
    let ω := Complex.exp (-angle)
    ω*F (W s)=(rad s:ℂ) ∧
      ω*(derF*v)=(speed:ℂ)*(1+((2*(rad s)^2*β:ℝ):ℂ)*Complex.I) := by
  intro angle ω
  let angleAt (t : ℝ) := ((Θ ((rad t)^2):ℝ):ℂ)*Complex.I
  have hr2 : HasDerivAt (fun t : ℝ => (rad t)^2) (2*rad s*speed) s := by
    convert hr.pow 2 using 1 <;> ring
  have hθ : HasDerivAt (fun t : ℝ => Θ ((rad t)^2)) (β*(2*rad s*speed)) s :=
    hΘ.comp s hr2
  have hAngle : HasDerivAt angleAt (((β*(2*rad s*speed):ℝ):ℂ)*Complex.I) s :=
    hθ.ofReal_comp.mul_const Complex.I
  have hExp : HasDerivAt (fun t : ℝ => Complex.exp (angleAt t))
      (Complex.exp angle*((((β*(2*rad s*speed):ℝ):ℂ))*Complex.I)) s :=
    complex_comp_real_hasDerivAt (Complex.hasDerivAt_exp (angleAt s)) hAngle
  have hProd := hr.ofReal_comp.mul hExp
  have hPhys := complex_comp_real_hasDerivAt hF hW
  have hDiff : derF*v=(speed:ℂ)*Complex.exp angle+
      (rad s:ℂ)*(Complex.exp angle*((((β*(2*rad s*speed):ℝ):ℂ))*Complex.I)) :=
    hPhys.unique (hProd.congr_of_eventuallyEq hModel)
  have hUnits : ω*Complex.exp angle=1 := by
    rw [show ω=Complex.exp (-angle) from rfl,Complex.exp_neg]
    exact inv_mul_cancel₀ (Complex.exp_ne_zero _)
  have hPoint : F (W s)=(rad s:ℂ)*Complex.exp angle := hModel.eq_of_nhds
  constructor
  · rw [hPoint,show ω*((rad s:ℂ)*Complex.exp angle)=(rad s:ℂ)*(ω*Complex.exp angle) by ring,
      hUnits,mul_one]
  · rw [hDiff]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
    linear_combination
      ((speed:ℂ)*(1+(2:ℂ)*(rad s:ℂ)^2*(β:ℂ)*Complex.I))*hUnits

/-- Ready-to-use actual endpoint normal labels from an
arclength chart of the physical ray or turn. The exact
local polar identity and native positive radial derivative
are the only new geometric inputs to the previous theorem. -/
theorem endpointPolarLipRegion_eventually_upward_banks_of_native_radius
    {F : ℂ→ℂ} {W : ℝ→ℂ} {rad Θ : ℝ→ℝ} {s speed β : ℝ} {v derF : ℂ}
    (tipUpper right : Bool)
    (hW : HasDerivAt W v s) (hF : HasDerivAt F derF (W s))
    (hr : HasDerivAt rad speed s) (hΘ : HasDerivAt Θ β ((rad s)^2))
    (hsp : 0<speed) (hr0 : 0<rad s)
    (hModel : (fun t : ℝ => F (W t)) =ᶠ[𝓝 s]
      (fun t : ℝ => (rad t:ℂ)*Complex.exp (((Θ ((rad t)^2):ℝ):ℂ)*Complex.I))) :
    let ω := Complex.exp (-(((Θ ((rad s)^2):ℝ):ℂ)*Complex.I))
    let ε : ℝ := if tipUpper then -1 else 1
    let gap (τ t : ℝ) := rotatedPolarLipGap Θ (rad s)
      (ω*F (openedLipPhysicalNormal (W s) v (ε*τ) t))
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right (gap 1 t)=
      (if right then some false else none)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right (gap (-1) t)=
      (if right then none else some true)) := by
  intro ω ε gap
  obtain ⟨h0,hTan⟩ := conformalPolarLip_tangent_of_native_radius hW hF hr hΘ hModel
  exact endpointPolarLipRegion_eventually_upward_banks (ω:=ω)
    tipUpper right hF h0 hTan hsp hr0 hΘ

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.conformalPolarLip_tangent_of_native_radius
#print axioms Nuttall.DeficitI.endpointPolarLipRegion_eventually_upward_banks_of_native_radius
