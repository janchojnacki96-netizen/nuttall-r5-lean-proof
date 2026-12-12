import Nuttall.DeficitIEndpointConformalNativeRadius
import Nuttall.DeficitICauchyArclengthParam

/-! Actual conformal endpoint label transport through the
existing D native arclength parametrization of the radial
parent. Neither W, its tangent, nor the radial speed is
chosen independently of the parent. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- The native chart on a radial parent provides the positive
inverse arclength derivative used by the conformal side test.
The literal model identity is required only near the chosen
radial parameter, and is pulled back along the same inverse. -/
theorem CauchyRegularCurveData.conformal_opened_endpointLip_banks
    {γ v w : ℝ→ℂ} {lo a b hi m M V s β : ℝ} {F : ℂ→ℂ} {derF : ℂ}
    {Θ : ℝ→ℝ}
    (D : CauchyRegularCurveData γ v w lo a b hi m M V)
    (tipUpper right : Bool)
    (hs : s∈Icc 0 (cauchyCurveArclength v a b)) :
    let rad := cauchyCurveArclengthInv v a lo hi
    let W := cauchyCurveArclengthParam γ v a lo hi
    let tangent := cauchyCurveArclengthTangent v a lo hi
    let ω := Complex.exp (-(((Θ ((rad s)^2):ℝ):ℂ)*Complex.I))
    let ε : ℝ := if tipUpper then -1 else 1
    let gap (τ t : ℝ) := rotatedPolarLipGap Θ (rad s)
      (ω*F (openedLipPhysicalNormal (W s) (tangent s) (ε*τ) t))
    HasDerivAt F derF (W s) →
    HasDerivAt Θ β ((rad s)^2) →
    0<rad s →
    (∀ x∈Ioo lo hi, F (γ x)=(x:ℂ)*Complex.exp (((Θ (x^2):ℝ):ℂ)*Complex.I)) →
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right (gap 1 t)=
      (if right then some false else none)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right (gap (-1) t)=
      (if right then none else some true)) := by
  intro rad W tangent ω ε gap hF hΘ hr0 hModel
  have hInt : rad s∈Ioo lo hi := D.compact_subset (D.inverse_mem hs)
  let speed := ‖v (rad s)‖⁻¹
  have hsp : 0<speed := inv_pos.mpr (norm_pos_iff.mpr (D.regular _ hInt))
  have hR : HasDerivAt rad speed s := (D.inverse_hasStrictDerivAt hs).hasDerivAt
  have hW : HasDerivAt W (tangent s) s := by
    have H := (D.curve_deriv _ hInt).scomp s hR
    unfold W tangent cauchyCurveArclengthParam cauchyCurveArclengthTangent cauchyCurveUnitTangent
    exact H
  have hNear : ∀ᶠ t in 𝓝 s, rad t∈Ioo lo hi :=
    hR.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hInt)
  have hLiteral : (fun t : ℝ => F (W t)) =ᶠ[𝓝 s]
      (fun t : ℝ => (rad t:ℂ)*Complex.exp (((Θ ((rad t)^2):ℝ):ℂ)*Complex.I)) := by
    filter_upwards [hNear] with t ht
    exact hModel (rad t) ht
  exact endpointPolarLipRegion_eventually_upward_banks_of_native_radius
    tipUpper right hW hF hR hΘ hsp hr0 hLiteral

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyRegularCurveData.conformal_opened_endpointLip_banks
