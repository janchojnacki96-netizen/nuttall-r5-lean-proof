import Nuttall.DeficitICauchyActualNativeRefinementConstructors
import Nuttall.DeficitICauchyLensTurnParallelJoin
import Nuttall.DeficitILensCommonCollar

/-! The actual stopped radial native cell inherits the exact
parent arclength, model radius and tangent. Interior of a native
cell is strictly inside the actual turn or clipped parallel
parent, not merely a point in the parent's closed image. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation

set_option autoImplicit false

private theorem inverse_mem_open_actual_parent
    {γ v w : ℝ→ℂ} {lo a b hi m M V x : ℝ}
    (D : CauchyRegularCurveData γ v w lo a b hi m M V)
    (hx : x∈Ioo 0 (cauchyCurveArclength v a b)) :
    cauchyCurveArclengthInv v a lo hi x ∈ Ioo a b := by
  have hM := D.inverse_strictMonoOn
  have hX := Ioo_subset_Icc_self hx
  have hLen : 0≤cauchyCurveArclength v a b := hx.1.le.trans hx.2.le
  constructor
  · simpa only [D.inverse_left] using hM ⟨le_rfl,hLen⟩ hX hx.1
  · simpa only [D.inverse_right] using hM hX ⟨hLen,le_rfl⟩ hx.2

set_option maxHeartbeats 1300000 in
theorem CauchyPhysicalNativeArcRefinement.stoppedRadialLiteral_open_cell_model
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    {Q : Scales} {tipCenter : ℂ} {L : ℂ→ℂ} {dlo dhi ρ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate tipCenter L Q.R Q.S dlo dhi Q.K)
    (bank parallel : Bool)
    (hW : W.StoppedRadialLiteral D bank parallel ρ Q.c₁ Q.C₁ stop)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi)
    (hStop₀ : 2*(Q.C₁*ρ)≤stop) (hStop : stop<Q.S)
    (k : Fin W.cells.count) {s : ℝ} (hs : s∈Ioo 0 W.length) :
    let d := Q.C₁*ρ
    let a := if parallel then 2*d else d
    let e := if parallel then stop else 2*d
    let ψ := fun t => D.Z (lensTransition ρ Q.c₁ Q.C₁ bank t)
    let v := d8PhysicalLensTurnD D.Z₁ ρ Q.c₁ Q.C₁ bank
    let x := W.start k+s
    let r := cauchyCurveArclengthInv v a (d/2) Q.S x
    x∈Ioo 0 (cauchyCurveArclength v a e) ∧ r∈Ioo a e ∧
      (W.cells.source k).point s=D.Z (lensTransition ρ Q.c₁ Q.C₁ bank r) ∧
      (W.cells.source k).tangent s=cauchyCurveArclengthTangent v a (d/2) Q.S x := by
  intro d a e ψ v x r
  have hP : W.LiteralParent (cauchyCurveArclengthParam ψ v a (d/2) Q.S)
      (cauchyCurveArclengthTangent v a (d/2) Q.S)
      (d8LensSubdivisionCurvature dlo dhi Q.K ρ Q.C₁) (cauchyCurveArclength v a e) := hW
  have hc := hP.cell k
  have hCell := (W.chart k).boundedParameterInterval
  have hX : x∈Ioo 0 W.parentLength := by
    change 0<W.start k+s ∧ W.start k+s<W.parentLength
    exact ⟨by linarith only [hCell.1,hs.1],by linarith only [hCell.2,hs.2]⟩
  rw [hP.parentLength] at hX
  have hC : 0<Q.C₁ := by linarith only [Q.c₁_pos,hSmall]
  have hCap : 2*(Q.C₁*ρ)<Q.S := hStop₀.trans_lt hStop
  have hR : r∈Ioo a e := by
    cases parallel
    · exact inverse_mem_open_actual_parent
        (D.regular_lensTurn bank hρ.1 Q.c₁_pos hC hSmall hdlo hdhi hCap) hX
    · exact inverse_mem_open_actual_parent
        (D.regular_lensParallel bank hρ.1 Q.c₁_pos hC hSmall hdlo hdhi hStop₀ hStop) hX
  have hsA : s∈(W.cells.source k).support := hc.support.symm ▸ Ioo_subset_Icc_self hs
  exact ⟨hX,hR,hc.point hsA,hc.tangent hsA⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyPhysicalNativeArcRefinement.stoppedRadialLiteral_open_cell_model
