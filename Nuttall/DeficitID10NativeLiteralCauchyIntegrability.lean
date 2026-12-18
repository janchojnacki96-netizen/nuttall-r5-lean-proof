import Nuttall.DeficitID10NativeBoundaryData

namespace Nuttall.DeficitI.D10NativeBoundaryData

open Complex Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

/-- The literal native scalar weighted integrand needed by B's
finite-face exhaustion is already integrable off the true carrier.
Use the exact D10 record's minus bank and jump. The numeric slack
β does not mean the physical endpoint height. No representation
identity or assertion on the artificial exception set is assumed. -/
theorem literalWeighted_integrableOn
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} {q ρ β : ℝ}
    {Sasm : Set ℂ} {H : ℂ → D8Row}
    (W : D10NativeBoundaryData E N R q ρ β Sasm H)
    (hCarrier : Sasm=⋃ i, (d10StoppedSource E N R i).closedSource)
    {z : ℂ} (hz : z∉Sasm) (i : D8StoppedArcIndex E N R) (k : Fin 2) :
    let A := d10StoppedSource E N R
    let σ := (d10StoppedOrientation W.circle W.kind i : ℂ)
    IntegrableOn (fun s => (cauchyArcCauchyScale σ * ((A i).tangent s/((A i).point s-z))) *
      (d8RowMul (W.Hminus i s) (W.Δ i s)).ofLp k) (A i).support volume := by
  intro A σ
  have budget : D9ScalarBudget q ρ W.aL W.aV W.Ap W.Am W.BL W.BV (W.C^2*W.B) :=
    d9_scalar_budget_of_manuscript q ρ W.aL W.aV W.Ap W.Am W.BL W.BV (W.C^2*W.B) β
      W.hq W.hL W.hb W.hAp W.hBL W.hBV W.hradius W.haL W.haV W.hthreshold W.hlarge
  have hBound (j : D8StoppedArcIndex E N R) : ∀ᵐ s ∂volume.restrict (A j).support,
      ‖W.Δ j s‖ ≤ d9JumpConstant W.Ap W.Am W.BL W.BV / (q*ρ^2) :=
    (W.hCases j).mono fun _ hs => budget.matrix_bound _ hs
  obtain ⟨g,_,hCoordinate,_⟩ :=
    d8Exists_nativePaddedJumpDensity_of_factors (fun j => (A j).support)
      (fun j => (A j).support_measurable) W.Hminus W.Δ W.hFin hBound W.hMeas
  let f : CauchyArcL2 := (d8TraceRowCoordinate g k).ofLp i
  have hz' : z∉(A i).closedSource := fun hi => hz (hCarrier.symm ▸ mem_iUnion_of_mem i hi)
  obtain ⟨δ,hδ,hGap⟩ := (A i).gap_of_notMem_closedSource hz'
  have hI := ((A i).hasDerivAt_of_gap σ f hδ hGap).1
  apply hI.congr_fun_ae
  filter_upwards [ae_restrict_of_ae (hCoordinate i k),
    ae_restrict_mem (A i).support_measurable] with s hs hm
  have hEq : f s = (d8RowMul (W.Hminus i s) (W.Δ i s)).ofLp k := by
    simpa only [f,indicator_of_mem hm] using hs
  exact congrArg (fun v : ℂ => (cauchyArcCauchyScale σ * ((A i).tangent s/((A i).point s-z))) * v) hEq

end
end Nuttall.DeficitI.D10NativeBoundaryData

#print axioms Nuttall.DeficitI.D10NativeBoundaryData.literalWeighted_integrableOn
