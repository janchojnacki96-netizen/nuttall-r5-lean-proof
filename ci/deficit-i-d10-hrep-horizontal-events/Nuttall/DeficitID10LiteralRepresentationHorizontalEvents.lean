import Nuttall.DeficitID10LiteralRepresentationAway
import Nuttall.DeficitICauchyActualStoppedHFarRight
import Nuttall.DeficitICauchyHorizontalEventProbeAvoidance

/-! Restore the literal finite-face identity at every far-right
horizontal event point, so its exceptional lines can be clipped.
The analytic right-hand side is proved from the existing D9 bounds
and the exact same native L² density, not a new measure. -/

noncomputable section

namespace Nuttall.DeficitI.D10NativeBoundaryData

open Complex Set Filter MeasureTheory
open scoped Topology Matrix Matrix.Norms.Operator BigOperators

set_option autoImplicit false

variable {E : Bool→CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
  {R : D8StoppedArcRefinement N} {q ρ b : ℝ} {Sasm : Set ℂ} {H : ℂ→D8Row}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- The exact integral on the right of the D10 identity is
holomorphic off the true native contour, including points where
the horizontal finite-face construction changes its framing. -/
theorem literalIntegral_coordinate_analyticOnNhd
    (D : D10NativeBoundaryData E N R q ρ b Sasm H)
    (hSasm : Sasm=⋃ i, (d10StoppedSource E N R i).closedSource) (k : Fin 2) :
    AnalyticOnNhd ℂ (fun z => (D.literalIntegral z).ofLp k) Sasmᶜ := by
  let A := d10StoppedSource E N R
  let e := d10StoppedOrientation D.circle D.kind (E := E) (N := N) (R := R)
  have budget : D9ScalarBudget q ρ D.aL D.aV D.Ap D.Am D.BL D.BV (D.C^2*D.B) :=
    d9_scalar_budget_of_manuscript q ρ D.aL D.aV D.Ap D.Am D.BL D.BV (D.C^2*D.B) b
      D.hq D.hL D.hb D.hAp D.hBL D.hBV D.hradius D.haL D.haV D.hthreshold D.hlarge
  have hBound (i : D8StoppedArcIndex E N R) : ∀ᵐ s ∂volume.restrict (A i).support,
      ‖D.Δ i s‖ ≤ d9JumpConstant D.Ap D.Am D.BL D.BV / (q*ρ^2) :=
    (D.hCases i).mono fun s hs => budget.matrix_bound _ hs
  obtain ⟨g,_,hCoordinate,_⟩ :=
    d8Exists_nativePaddedJumpDensity_of_factors (fun i => (A i).support)
      (fun i => (A i).support_measurable) D.Hminus D.Δ D.hFin hBound D.hMeas
  let f (j : D8StoppedArcIndex E N R) : CauchyArcL2 := (d8TraceRowCoordinate g k).ofLp j
  have hId : (fun z => (D.literalIntegral z).ofLp k) =
      fun z => ∑ j, (A j).apply (e j:ℂ) (f j) z := by
    funext z
    change (∑ j, ∫ s in (A j).support,
      (cauchyArcCauchyScale (e j:ℂ) * ((A j).tangent s/((A j).point s-z))) *
          (d8RowMul (D.Hminus j s) (D.Δ j s)).ofLp k) =
      (∑ j, (A j).apply (e j:ℂ) (f j) z)
    apply Finset.sum_congr rfl
    intro j _
    exact ((A j).apply_eq_literalDensity (e j:ℂ) (f j)
      (fun s => (d8RowMul (D.Hminus j s) (D.Δ j s)).ofLp k) (hCoordinate j k) z).symm
  rw [hId,hSasm]
  exact cauchyFiniteContour_analyticOnNhd A (fun j => (e j:ℂ)) f

set_option maxRecDepth 4096 in
/-- If the face-built identity initially omits all horizontal event
heights, continuity of the literal exterior branch beyond Xcut and
the genuinely analytic integral restore all those far-right points.
Only the clipped event lines and actual internal interfaces remain. -/
theorem representation_away_of_offHorizontalEvents
    (D : D10NativeBoundaryData E N R q ρ b Sasm H)
    {J : Set ℂ} (hJ : IsClosed J)
    (hSasm : Sasm=⋃ i, (d10StoppedSource E N R i).closedSource)
    (Y : Finset ℝ) (Xcut : ℝ)
    (hExt : ∀ (k : Fin 2) z, z∉Sasm → z∉J → Xcut<z.re →
      ContinuousAt (fun w => (H w).ofLp k) z)
    (hRep : ∀ (k : Fin 2) z, z∉Sasm → z∉J → z.im∉Y →
      (H z).ofLp k=(D.literalIntegral z).ofLp k) :
    ∀ (k : Fin 2) z, z∉Sasm → z∉J∪cauchyHorizontalEventExceptions Y Xcut →
      (H z).ofLp k=(D.literalIntegral z).ofLp k := by
  intro k z hz hBad
  have hzJ : z∉J := fun h => hBad (Or.inl h)
  by_cases hy : z.im∈Y
  · have hx : Xcut<z.re := lt_of_not_ge (fun h => hBad (Or.inr ⟨hy,h⟩))
    have hS : IsClosed Sasm := by
      rw [hSasm]
      exact isClosed_iUnion_of_finite (fun i => (d10StoppedSource E N R i).isClosed_closedSource)
    have hN : Sasmᶜ∩Jᶜ∈𝓝 z := (hS.isOpen_compl.inter hJ.isOpen_compl).mem_nhds ⟨hz,hzJ⟩
    exact continuousAt_eq_of_eq_off_finite_horizontal_events Y hN (hExt k z hz hzJ hx)
      ((D.literalIntegral_coordinate_analyticOnNhd hSasm k z hz).continuousAt)
      (fun w hm hy => hRep k w hm.1 hm.2 hy)
  · exact hRep k z hz hzJ hy

end Nuttall.DeficitI.D10NativeBoundaryData
