import Nuttall.DeficitICauchyNativeD9Physical
import Nuttall.DeficitICauchyNativeJumpDensityMeasurable

/-! D9 on the literal physical homogeneous jump density: B supplies
its integrated representation in the original physical coordinates,
and C supplies the actual L² minus trace and four norm cases.
The L² representative is formed on these very same native supports. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped BigOperators Topology Matrix Matrix.Norms.Operator

namespace Nuttall.DeficitI

set_option maxHeartbeats 2200000 in
theorem d9StoppedArcAssemble_literalDensity_vanish_of_manuscript
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (T : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E M R))
    {q ρ aL aV Ap Am BL BV C B b : ℝ}
    (certificate : D8StoppedArcMatrixCertificate E M R circle kind ((C^2*B)*(ρ^2)⁻¹) T)
    (hq : 0 < q) (hL : 1 ≤ Real.log q) (hb : 0 < b)
    (hAp : 0 ≤ Ap) (hBL : 0 ≤ BL) (hBV : 0 ≤ BV)
    (hradius : ρ = 1/(Real.log q)^2 ∨ ρ = 1/(Real.log q)^3)
    (haL : b/Real.log q ≤ aL) (haV : b/Real.log q ≤ aV)
    (hthreshold : 40320 ≤ b*Real.log q)
    (hlarge : 87178291200 * (2*Real.sqrt 2*(C^2*B)*d9JumpConstant Ap Am BL BV) ≤ (Real.log q)^2)
    (Sasm : Set ℂ) (H : ℂ → D8Row)
    (Hplus Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let ε := fun j : D8StoppedArcIndex E M R => d8StoppedContourOrientation circle kind j.1
    let Z := fun (τ h : ℝ) (i : D8StoppedArcIndex E M R) (s : ℝ) =>
      (A i).point s+((((ε i*τ)*h:ℝ):ℂ)*I)*(A i).tangent s
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support,
      d9FourJumpBounds q ρ aL aV Ap Am BL BV ‖Δ i s‖) →
    (∀ i j, i ≠ j → ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∉ (A j).closedSource) →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support, ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
      ∀ᶠ h in 𝓝[>] (0:ℝ), Z τ h i s ∉ Sasm) →
    (∀ i, MemLp (Hminus i) 2 (volume.restrict (A i).support)) →
    (∀ i, AEStronglyMeasurable (Δ i) (volume.restrict (A i).support)) →
    (∀ (k : Fin 2) z, z ∉ Sasm → (H z).ofLp k =
      ∑ j, ∫ s in (A j).support,
        (cauchyArcCauchyScale (ε j:ℂ) * ((A j).tangent s/((A j).point s-z))) *
          (d8RowMul (Hminus j s) (Δ j s)).ofLp k) →
    (∀ i k, ∀ᵐ s ∂volume.restrict (A i).support, Tendsto
      (fun h => (H (Z 1 h i s)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((Hplus i s).ofLp k))) →
    (∀ i k, ∀ᵐ s ∂volume.restrict (A i).support, Tendsto
      (fun h => (H (Z (-1) h i s)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((Hminus i s).ofLp k))) →
    (∀ i, ∀ᵐ s ∂(volume : Measure ℝ), s ∈ (A i).support →
      Hplus i s = d8RowMul (Hminus i s) (1+Δ i s)) →
    (∀ z ∉ Sasm, H z = 0) ∧
      (∀ i, (A i).support.indicator (Hminus i) =ᵐ[volume] (0 : ℝ → D8Row)) ∧
      ∀ i, (A i).support.indicator (fun s => d8RowMul (Hminus i s) (Δ i s)) =ᵐ[volume]
        (0 : ℝ → D8Row) := by
  intro A ε Z hCases hAnch hMiss hFin hMeas hLiteral hPlus hMinus hJump
  have budget : D9ScalarBudget q ρ aL aV Ap Am BL BV (C^2*B) :=
    d9_scalar_budget_of_manuscript q ρ aL aV Ap Am BL BV (C^2*B) b
      hq hL hb hAp hBL hBV hradius haL haV hthreshold hlarge
  have hBound (i : D8StoppedArcIndex E M R) : ∀ᵐ s ∂volume.restrict (A i).support,
      ‖Δ i s‖ ≤ d9JumpConstant Ap Am BL BV / (q*ρ^2) :=
    (hCases i).mono fun s hs => budget.matrix_bound _ hs
  obtain ⟨g,hG,hCoordinate,hSupport⟩ :=
    d8Exists_nativePaddedJumpDensity_of_factors (fun i => (A i).support)
      (fun i => (A i).support_measurable) Hminus Δ hFin hBound hMeas
  have hRep (k : Fin 2) (z : ℂ) (hz : z ∉ Sasm) : (H z).ofLp k =
      ∑ j, (A j).apply (ε j:ℂ) ((d8TraceRowCoordinate g k).ofLp j) z := by
    rw [hLiteral k z hz]
    apply Finset.sum_congr rfl
    intro j _
    exact (CauchyAnalyticSource.apply_eq_literalDensity (A j) (ε j:ℂ)
      ((d8TraceRowCoordinate g k).ofLp j) (fun s => (d8RowMul (Hminus j s) (Δ j s)).ofLp k)
      (hCoordinate j k) z).symm
  obtain ⟨hg,hOutside,hTraceZero⟩ :=
    d9StoppedArcAssemble_physicalRow_vanish_of_manuscript E M R circle kind hCircle T
      certificate hq hL hb hAp hBL hBV hradius haL haV hthreshold hlarge
      g Sasm H Hplus Hminus Δ hCases hAnch hMiss hRep hPlus hMinus hJump hSupport
  refine ⟨hOutside,hTraceZero,?_⟩
  intro i
  refine (hG i).symm.trans ?_
  rw [hg]
  change ((0 : Lp D8Row 2 volume) : ℝ → D8Row) =ᵐ[volume] 0
  exact Lp.coeFn_zero D8Row 2 volume

end Nuttall.DeficitI
