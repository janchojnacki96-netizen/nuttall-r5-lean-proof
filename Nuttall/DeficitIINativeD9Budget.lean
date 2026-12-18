import Nuttall.DeficitIID9ExplicitBudget
import Nuttall.DeficitICauchyNativeD9LiteralDensitySequence

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open scoped BigOperators Topology Matrix Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

private theorem nativeApply_zero_II
    (A : CauchyAnalyticSource) (σ z : ℂ) :
    A.apply σ (0 : CauchyArcL2) z = 0 := by

  unfold CauchyAnalyticSource.apply

  apply integral_eq_zero_of_ae

  have h0 :
      ((0 : CauchyArcL2) : ℝ → ℂ)
        =ᵐ[volume] 0 :=
    Lp.coeFn_zero ℂ 2 volume

  filter_upwards [ae_restrict_of_ae h0]
    with s hs

  simp [hs]

set_option maxHeartbeats 2200000 in
/-- The literal native D9 mechanism, with its
    scalar budget supplied independently of the
    two old manuscript radii. -/
theorem d9_native_literal_vanish_of_budget
    {ι : Type*} [Fintype ι]
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ)
    (kind : Bool → ι →
      D8StoppedContinuationDirection)
    (hCircle : ∀ tip,
      circle tip = 1 ∨ circle tip = -1)
    (T : ℝ → ℝ →
      CauchyPaddedBlocks (D8StoppedArcIndex E M R))
    {q ρ aL aV Ap Am BL BV C B : ℝ}
    (certificate :
      D8StoppedArcMatrixCertificate
        E M R circle kind
        ((C^2*B)*(ρ^2)⁻¹) T)
    (budget :
      D9ScalarBudget
        q ρ aL aV Ap Am BL BV (C^2*B))
    (κ : ℕ → ℝ)
    (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (Sasm : Set ℂ)
    (H : ℂ → D8Row)
    (Hplus Hminus :
      D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ :
      D8StoppedArcIndex E M R →
        ℝ → D8JumpMatrix) :
    let A :=
      CauchyPhysicalNativeCells.physicalSource
        (d8StoppedArcParents E M R)
    let ε := fun j : D8StoppedArcIndex E M R =>
      d8StoppedContourOrientation circle kind j.1
    let Z := fun (τ h : ℝ)
        (i : D8StoppedArcIndex E M R) (s : ℝ) =>
      (A i).point s +
        ((((ε i*τ)*h:ℝ):ℂ)*I)*(A i).tangent s
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support,
      d9FourJumpBounds
        q ρ aL aV Ap Am BL BV ‖Δ i s‖) →
    (∀ i j, i ≠ j →
      ∀ᵐ s ∂volume.restrict (A i).support,
        (A i).point s ∉ (A j).closedSource) →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
        ∀ᶠ h in 𝓝[>] (0:ℝ),
          Z τ h i s ∉ Sasm) →
    (∀ i, MemLp (Hminus i) 2
      (volume.restrict (A i).support)) →
    (∀ i, AEStronglyMeasurable (Δ i)
      (volume.restrict (A i).support)) →
    (∀ (k : Fin 2) z, z ∉ Sasm →
      (H z).ofLp k =
        ∑ j, ∫ s in (A j).support,
          (cauchyArcCauchyScale (ε j:ℂ) *
            ((A j).tangent s/
              ((A j).point s-z))) *
            (d8RowMul
              (Hminus j s) (Δ j s)).ofLp k) →
    (∀ i k,
      ∀ᵐ s ∂volume.restrict (A i).support,
        Tendsto
          (fun n =>
            (H (Z 1 (κ n) i s)).ofLp k)
          atTop (𝓝 ((Hplus i s).ofLp k))) →
    (∀ i k,
      ∀ᵐ s ∂volume.restrict (A i).support,
        Tendsto
          (fun n =>
            (H (Z (-1) (κ n) i s)).ofLp k)
          atTop (𝓝 ((Hminus i s).ofLp k))) →
    (∀ i, ∀ᵐ s ∂(volume : Measure ℝ),
      s ∈ (A i).support →
        Hplus i s =
          d8RowMul (Hminus i s) (1+Δ i s)) →
    ∀ z ∉ Sasm, H z = 0 := by

  intro A ε Z hCases hAnch hMiss hFin
    hMeas hLiteral hPlus hMinus hJump

  have hBound (i : D8StoppedArcIndex E M R) :
      ∀ᵐ s ∂volume.restrict (A i).support,
        ‖Δ i s‖ ≤
          d9JumpConstant Ap Am BL BV/(q*ρ^2) :=
    (hCases i).mono
      fun s hs => budget.matrix_bound _ hs

  obtain ⟨g,hG,hCoordinate,hSupport⟩ :=
    d8Exists_nativePaddedJumpDensity_of_factors
      (fun i => (A i).support)
      (fun i => (A i).support_measurable)
      Hminus Δ hFin hBound hMeas

  have hRep (k : Fin 2) (z : ℂ)
      (hz : z ∉ Sasm) :
      (H z).ofLp k =
        ∑ j,
          (A j).apply (ε j:ℂ)
            ((d8TraceRowCoordinate g k).ofLp j)
            z := by

    rw [hLiteral k z hz]

    apply Finset.sum_congr rfl

    intro j _

    exact
      (CauchyAnalyticSource.apply_eq_literalDensity
        (A j) (ε j:ℂ)
        ((d8TraceRowCoordinate g k).ofLp j)
        (fun s =>
          (d8RowMul
            (Hminus j s) (Δ j s)).ofLp k)
        (hCoordinate j k) z).symm

  obtain ⟨h,hfixed,hpad,hjump⟩ :=
    d8StoppedArcAssemble_representedRow_boundaryEquation_along_sequence
      E M R circle kind hCircle T
      g κ hκ Sasm H Hplus Hminus Δ
      certificate.diagonal
      certificate.offdiag_const
      certificate.offdiag_rep
      hAnch hMiss hRep hPlus hMinus hJump
      hSupport

  obtain ⟨hh,hg⟩ :=
    D8NativeMatrixCertificate.d9_rows_eq_zero
      certificate budget Δ hCases Hminus
      hfixed hpad hjump

  intro z hz

  apply PiLp.ext

  intro k

  have hr := hRep k z hz

  have hf (j : D8StoppedArcIndex E M R) :
      (d8TraceRowCoordinate g k).ofLp j = 0 := by

    rw [hg]

    change
      d8LpRowCoordinate volume k
        (0 : Lp D8Row 2 volume) = 0

    exact map_zero _

  change (H z).ofLp k = 0

  simpa only
    [hf,nativeApply_zero_II,Finset.sum_const_zero]
    using hr

end
end Nuttall.DeficitII
