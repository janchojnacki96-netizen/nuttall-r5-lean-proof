import Nuttall.DeficitICauchyNativeD9Contraction
import Nuttall.DeficitICauchyActualNativeBoundaryEquation

/-! Close D9 for a signed physical row on the very same native Cauchy
matrix: the manuscript numerical threshold and four geometric jump
cases force the represented homogeneous row to vanish. The analytic
Cauchy representation and actual signed traces are explicit inputs. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped BigOperators Topology Matrix Matrix.Norms.Operator

namespace Nuttall.DeficitI

private theorem d9NativeApply_zero (A : CauchyAnalyticSource) (σ z : ℂ) :
    A.apply σ (0 : CauchyArcL2) z = 0 := by
  unfold CauchyAnalyticSource.apply
  apply integral_eq_zero_of_ae
  have h0 : ((0 : CauchyArcL2) : ℝ → ℂ) =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 volume
  filter_upwards [ae_restrict_of_ae h0] with s hs
  simp [hs]

set_option maxHeartbeats 1700000 in
theorem d9StoppedArcAssemble_physicalRow_vanish_of_manuscript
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
    (g : D8TraceRows (D8StoppedArcIndex E M R) (Fin 2))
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
    (∀ k z, z ∉ Sasm → (H z).ofLp k =
      ∑ j, (A j).apply (ε j:ℂ) ((d8TraceRowCoordinate g k).ofLp j) z) →
    (∀ i k, ∀ᵐ s ∂volume.restrict (A i).support, Tendsto
      (fun h => (H (Z 1 h i s)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((Hplus i s).ofLp k))) →
    (∀ i k, ∀ᵐ s ∂volume.restrict (A i).support, Tendsto
      (fun h => (H (Z (-1) h i s)).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((Hminus i s).ofLp k))) →
    (∀ i, ∀ᵐ s ∂(volume : Measure ℝ), s ∈ (A i).support →
      Hplus i s = d8RowMul (Hminus i s) (1+Δ i s)) →
    (∀ i k, ∀ᵐ s ∂(volume : Measure ℝ), s ∉ (A i).support →
      ((d8TraceRowCoordinate g k).ofLp i) s = 0) →
    g = 0 ∧ (∀ z ∉ Sasm, H z = 0) ∧
      ∀ i, (A i).support.indicator (Hminus i) =ᵐ[volume] (0 : ℝ → D8Row) := by
  intro A ε Z hCases hAnch hMiss hRep hPlus hMinus hJump hSupport
  have budget : D9ScalarBudget q ρ aL aV Ap Am BL BV (C^2*B) :=
    d9_scalar_budget_of_manuscript q ρ aL aV Ap Am BL BV (C^2*B) b
      hq hL hb hAp hBL hBV hradius haL haV hthreshold hlarge
  obtain ⟨h,hfixed,hpad,hjump⟩ :=
    d8StoppedArcAssemble_representedRow_boundaryEquation E M R circle kind hCircle T
      g Sasm H Hplus Hminus Δ certificate.diagonal certificate.offdiag_const certificate.offdiag_rep
      hAnch hMiss hRep hPlus hMinus hJump hSupport
  obtain ⟨hh,hg⟩ := D8NativeMatrixCertificate.d9_rows_eq_zero certificate budget Δ hCases Hminus
    hfixed hpad hjump
  refine ⟨hg,?_,?_⟩
  · intro z hz
    apply PiLp.ext
    intro k
    have hr := hRep k z hz
    have hf (j : D8StoppedArcIndex E M R) : (d8TraceRowCoordinate g k).ofLp j = 0 := by
      rw [hg]
      change d8LpRowCoordinate volume k (0 : Lp D8Row 2 volume) = 0
      exact map_zero _
    change (H z).ofLp k = 0
    simpa only [hf,d9NativeApply_zero,Finset.sum_const_zero] using hr
  · intro i
    refine (hpad i).trans ?_
    rw [hh]
    change ((0 : Lp D8Row 2 volume) : ℝ → D8Row) =ᵐ[volume] 0
    exact Lp.coeFn_zero D8Row 2 volume

end Nuttall.DeficitI
