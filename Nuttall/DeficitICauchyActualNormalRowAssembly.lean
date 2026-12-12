import Nuttall.DeficitICauchyAnalyticOffDiagonalRows
import Nuttall.DeficitICauchyPiecewisePhysicalTrace

/-! A physical sectorwise row, if it has an actual normal limit, is
the assembled padded L² row of the real arcs and rays. Off-diagonal
limits come for free from actual-source holomorphy at the anchors.
The only L² approach hypothesis is the diagonal of that row. -/

noncomputable section

open Complex Set MeasureTheory Filter
open scoped BigOperators Topology

namespace Nuttall.DeficitI

theorem cauchyActualNormalRow_eq_assembled
    {ι : Type*} [Fintype ι] (A : ι → CauchyAnalyticSource)
    (σ : ι → ℂ) (T : CauchyPaddedBlocks ι) (f : CauchyFiniteArcContourL2 ι)
    (i : ι) (τ : ℝ) (D : ℝ → CauchyArcL2) (g : ℝ → ℂ)
    (hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 (T i i (f.ofLp i))))
    (hOff : ∀ j, j ≠ i →
      CauchyEndpointBlockRep (A i).support (A j).support
        (A i).point (A j).point (A j).tangent (σ j) (T i j))
    (hAnchors : ∀ j, j ≠ i → ∀ᵐ s ∂volume.restrict (A i).support,
      (A i).point s ∉ (A j).closedSource) :
    let Z := fun (h s : ℝ) => (A i).point s+(((τ*h:ℝ):ℂ)*I)*(A i).tangent s
    (∀ᶠ h in 𝓝[>] (0:ℝ), (D h : ℝ → ℂ) =ᵐ[volume]
      (A i).support.indicator (fun s => (A i).apply (σ i) (f.ofLp i) (Z h s))) →
    (∀ᵐ s ∂volume.restrict (A i).support, Tendsto
      (fun h => ∑ j, (A j).apply (σ j) (f.ofLp j) (Z h s)) (𝓝[>] (0:ℝ)) (𝓝 (g s))) →
    g =ᵐ[volume.restrict (A i).support] ((cauchyContourAssemble T f).ofLp i : ℝ → ℂ) := by
  classical
  intro Z hDiag hG
  let V := fun h j => (A i).support.indicator
    (fun s => (A j).apply (σ j) (f.ofLp j) (Z h s))
  let P := fun h s => ∑ j, (A j).apply (σ j) (f.ofLp j) (Z h s)
  have hlo (j : ι) (hji : j ≠ i) :
      ∀ᵐ s ∂volume.restrict (A i).support,
        Tendsto (fun h => V h j s) (𝓝[>] (0:ℝ)) (𝓝 (T i j (f.ofLp j) s)) := by
    have h := (hOff j hji).tendsto_actual_offDiagonal (hAnchors j hji) (f.ofLp j) τ
    filter_upwards [ae_restrict_mem (A i).support_measurable,h] with s hs hs'
    simpa only [V,Z,indicator_of_mem hs] using hs'
  have hPart : ∀ᵐ s ∂volume.restrict (A i).support, ∀ᶠ h in 𝓝[>] (0:ℝ),
      P h s = ∑ j, V h j s := by
    filter_upwards [ae_restrict_mem (A i).support_measurable] with s hs
    exact Eventually.of_forall fun _ => by simp only [P,V,indicator_of_mem hs]
  exact cauchyPiecewisePhysical_row_ae
    (V := V) (P := P) (T := T) (f := f) (i := i)
    ⟨⟨D,hD,hDiag⟩,hlo,hPart,hG⟩

end Nuttall.DeficitI
