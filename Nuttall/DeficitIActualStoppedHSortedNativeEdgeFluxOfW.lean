import Nuttall.DeficitIActualStoppedHSortedNativeEdgeFluxFromActualNormalProbes
import Nuttall.DeficitIActualStoppedSourceTrimInSupport

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Interval Topology Matrix
noncomputable section

set_option maxHeartbeats 2800000 in
/-- The actual same-W native edge contribution of a sorted physical
slab, with the literal D9 H₋Δ and orientation. Both signed trace
receipts come from W itself and the support of the mapped trim is
derived from the two selected inverse endpoint values. -/
theorem actual_stopped_H_sorted_native_edge_flux_of_W
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {Sasm : Set ℂ} {βquant : ℝ}
    (Wdata : D10NativeBoundaryData E M R (q:ℝ) ρ βquant Sasm
      (d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell))
    (j : D8StoppedArcIndex E M R)
    (pole : ℂ) (k : Fin 2) {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n) (inv : ℝ → ℝ)
    {lo hi l r α β : ℝ} (hα : lo < α) (hαβ : α < β) (hβ : β < hi) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let orient := d8StoppedContourOrientation Wdata.circle Wdata.kind j.1
    let Hminus := Wdata.Hminus j
    let Δ := Wdata.Δ j
    let y := fun s : ℝ => (A.point s).im
    let s₀ := min (inv α) (inv β)
    let s₁ := max (inv α) (inv β)
    let mid := i.castSucc.succ
    let H := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell
    let W := fun z => WithLp.toLp 2 (fun t : Fin 2 =>
      extendFrom (physicalHorizontalStripFace X α β i.castSucc) (fun v => (H v).ofLp t) z)
    let B := fun z => WithLp.toLp 2 (fun t : Fin 2 =>
      extendFrom (physicalHorizontalStripFace X α β i.succ) (fun v => (H v).ofLp t) z)
    (∀ e, ContinuousOn (X e) (Icc α β)) →
    (∀ y∈Icc α β, StrictMono (fun e => X e y)) →
    (∀ y∈Icc α β, cartPoint (X mid y) y ≠ pole) →
    ContinuousOn (X₁ mid) (Icc α β) →
    ContinuousOn (fun z => (W z).ofLp k) (physicalClosedHorizontalStripFace X α β i.castSucc) →
    ContinuousOn (fun z => (B z).ofLp k) (physicalClosedHorizontalStripFace X α β i.succ) →
    (StrictMonoOn y (Icc l r) ∨ StrictAntiOn y (Icc l r)) →
    (∀ s∈Ioo l r, HasDerivAt A.point (A.tangent s) s) →
    ContinuousOn (fun s => (A.tangent s).im) (Ioo l r) →
    (∀ t∈Ioo lo hi,
      inv t∈Ioo l r ∧ y (inv t)=t ∧ A.point (inv t)=cartPoint (X mid t) t ∧
      X₁ mid t=(A.tangent (inv t)).re/(A.tangent (inv t)).im ∧ (A.tangent (inv t)).im≠0) →
    (∀ t∈Ioo lo hi, inv t∈A.support) →
    (∀ t∈Icc α β, HasDerivAt (X mid) (X₁ mid t) t) →
    (∀ t∈Icc α β, ∀ k : Fin 2, ∃ w e : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<X mid z.im}] (cartPoint (X mid t) t)) (𝓝 w) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | X mid z.im<z.re}] (cartPoint (X mid t) t)) (𝓝 e)) →
    cauchyArcCauchyScale 1 *
      (graphUpward (fun w => (W w).ofLp k/(w-pole)) α β (X mid) (X₁ mid) -
       graphUpward (fun w => (B w).ofLp k/(w-pole)) α β (X i.succ.castSucc) (X₁ i.succ.castSucc)) =
      (∫ s in s₀..s₁, cauchyArcCauchyScale (orient:ℂ) *
        (A.tangent s/(A.point s-pole)) * (d8RowMul (Hminus s) (Δ s)).ofLp k) := by
  intro A orient Hminus Δ y s₀ s₁ mid H W B hX hOrder hMiss hX₁ hCW hCE hMon hJet hVC hInv
    hSupport hGraphJet hBanks
  have hSub : uIoc s₀ s₁⊆A.support :=
    actual_stopped_source_trim_in_support E M R j (inv α) (inv β)
      (hSupport α ⟨hα,hαβ.trans hβ⟩) (hSupport β ⟨hα.trans hαβ,hβ⟩)
  obtain ⟨hNZ,hJump,hNormal⟩ := d10NativeBoundaryData.actual_signed_trim_probe_fields Wdata j s₀ s₁ hSub
  exact actual_stopped_H_sorted_native_edge_flux_from_actual_normal_probes
    (fun _ : Bool => Wdata.κ) (fun _ => Wdata.hκ)
    E Q F q p a b u h R₀ lam d ε ρ χ c ell M R Wdata.circle Wdata.kind Wdata.hCircle
    j Hminus (Wdata.Hplus j) Δ pole k X X₁ i inv hα hαβ hβ hX hOrder hMiss hX₁ hCW hCE
    hMon hJet hVC hInv hJump hNZ hGraphJet hBanks hNormal

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_sorted_native_edge_flux_of_W
