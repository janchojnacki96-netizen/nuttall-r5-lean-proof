import Nuttall.DeficitIActualStoppedHSortedNativeEdgeWeightedIntegrability
import Nuttall.DeficitIActualNativeSortedFragmentTrimmedFaceFlux

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval Matrix
noncomputable section

set_option maxHeartbeats 2200000 in
/-- A literal true native row in the physical slab has the literal
oriented D9 integral. The two values on the edge are the completed
literal H from the two adjacent faces. Only the signed trace match
and jump are required almost everywhere. -/
theorem actual_stopped_H_sorted_native_edge_flux
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (j : D8StoppedArcIndex E M R)
    (Hminus Hplus : ℝ → D8Row) (Δ : ℝ → D8JumpMatrix)
    (pole : ℂ) (k : Fin 2) {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n) (inv : ℝ → ℝ)
    {lo hi l r α β : ℝ} (hα : lo < α) (hαβ : α < β) (hβ : β < hi) :
       let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let orient := d8StoppedContourOrientation circle kind j.1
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
    (∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc s₀ s₁ → Hplus s=d8RowMul (Hminus s) (1+Δ s)) →
    (∀ τ : ℝ, (τ=1 ∨ τ= -1) → (∀ s∈uIcc s₀ s₁, 0<τ*(A.tangent s).im) →
      ∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc s₀ s₁ →
        Hplus s=(if 0<orient*τ then W (A.point s) else B (A.point s)) ∧
        Hminus s=(if 0<orient*τ then B (A.point s) else W (A.point s))) →
    cauchyArcCauchyScale 1 *
      (graphUpward (fun w => (W w).ofLp k/(w-pole)) α β (X mid) (X₁ mid) -
       graphUpward (fun w => (B w).ofLp k/(w-pole)) α β (X i.succ.castSucc) (X₁ i.succ.castSucc)) =
      (∫ s in s₀..s₁, cauchyArcCauchyScale (orient:ℂ) *
        (A.tangent s/(A.point s-pole)) * (d8RowMul (Hminus s) (Δ s)).ofLp k) := by
  intro A orient y s₀ s₁ mid H W B hX hOrder hMiss hX₁ hCW hCE hMon hJet hVC hInv hJump hMatch
  obtain ⟨hC,hIW,hIE⟩ := actual_stopped_H_sorted_native_edge_weighted_integrability
    E Q F q p a b u h R₀ lam d ε ρ χ c ell k X X₁ i hαβ.le hX hOrder pole hMiss hX₁ hCW hCE
  obtain ⟨τ,hτ,hSign,hEq⟩ := actual_native_sorted_fragment_trimmed_face_flux_ae
    E M R circle kind hCircle j Hminus Hplus Δ W B pole k hα hαβ hβ (X mid) (X₁ mid) inv
    hMon hJet hVC hInv hC hJump hIW hIE
  have hIndex : i.succ.castSucc=mid := Fin.ext rfl
  rw [hIndex]
  exact (hEq (hMatch τ hτ hSign)).symm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_sorted_native_edge_flux
