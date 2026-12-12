import Nuttall.DeficitIActualCentralLensGeometry
import Nuttall.DeficitICauchyActualMiddleCentralCarrier

/-! Reuse the exact central geometry on the true original-height
band. This is separate from the numerical damping estimate:
it preserves the actual Mellin tube, the cut, both disks and
its signed central phase bound before any matrix elaboration. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set
open TruncatedDeformation CurvedRoot RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open LensCommonCollar LensHorizontalOverlap PhysicalCutClearance ActualCentralLensGeometry LensCentralDamping

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
theorem exists_uniform_actual_middle_graph_geometry
    {C E X : ℝ} (Q : Scales) (hE : 0 ≤ E) (hX : RightAnchor C E X) :
    ∃ s > 0, ∃ cM > 0, ∀ {p : PhaseParameterVector}, p∈saddleParamDomain C E →
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      let Φ := centralCurvedPhase (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) χ
      let δc := d8MiddleNormalizedHeightMargin C Q
      let α := min (Q.c₁/Q.M) 1
      let β := max (Q.c₁/Q.m) 1
      ∀ {ρ M l r : ℝ} {g : ℝ → ℝ},
        0 < ρ → ρ ≤ 1 → ρ ≤ δc*endpointBMin C E → β < M → β * ρ ≤ s / 2 →
        Icc l r ⊆ Icc (-(p 1)+Q.my*Q.t₀) (p 1-Q.my*Q.t₀) →
        (∀ y∈Icc l r, α*ρ ≤ abs (g y-χ y) ∧ abs (g y-χ y) ≤ β*ρ) →
        ∀ w∈graphPoint g '' Icc l r,
          w∈physicalCutTube (curvedCut (p 1) χ) (M*ρ) \ curvedCut (p 1) χ ∧
          ρ ≤ ‖w-cartPoint (p 0) (p 1)‖ ∧ ρ ≤ ‖w-cartPoint (p 0) (-(p 1))‖ ∧
          cM*ρ^(3/2:ℝ) ≤ (Φ w).re := by
  let δc := d8MiddleNormalizedHeightMargin C Q
  have hδc : 0 < δc := d8MiddleNormalizedHeightMargin_pos C Q
  obtain ⟨s,hs,c,hc,H⟩ := exists_uniform_actual_central_lens_geometry_clearance hδc hE hX
  let α₀ := min (Q.c₁/Q.M) 1
  have hM₀ : 0<Q.M := by
    unfold Scales.M
    positivity [Q.U_pos,Q.μ_pos]
  have hα : 0 < α₀ := lt_min (div_pos Q.c₁_pos hM₀) zero_lt_one
  refine ⟨s,hs,c*α₀,mul_pos hc hα,?_⟩
  intro p hp χ Φ δ' α β ρ M l r g hρ hρ₁ hρB hM hScale hBand hOffset w hw
  obtain ⟨y,hy,rfl⟩ := hw
  let j : GraphParameter := (p,y/(p 1))
  obtain ⟨hj,hY⟩ := d8ActualMiddleHeight_in_centralParameterDomain Q hE hp (hBand hy)
  have hY' : setHeight j = y := hY
  obtain ⟨hLo,hHi⟩ := hOffset y hy
  have ht := H (j:=j) hj (ρ:=ρ) (M:=M) (κ:=α) (Md:=β)
    hρ hρ₁ hρB hα hM hScale (g y-χ y) hLo hHi
  let z := cartPoint (χ (setHeight j)+(g y-χ y)) (setHeight j)
  obtain ⟨hTube,hOff,hU,hL,hDecay⟩ := ht
  have hZ : z = graphPoint g y := by
    dsimp only [z]
    rw [hY',show χ y+(g y-χ y)=g y by ring]
    simp only [cartPoint,graphPoint,mul_comm Complex.I (y:ℂ)]
  have hT : z∈physicalCutTube (curvedCut (p 1) χ) (M*ρ) ∧ z∉curvedCut (p 1) χ :=
    ⟨hTube,hOff⟩
  have hD : ρ ≤ ‖z-cartPoint (p 0) (p 1)‖ ∧ ρ ≤ ‖z-cartPoint (p 0) (-(p 1))‖ :=
    ⟨hU,hL⟩
  rw [←hZ]
  exact ⟨hT,hD.1,hD.2,hDecay⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_uniform_actual_middle_graph_geometry
