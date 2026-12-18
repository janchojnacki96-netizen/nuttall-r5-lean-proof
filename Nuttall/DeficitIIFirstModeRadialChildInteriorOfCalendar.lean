import Nuttall.DeficitIIFirstModeExactNativeParallelChildProbe

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensEndpointAngles
open LensHorizontalOverlap LensPhysicalOrientation
noncomputable section
set_option autoImplicit false

/-- At every regular height, the literal refined radial point supported
on its closed cell has a strictly interior local arclength parameter.
This applies to the actual parameter supplied by an inverse height map. -/
theorem firstMode_actual_radial_child_interior_of_unmarked_height
    (G : D10ActualStoppedContour) (tip right par : Bool) {Lc : ℂ → ℂ}
    {dlo dhi ρ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (hLiteral : (G.R right (.inl (tip,par))).StoppedRadialLiteral
      D (endpointLensUpper tip right) par ρ G.Q.c₁ G.Q.C₁ stop)
    (i : Fin (G.R right (.inl (tip,par))).cells.count) (s : ℝ) (marks : Set ℝ) :
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨.inr (right,.inl (tip,par)),i⟩
    let A := d10StoppedSource G.E G.N G.R j
    let len := (G.R right (.inl (tip,par))).length
    (A.point 0).im ∈ marks →
    (A.point len).im ∈ marks →
    s ∈ A.support →
    (A.point s).im ∉ marks →
    s ∈ Ioo 0 len := by
  intro j A len h0 hL hs hy
  have hc := hLiteral.nativeCell i
  have hs' : s ∈ Icc 0 len := by
    change s ∈ ((G.R right (.inl (tip,par))).cells.source i).support at hs
    rwa [hc.support] at hs
  have hn : s ≠ 0 := by
    intro he
    exact hy (by rw [he]; exact h0)
  have hm : s ≠ len := by
    intro he
    exact hy (by rw [he]; exact hL)
  exact ⟨lt_of_le_of_ne hs'.1 (Ne.symm hn),lt_of_le_of_ne hs'.2 hm⟩

end
end Nuttall.DeficitII
