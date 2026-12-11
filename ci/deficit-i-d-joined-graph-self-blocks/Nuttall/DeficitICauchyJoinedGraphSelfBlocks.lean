import Nuttall.DeficitICauchyJoinedGraphSelfSubdivision
import Nuttall.DeficitICauchyLensTurnPartitionBlocks

/-! Actual same-bank joined graph cross entries. The existing
equal-subdivision operator is used unchanged on true arclength cells. -/

namespace Nuttall.DeficitI

open Set

noncomputable section

/-- Both physical row directions on one guarded graph bank. Neighbor
cells use the existing touching Schur operator, and non-neighbors use
the existing separated operator. Both use the original unit-speed
cell tangents and independent physical source signs. -/
theorem d8GuardedGraph_selfSubdivision_crossOperators
    {g : ℝ → ℝ} {η y₀ lo a b hi BG KG κ : ℝ} {σ τ : ℂ}
    (hη : η = 1 ∨ η = -1)
    (H : CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      lo a b hi 1 KG (BG+1))
    (hab : a < b) (hκ : 2*KG ≤ κ) (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let v := d8GuardedGraphVelocity g η y₀
    let L := cauchyCurveArclength v a b
    let γ := cauchyCurveArclengthParam (d8GuardedGraphPoint g η y₀) v a lo hi
    let T := cauchyCurveArclengthTangent v a lo hi
    let I := Fin (cauchyArcSubdivision_count κ L)
    let ℓ := cauchyArcSubdivision_length κ L
    let P (i : I) (s : ℝ) := γ (cauchyArcSubdivision_start κ L i+s)
    let W (i : I) (s : ℝ) := T (cauchyArcSubdivision_start κ L i+s)
    let blocks (i j : I) (cap : ℝ) := ∃ U V : CauchyArcOp, ‖U‖ ≤ cap ∧ ‖V‖ ≤ cap ∧
      CauchyEndpointBlockRep (Icc 0 ℓ) (Icc 0 ℓ) (P i) (P j) (W j) σ U ∧
      CauchyEndpointBlockRep (Icc 0 ℓ) (Icc 0 ℓ) (P j) (P i) (W i) τ V
    (∀ i j : I, i.val+1 = j.val → blocks i j ((BG+1)/2)) ∧
      (∀ i j : I, i.val+2 ≤ j.val → blocks i j ((BG+1)/(2*Real.pi))) := by
  intro v L γ T I ℓ P W blocks
  have hL : 0 < L := (sub_pos.mpr hab).trans_le (by
    simpa only [one_mul] using H.length_bounds.1)
  have ha : a ∈ Icc a b := ⟨le_rfl,H.ordered⟩
  have hBG : 0 < BG+1 :=
    (by norm_num : (0:ℝ) < 1).trans_le ((H.speed_lower _ ha).trans (H.speed_upper _ ha))
  have hChord : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, (BG+1)⁻¹*|y-x| ≤ ‖γ y-γ x‖ :=
    d8GuardedGraph_arclength_chord_lower hη H
  have hCells : ∀ i : I, CauchyArcData (P i) (W i) κ ℓ :=
    (d8GuardedGraph_selfSubdivision (κ := κ) hη H hκ).1
  have hData (i : Fin (cauchyArcSubdivision_count κ L)) :
      CauchyFiniteArcData (fun s => γ (cauchyArcSubdivision_start κ L i+s))
        (fun s => T (cauchyArcSubdivision_start κ L i+s)) (cauchyArcSubdivision_length κ L) :=
    (hCells i).toFiniteArcData
  have hCross := d8EqualSubdivision_crossOperators (γ := γ) (v := T) (κ := κ) (L := L)
    (c := (BG+1)⁻¹) hL (inv_pos.mpr hBG) hChord hData hσ hτ
  have hN : 1/(2*(BG+1)⁻¹) = (BG+1)/2 := by
    field_simp [hBG.ne'] <;> ring
  have hF : 1/(2*Real.pi*(BG+1)⁻¹) = (BG+1)/(2*Real.pi) := by
    field_simp [hBG.ne',Real.pi_pos.ne'] <;> ring
  constructor
  · intro i j hij
    rw [← hN]
    exact hCross.1 i j hij
  · intro i j hij
    rw [← hF]
    exact hCross.2 i j hij

end
end Nuttall.DeficitI
