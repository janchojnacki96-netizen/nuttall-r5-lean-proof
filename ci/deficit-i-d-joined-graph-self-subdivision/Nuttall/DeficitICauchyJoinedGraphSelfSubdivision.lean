import Nuttall.DeficitICauchyJoinedGraphArclength
import Nuttall.DeficitICauchyLensTurnChord
import Nuttall.DeficitICauchySubdivisionChordPairs

/-! Quantitative true-arclength geometry of one joined graph bank.
This reuses the parent's existing equal subdivision and its short
diagonal data. No small global tangent oscillation is assumed. -/

namespace Nuttall.DeficitI

open Complex Set

noncomputable section

/-- For the actual graph with either direction of signed height,
arclength distance is at most the speed cap times the height
difference. Hence the whole physical graph has the indicated chord
lower bound, without a global tangent-angle assumption. -/
theorem d8GuardedGraph_arclength_chord_lower
    {g : ℝ → ℝ} {η y₀ lo a b hi BG KG : ℝ} (hη : η = 1 ∨ η = -1)
    (H : CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      lo a b hi 1 KG (BG+1)) :
    let v := d8GuardedGraphVelocity g η y₀
    let L := cauchyCurveArclength v a b
    let γ := cauchyCurveArclengthParam (d8GuardedGraphPoint g η y₀) v a lo hi
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, (BG+1)⁻¹*|t-s| ≤ ‖γ t-γ s‖ := by
  intro v L γ
  have hA : a ∈ Icc a b := ⟨le_rfl,H.ordered⟩
  have hB : 0 < BG+1 :=
    (by norm_num : (0:ℝ) < 1).trans_le ((H.speed_lower _ hA).trans (H.speed_upper _ hA))
  have hηabs : |η| = 1 := by rcases hη with h | h <;> simp [h]
  have hord (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      (BG+1)⁻¹*|t-s| ≤ ‖γ t-γ s‖ := by
    let i := cauchyCurveArclengthInv v a lo hi s
    let j := cauchyCurveArclengthInv v a lo hi t
    have hij : i ≤ j := H.inverse_strictMonoOn.monotoneOn hs ht hst
    have hlen : t-s ≤ (BG+1)*(j-i) := H.arclength_sub_le_inv_sub hs ht hst
    have hIm : (γ t-γ s).im = η*(j-i) := by
      change (d8GuardedGraphPoint g η y₀ j-d8GuardedGraphPoint g η y₀ i).im = _
      simp only [Complex.sub_im,d8GuardedGraphPoint_im]
      ring
    have hproj := Complex.abs_im_le_norm (γ t-γ s)
    rw [hIm,abs_mul,hηabs,one_mul,abs_of_nonneg (sub_nonneg.mpr hij)] at hproj
    calc
      _ = (t-s)/(BG+1) := by rw [abs_of_nonneg (sub_nonneg.mpr hst),div_eq_inv_mul]
      _ ≤ j-i := (div_le_iff₀ hB).2 (by simpa only [mul_comm] using hlen)
      _ ≤ _ := hproj
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact hord s hs t ht hst
  · rw [abs_sub_comm,norm_sub_rev]
    exact hord t ht s hs hts

set_option maxHeartbeats 800000 in
/-- Actual equal cells on the same guarded graph. Each cell is short
in the exact unit-speed parametrization and is ready for the existing
short-arc diagonal. The touching estimate is zero at the true common
endpoint; the non-neighbor estimate uses one exact cell length. -/
theorem d8GuardedGraph_selfSubdivision
    {g : ℝ → ℝ} {η y₀ lo a b hi BG KG κ : ℝ} (hη : η = 1 ∨ η = -1)
    (H : CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      lo a b hi 1 KG (BG+1)) (hκ : 2*KG ≤ κ) :
    let v := d8GuardedGraphVelocity g η y₀
    let L := cauchyCurveArclength v a b
    let γ := cauchyCurveArclengthParam (d8GuardedGraphPoint g η y₀) v a lo hi
    let T := cauchyCurveArclengthTangent v a lo hi
    let I := Fin (cauchyArcSubdivision_count κ L)
    let ℓ := cauchyArcSubdivision_length κ L
    let P (i : I) (s : ℝ) := γ (cauchyArcSubdivision_start κ L i+s)
    let W (i : I) (s : ℝ) := T (cauchyArcSubdivision_start κ L i+s)
    let c := (BG+1)⁻¹
    (∀ i : I, CauchyArcData (P i) (W i) κ ℓ) ∧
      (∀ i j : I, i.val+1 = j.val → ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ,
        c*(s+t) ≤ ‖P j t-P i (ℓ-s)‖) ∧
      (∀ i j : I, i.val+2 ≤ j.val → ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ,
        c*ℓ ≤ ‖P j t-P i s‖) := by
  intro v L γ T I ℓ P W c
  have D : CauchyBoundedCurvatureArcData γ T (2*KG) L :=
    (d8GuardedGraph_finiteArclength hη H).1
  have Dκ : CauchyBoundedCurvatureArcData γ T κ L := by
    obtain ⟨u,hu,hU⟩ := D.tangentDeriv
    exact ⟨D.toFiniteArcData,D.curvature_nonneg.trans hκ,⟨u,hu,fun x hx => (hU x hx).trans hκ⟩⟩
  have hL := D.toFiniteArcData.length_nonneg
  have hA : a ∈ Icc a b := ⟨le_rfl,H.ordered⟩
  have hB : 0 < BG+1 :=
    (by norm_num : (0:ℝ) < 1).trans_le ((H.speed_lower _ hA).trans (H.speed_upper _ hA))
  have hc : 0 ≤ c := (inv_pos.mpr hB).le
  have hChord : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, c*|t-s| ≤ ‖γ t-γ s‖ :=
    d8GuardedGraph_arclength_chord_lower hη H
  have hloc (i : I) {s : ℝ} (hs : s ∈ Icc 0 ℓ) :
      cauchyArcSubdivision_start κ L i+s ∈ cauchyArcSubdivision_closed κ L i := by
    change cauchyArcSubdivision_start κ L i+s ∈
      Icc (cauchyArcSubdivision_start κ L i) (cauchyArcSubdivision_end κ L i)
    rw [cauchyArcSubdivision_end_eq]
    exact ⟨le_add_of_nonneg_right hs.1,add_le_add le_rfl hs.2⟩
  refine ⟨fun i => cauchyArcSubdivision_pieces Dκ i,?_,?_⟩
  · intro i j hij s hs t ht
    have Hgap := cauchyArcSubdivision_neighbor_touching_gap_of_chord hL hChord hij hs ht
    change c*(s+t) ≤
      ‖γ (cauchyArcSubdivision_start κ L j+t)-γ (cauchyArcSubdivision_start κ L i+(ℓ-s))‖
    rw [show cauchyArcSubdivision_start κ L i+(ℓ-s) =
      cauchyArcSubdivision_end κ L i-s by rw [cauchyArcSubdivision_end_eq]; ring]
    exact Hgap
  · intro i j hij s hs t ht
    let x : ℝ := cauchyArcSubdivision_start κ L i+s
    let y : ℝ := cauchyArcSubdivision_start κ L j+t
    have hx : x ∈ cauchyArcSubdivision_closed κ L i := hloc i hs
    have hy : y ∈ cauchyArcSubdivision_closed κ L j := hloc j ht
    change c*cauchyArcSubdivision_length κ L ≤ ‖γ y-γ x‖
    exact cauchyArcSubdivision_nonneighbor_gap_of_chord
      (γ := γ) (κ := κ) (L := L) (c := c) (s := x) (t := y) (i := i) (j := j)
      hL hc hChord hij hx hy

end
end Nuttall.DeficitI
