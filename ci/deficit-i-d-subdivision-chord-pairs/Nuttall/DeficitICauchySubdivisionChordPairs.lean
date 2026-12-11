import Nuttall.DeficitICauchyArcSubdivision

/-! Convert a chord estimate for the parent arc into the two exact
off-diagonal subdivision gaps, with no projected tangent premise. -/

namespace Nuttall.DeficitI

open Set

theorem cauchyArcSubdivision_neighbor_touching_gap_of_chord
    {γ : ℝ → ℂ} {κ L c s t : ℝ}
    (hL : 0 ≤ L)
    (hchord : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, c*|y-x| ≤ ‖γ y-γ x‖)
    {i j : Fin (cauchyArcSubdivision_count κ L)} (hnext : i.val+1 = j.val)
    (hs : s ∈ Icc 0 (cauchyArcSubdivision_length κ L))
    (ht : t ∈ Icc 0 (cauchyArcSubdivision_length κ L)) :
    c*(s+t) ≤ ‖γ (cauchyArcSubdivision_start κ L j+t) -
      γ (cauchyArcSubdivision_end κ L i-s)‖ := by
  have hjoin : cauchyArcSubdivision_end κ L i = cauchyArcSubdivision_start κ L j := by
    simp only [cauchyArcSubdivision_end, cauchyArcSubdivision_start, hnext]
  let x := cauchyArcSubdivision_end κ L i-s
  let y := cauchyArcSubdivision_start κ L j+t
  have hx : x ∈ cauchyArcSubdivision_closed κ L i := by
    have he := cauchyArcSubdivision_end_eq κ L i
    exact ⟨by dsimp only [x]; linarith only [he,hs.2], sub_le_self _ hs.1⟩
  have hy : y ∈ cauchyArcSubdivision_closed κ L j := by
    have he := cauchyArcSubdivision_end_eq κ L j
    exact ⟨le_add_of_nonneg_right ht.1, by dsimp only [y]; linarith only [he,ht.2]⟩
  have hxy : y-x = s+t := by
    dsimp only [x,y]
    linarith only [hjoin]
  have h := hchord x (cauchyArcSubdivision_closed_subset κ hL i hx)
    y (cauchyArcSubdivision_closed_subset κ hL j hy)
  rw [hxy, abs_of_nonneg (add_nonneg hs.1 ht.1)] at h
  exact h

theorem cauchyArcSubdivision_nonneighbor_gap_of_chord
    {γ : ℝ → ℂ} {κ L c s t : ℝ}
    (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hchord : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, c*|y-x| ≤ ‖γ y-γ x‖)
    {i j : Fin (cauchyArcSubdivision_count κ L)} (hgap : i.val+2 ≤ j.val)
    (hs : s ∈ cauchyArcSubdivision_closed κ L i)
    (ht : t ∈ cauchyArcSubdivision_closed κ L j) :
    c*cauchyArcSubdivision_length κ L ≤ ‖γ t-γ s‖ := by
  have hℓ := cauchyArcSubdivision_length_nonneg κ hL
  have he : cauchyArcSubdivision_end κ L i + cauchyArcSubdivision_length κ L ≤
      cauchyArcSubdivision_start κ L j := by
    calc
      _ = ((i.val+2 : ℕ) : ℝ)*cauchyArcSubdivision_length κ L := by
        simp only [cauchyArcSubdivision_end, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgap) hℓ
  have hd : cauchyArcSubdivision_length κ L ≤ t-s :=
    by linarith only [hs.2,ht.1,he]
  have h := hchord s (cauchyArcSubdivision_closed_subset κ hL i hs)
    t (cauchyArcSubdivision_closed_subset κ hL j ht)
  rw [abs_of_nonneg (hℓ.trans hd)] at h
  exact (mul_le_mul_of_nonneg_left hd hc).trans h

theorem cauchyArcSubdivision_nonneighbor_scale_of_chord
    {γ : ℝ → ℂ} {κ L c s t B ρ : ℝ}
    (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hchord : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, c*|y-x| ≤ ‖γ y-γ x‖)
    (hρ : 0 < ρ) (hB : 0 < B) (hCurv : κ ≤ B/ρ)
    {i j : Fin (cauchyArcSubdivision_count κ L)} (hgap : i.val+2 ≤ j.val)
    (hs : s ∈ cauchyArcSubdivision_closed κ L i)
    (ht : t ∈ cauchyArcSubdivision_closed κ L j) :
    c*(ρ/(2*B)) ≤ ‖γ t-γ s‖ := by
  have hj := j.isLt
  have hsplit : 1 < cauchyArcSubdivision_count κ L := by omega
  have hm := cauchyArcSubdivision_length_ge_scale_if_split hκ hL hρ hB hCurv hsplit
  exact (mul_le_mul_of_nonneg_left hm hc).trans
    (cauchyArcSubdivision_nonneighbor_gap_of_chord hL hc hchord hgap hs ht)

end Nuttall.DeficitI
