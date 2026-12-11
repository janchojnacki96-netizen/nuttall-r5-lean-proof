import Nuttall.DeficitICauchyLensTurnChord
import Nuttall.DeficitICauchyLensPhysicalSubdivision
import Nuttall.DeficitICauchySubdivisionChordPairs

/-! The two classes of physical off-diagonal blocks within the
existing true-arclength turn subdivision. -/

namespace Nuttall.DeficitI

open Set
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- Bounds in the two source orientations, on the unchanged local
coordinates of an actual equal subdivision. -/
private theorem d8EqualSubdivision_crossOperators
    {γ v : ℝ → ℂ} {κ L c : ℝ} {σ τ : ℂ}
    (hL : 0 < L) (hc : 0 < c)
    (hchord : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, c*|y-x| ≤ ‖γ y-γ x‖)
    (hdata : ∀ i : Fin (cauchyArcSubdivision_count κ L),
      CauchyFiniteArcData (fun s => γ (cauchyArcSubdivision_start κ L i+s))
        (fun s => v (cauchyArcSubdivision_start κ L i+s))
        (cauchyArcSubdivision_length κ L))
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let I := Fin (cauchyArcSubdivision_count κ L)
    let ℓ := cauchyArcSubdivision_length κ L
    let G (i : I) (s : ℝ) := γ (cauchyArcSubdivision_start κ L i+s)
    let W (i : I) (s : ℝ) := v (cauchyArcSubdivision_start κ L i+s)
    let blocks (i j : I) (b : ℝ) := ∃ T U : CauchyArcOp, ‖T‖ ≤ b ∧ ‖U‖ ≤ b ∧
      CauchyEndpointBlockRep (Icc 0 ℓ) (Icc 0 ℓ) (G i) (G j) (W j) σ T ∧
      CauchyEndpointBlockRep (Icc 0 ℓ) (Icc 0 ℓ) (G j) (G i) (W i) τ U
    (∀ i j : I, i.val+1 = j.val → blocks i j (1/(2*c))) ∧
    (∀ i j : I, i.val+2 ≤ j.val → blocks i j (1/(2*Real.pi*c))) := by
  intro I ℓ G W blocks
  have hℓ : 0 < ℓ :=
    div_pos hL (Nat.cast_pos.mpr (cauchyArcSubdivision_count_pos κ L))
  constructor
  · intro i j hij
    have hsep (s : ℝ) (hs : s ∈ Icc 0 ℓ) (t : ℝ) (ht : t ∈ Icc 0 ℓ) :
        c*(s+t) ≤ ‖G i (cauchyEndpointFlip ℓ true s)-G j (cauchyEndpointFlip ℓ false t)‖ := by
      have h := cauchyArcSubdivision_neighbor_touching_gap_of_chord hL.le hchord hij hs ht
      change c*(s+t) ≤
        ‖γ (cauchyArcSubdivision_start κ L i+(ℓ-s))-γ (cauchyArcSubdivision_start κ L j+t)‖
      rw [norm_sub_rev, show cauchyArcSubdivision_start κ L i+(ℓ-s) =
        cauchyArcSubdivision_end κ L i-s by rw [cauchyArcSubdivision_end_eq]; ring]
      exact h
    have hsep' (s : ℝ) (hs : s ∈ Icc 0 ℓ) (t : ℝ) (ht : t ∈ Icc 0 ℓ) :
        c*(s+t) ≤ ‖G j (cauchyEndpointFlip ℓ false s)-G i (cauchyEndpointFlip ℓ true t)‖ := by
      rw [norm_sub_rev, add_comm s t]
      exact hsep t ht s hs
    obtain ⟨T,hT,hTrep⟩ := cauchyEndpointTouchingArcs (hdata i) (hdata j) true false hσ hc hsep
    obtain ⟨U,hU,hUrep⟩ := cauchyEndpointTouchingArcs (hdata j) (hdata i) false true hτ hc hsep'
    exact ⟨T,U,hT,hU,hTrep,hUrep⟩
  · intro i j hij
    let δ := c*ℓ
    have hδ : 0 < δ := mul_pos hc hℓ
    have hloc (k : I) {s : ℝ} (hs : s ∈ Icc 0 ℓ) :
        cauchyArcSubdivision_start κ L k+s ∈ cauchyArcSubdivision_closed κ L k := by
      change cauchyArcSubdivision_start κ L k+s ∈
        Icc (cauchyArcSubdivision_start κ L k) (cauchyArcSubdivision_end κ L k)
      rw [cauchyArcSubdivision_end_eq]
      exact ⟨le_add_of_nonneg_right hs.1, add_le_add le_rfl hs.2⟩
    have hsep (s : ℝ) (hs : s ∈ Icc 0 ℓ) (t : ℝ) (ht : t ∈ Icc 0 ℓ) :
        δ ≤ ‖G i s-G j t‖ := by
      rw [norm_sub_rev]
      exact cauchyArcSubdivision_nonneighbor_gap_of_chord hL.le hc.le hchord hij
        (hloc i hs) (hloc j ht)
    obtain ⟨T,U,hT,hU,hTrep,hUrep⟩ :=
      cauchyEndpointSeparatedArcs_both (hdata i) (hdata j) hσ hτ hδ hsep
    have he : √(ℓ*ℓ)/(2*Real.pi*δ) = 1/(2*Real.pi*c) := by
      rw [← pow_two, Real.sqrt_sq hℓ.le]
      dsimp only [δ]
      field_simp [hℓ.ne', hc.ne', Real.pi_pos.ne'] <;> ring
    rw [he] at hT hU
    exact ⟨T,U,hT,hU,hTrep,hUrep⟩

/-- Neighboring true turn cells have two oriented Schur operators.
All non-neighbors have the two separated operators; the equal-cell
length cancels the equal-cell factor in the squared-kernel norm. -/
theorem PhysicalEndpointInverseCertificate.turn_subdivision_crossOperators
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ : ℝ} {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2*(C₁*ρ) < S)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let d := C₁*ρ
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let L := cauchyCurveArclength w d (2*d)
    let κ := d8LensSubdivisionCurvature dlo dhi K ρ C₁
    let γ := cauchyCurveArclengthParam ψ w d (d/2) S
    let v := cauchyCurveArclengthTangent w d (d/2) S
    let I := Fin (cauchyArcSubdivision_count κ L)
    let ℓ := cauchyArcSubdivision_length κ L
    let G (i : I) (s : ℝ) := γ (cauchyArcSubdivision_start κ L i+s)
    let W (i : I) (s : ℝ) := v (cauchyArcSubdivision_start κ L i+s)
    let B := ((10/9 : ℝ)*dhi)*d8LensTurnSpeedCap dlo
    let blocks (i j : I) (b : ℝ) := ∃ T U : CauchyArcOp, ‖T‖ ≤ b ∧ ‖U‖ ≤ b ∧
      CauchyEndpointBlockRep (Icc 0 ℓ) (Icc 0 ℓ) (G i) (G j) (W j) σ T ∧
      CauchyEndpointBlockRep (Icc 0 ℓ) (Icc 0 ℓ) (G j) (G i) (W i) τ U
    (∀ i j : I, i.val+1 = j.val → blocks i j (B/2)) ∧
    (∀ i j : I, i.val+2 ≤ j.val → blocks i j (B/(2*Real.pi))) := by
  intro d ψ w L κ γ v I ℓ G W B blocks
  have hd : 0 < d := mul_pos hC hρ
  have hB : 0 < B := by unfold B d8LensTurnSpeedCap; positivity
  have H := D.regular_lensTurn side hρ hc hC hsmall hdlo hdhi hCap
  have hm : 0 < (7/8 : ℝ)*dhi⁻¹ := by positivity
  have hLow : ((7/8 : ℝ)*dhi⁻¹)*d ≤ L := by
    have hh := H.length_bounds.1
    change ((7/8 : ℝ)*dhi⁻¹)*(2*d-d) ≤ L at hh
    simpa only [show 2*d-d = d by ring] using hh
  have hL : 0 < L := (mul_pos hm hd).trans_le hLow
  have hChord := D.turn_arclength_chord_lower side hρ hc hC hsmall hdlo hdhi hCap
  have hShort := D.lensTurn_shortSubdivision side hρ hc hC hsmall hdlo hdhi hCap
  have hdata (i : I) : CauchyFiniteArcData (G i) (W i) ℓ := (hShort.2 i).toFiniteArcData
  have Hcross := d8EqualSubdivision_crossOperators (γ := γ) (v := v) (κ := κ) (L := L)
    (c := B⁻¹) hL (inv_pos.mpr hB) hChord hdata hσ hτ
  have hN : 1/(2*B⁻¹) = B/2 := by
    field_simp [hB.ne'] <;> ring
  have hS : 1/(2*Real.pi*B⁻¹) = B/(2*Real.pi) := by
    field_simp [hB.ne', Real.pi_pos.ne'] <;> ring
  constructor
  · intro i j hij
    rw [← hN]
    exact Hcross.1 i j hij
  · intro i j hij
    rw [← hS]
    exact Hcross.2 i j hij

end
end Nuttall.DeficitI
