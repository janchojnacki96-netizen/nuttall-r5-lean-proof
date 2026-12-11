import Nuttall.DeficitICauchyArcSubdivision
import Nuttall.DeficitICauchyLensEndpointBlock

/-!
# Uniform separated blocks between actual short arclength cells

Raise just the bound used by the existing subdivision, not the curvature
of the actual arc. This ensures length at most ρ. A physical gap cρ
between the parent arcs then gives an O(1) bound between literal cells,
even when the whole-parent estimate would be O(ρ⁻¹).
-/

noncomputable section

open MeasureTheory Set

namespace Nuttall.DeficitI

def cauchyArcScaleCurvature (κ ρ : ℝ) : ℝ := max κ (1/ρ)

theorem CauchyBoundedCurvatureArcData.scaleSubdivision_curvature
    {γ v : ℝ → ℂ} {κ L : ℝ} (A : CauchyBoundedCurvatureArcData γ v κ L) (ρ : ℝ) :
    CauchyBoundedCurvatureArcData γ v (cauchyArcScaleCurvature κ ρ) L := by
  have hκ : κ ≤ cauchyArcScaleCurvature κ ρ := le_max_left _ _
  obtain ⟨b, hb, hbnd⟩ := A.tangentDeriv
  exact ⟨A.toFiniteArcData, A.curvature_nonneg.trans hκ, b, hb,
    fun s hs => (hbnd s hs).trans hκ⟩

theorem cauchyArcScaleSubdivision_length_le (κ : ℝ) {L ρ : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L) :
    cauchyArcSubdivision_length (cauchyArcScaleCurvature κ ρ) L ≤ ρ := by
  let K := cauchyArcScaleCurvature κ ρ
  let ℓ := cauchyArcSubdivision_length K L
  have hℓ : 0 ≤ ℓ := cauchyArcSubdivision_length_nonneg K hL
  have hK : 1 ≤ K*ρ := (div_le_iff₀ hρ).1 (show 1/ρ ≤ K from le_max_right _ _)
  change ℓ ≤ ρ
  calc
    ℓ = 1*ℓ := (one_mul _).symm
    _ ≤ (K*ρ)*ℓ := mul_le_mul_of_nonneg_right hK hℓ
    _ = (K*ℓ)*ρ := by ring
    _ ≤ 1*ρ := mul_le_mul_of_nonneg_right (cauchyArcSubdivision_short K L) hρ.le
    _ = ρ := one_mul _

/-- Number of cells with the same actual parent and curvature inflation. -/
theorem cauchyArcScaleSubdivision_count_le {κ L A ρ R : ℝ}
    (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hρ : 0 < ρ) (hR : ρ ≤ R) (hA : L ≤ A) :
    (cauchyArcSubdivision_count (cauchyArcScaleCurvature κ ρ) L : ℝ) ≤
      (R+A*max (κ*R) 1)/ρ := by
  have hK0 : 0 ≤ cauchyArcScaleCurvature κ ρ := hκ.trans (le_max_left _ _)
  have hK : cauchyArcScaleCurvature κ ρ ≤ max (κ*R) 1 / ρ := by
    unfold cauchyArcScaleCurvature
    apply max_le
    · exact (le_div_iff₀ hρ).2
        ((mul_le_mul_of_nonneg_left hR hκ).trans (le_max_left _ _))
    · apply (div_le_iff₀ hρ).2
      rw [div_mul_cancel₀ _ hρ.ne']
      exact le_max_right _ _
  exact cauchyArcSubdivision_card_le_scale hK0 hL hρ hR hA hK

/-- Direct specialization of the existing finite physical operator. Source
orientation and the exact normalized row representation are unchanged. -/
theorem cauchyEndpointSeparatedArcs_both_scale
    {γ η v w : ℝ → ℂ} {L M K c ρ : ℝ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hc : 0 < c)
    (hL : L ≤ K*ρ) (hM : M ≤ K*ρ)
    (hsep : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 M, c*ρ ≤ ‖γ s-η t‖) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ K/(2*Real.pi*c) ∧ ‖U‖ ≤ K/(2*Real.pi*c) ∧
      CauchyEndpointBlockRep (Icc 0 L) (Icc 0 M) γ η w σ T ∧
      CauchyEndpointBlockRep (Icc 0 M) (Icc 0 L) η γ v τ U := by
  have hKρ : 0 ≤ K*ρ := mul_nonneg hK hρ.le
  have hδ : 0 < c*ρ := mul_pos hc hρ
  obtain ⟨T,U,hT,hU,hTR,hUR⟩ := cauchyEndpointSeparatedArcs_both A B hσ hτ hδ hsep
  have hroot : Real.sqrt (L*M) ≤ K*ρ := calc
    _ ≤ Real.sqrt ((K*ρ)*(K*ρ)) :=
      Real.sqrt_le_sqrt (mul_le_mul hL hM B.length_nonneg hKρ)
    _ = _ := Real.sqrt_mul_self hKρ
  have hden : 0 < 2*Real.pi*(c*ρ) := by positivity
  have hcap : Real.sqrt (L*M)/(2*Real.pi*(c*ρ)) ≤ K/(2*Real.pi*c) := calc
    _ ≤ (K*ρ)/(2*Real.pi*(c*ρ)) := div_le_div_of_nonneg_right hroot hden.le
    _ = _ := by
      field_simp [hρ.ne', hc.ne', Real.pi_pos.ne'] <;> ring
  exact ⟨T,U,hT.trans hcap,hU.trans hcap,hTR,hUR⟩

/-- Exact cells of separated parents, in the same arclength coordinates
returned by the existing subdivision. This does not apply across a touching
seam: its positive gap is a required, independently checked input. -/
theorem cauchyEndpointScaledSubdivisionSeparated_both
    {γ η v w : ℝ → ℂ} {L M κ ν c ρ : ℝ}
    (A : CauchyBoundedCurvatureArcData γ v κ L)
    (B : CauchyBoundedCurvatureArcData η w ν M)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1)
    (hρ : 0 < ρ) (hc : 0 < c)
    (hsep : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 M, c*ρ ≤ ‖γ s-η t‖) :
    let κA := cauchyArcScaleCurvature κ ρ
    let κB := cauchyArcScaleCurvature ν ρ
    ∀ (i : Fin (cauchyArcSubdivision_count κA L)) (j : Fin (cauchyArcSubdivision_count κB M)),
    let a := cauchyArcSubdivision_start κA L i
    let b := cauchyArcSubdivision_start κB M j
    let ℓ := cauchyArcSubdivision_length κA L
    let m := cauchyArcSubdivision_length κB M
    ∃ T U : CauchyArcOp, ‖T‖ ≤ 1/(2*Real.pi*c) ∧ ‖U‖ ≤ 1/(2*Real.pi*c) ∧
      CauchyEndpointBlockRep (Icc 0 ℓ) (Icc 0 m)
        (fun s => γ (a+s)) (fun t => η (b+t)) (fun t => w (b+t)) σ T ∧
      CauchyEndpointBlockRep (Icc 0 m) (Icc 0 ℓ)
        (fun t => η (b+t)) (fun s => γ (a+s)) (fun s => v (a+s)) τ U := by
  intro κA κB i j a b ℓ m
  have hL := A.toFiniteArcData.length_nonneg
  have hM := B.toFiniteArcData.length_nonneg
  have A₀ : CauchyArcData (fun s => γ (a+s)) (fun s => v (a+s)) κA ℓ :=
    cauchyArcSubdivision_pieces (A.scaleSubdivision_curvature ρ) i
  have B₀ : CauchyArcData (fun t => η (b+t)) (fun t => w (b+t)) κB m :=
    cauchyArcSubdivision_pieces (B.scaleSubdivision_curvature ρ) j
  have ha (s : ℝ) (hs : s ∈ Icc 0 ℓ) : a+s ∈ Icc 0 L := by
    refine cauchyArcSubdivision_closed_subset κA hL i ?_
    apply (cauchyArcSubdivision_mem_closed_iff κA L i (a+s)).2
    simpa only [a, add_sub_cancel_left] using hs
  have hb (t : ℝ) (ht : t ∈ Icc 0 m) : b+t ∈ Icc 0 M := by
    refine cauchyArcSubdivision_closed_subset κB hM j ?_
    apply (cauchyArcSubdivision_mem_closed_iff κB M j (b+t)).2
    simpa only [b, add_sub_cancel_left] using ht
  have hℓ : ℓ ≤ 1*ρ := by
    rw [one_mul]
    exact cauchyArcScaleSubdivision_length_le κ hρ hL
  have hm : m ≤ 1*ρ := by
    rw [one_mul]
    exact cauchyArcScaleSubdivision_length_le ν hρ hM
  exact cauchyEndpointSeparatedArcs_both_scale A₀.toFiniteArcData B₀.toFiniteArcData hσ hτ
    hρ zero_le_one hc hℓ hm (fun s hs t ht => hsep (a+s) (ha s hs) (b+t) (hb t ht))

end Nuttall.DeficitI
