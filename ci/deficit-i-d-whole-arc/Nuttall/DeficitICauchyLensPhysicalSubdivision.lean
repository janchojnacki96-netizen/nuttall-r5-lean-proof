import Nuttall.DeficitICauchyLensTurnParallelJoin

/-!
Quantitative short pieces of the actual turn and parallel lens arcs.
The subdivision is the existing equal subdivision in true arclength,
using the same physical curves and the same orientation. The angular
turn has a bounded number of pieces because its entire length is
O(C₁ρ), whereas the longer parallel arc uses the coarse O(1/ρ) count.
-/

namespace Nuttall.DeficitI

open Set Metric
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

def d8LensSubdivisionCurvature (dlo dhi K ρ C₁ : ℝ) : ℝ :=
  2 * d8LensTurnAccelCap dlo K ρ C₁ / (((7/8 : ℝ) * dhi⁻¹)^2)

/-- A bound for curvature times C₁ρ that does not contain ρ. -/
def d8LensSubdivisionRadiusWeight (dlo dhi K S : ℝ) : ℝ :=
  2 * ((K / ((8/9 : ℝ) * dlo)^3) * 11^2 * (S/2) +
      ((8/9 : ℝ) * dlo)⁻¹ * 134) / (((7/8 : ℝ) * dhi⁻¹)^2)

theorem d8LensSubdivisionCurvature_mul_radius_le
    {dlo dhi K ρ C₁ S : ℝ}
    (hd : 0 < C₁ * ρ) (hdS : C₁ * ρ ≤ S/2) (hK : 0 ≤ K / ((8/9 : ℝ) * dlo)^3) :
    d8LensSubdivisionCurvature dlo dhi K ρ C₁ * (C₁ * ρ) ≤
      d8LensSubdivisionRadiusWeight dlo dhi K S := by
  let d := C₁ * ρ
  let a := (K / ((8/9 : ℝ) * dlo)^3) * 11^2
  let u := ((8/9 : ℝ) * dlo)⁻¹
  let m := (7/8 : ℝ) * dhi⁻¹
  have E : d8LensTurnAccelCap dlo K ρ C₁ * d = a*d + u*134 := by
    change (a+u*(134/d))*d = _
    rw [add_mul, mul_assoc u, div_mul_cancel₀ _ hd.ne']
  change 2 * d8LensTurnAccelCap dlo K ρ C₁ / m^2 * d ≤
    2 * (a*(S/2) + u*134) / m^2
  calc
    _ = 2 * (d8LensTurnAccelCap dlo K ρ C₁ * d) / m^2 := by ring
    _ = 2 * (a*d + u*134) / m^2 := by rw [E]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hdS (mul_nonneg hK (sq_nonneg (11 : ℝ)))) le_rfl)
        (by norm_num)) (sq_nonneg _)

private theorem d8LensSubdivision_secondQuot_nonneg
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (hS : 0 < S) :
    0 ≤ K / ((8/9 : ℝ) * dlo)^3 :=
  (norm_nonneg _).trans (D.secondBound 0 (mem_closedBall_self hS.le))

/-- The actual turning arc takes O(1) short pieces. The theorem
exports the pieces of the existing true-arclength subdivision, with
their original direction and their verified curvature-length test. -/
theorem PhysicalEndpointInverseCertificate.lensTurn_shortSubdivision
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2 * (C₁ * ρ) < S) :
    let d := C₁ * ρ
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let L := cauchyCurveArclength w d (2*d)
    let κ := d8LensSubdivisionCurvature dlo dhi K ρ C₁
    let γ := cauchyCurveArclengthParam ψ w d (d/2) S
    let v := cauchyCurveArclengthTangent w d (d/2) S
    (cauchyArcSubdivision_count κ L : ℝ) ≤
          d8LensTurnSpeedCap dlo * d8LensSubdivisionRadiusWeight dlo dhi K S + 1 ∧
      ∀ i : Fin (cauchyArcSubdivision_count κ L),
        CauchyArcData (fun s => γ (cauchyArcSubdivision_start κ L i + s))
          (fun s => v (cauchyArcSubdivision_start κ L i + s)) κ
          (cauchyArcSubdivision_length κ L) := by
  intro d ψ w L κ γ v
  let V := d8LensTurnSpeedCap dlo
  have H := D.regular_lensTurn side hρ hc hC hsmall hdlo hdhi hCap
  have G : CauchyBoundedCurvatureArcData γ v κ L := H.arclengthParam
  have hd : 0 < d := mul_pos hC hρ
  have hdS : d ≤ S/2 := by linarith only [hCap]
  have hS : 0 < S := (by positivity : 0 < 2 * d).trans hCap
  have hk := d8LensSubdivisionCurvature_mul_radius_le
    (dlo := dlo) (dhi := dhi) (K := K) (ρ := ρ) (C₁ := C₁) (S := S) hd hdS
    (d8LensSubdivision_secondQuot_nonneg D hS)
  have hV : 0 ≤ V := by unfold V d8LensTurnSpeedCap; positivity
  have hLen : L ≤ V*d := by
    have H' := H.length_bounds.2
    change L ≤ V*(2*d-d) at H'
    simpa only [two_mul, add_sub_cancel_right] using H'
  refine ⟨?_, cauchyArcSubdivision_pieces G⟩
  calc
    _ ≤ κ*L+1 := cauchyArcSubdivision_card_le_one_add G.curvature_nonneg
      G.toFiniteArcData.length_nonneg
    _ ≤ κ*(V*d)+1 := add_le_add (mul_le_mul_of_nonneg_left hLen G.curvature_nonneg) le_rfl
    _ = V*(κ*d)+1 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hk hV) le_rfl

/-- The subsequent physical parallel arc uses the same chart and
keeps the existing coarse curvature cap. Its actual subdivision has
at most a fixed constant divided by C₁ρ pieces. -/
theorem PhysicalEndpointInverseCertificate.lensParallel_shortSubdivision
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ E : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hE : 2 * (C₁ * ρ) ≤ E) (hES : E < S) :
    let d := C₁ * ρ
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let L := cauchyCurveArclength w (2*d) E
    let κ := d8LensSubdivisionCurvature dlo dhi K ρ C₁
    let γ := cauchyCurveArclengthParam ψ w (2*d) (d/2) S
    let v := cauchyCurveArclengthTangent w (2*d) (d/2) S
    (cauchyArcSubdivision_count κ L : ℝ) ≤
      (S/2 + (d8LensTurnSpeedCap dlo * S) * d8LensSubdivisionRadiusWeight dlo dhi K S)/d ∧
      ∀ i : Fin (cauchyArcSubdivision_count κ L),
        CauchyArcData (fun s => γ (cauchyArcSubdivision_start κ L i + s))
          (fun s => v (cauchyArcSubdivision_start κ L i + s)) κ
          (cauchyArcSubdivision_length κ L) := by
  intro d ψ w L κ γ v
  let V := d8LensTurnSpeedCap dlo
  have H := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  have G : CauchyBoundedCurvatureArcData γ v κ L := H.arclengthParam
  have hd : 0 < d := mul_pos hC hρ
  have hCap : 2*d < S := hE.trans_lt hES
  have hdS : d ≤ S/2 := by linarith only [hCap]
  have hS : 0 < S := (by positivity : 0 < 2 * d).trans hCap
  have hk := d8LensSubdivisionCurvature_mul_radius_le
    (dlo := dlo) (dhi := dhi) (K := K) (ρ := ρ) (C₁ := C₁) (S := S) hd hdS
    (d8LensSubdivision_secondQuot_nonneg D hS)
  have hV : 0 ≤ V := by unfold V d8LensTurnSpeedCap; positivity
  have hLen : L ≤ V*S := H.length_bounds.2.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hd, hES] : E-2*d ≤ S) hV)
  exact ⟨cauchyArcSubdivision_card_le_scale G.curvature_nonneg G.toFiniteArcData.length_nonneg
    hd hdS hLen ((le_div_iff₀ hd).2 hk), cauchyArcSubdivision_pieces G⟩

end
end Nuttall.DeficitI

