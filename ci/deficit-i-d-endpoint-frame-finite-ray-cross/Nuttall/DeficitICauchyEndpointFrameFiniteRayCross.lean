import Nuttall.DeficitICauchyEndpointFrameFiniteCross

/-! Physical cross entries between a finite piece of one D27 frame
and the outward vertical ray of the other frame. No reparameterization
or new estimate for the tail of an affine ray is needed. -/

namespace Nuttall.DeficitI

open Complex Set MeasureTheory

noncomputable section

/-- Both normalized directions across a finite/ray pair, for an
arbitrary proven positive envelope gap. The cap keeps its exact
length/gap dependence. -/
theorem d8EndpointFrames_finite_ray_crossOperators
    (F R : CauchyLensEndpointAssemblyData) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ z ∈ F.closedEnvelope, ∀ w ∈ R.closedEnvelope, δ ≤ ‖z-w‖)
    (i : CauchyEndpointFinitePiece)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let r : CauchyLensEndpointPiece := .inr none
    let B := √(4*i.length F/δ)/(2*Real.pi)
    ∃ T V : CauchyArcOp, ‖T‖ ≤ B ∧ ‖V‖ ≤ B ∧
      CauchyEndpointBlockRep (F.support i.toPiece) (R.support r)
        (F.point i.toPiece) (R.point r) (R.velocity r) σ T ∧
      CauchyEndpointBlockRep (R.support r) (F.support i.toPiece)
        (R.point r) (F.point i.toPiece) (F.velocity i.toPiece) τ V := by
  intro r B
  have hAff : R.outRay = cauchySeparatedLine (R.chart.tip+R.o*(R.ρ : ℂ)) R.o := by
    funext t
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay cauchySeparatedLine
    push_cast
    ring
  have hsep (s : ℝ) (hs : s ∈ Icc 0 (i.length F)) (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      δ ≤ ‖cauchySeparatedLine (R.chart.tip+R.o*(R.ρ : ℂ)) R.o t-F.point i.toPiece s‖ := by
    rw [← hAff, norm_sub_rev]
    exact hGap _ (F.point_mem_closedEnvelope i.toPiece (s := s) (by rwa [i.support F])) _
      (R.point_mem_closedEnvelope r (s := t) ht)
  obtain ⟨T,V,hT,hV,hTr,hVr⟩ := cauchySeparated_finite_line_both
    (i.data F) hδ (R := Ioi (0:ℝ)) measurableSet_Ioi R.o_unit hσ hτ hsep
  rw [← hAff] at hTr hVr
  refine ⟨T,V,hT,hV,?_,?_⟩
  · rw [i.support F]
    exact hTr
  · rw [i.support F]
    exact hVr

/-- In the physical two-endpoint regime the exact gap b is at least
the finite piece's own frame radius. This is the only extra
comparison needed for a radius-independent mixed cap. -/
theorem d8EndpointFrames_finite_ray_crossOperators_of_radius_le
    (F R : CauchyLensEndpointAssemblyData) {δ : ℝ} (hδ : 0 < δ)
    (hF : F.ρ ≤ δ)
    (hGap : ∀ z ∈ F.closedEnvelope, ∀ w ∈ R.closedEnvelope, δ ≤ ‖z-w‖)
    (i : CauchyEndpointFinitePiece)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let r : CauchyLensEndpointPiece := .inr none
    let B := √(4*F.C)/(2*Real.pi)
    ∃ T V : CauchyArcOp, ‖T‖ ≤ B ∧ ‖V‖ ≤ B ∧
      CauchyEndpointBlockRep (F.support i.toPiece) (R.support r)
        (F.point i.toPiece) (R.point r) (R.velocity r) σ T ∧
      CauchyEndpointBlockRep (R.support r) (F.support i.toPiece)
        (R.point r) (F.point i.toPiece) (F.velocity i.toPiece) τ V := by
  intro r B
  have hC : 0 ≤ F.C := zero_le_one.trans F.C_ge
  have hlen : i.length F ≤ F.C*δ :=
    (i.length_le F).trans (mul_le_mul_of_nonneg_left hF hC)
  have hb : √(4*i.length F/δ)/(2*Real.pi) ≤ B := by
    apply div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by positivity)
    apply (div_le_iff₀ hδ).2
    calc
      _ ≤ 4*(F.C*δ) := mul_le_mul_of_nonneg_left hlen (by norm_num)
      _ = _ := by ring
  obtain ⟨T,V,hT,hV,hTr,hVr⟩ :=
    d8EndpointFrames_finite_ray_crossOperators F R hδ hGap i hσ hτ
  exact ⟨T,V,hT.trans hb,hV.trans hb,hTr,hVr⟩

end
end Nuttall.DeficitI
