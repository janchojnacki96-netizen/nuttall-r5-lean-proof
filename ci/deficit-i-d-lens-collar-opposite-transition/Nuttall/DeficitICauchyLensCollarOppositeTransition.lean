import Nuttall.DeficitICauchyLensOppositeTransition

/-! An existing physical straight Airy collar against the continuation
on the other bank of the same endpoint. The old collar needs only the
sign of its model height, not a new lower bound on its starting radius. -/

namespace Nuttall.DeficitI

open Set Metric
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

private theorem d8LensStraightAiry_model_im (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ (cauchyAiryLensDirection true * (r : ℂ)).im ∧
      (cauchyAiryLensDirection false * (r : ℂ)).im ≤ 0 := by
  constructor
  · simp only [cauchyAiryLensDirection,ite_true,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    exact mul_nonneg (by positivity) hr
  · simp only [cauchyAiryLensDirection,Bool.false_eq_true,ite_false,Complex.mul_im,
      Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) (by norm_num)) hr

/-- Common-chart radial membership and opposite signs give physical
separation for the old collar and the opposite actual transition. -/
theorem CauchyLensEndpointCollar.oppositeTransition_distance
    {C : CauchyLensEndpointChart} {ρ c₁ C₁ R S dlo dhi K : ℝ} {F : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate C.tip F R S dlo dhi K)
    (A : CauchyLensEndpointCollar C ρ) (hZ : C.Z = D.Z) (hstop : A.stop = C₁*ρ)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdhi : 0 < dhi) {s r : ℝ} (hs : s ∈ Icc 0 A.len) (hr : r ∈ Icc (C₁*ρ) S) :
    (c₁*ρ)/((10/9 : ℝ)*dhi) ≤
      ‖A.point s - D.Z (lensTransition ρ c₁ C₁ (!A.side) r)‖ := by
  let i := A.curveIndex s
  let p := cauchyAiryLensDirection A.side * (i : ℂ)
  let q := lensTransition ρ c₁ C₁ (!A.side) r
  have hi : i ∈ Icc A.start A.stop := A.curveIndex_mem hs
  have hi₀ : 0 ≤ i := A.start_mem.1.trans hi.1
  have hiS : i ≤ S := calc
    _ ≤ A.stop := hi.2
    _ = C₁*ρ := hstop
    _ ≤ S := hr.1.trans hr.2
  have hpN : ‖p‖ = i := by
    dsimp only [p]
    rw [norm_mul,cauchyAiryLensDirection_unit,one_mul,Complex.norm_of_nonneg hi₀]
  have hqN : ‖q‖ = r := lensPoint_norm r _ _ ((mul_nonneg hC.le hρ.le).trans hr.1)
  have hp : p ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hpN] using hiS
  have hq : q ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hqN] using hr.2
  have hP : A.point s = D.Z p := by
    rw [A.point_index]
    change C.Z p = D.Z p
    rw [hZ]
  have hdir := d8LensStraightAiry_model_im i hi₀
  have ht := d8LensTransition_opposite_im hρ hc hC hsmall hr.1
  have hgap : c₁*ρ ≤ ‖p-q‖ := by
    cases hj : A.side
    · have hpI : p.im ≤ 0 := by simpa only [p,hj] using hdir.2
      have hqI : c₁*ρ ≤ q.im := by simpa only [q,hj,Bool.not_false] using ht.1
      rw [norm_sub_rev]
      apply (show c₁*ρ ≤ (q-p).im from ?_).trans (Complex.im_le_norm _)
      rw [Complex.sub_im]
      linarith only [hpI,hqI]
    · have hpI : 0 ≤ p.im := by simpa only [p,hj] using hdir.1
      have hqI : q.im ≤ -(c₁*ρ) := by simpa only [q,hj,Bool.not_true] using ht.2
      apply (show c₁*ρ ≤ (p-q).im from ?_).trans (Complex.im_le_norm _)
      rw [Complex.sub_im]
      linarith only [hpI,hqI]
  rw [hP]
  exact (div_le_div_of_nonneg_right hgap (by positivity)).trans (D.distortion q hq p hp).1

/-- Physical Cauchy blocks from the old collar to an opposite true
turn or parallel piece, and vice versa, on the unchanged arclength
supports and with independent source orientations. -/
theorem CauchyLensEndpointCollar.oppositeTransition_crossOperators
    {C : CauchyLensEndpointChart} {ρ c₁ C₁ R S dlo dhi K a b : ℝ}
    {F : ℂ → ℂ} {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate C.tip F R S dlo dhi K)
    (A : CauchyLensEndpointCollar C ρ) (hZ : C.Z = D.Z) (hstop : A.stop = C₁*ρ)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdhi : 0 < dhi) (ha : C₁*ρ ≤ a)
    (H : CauchyRegularCurveData (fun x => D.Z (lensTransition ρ c₁ C₁ (!A.side) x))
      (d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ (!A.side)) (d8PhysicalLensTurnDD D.Z₁ D.Z₂ ρ c₁ C₁ (!A.side))
      ((C₁*ρ)/2) a b S ((7/8 : ℝ)*dhi⁻¹) (d8LensTurnAccelCap dlo K ρ C₁) (d8LensTurnSpeedCap dlo))
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let d := C₁*ρ
    let v := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ (!A.side)
    let L := cauchyCurveArclength v a b
    let γ := cauchyCurveArclengthParam (fun x => D.Z (lensTransition ρ c₁ C₁ (!A.side) x)) v a (d/2) S
    let w := cauchyCurveArclengthTangent v a (d/2) S
    let δ := (c₁*ρ)/((10/9 : ℝ)*dhi)
    let B := √(A.len*L)/(2*Real.pi*δ)
    ∃ T V : CauchyArcOp, ‖T‖ ≤ B ∧ ‖V‖ ≤ B ∧
      CauchyEndpointBlockRep (Icc 0 A.len) (Icc 0 L) A.point γ w σ T ∧
      CauchyEndpointBlockRep (Icc 0 L) (Icc 0 A.len) γ A.point A.velocity τ V := by
  intro d v L γ w δ B
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hL : CauchyFiniteArcData γ w L := H.arclengthParam.toFiniteArcData
  have hsep (t : ℝ) (ht : t ∈ Icc 0 L) (s : ℝ) (hs : s ∈ Icc 0 A.len) :
      δ ≤ ‖A.point s - γ t‖ := by
    let i := cauchyCurveArclengthInv v a (d/2) S t
    have hi : i ∈ Icc a b := H.inverse_mem ht
    change δ ≤ ‖A.point s - D.Z (lensTransition ρ c₁ C₁ (!A.side) i)‖
    exact A.oppositeTransition_distance D hZ hstop hρ hc hC hsmall hdhi hs
      ⟨ha.trans hi.1,hi.2.trans H.right_open.le⟩
  have hsep' (s : ℝ) (hs : s ∈ Icc 0 A.len) (t : ℝ) (ht : t ∈ Icc 0 L) :
      δ ≤ ‖γ t - A.point s‖ := by rw [norm_sub_rev]; exact hsep t ht s hs
  obtain ⟨T,hT,hTr⟩ := cauchySeparated_finite_arcs hσ A.finiteData hL hδ hsep'
  obtain ⟨V,hV,hVr⟩ := cauchySeparated_finite_arcs hτ hL A.finiteData hδ hsep
  refine ⟨T,V,hT,?_,hTr,hVr⟩
  exact hV.trans_eq (by dsimp only [B]; rw [mul_comm L A.len])

end
end Nuttall.DeficitI
