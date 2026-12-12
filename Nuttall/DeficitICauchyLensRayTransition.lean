import Nuttall.DeficitICauchyLensEndpointAssembly
import Nuttall.DeficitICauchyLensPhysicalTurn

/-! The true outward vertical ray against the post-collar turn and
parallel pieces of either bank of the same D27 endpoint. Only the
finite lens point is evaluated in the inverse chart. -/

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- The actual smooth transition stays in the left model sector,
including its horizontal continuation. -/
theorem d8LensTransition_re_le_neg_half {ρ c₁ C₁ r : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hr : C₁*ρ ≤ r) (j : Bool) :
    (lensTransition ρ c₁ C₁ j r).re ≤ -r/2 := by
  have hd : 0 < C₁*ρ := mul_pos hC hρ
  let α := lensBlend ρ c₁ r (lensCutoff ρ C₁ r)
  have hcut := (lensCutoff_bounds ρ C₁ r hd).1
  obtain ⟨hb,hle,hup⟩ := lensBlend_bounds ρ c₁ C₁ r (lensCutoff ρ C₁ r)
    hρ hc hC hsmall hr hcut.1 hcut.2
  have ha : α ∈ Icc 0 Real.pi :=
    ⟨hb.le.trans hle, hup.trans (by linarith only [Real.pi_pos])⟩
  have hb' : Real.pi/3 ∈ Icc 0 Real.pi :=
    ⟨by positivity, by linarith only [Real.pi_pos]⟩
  have hcos := Real.antitoneOn_cos ha hb' hup
  rw [Real.cos_pi_div_three] at hcos
  have hRe : (lensPoint r j α).re = -(r*Real.cos α) := by
    cases j <;>
      simp [lensPoint,lensAngle,Complex.mul_re,Real.cos_neg,Real.cos_pi_sub,
        Complex.cos_ofReal_re] <;> ring
  change (lensPoint r j α).re ≤ -r/2
  rw [hRe]
  have H := mul_le_mul_of_nonneg_left hcos (hd.le.trans hr)
  linarith only [H]

private theorem d8LensRay_axis_mul {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    cauchyArcUnitProjection (cauchyCurveUnitTangent a) (a*z) = ‖a‖*z.re := by
  let v := cauchyCurveUnitTangent a
  have hv : ‖v‖ = 1 := cauchyCurveUnitTangent_norm _ ha
  have hscale : (‖a‖ : ℝ) • v = a := by
    change (‖a‖ : ℝ) • cauchyCurveUnitTangent a = a
    rw [cauchyCurveUnitTangent,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha),one_smul]
  have hrot : cauchyArcUnitProjection v (v*z) = z.re := by
    change (((starRingEnd ℂ) v)*(v*z)).re = z.re
    rw [← mul_assoc,Complex.conj_mul',hv,pow_two,Complex.ofReal_one,one_mul,one_mul]
  have hs : a*z = (‖a‖ : ℝ) • (v*z) := by
    calc
      a*z = ((‖a‖ : ℝ) • v)*z := congrArg (fun w : ℂ => w*z) hscale.symm
      _ = _ := by simp only [Complex.real_smul,mul_assoc]
  change cauchyArcUnitProjection v (a*z) = _
  rw [hs,map_smul,smul_eq_mul,hrot]

/-- Exact projecting separation from the whole true outward ray.
No fixed ray offset is used and no point of the ray is put in a chart. -/
theorem CauchyLensEndpointAssemblyData.ray_transition_distance
    (E : CauchyLensEndpointAssemblyData) {F : ℂ → ℂ} {R S dlo dhi K c₁ C₁ r t : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip F R S dlo dhi K)
    (hLinear : E.chart.linear = D.Z₁ 0) (hdhi : 0 < dhi)
    (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (j : Bool) (hr : r ∈ Icc (C₁*E.ρ) S) (ht : 0 ≤ t) :
    (E.ρ+t)/2+(3/8 : ℝ)*‖D.Z₁ 0‖*r ≤
      ‖E.outRay t-D.Z (lensTransition E.ρ c₁ C₁ j r)‖ := by
  let a := D.Z₁ 0
  let q := lensTransition E.ρ c₁ C₁ j r
  let b := q/(r:ℂ)
  let v := cauchyCurveUnitTangent a
  let P := cauchyArcUnitProjection v
  let z := D.Z q
  have hrp : 0 < r := (mul_pos hC E.ρ_pos).trans_le hr.1
  have hS : 0 ≤ S := hrp.le.trans hr.2
  have ha : a ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hdhi).trans_le D.centerSpeedLower)
  have hv : ‖v‖ = 1 := cauchyCurveUnitTangent_norm _ ha
  have hqN : ‖q‖ = r := lensPoint_norm r j _ hrp.le
  have hbN : ‖b‖ = 1 := by
    dsimp only [b]
    rw [norm_div,hqN,Complex.norm_of_nonneg hrp.le,div_self hrp.ne']
  have hbR : b*(r:ℂ) = q := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hrp.ne')
  have H := cauchyLensRayData_of_chart hS ha hbN D.zero
    (fun q hq => (D.first q hq).1) D.relativeFirst
  have hError := H.displacement_error ⟨hrp.le,hr.2⟩
  change ‖D.Z (b*(r:ℂ))-E.chart.tip-r • (a*b)‖ ≤ (‖a*b‖/8)*r at hError
  have hlin : r • (a*b) = a*q := by
    rw [Complex.real_smul]
    calc
      _ = a*(b*(r:ℂ)) := by ring
      _ = _ := by rw [hbR]
  rw [hbR,hlin,norm_mul,hbN,mul_one] at hError
  have he := (cauchyArcUnitProjection_le_norm v (z-E.chart.tip-a*q) hv).trans hError
  have hPq : P (a*q) = ‖a‖*q.re := d8LensRay_axis_mul ha q
  have hqRe : q.re ≤ -r/2 := d8LensTransition_re_le_neg_half E.ρ_pos hc hC hsmall hr.1 j
  have hz : P (z-E.chart.tip) ≤ -(3/8 : ℝ)*‖a‖*r := by
    change P (z-E.chart.tip-a*q) ≤ _ at he
    rw [map_sub,hPq] at he
    have H' := mul_le_mul_of_nonneg_left hqRe (norm_nonneg a)
    linarith only [he,H']
  have hAxis : 1/2 ≤ P E.o := by
    change 1/2 ≤ cauchyArcUnitProjection (cauchyCurveUnitTangent (D.Z₁ 0)) E.o
    rw [← hLinear]
    exact E.axis
  have hRel : P (E.outRay t-z) = (E.ρ+t)*P E.o - P (z-E.chart.tip) := by
    rw [show E.outRay t-z = (E.ρ+t) • E.o-(z-E.chart.tip) by
      simp only [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,Complex.real_smul]
      push_cast <;> ring,map_sub,map_smul,smul_eq_mul]
  have hRay : (E.ρ+t)/2 ≤ (E.ρ+t)*P E.o := by
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_comm (2:ℝ)⁻¹] using
      mul_le_mul_of_nonneg_left hAxis (add_nonneg E.ρ_pos.le ht)
  exact (by linarith only [hRel,hz,hRay] :
    (E.ρ+t)/2+(3/8 : ℝ)*‖a‖*r ≤ P (E.outRay t-z)).trans
    (cauchyArcUnitProjection_le_norm v (E.outRay t-z) hv)

/-- Actual compact/ray Cauchy entries for the post-collar transition,
including the infinite tail in either order. The constant keeps its
actual finite length and ray gap dependence. -/
theorem CauchyLensEndpointAssemblyData.ray_transition_crossOperators
    (E : CauchyLensEndpointAssemblyData) {F : ℂ → ℂ} {R S dlo dhi K c₁ C₁ a b : ℝ}
    {σ τ : ℂ} (D : PhysicalEndpointInverseCertificate E.chart.tip F R S dlo dhi K)
    (hLinear : E.chart.linear = D.Z₁ 0) (hdhi : 0 < dhi)
    (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (j : Bool) (ha : C₁*E.ρ ≤ a)
    (H : CauchyRegularCurveData (fun x => D.Z (lensTransition E.ρ c₁ C₁ j x))
      (d8PhysicalLensTurnD D.Z₁ E.ρ c₁ C₁ j)
      (d8PhysicalLensTurnDD D.Z₁ D.Z₂ E.ρ c₁ C₁ j)
      ((C₁*E.ρ)/2) a b S ((7/8 : ℝ)*dhi⁻¹)
      (d8LensTurnAccelCap dlo K E.ρ C₁) (d8LensTurnSpeedCap dlo))
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let r : CauchyLensEndpointPiece := .inr none
    let d := C₁*E.ρ
    let v := d8PhysicalLensTurnD D.Z₁ E.ρ c₁ C₁ j
    let L := cauchyCurveArclength v a b
    let γ := cauchyCurveArclengthParam (fun x => D.Z (lensTransition E.ρ c₁ C₁ j x)) v a (d/2) S
    let w := cauchyCurveArclengthTangent v a (d/2) S
    let B := √(4*L/(E.ρ/2))/(2*Real.pi)
    ∃ T U : CauchyArcOp, ‖T‖ ≤ B ∧ ‖U‖ ≤ B ∧
      CauchyEndpointBlockRep (Icc 0 L) (E.support r) γ (E.point r) (E.velocity r) σ T ∧
      CauchyEndpointBlockRep (E.support r) (Icc 0 L) (E.point r) γ w τ U := by
  intro r d v L γ w B
  have hAff : E.outRay = cauchySeparatedLine (E.chart.tip+E.o*(E.ρ : ℂ)) E.o := by
    funext t
    unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay cauchySeparatedLine
    push_cast
    ring
  have hL : CauchyFiniteArcData γ w L := H.arclengthParam.toFiniteArcData
  have hsep (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      E.ρ/2 ≤ ‖cauchySeparatedLine (E.chart.tip+E.o*(E.ρ : ℂ)) E.o t-γ s‖ := by
    let i := cauchyCurveArclengthInv v a (d/2) S s
    have hi : i ∈ Icc a b := H.inverse_mem hs
    have hi' : i ∈ Icc (C₁*E.ρ) S := ⟨ha.trans hi.1,hi.2.trans H.right_open.le⟩
    have ht_pos : 0 < t := ht
    have ht_nonneg : 0 ≤ t := ht_pos.le
    have Hgap := E.ray_transition_distance D hLinear hdhi hc hC hsmall j hi' ht_nonneg
    have hprod : 0 ≤ (3/8 : ℝ)*‖D.Z₁ 0‖*i :=
      mul_nonneg (by positivity) ((mul_nonneg hC.le E.ρ_pos.le).trans hi'.1)
    rw [← hAff]
    change E.ρ/2 ≤ ‖E.outRay t-D.Z (lensTransition E.ρ c₁ C₁ j i)‖
    linarith only [Hgap,hprod,ht_nonneg]
  obtain ⟨T,U,hT,hU,hTr,hUr⟩ := cauchySeparated_finite_line_both hL
    (by positivity [E.ρ_pos] : 0 < E.ρ/2) measurableSet_Ioi E.o_unit hσ hτ hsep
  rw [← hAff] at hTr hUr
  exact ⟨T,U,hT,hU,hTr,hUr⟩

end
end Nuttall.DeficitI
