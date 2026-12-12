import Nuttall.DeficitICauchyLensPhysicalTurn

/-! Opposite upper/lower banks in one physical endpoint chart, from the
start of the actual angular turn through the end of the parallel part.
The fixed height gap is in the model chart; physical monotonicity of
height on the turn is not assumed. -/

namespace Nuttall.DeficitI

open Set Metric
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- The actual smooth guard preserves the signed model-height gap,
including at its seams and on the parallel continuation. -/
theorem d8LensTransition_opposite_im {ρ c₁ C₁ r : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hr : C₁*ρ ≤ r) :
    c₁*ρ ≤ (lensTransition ρ c₁ C₁ true r).im ∧
      (lensTransition ρ c₁ C₁ false r).im ≤ -(c₁*ρ) := by
  have hd : 0 < C₁*ρ := mul_pos hC hρ
  have hrp : 0 < r := hd.trans_le hr
  let α := lensBlend ρ c₁ r (lensCutoff ρ C₁ r)
  have hcut := (lensCutoff_bounds ρ C₁ r hd).1
  obtain ⟨hb,hle,hup⟩ := lensBlend_bounds ρ c₁ C₁ r (lensCutoff ρ C₁ r)
    hρ hc hC hsmall hr hcut.1 hcut.2
  have hx : 0 ≤ c₁*ρ/r := div_nonneg (mul_nonneg hc.le hρ.le) hrp.le
  have hhalf : c₁*ρ/r ≤ 1/2 := by
    apply (div_le_iff₀ hrp).2
    have H := mul_le_mul_of_nonneg_right hsmall hρ.le
    linarith only [H,hr]
  have hS : Real.sin (Real.arcsin (c₁*ρ/r)) ≤ Real.sin α :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [hb,Real.pi_pos]) (by linarith only [hup,Real.pi_pos]) hle
  have hsin : Real.sin (Real.arcsin (c₁*ρ/r)) = c₁*ρ/r :=
    Real.sin_arcsin (by linarith only [hx]) (by linarith only [hhalf])
  rw [hsin] at hS
  have hmul : c₁*ρ ≤ r * Real.sin α :=
    ((div_le_iff₀ hrp).1 hS).trans_eq (mul_comm _ _)
  have hI : (lensPoint r true α).im = r * Real.sin α := by
    simp [lensPoint, lensAngle, Complex.mul_im, Complex.sin_ofReal_re, Real.sin_pi_sub]
  have hJ : (lensPoint r false α).im = -(r * Real.sin α) := by
    simp [lensPoint, lensAngle, Complex.mul_im, Complex.sin_ofReal_re, Real.sin_pi_sub, Real.sin_neg] <;> ring
  change c₁*ρ ≤ (lensPoint r true α).im ∧ (lensPoint r false α).im ≤ -(c₁*ρ)
  rw [hI,hJ]
  exact ⟨hmul,neg_le_neg hmul⟩

/-- Transport the opposite-bank model gap through the very same physical
inverse certificate on which the pieces are built. -/
theorem PhysicalEndpointInverseCertificate.lensTransition_opposite_distance
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ r t : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdhi : 0 < dhi) (hr : r ∈ Icc (C₁*ρ) S) (ht : t ∈ Icc (C₁*ρ) S) :
    2*(c₁*ρ)/((10/9 : ℝ)*dhi) ≤
      ‖D.Z (lensTransition ρ c₁ C₁ true r) - D.Z (lensTransition ρ c₁ C₁ false t)‖ := by
  let p := lensTransition ρ c₁ C₁ true r
  let q := lensTransition ρ c₁ C₁ false t
  have hd := mul_pos hC hρ
  have hpN : ‖p‖ = r := lensPoint_norm r true _ (hd.le.trans hr.1)
  have hqN : ‖q‖ = t := lensPoint_norm t false _ (hd.le.trans ht.1)
  have hp : p ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hpN] using hr.2
  have hq : q ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hqN] using ht.2
  have hpI : c₁*ρ ≤ p.im := (d8LensTransition_opposite_im hρ hc hC hsmall hr.1).1
  have hqI : q.im ≤ -(c₁*ρ) := (d8LensTransition_opposite_im hρ hc hC hsmall ht.1).2
  have hgap : 2*(c₁*ρ) ≤ ‖p-q‖ := calc
    _ ≤ (p-q).im := by rw [Complex.sub_im]; linarith only [hpI,hqI]
    _ ≤ _ := Complex.im_le_norm _
  exact (div_le_div_of_nonneg_right hgap (by positivity)).trans (D.distortion q hq p hp).1

/-- Both physical cross operators for regular subintervals of the two
actual chart banks. The turn and the parallel pieces furnish these
regular-curve inputs without changing either original arclength map. -/
theorem PhysicalEndpointInverseCertificate.lensTransition_opposite_crossOperators
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ a b e f : ℝ} {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdhi : 0 < dhi) (ha : C₁*ρ ≤ a) (he : C₁*ρ ≤ e)
    (HU : CauchyRegularCurveData (fun x => D.Z (lensTransition ρ c₁ C₁ true x))
      (d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ true) (d8PhysicalLensTurnDD D.Z₁ D.Z₂ ρ c₁ C₁ true)
      ((C₁*ρ)/2) a b S ((7/8 : ℝ)*dhi⁻¹) (d8LensTurnAccelCap dlo K ρ C₁) (d8LensTurnSpeedCap dlo))
    (HL : CauchyRegularCurveData (fun x => D.Z (lensTransition ρ c₁ C₁ false x))
      (d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ false) (d8PhysicalLensTurnDD D.Z₁ D.Z₂ ρ c₁ C₁ false)
      ((C₁*ρ)/2) e f S ((7/8 : ℝ)*dhi⁻¹) (d8LensTurnAccelCap dlo K ρ C₁) (d8LensTurnSpeedCap dlo))
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let d := C₁*ρ
    let wU := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ true
    let wL := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ false
    let U := cauchyCurveArclength wU a b
    let L := cauchyCurveArclength wL e f
    let γ := cauchyCurveArclengthParam (fun x => D.Z (lensTransition ρ c₁ C₁ true x)) wU a (d/2) S
    let η := cauchyCurveArclengthParam (fun x => D.Z (lensTransition ρ c₁ C₁ false x)) wL e (d/2) S
    let v := cauchyCurveArclengthTangent wU a (d/2) S
    let w := cauchyCurveArclengthTangent wL e (d/2) S
    let δ := 2*(c₁*ρ)/((10/9 : ℝ)*dhi)
    let B := √(U*L)/(2*Real.pi*δ)
    ∃ T V : CauchyArcOp, ‖T‖ ≤ B ∧ ‖V‖ ≤ B ∧
      CauchyEndpointBlockRep (Icc 0 U) (Icc 0 L) γ η w σ T ∧
      CauchyEndpointBlockRep (Icc 0 L) (Icc 0 U) η γ v τ V := by
  intro d wU wL U L γ η v w δ B
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hU : CauchyFiniteArcData γ v U := HU.arclengthParam.toFiniteArcData
  have hL : CauchyFiniteArcData η w L := HL.arclengthParam.toFiniteArcData
  have hsep (s : ℝ) (hs : s ∈ Icc 0 U) (t : ℝ) (ht : t ∈ Icc 0 L) :
      δ ≤ ‖η t - γ s‖ := by
    let i := cauchyCurveArclengthInv wU a (d/2) S s
    let j := cauchyCurveArclengthInv wL e (d/2) S t
    have hi : i ∈ Icc a b := HU.inverse_mem hs
    have hj : j ∈ Icc e f := HL.inverse_mem ht
    rw [norm_sub_rev]
    change δ ≤ ‖D.Z (lensTransition ρ c₁ C₁ true i) -
      D.Z (lensTransition ρ c₁ C₁ false j)‖
    exact D.lensTransition_opposite_distance hρ hc hC hsmall hdhi
      ⟨ha.trans hi.1,hi.2.trans HU.right_open.le⟩
      ⟨he.trans hj.1,hj.2.trans HL.right_open.le⟩
  have hsep' (t : ℝ) (ht : t ∈ Icc 0 L) (s : ℝ) (hs : s ∈ Icc 0 U) :
      δ ≤ ‖γ s - η t‖ := by rw [norm_sub_rev]; exact hsep s hs t ht
  obtain ⟨T,hT,hTr⟩ := cauchySeparated_finite_arcs hσ hU hL hδ hsep
  obtain ⟨V,hV,hVr⟩ := cauchySeparated_finite_arcs hτ hL hU hδ hsep'
  refine ⟨T,V,hT,?_,hTr,hVr⟩
  exact hV.trans_eq (by dsimp only [B]; rw [mul_comm L U])

end
end Nuttall.DeficitI
