import Nuttall.DeficitICauchyLensTurnParallelJoin
import Nuttall.DeficitICauchyLensParallelHeight
import Nuttall.DeficitICauchyJoinedGraphArclength

/-! The same physical bank's parallel piece joins the guarded graph
at the actual common-height point. This is a touching Schur pair,
not a pair with a positive uniform distance at the join. -/

namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend

noncomputable section

/-- Same-bank seam, including the actual common point, true arclength
touching estimate, and both normalized physical operators. The graph
starts at the certified inward height and runs toward the middle.
The source orientations are independent of the coordinate reversal
used only to put the parallel endpoint at distance zero. -/
theorem PhysicalEndpointInverseCertificate.parallel_joinedSame_touchingOperators
    {A : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {χ x : ℝ → ℝ}
    {R S dlo dhi K ρ e l u a w loG eG hiG BG KG : ℝ} {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (q : Scales) (tipUpper bank : Bool)
    (C : Chart q A Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tipUpper))
    (hS : q.S = S) (hρ : 0 < ρ) (hC₁ : 0 < q.C₁)
    (hsmall : 2*q.c₁ ≤ q.C₁) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (he₀ : 2*(q.C₁*ρ) ≤ e) (he : e < S) (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let j := endpointLensUpper tipUpper bank
    let m := q.c₁*ρ
    let p₀ := D.Z (lensHorizontal m j e)
    let g := joinedPhysical l u a w ρ bank χ x
    let η := -sideSign tipUpper
    CauchyRegularCurveData (d8GuardedGraphPoint g η p₀.im)
      (d8GuardedGraphVelocity g η p₀.im) (d8GuardedGraphAcceleration g η p₀.im)
      loG 0 eG hiG 1 KG (BG+1) →
    graphPoint g p₀.im = p₀ →
    let d := q.C₁*ρ
    let wP := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    let LP := cauchyCurveArclength wP (2*d) e
    let P := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r))
      wP (2*d) (d/2) S
    let vP := cauchyCurveArclengthTangent wP (2*d) (d/2) S
    let wG := d8GuardedGraphVelocity g η p₀.im
    let LG := cauchyCurveArclength wG 0 eG
    let G := cauchyCurveArclengthParam (d8GuardedGraphPoint g η p₀.im) wG 0 loG hiG
    let vG := cauchyCurveArclengthTangent wG 0 loG hiG
    let V := d8LensTurnSpeedCap dlo
    let c := min (q.my/V) (BG+1)⁻¹
    P LP = G 0 ∧ 0 < c ∧
      (∀ s ∈ Icc 0 LP, ∀ t ∈ Icc 0 LG, c*(LP-s+t) ≤ ‖G t-P s‖) ∧
      ∃ T U : CauchyArcOp, ‖T‖ ≤ 1/(2*c) ∧ ‖U‖ ≤ 1/(2*c) ∧
        CauchyEndpointBlockRep (Icc 0 LP) (Icc 0 LG) P G vG σ T ∧
        CauchyEndpointBlockRep (Icc 0 LG) (Icc 0 LP) G P vP τ U := by
  intro j m p₀ g η HG hjoin d wP LP P vP wG LG G vG V c
  have hη : η = 1 ∨ η = -1 := by
    rcases C.sign with h | h
    · exact Or.inr (by simp only [η,h])
    · exact Or.inl (by simp only [η,h,neg_neg])
  have hη₂ : η*η = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
  have hV : 0 < V := by dsimp only [V,d8LensTurnSpeedCap]; positivity
  have hgin : (0:ℝ) ∈ Icc 0 eG := ⟨le_rfl,HG.ordered⟩
  have hBG : 0 < BG+1 :=
    (by norm_num : (0:ℝ) < 1).trans_le ((HG.speed_lower _ hgin).trans (HG.speed_upper _ hgin))
  have hc : 0 < c := lt_min (div_pos q.my_pos hV) (inv_pos.mpr hBG)
  have HP := D.regular_lensParallel j hρ q.c₁_pos hC₁ hsmall hdlo hdhi he₀ he
  have hPfin : CauchyFiniteArcData P vP LP := HP.arclengthParam.toFiniteArcData
  have hGfin : CauchyFiniteArcData G vG LG :=
    (d8GuardedGraph_finiteArclength hη HG).1.toFiniteArcData
  have hhor (r : ℝ) (hr : 2*(q.C₁*ρ) ≤ r) :
      lensTransition ρ q.c₁ q.C₁ j r = lensHorizontal m j r :=
    (d8LensTurn_parallel_modelJet_of_ge j hρ q.c₁_pos hC₁ hsmall hr).1
  have hP₀ : P LP = p₀ := HP.arclengthParam_endpoints.2.trans (congrArg D.Z (hhor e he₀))
  have hG₀ : G 0 = p₀ := HG.arclengthParam_endpoints.1.trans (by
    change graphPoint g (p₀.im+η*0) = p₀
    simpa only [mul_zero,add_zero] using hjoin)
  have hm : 0 ≤ m := mul_nonneg q.c₁_pos.le hρ.le
  have hlow : m < 2*(q.C₁*ρ) := by
    have H := mul_le_mul_of_nonneg_right hsmall hρ.le
    have H' : 0 < q.c₁*ρ := mul_pos q.c₁_pos hρ
    change q.c₁*ρ < _
    nlinarith only [H,H']
  have hPrate (s : ℝ) (hs : s ∈ Icc 0 LP) :
      (q.my/V)*(LP-s) ≤ η*(p₀.im-(P s).im) := by
    let i := cauchyCurveArclengthInv wP (2*d) (d/2) S s
    have hi : i ∈ Icc (2*(q.C₁*ρ)) e := HP.inverse_mem hs
    have he' : e ∈ Icc (2*(q.C₁*ρ)) e := ⟨he₀,le_rfl⟩
    have hL : LP-s ≤ V*(e-i) := (HP.inverse_length_budgets hs).2
    have hH : q.my*(e-i) ≤ η*(p₀.im-(P s).im) := by
      change q.my*(e-i) ≤ η*(p₀.im-(D.Z (lensTransition ρ q.c₁ q.C₁ j i)).im)
      rw [hhor i hi.1]
      exact d8PhysicalParallelLens_signedHeight_increment C j hm hlow
        (hS.symm ▸ he.le) hi he' hi.2
    calc
      _ ≤ (q.my/V)*(V*(e-i)) :=
        mul_le_mul_of_nonneg_left hL (div_nonneg q.my_pos.le hV.le)
      _ = q.my*(e-i) := by field_simp [hV.ne'] <;> ring
      _ ≤ _ := hH
  have hGrate (t : ℝ) (ht : t ∈ Icc 0 LG) :
      (BG+1)⁻¹*t ≤ η*((G t).im-p₀.im) := by
    let k := cauchyCurveArclengthInv wG 0 loG hiG t
    have hL : t ≤ (BG+1)*k := by simpa only [sub_zero] using (HG.inverse_length_budgets ht).1
    have hH : η*((G t).im-p₀.im) = k := by
      change η*((d8GuardedGraphPoint g η p₀.im k).im-p₀.im) = k
      rw [d8GuardedGraphPoint_im]
      calc
        _ = (η*η)*k := by ring
        _ = _ := by rw [hη₂,one_mul]
    rw [hH, ← div_eq_inv_mul]
    exact (div_le_iff₀ hBG).2 (by simpa only [mul_comm] using hL)
  have hgap (s : ℝ) (hs : s ∈ Icc 0 LP) (t : ℝ) (ht : t ∈ Icc 0 LG) :
      c*(LP-s+t) ≤ ‖G t-P s‖ := by
    have hI : η*((G t).im-(P s).im) ≤ ‖G t-P s‖ := by
      rw [← Complex.sub_im]
      rcases hη with h | h
      · simpa only [h,one_mul] using Complex.im_le_norm (G t-P s)
      · simpa only [h,neg_one_mul] using
          (neg_le_abs (G t-P s).im).trans (Complex.abs_im_le_norm (G t-P s))
    calc
      _ = c*(LP-s)+c*t := by ring
      _ ≤ (q.my/V)*(LP-s)+(BG+1)⁻¹*t :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hs.2))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.1)
      _ ≤ η*(p₀.im-(P s).im)+η*((G t).im-p₀.im) := add_le_add (hPrate s hs) (hGrate t ht)
      _ = η*((G t).im-(P s).im) := by ring
      _ ≤ _ := hI
  have hsep (s : ℝ) (hs : s ∈ Icc 0 LP) (t : ℝ) (ht : t ∈ Icc 0 LG) :
      c*(s+t) ≤ ‖P (cauchyEndpointFlip LP true s) - G (cauchyEndpointFlip LG false t)‖ := by
    have hs' : LP-s ∈ Icc 0 LP := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    have H := hgap (LP-s) hs' t ht
    change c*(s+t) ≤ ‖P (LP-s) - G t‖
    simpa only [sub_sub_cancel,norm_sub_rev (G t) (P (LP-s))] using H
  have hsep' (t : ℝ) (ht : t ∈ Icc 0 LG) (s : ℝ) (hs : s ∈ Icc 0 LP) :
      c*(t+s) ≤ ‖G (cauchyEndpointFlip LG false t) - P (cauchyEndpointFlip LP true s)‖ := by
    rw [norm_sub_rev,add_comm t s]
    exact hsep s hs t ht
  obtain ⟨T,hT,hTr⟩ := cauchyEndpointTouchingArcs hPfin hGfin true false hσ hc hsep
  obtain ⟨U,hU,hUr⟩ := cauchyEndpointTouchingArcs hGfin hPfin false true hτ hc hsep'
  exact ⟨hP₀.trans hG₀.symm,hc,hgap,T,U,hT,hU,hTr,hUr⟩

end
end Nuttall.DeficitI
