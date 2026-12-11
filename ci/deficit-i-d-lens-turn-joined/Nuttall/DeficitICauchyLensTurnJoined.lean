import Nuttall.DeficitICauchyLensPhysicalTurn
import Nuttall.DeficitICauchyJoinedGraphArclength
import Nuttall.DeficitILensCommonCollar

/-! True angular turn versus the joined graph of the same endpoint
on either physical bank. The common C44 chart gives the actual
anchor depth at Z(-t₀); the turn's small physical reach is compared
to this depth explicitly. -/

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend

noncomputable section

/-- The signed depth of the actual C44 common-height anchor. The
published vertical derivative bound is integrated from the physical
tip, not just from one end of the overlap band. -/
theorem d8JoinedAnchor_signed_depth
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (C : Chart q A F F₁ F₂ Z Z₁ σ) :
    q.my*q.t₀ ≤ σ*(A.im-(Z (-(q.t₀ : ℂ))).im) := by
  let g : ℝ → ℝ := fun t => σ*(A.im-(Z (-(t : ℂ))).im)
  have hS : q.t₀ < q.S := q.t₀_lt_t₁.trans q.t₁_lt_S
  have hDisk (t : ℝ) (ht : t ∈ Icc 0 q.t₀) : -(t : ℂ) ∈ closedBall (0 : ℂ) q.S := by
    simpa only [Metric.mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.1]
      using ht.2.trans hS.le
  have hg (t : ℝ) (ht : t ∈ Icc 0 q.t₀) :
      HasDerivAt g (σ*(Z₁ (-(t : ℂ))).im) t := by
    have hId : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    have H := (C.inverse _ (hDisk t ht)).1.comp t hId.neg
    have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H
    have hY : HasDerivAt (fun x : ℝ => (Z (-(x : ℂ))).im) (-(Z₁ (-(t : ℂ))).im) t := by
      simpa only [Function.comp_def,Complex.imCLM_apply,Pi.neg_apply,mul_neg,mul_one,Complex.neg_im]
        using H'
    simpa only [g,neg_neg] using (hY.const_sub A.im).const_mul σ
  have hm (t : ℝ) (ht : t ∈ interior (Icc 0 q.t₀)) : q.my ≤ deriv g t := by
    have ht' : t ∈ Icc 0 q.t₀ := interior_subset ht
    rw [(hg t ht').deriv]
    exact C.vertical (hDisk t ht')
  have H := (convex_Icc (0:ℝ) q.t₀).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    hm 0 ⟨le_rfl,q.t₀_pos.le⟩ q.t₀ ⟨q.t₀_pos.le,le_rfl⟩ q.t₀_pos.le
  simpa [g,C.zero] using H

/-- This explicit additional smallness bound suffices; no stronger
physical radius claim is read into the original model guard. -/
theorem d8JoinedAnchor_turn_small_rho (q : Scales) {ρ : ℝ} (hρ : 0 < ρ)
    (hsmall : ρ ≤ q.my*q.t₀/(4*q.V*(q.C₁+1))) :
    q.V*(2*(q.C₁*ρ)) < q.my*q.t₀ := by
  have hp : 0 < 4*q.V*(q.C₁+1) := by positivity [q.V_pos,q.C₁_nonneg]
  have H := (le_div_iff₀ hp).1 hsmall
  have H' : 0 < 2*q.V*ρ := by positivity [q.V_pos]
  have HH := mul_nonneg (mul_nonneg q.V_pos.le q.C₁_nonneg) hρ.le
  nlinarith only [H,H',HH]

/-- Both physical directions between the actual angular turn and the
true guarded graph starting at the same C44 anchor height. Their banks
are independent. The cap uses the demonstrated positive vertical gap
and their original, finite arclength lengths. -/
theorem PhysicalEndpointInverseCertificate.turn_joined_crossOperators
    {q : Scales} {A : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {χ x : ℝ → ℝ}
    {R dlo dhi K ρ l u a w loG eG hiG BG KG : ℝ} {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate A F R q.S dlo dhi K)
    (tipUpper turnBank graphBank : Bool)
    (C : Chart q A Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tipUpper))
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hC₁ : 0 < q.C₁) (hsmall : 2*q.c₁ ≤ q.C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hsize : q.V*(2*(q.C₁*ρ)) < q.my*q.t₀) (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let j := endpointLensUpper tipUpper turnBank
    let y₀ := (D.Z (-(q.t₀ : ℂ))).im
    let η := -sideSign tipUpper
    let g := joinedPhysical l u a w ρ graphBank χ x
    CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      loG 0 eG hiG 1 KG (BG+1) →
    let d := q.C₁*ρ
    let vT := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    let LT := cauchyCurveArclength vT d (2*d)
    let T := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r))
      vT d (d/2) q.S
    let wT := cauchyCurveArclengthTangent vT d (d/2) q.S
    let vG := d8GuardedGraphVelocity g η y₀
    let LG := cauchyCurveArclength vG 0 eG
    let G := cauchyCurveArclengthParam (d8GuardedGraphPoint g η y₀) vG 0 loG hiG
    let wG := cauchyCurveArclengthTangent vG 0 loG hiG
    let δ := q.my*q.t₀-q.V*(2*d)
    let cap := √(LT*LG)/(2*Real.pi*δ)
    ∃ U V : CauchyArcOp, ‖U‖ ≤ cap ∧ ‖V‖ ≤ cap ∧
      CauchyEndpointBlockRep (Icc 0 LT) (Icc 0 LG) T G wG σ U ∧
      CauchyEndpointBlockRep (Icc 0 LG) (Icc 0 LT) G T wT τ V := by
  intro j y₀ η g HG d vT LT T wT vG LG G wG δ cap
  have hsign := C.sign
  have hη : η = 1 ∨ η = -1 := by
    rcases hsign with h | h
    · exact Or.inr (by simp only [η,h])
    · exact Or.inl (by simp only [η,h,neg_neg])
  have hη₂ : η*η = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
  have hS : 0 < q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hlow : q.lower < q.S := by
    unfold Scales.lower
    linarith only [q.t₀_pos,q.t₀_lt_t₁,q.t₁_lt_S]
  have hTcap : 2*d < q.S := (q.transition_radius hρ).trans_lt hlow
  have HT := D.regular_lensTurn j hρ.1 q.c₁_pos hC₁ hsmall hdlo hdhi hTcap
  have hT : CauchyFiniteArcData T wT LT := HT.arclengthParam.toFiniteArcData
  have hG : CauchyFiniteArcData G wG LG := (d8GuardedGraph_finiteArclength hη HG).1.toFiniteArcData
  have hδ : 0 < δ := sub_pos.mpr hsize
  have hA : q.my*q.t₀ ≤ sideSign tipUpper*(A.im-y₀) := d8JoinedAnchor_signed_depth C
  have hsep (s : ℝ) (hs : s ∈ Icc 0 LT) (t : ℝ) (ht : t ∈ Icc 0 LG) :
      δ ≤ ‖T s-G t‖ := by
    let i := cauchyCurveArclengthInv vT d (d/2) q.S s
    let k := cauchyCurveArclengthInv vG 0 loG hiG t
    let p := lensTransition ρ q.c₁ q.C₁ j i
    have hi : i ∈ Icc d (2*d) := HT.inverse_mem hs
    have hk : k ∈ Icc 0 eG := HG.inverse_mem ht
    have hi₀ : 0 ≤ i := (mul_nonneg hC₁.le hρ.1.le).trans hi.1
    have hpN : ‖p‖ = i := lensPoint_norm i j _ hi₀
    have hp : p ∈ closedBall (0 : ℂ) q.S := by
      simpa only [Metric.mem_closedBall,dist_zero_right,hpN] using hi.2.trans hTcap.le
    have HD := C.distortion 0 (mem_closedBall_self hS.le) p hp
    rw [C.zero,sub_zero,hpN] at HD
    have htReach : ‖T s-A‖ ≤ q.V*(2*d) :=
      HD.trans (mul_le_mul_of_nonneg_left hi.2 q.V_pos.le)
    have htI := (Complex.abs_im_le_norm (T s-A)).trans htReach
    rw [Complex.sub_im] at htI
    have htD : sideSign tipUpper*(A.im-(T s).im) ≤ q.V*(2*d) := by
      rcases hsign with h | h
      · rw [h,one_mul]
        linarith only [(abs_le.mp htI).1]
      · rw [h,neg_one_mul]
        linarith only [(abs_le.mp htI).2]
    have hGy : (G t).im = y₀+η*k := d8GuardedGraphPoint_im g η y₀ k
    have hGd : 0 ≤ sideSign tipUpper*(y₀-(G t).im) := by
      have hηNeg : sideSign tipUpper = -η := by simp only [η,neg_neg]
      rw [hGy,hηNeg]
      have H : (-η)*(y₀-(y₀+η*k)) = k := by
        calc
          _ = (η*η)*k := by ring
          _ = _ := by rw [hη₂,one_mul]
      rw [H]
      exact hk.1
    have hProj : δ ≤ sideSign tipUpper*(T s-G t).im := by
      rw [Complex.sub_im]
      dsimp only [δ]
      linarith only [hA,htD,hGd]
    refine hProj.trans ?_
    rcases hsign with h | h
    · simpa only [h,one_mul] using Complex.im_le_norm (T s-G t)
    · simpa only [h,neg_one_mul] using
        (neg_le_abs (T s-G t).im).trans (Complex.abs_im_le_norm (T s-G t))
  exact cauchyEndpointSeparatedArcs_both hT hG hσ hτ hδ hsep

end
end Nuttall.DeficitI
