import Nuttall.DeficitICauchyLensTurnJoined

/-! The true angular turn against the remote guarded half. The gap
uses the actual C44 anchor depth carried by the same chart, and the
two physical halves' explicit central height equalities. -/

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend

noncomputable section

/-- A genuine guarded graph with its native direction towards the
common central height has the indicated signed one-sided support.
This only uses its actual finite arclength inverse. -/
theorem d8GuardedGraph_signed_before_central
    {g : ℝ → ℝ} {η y₀ yC lo a b hi BG KG : ℝ} (hη : η = 1 ∨ η = -1)
    (H : CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      lo a b hi 1 KG (BG+1)) (hend : y₀+η*b = yC) :
    let v := d8GuardedGraphVelocity g η y₀
    let L := cauchyCurveArclength v a b
    let γ := cauchyCurveArclengthParam (d8GuardedGraphPoint g η y₀) v a lo hi
    ∀ s ∈ Icc 0 L, 0 ≤ η*(yC-(γ s).im) := by
  intro v L γ s hs
  let i := cauchyCurveArclengthInv v a lo hi s
  have hi : i ∈ Icc a b := H.inverse_mem hs
  have hη₂ : η*η = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
  have hI : (γ s).im = y₀+η*i := d8GuardedGraphPoint_im g η y₀ i
  rw [hI,← hend]
  have hEq : η*(y₀+η*b-(y₀+η*i)) = b-i := by
    calc
      _ = (η*η)*(b-i) := by ring
      _ = _ := by rw [hη₂,one_mul]
  rw [hEq]
  exact sub_nonneg.mpr hi.2

/-- Original finite unit-speed row operators for the true angular turn
and remote guarded half, in both orders. The two given height spans
refer to one common central height. Whole-turn reach is estimated in
its actual physical chart, not by angular height monotonicity. -/
theorem PhysicalEndpointInverseCertificate.turn_remoteJoined_crossOperators
    {q : Scales} {A : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {χ x : ℝ → ℝ}
    {R dlo dhi K ρ yC eNear l u a w yR loR eR hiR BR KR : ℝ} {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate A F R q.S dlo dhi K)
    (tipUpper turnBank remoteBank : Bool)
    (C : Chart q A Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tipUpper))
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hC₁ : 0 < q.C₁) (hsmall : 2*q.c₁ ≤ q.C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hsize : q.V*(2*(q.C₁*ρ)) < q.my*q.t₀) (hNearPos : 0 < eNear)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let j := endpointLensUpper tipUpper turnBank
    let η := sideSign tipUpper
    let yA := (D.Z (-(q.t₀ : ℂ))).im
    yA-η*eNear = yC →
    yR+η*eR = yC →
    let gR := if tipUpper then joinedPhysical l u a w ρ remoteBank χ x
      else fun y => joinedPhysical l u a w ρ remoteBank (fun z => χ (-z)) x (-y)
    CauchyRegularCurveData (d8GuardedGraphPoint gR η yR)
      (d8GuardedGraphVelocity gR η yR) (d8GuardedGraphAcceleration gR η yR)
      loR 0 eR hiR 1 KR (BR+1) →
    let d := q.C₁*ρ
    let vT := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    let LT := cauchyCurveArclength vT d (2*d)
    let T := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r)) vT d (d/2) q.S
    let wT := cauchyCurveArclengthTangent vT d (d/2) q.S
    let vG := d8GuardedGraphVelocity gR η yR
    let LG := cauchyCurveArclength vG 0 eR
    let G := cauchyCurveArclengthParam (d8GuardedGraphPoint gR η yR) vG 0 loR hiR
    let wG := cauchyCurveArclengthTangent vG 0 loR hiR
    let δ := q.my*q.t₀-q.V*(2*d)+eNear
    let cap := √(LT*LG)/(2*Real.pi*δ)
    (∀ s ∈ Icc 0 LT, ∀ t ∈ Icc 0 LG, δ ≤ ‖T s-G t‖) ∧
    ∃ U V : CauchyArcOp, ‖U‖ ≤ cap ∧ ‖V‖ ≤ cap ∧
      CauchyEndpointBlockRep (Icc 0 LT) (Icc 0 LG) T G wG σ U ∧
      CauchyEndpointBlockRep (Icc 0 LG) (Icc 0 LT) G T wT τ V := by
  intro j η yA hNear hRemote gR HG d vT LT T wT vG LG G wG δ cap
  have hη : η = 1 ∨ η = -1 := C.sign
  have hη₂ : η*η = 1 := by rcases hη with h | h <;> rw [h] <;> norm_num
  have hS : 0 < q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hlo : q.lower < q.S := by
    unfold Scales.lower
    linarith only [q.t₀_pos,q.t₀_lt_t₁,q.t₁_lt_S]
  have hTcap : 2*d < q.S := (q.transition_radius hρ).trans_lt hlo
  have HT := D.regular_lensTurn j hρ.1 q.c₁_pos hC₁ hsmall hdlo hdhi hTcap
  have hTfin : CauchyFiniteArcData T wT LT := HT.arclengthParam.toFiniteArcData
  have hGfin : CauchyFiniteArcData G wG LG := (d8GuardedGraph_finiteArclength hη HG).1.toFiniteArcData
  have hδ : 0 < δ := add_pos (sub_pos.mpr hsize) hNearPos
  have hA : q.my*q.t₀ ≤ η*(A.im-yA) := d8JoinedAnchor_signed_depth C
  have hCentral : η*(yA-yC) = eNear := by
    rw [← hNear]
    calc
      _ = (η*η)*eNear := by ring
      _ = _ := by rw [hη₂,one_mul]
  have hGd : ∀ t ∈ Icc 0 LG, 0 ≤ η*(yC-(G t).im) :=
    d8GuardedGraph_signed_before_central hη HG hRemote
  have hsep (s : ℝ) (hs : s ∈ Icc 0 LT) (t : ℝ) (ht : t ∈ Icc 0 LG) :
      δ ≤ ‖T s-G t‖ := by
    let i := cauchyCurveArclengthInv vT d (d/2) q.S s
    let p := lensTransition ρ q.c₁ q.C₁ j i
    have hi : i ∈ Icc d (2*d) := HT.inverse_mem hs
    have hi₀ : 0 ≤ i := (mul_nonneg hC₁.le hρ.1.le).trans hi.1
    have hpN : ‖p‖ = i := lensPoint_norm i j _ hi₀
    have hp : p ∈ closedBall (0 : ℂ) q.S := by
      simpa only [Metric.mem_closedBall,dist_zero_right,hpN] using hi.2.trans hTcap.le
    have H := C.distortion 0 (mem_closedBall_self hS.le) p hp
    rw [C.zero,sub_zero,hpN] at H
    have hReach : ‖T s-A‖ ≤ q.V*(2*d) :=
      H.trans (mul_le_mul_of_nonneg_left hi.2 q.V_pos.le)
    have hI := (Complex.abs_im_le_norm (T s-A)).trans hReach
    rw [Complex.sub_im] at hI
    have hTD : η*(A.im-(T s).im) ≤ q.V*(2*d) := by
      rcases hη with h | h
      · rw [h,one_mul]
        linarith only [(abs_le.mp hI).1]
      · rw [h,neg_one_mul]
        linarith only [(abs_le.mp hI).2]
    have hProj : δ ≤ η*(T s-G t).im := by
      rw [Complex.sub_im]
      dsimp only [δ]
      linarith only [hA,hTD,hCentral,hGd t ht]
    refine hProj.trans ?_
    rcases hη with h | h
    · simpa only [h,one_mul] using Complex.im_le_norm (T s-G t)
    · simpa only [h,neg_one_mul] using
        (neg_le_abs (T s-G t).im).trans (Complex.abs_im_le_norm (T s-G t))
  exact ⟨hsep,cauchyEndpointSeparatedArcs_both hTfin hGfin hσ hτ hδ hsep⟩

end
end Nuttall.DeficitI
