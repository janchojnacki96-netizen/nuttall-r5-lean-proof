import Nuttall.DeficitILensTransitionArgAnchor
import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitICauchyActualStoppedLipSources

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation
open scoped Topology
noncomputable section

/-- Zero of the literal signed angular gap in the same endpoint
chart is precisely the actual turn parent, as long as the radius
is in the turn's native radial interval. There is no sign ambiguity
from taking an argument modulo a full revolution. -/
theorem actual_turn_angular_gap_zero_iff_parent
    {q : LensCommonCollar.Scales} {a₀ : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q a₀ F FPrime FSecond Z ZPrime σ)
    (tipUpper right : Bool) {ρ : ℝ}
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    (hLiteral : (M (.inl (tipUpper,false))).closedSource =
      Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    {z : ℂ} (hz : z∈closedBall a₀ q.R)
    (hr : ‖F z‖∈Icc (q.C₁*ρ) (2*(q.C₁*ρ))) :
    let θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    (F z).arg = endpointSignedLipAngle tipUpper right θ (‖F z‖^2) ↔
      z∈(M (.inl (tipUpper,false))).closedSource := by
  intro θ
  let J := Icc (q.C₁*ρ) (2*(q.C₁*ρ))
  let T := lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right)
  have hc : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  have hModel (t : ℝ) (ht : t∈J) :
      ‖T t‖=t ∧ T t∈closedBall (0:ℂ) q.S ∧
        (T t).arg=endpointSignedLipAngle tipUpper right θ (‖T t‖^2) := by
    have ht₀ : 0<t := (mul_pos hc hρ).trans_le ht.1
    have hn : ‖T t‖=t := lensPoint_norm t _ _ ht₀.le
    have hB : LensTransitionRange ρ q.c₁ q.C₁ t := ⟨hρ,q.c₁_pos,hc,hsmall,ht.1,ht.2⟩
    exact ⟨hn,by simpa only [mem_closedBall,dist_zero_right,hn] using ht.2.trans hCap.le,
      (actual_lensTransition_arg_anchor hB tipUpper right).2.2.2⟩
  have hFz : F z∈closedBall (0:ℂ) q.S := by
    simpa only [mem_closedBall,dist_zero_right] using hr.2.trans hCap.le
  rw [hLiteral]
  change (F z).arg = endpointSignedLipAngle tipUpper right θ (‖F z‖^2) ↔ z∈Z '' (T '' J)
  constructor
  · intro he
    have hP := hModel ‖F z‖ hr
    have hZ : F z=T ‖F z‖ :=
      Complex.ext_norm_arg hP.1.symm (by rw [he,hP.2.2,hP.1])
    exact ⟨T ‖F z‖,mem_image_of_mem T hr,by rw [← hZ,D.left _ hz hFz]⟩
  · rintro ⟨v,⟨t,ht,rfl⟩,rfl⟩
    have hm := hModel t ht
    simpa only [D.right _ hm.2.1] using hm.2.2

set_option maxHeartbeats 1800000 in
/-- On a preconnected portion of the *same* actual turn chart
where the other lip is inactive, the precise endpoint region label
is forced by the sign at any one anchor. The chart-zero identity
is used to exclude a sign reversal. This only transports a label:
it does not claim arbitrary outside components have a common label. -/
theorem actual_turn_angular_label_constant_in_one_component
    {q : LensCommonCollar.Scales} {a₀ : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q a₀ F FPrime FSecond Z ZPrime σ)
    (tipUpper right : Bool) {ρ : ℝ}
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    (hLiteral : (M (.inl (tipUpper,false))).closedSource =
      Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    {Q : Set ℂ} (hConn : IsPreconnected Q)
    (hBox : Q⊆closedBall a₀ q.R)
    (hRadii : ∀ z∈Q, ‖F z‖∈Icc (q.C₁*ρ) (2*(q.C₁*ρ)))
    (hSlit : ∀ z∈Q, F z∈Complex.slitPlane)
    (hHalf : ∀ z∈Q, if endpointLensUpper tipUpper right then 0<(F z).arg else (F z).arg<0)
    (hAvoid : ∀ z∈Q, z∉(M (.inl (tipUpper,false))).closedSource)
    {z₁ z₂ : ℂ} (h₁ : z₁∈Q) (h₂ : z₂∈Q) :
    let θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    endpointTwoLipAngularRegion tipUpper θ (F z₁)=endpointTwoLipAngularRegion tipUpper θ (F z₂) := by
  intro θ
  let g := fun z : ℂ => (F z).arg-endpointSignedLipAngle tipUpper right θ (‖F z‖^2)
  have hθ (z : ℂ) (hz : z∈Q) :
      ContinuousAt θ (‖F z‖^2) ∧ 0<θ (‖F z‖^2) := by
    have hr := hRadii z hz
    have hc : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
    have hp : 0<‖F z‖ := (mul_pos hc hρ).trans_le hr.1
    have hB : LensTransitionRange ρ q.c₁ q.C₁ ‖F z‖ :=
      ⟨hρ,q.c₁_pos,hc,hsmall,hr.1,hr.2⟩
    have hn : ‖lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ‖F z‖‖=‖F z‖ :=
      lensPoint_norm ‖F z‖ _ _ hp.le
    have h := (actual_lensTransition_arg_anchor hB tipUpper right).2
    rw [hn] at h
    exact ⟨h.1,h.2.1⟩
  have hg : ContinuousOn g Q := by
    intro z hz
    have hF : ContinuousAt F z := ((D.forward z (hBox hz)).1).continuousAt
    have ha := (Complex.continuousAt_arg (hSlit z hz)).comp hF
    have hn : ContinuousAt (fun w => ‖F w‖^2) z := hF.norm.pow 2
    have hOuter : ContinuousAt θ ((fun w : ℂ => ‖F w‖^2) z) := (hθ z hz).1
    have hComp : ContinuousAt (θ ∘ (fun w : ℂ => ‖F w‖^2)) z :=
      ContinuousAt.comp hOuter hn
    have hb : ContinuousAt (fun w : ℂ => θ (‖F w‖^2)) z := by
      simpa only [Function.comp_def] using hComp
    have hSigned : ContinuousAt (fun w => endpointSignedLipAngle tipUpper right θ (‖F w‖^2)) z := by
      cases h : endpointLensUpper tipUpper right
      · have hN : ContinuousAt (fun x : ℝ => -x) ((fun w : ℂ => θ (‖F w‖^2)) z) :=
          (continuous_id.neg : Continuous (fun x : ℝ => -x)).continuousAt
        have hnC : ContinuousAt ((fun x : ℝ => -x) ∘ (fun w : ℂ => θ (‖F w‖^2))) z :=
          ContinuousAt.comp hN hb
        simpa only [endpointSignedLipAngle,h,Bool.false_eq_true,ite_false,Function.comp_def] using hnC
      · simpa only [endpointSignedLipAngle,h,if_true] using hb
    exact (ha.sub hSigned).continuousWithinAt
  have hNZ (z : ℂ) (hz : z∈Q) : g z≠0 := by
    intro e
    exact hAvoid z hz ((actual_turn_angular_gap_zero_iff_parent D tipUpper right hρ hsmall hCap
      M hLiteral (hBox hz) (hRadii z hz)).mp (sub_eq_zero.mp e))
  have hCompare (a b : ℂ) (ha : a∈Q) (hb : b∈Q) (hna : g a<0) : g b<0 := by
    by_contra! hpb
    obtain ⟨z,hz,h0⟩ := hConn.intermediate_value ha hb hg
      (show (0:ℝ)∈Icc (g a) (g b) from ⟨hna.le,hpb⟩)
    exact hNZ z hz h0
  have hNeg : g z₁<0 ↔ g z₂<0 :=
    ⟨hCompare z₁ z₂ h₁ h₂,hCompare z₂ z₁ h₂ h₁⟩
  have hPos : 0<g z₁ ↔ 0<g z₂ := by
    constructor
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt (fun e => (not_lt_of_ge h.le) (hNeg.mpr e))) (hNZ z₂ h₂).symm
    · intro h
      exact lt_of_le_of_ne (le_of_not_gt (fun e => (not_lt_of_ge h.le) (hNeg.mp e))) (hNZ z₁ h₁).symm
  cases hSide : endpointLensUpper tipUpper right
  · have hI (z : ℂ) (hz : z∈Q) : ¬ θ (‖F z‖^2)<(F z).arg := by
      have he : (F z).arg<0 := by
        simpa only [hSide,Bool.false_eq_true,if_false] using hHalf z hz
      exact not_lt_of_ge (he.le.trans (hθ z hz).2.le)
    have hChosen : (F z₁).arg< -θ (‖F z₁‖^2) ↔ (F z₂).arg< -θ (‖F z₂‖^2) := by
      simpa only [g,endpointSignedLipAngle,hSide,Bool.false_eq_true,if_false,sub_neg] using hNeg
    simp only [endpointTwoLipAngularRegion,if_neg (hI z₁ h₁),if_neg (hI z₂ h₂)]
    by_cases h : (F z₁).arg< -θ (‖F z₁‖^2)
    · simp only [if_pos h,if_pos (hChosen.mp h)]
    · simp only [if_neg h,if_neg (fun e => h (hChosen.mpr e))]
  · have hI (z : ℂ) (hz : z∈Q) : ¬ (F z).arg< -θ (‖F z‖^2) := by
      have he : 0<(F z).arg := by simpa only [hSide,if_true] using hHalf z hz
      exact not_lt_of_ge ((neg_nonpos.mpr (hθ z hz).2.le).trans he.le)
    have hChosen : θ (‖F z₁‖^2)<(F z₁).arg ↔ θ (‖F z₂‖^2)<(F z₂).arg := by
      simpa only [g,endpointSignedLipAngle,hSide,if_true,sub_pos] using hPos
    simp only [endpointTwoLipAngularRegion,if_neg (hI z₁ h₁),if_neg (hI z₂ h₂)]
    by_cases h : θ (‖F z₁‖^2)<(F z₁).arg
    · simp only [if_pos h,if_pos (hChosen.mp h)]
    · simp only [if_neg h,if_neg (fun e => h (hChosen.mpr e))]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_turn_angular_gap_zero_iff_parent
#print axioms Nuttall.DeficitI.actual_turn_angular_label_constant_in_one_component
