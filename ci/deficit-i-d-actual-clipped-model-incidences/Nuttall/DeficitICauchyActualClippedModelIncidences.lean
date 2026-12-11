import Nuttall.DeficitICauchyLensOppositeTransition
import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitILensCommonCollar

/-! Whole clipped endpoint model incidences. These cover all
old-collar, turn and parallel cross-pairs at once, without adding
a new block norm or requiring angular-height monotonicity. -/

noncomputable section

open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensActualEndpointSupport
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap

namespace Nuttall.DeficitI

/-- The actual three-piece clipped support stays in its prescribed
open model half-plane, including the true old-collar starting point.
For the collar, use the already certified signed turn value at its
actual seam and the literal straight ray scaling. -/
theorem d8ClippedModelSupport_signedImag
    {ρ c₁ C₁ start stop : ℝ} (bank : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hStart : 0 < start) :
    ∀ z ∈ modelSupport ρ c₁ C₁ start stop bank, 0 < sideSign bank*z.im := by
  have hd : 0 < C₁*ρ := mul_pos hC hρ
  have hm : 0 < c₁*ρ := mul_pos hc hρ
  have hI (j : Bool) (t : ℝ) : (lensRay j t).im = t*(lensRayDir j).im := by
    simp [lensRay,Complex.mul_im]
  have hT := d8LensTransition_opposite_im hρ hc hC hSmall (le_rfl : C₁*ρ ≤ C₁*ρ)
  have h8 := (lensTransition_left_join ρ c₁ C₁ (C₁*ρ) true hd le_rfl).1
  have h16 := (lensTransition_left_join ρ c₁ C₁ (C₁*ρ) false hd le_rfl).1
  simp only [h8,h16,hI] at hT
  have hp : 0 < (lensRayDir true).im := by
    by_contra! H
    linarith only [hT.1,hm,mul_nonpos_of_nonneg_of_nonpos hd.le H]
  have hn : (lensRayDir false).im < 0 := by
    by_contra! H
    linarith only [hT.2,hm,mul_nonneg hd.le H]
  intro z hz
  rcases hz with (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩
  · rw [hI]
    cases bank
    · simpa [sideSign] using neg_pos.mpr (mul_neg_of_pos_of_neg (hStart.trans_le ht.1) hn)
    · simpa [sideSign] using mul_pos (hStart.trans_le ht.1) hp
  · have H := d8LensTransition_opposite_im hρ hc hC hSmall ht.1
    cases bank
    · simpa [sideSign] using neg_pos.mpr (H.2.trans_lt (neg_lt_zero.mpr hm))
    · simpa [sideSign] using hm.trans_le H.1
  · rw [lensHorizontal_im]
    cases bank <;> simpa [lensHeight,sideSign] using hm

/-- At one actual tip, the two whole clipped model banks are
physically disjoint, including their original Airy collar pieces.
Only the actual shared chart and its forward inverse identity are used. -/
theorem d8ActualSameTip_oppositeStoppedModel_disjoint
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ ρ rPlus rMinus endPlus endMinus : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ)
    (hρ : 0 < ρ) (hC : 0 < q.C₁) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hrPlus : 0 < rPlus) (hrMinus : 0 < rMinus)
    (hStartPlus : rPlus ≤ q.C₁*ρ) (hStartMinus : rMinus ≤ q.C₁*ρ)
    (hEndPlus : 2*(q.C₁*ρ) ≤ endPlus) (hEndMinus : 2*(q.C₁*ρ) ≤ endMinus)
    (hSPlus : endPlus ≤ q.S) (hSMinus : endMinus ≤ q.S) :
    Disjoint (Z '' modelSupport ρ q.c₁ q.C₁ rPlus endPlus true)
      (Z '' modelSupport ρ q.c₁ q.C₁ rMinus endMinus false) := by
  have hMPlus := (modelSupport_connected_disk_guards true hρ q.c₁_pos hC hSmall
    hrPlus hStartPlus hEndPlus hSPlus).1
  have hMMinus := (modelSupport_connected_disk_guards false hρ q.c₁_pos hC hSmall
    hrMinus hStartMinus hEndMinus hSMinus).1
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huZ⟩ ⟨v,hv,hvZ⟩
  have hZ : Z u = Z v := huZ.trans hvZ.symm
  have hEq : u=v := (D.right u (hMPlus hu).1).symm.trans
    ((congrArg F hZ).trans (D.right v (hMMinus hv).1))
  have hU : 0 < u.im := by simpa [sideSign] using
    d8ClippedModelSupport_signedImag (stop := endPlus) true hρ q.c₁_pos hC hSmall hrPlus u hu
  have hV : 0 < -v.im := by simpa [sideSign] using
    d8ClippedModelSupport_signedImag (stop := endMinus) false hρ q.c₁_pos hC hSmall hrMinus v hv
  rw [hEq] at hU
  linarith only [hU,hV]

/-- The entire actual clipped endpoint supports, of either bank
selection, retain a fixed positive opposite-tip gap. The radius
budget uses the actual radial stop q.upper, not a stronger center
separation assumption or an asymptotic angular estimate. -/
theorem d8ActualOppositeTips_stoppedModel_gap
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    {σU σL ρ b startU startL endU endL : ℝ}
    (DU : Chart q A FU FU₁ FU₂ Z Z₁ σU) (DL : Chart q B FL FL₁ FL₂ W W₁ σL)
    (upper lower : Bool) (hTips : 2*b ≤ ‖A-B‖) (hDepth : q.V*q.S ≤ b)
    (hρ : 0 < ρ) (hC : 0 < q.C₁) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hStartU₀ : 0 < startU) (hStartL₀ : 0 < startL)
    (hStartU : startU ≤ q.C₁*ρ) (hStartL : startL ≤ q.C₁*ρ)
    (hEndU : 2*(q.C₁*ρ) ≤ endU) (hEndL : 2*(q.C₁*ρ) ≤ endL)
    (hSU : endU ≤ q.upper) (hSL : endL ≤ q.upper) :
    0 < 2*q.V*(q.S-q.upper) ∧
      ∀ z ∈ Z '' modelSupport ρ q.c₁ q.C₁ startU endU upper,
      ∀ w ∈ W '' modelSupport ρ q.c₁ q.C₁ startL endL lower,
        2*q.V*(q.S-q.upper) ≤ ‖z-w‖ := by
  have hS : 0 ≤ q.S := q.t₀_pos.le.trans (q.t₀_lt_t₁.le.trans q.t₁_lt_S.le)
  have hSup : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  refine ⟨mul_pos (mul_pos (by norm_num) q.V_pos) (sub_pos.mpr hSup),?_⟩
  rintro z ⟨u,hu,rfl⟩ w ⟨t,ht,rfl⟩
  have huN := (modelSupport_slit_radius upper hρ q.c₁_pos hC hSmall hStartU₀
    hStartU hEndU u hu).2.2.trans hSU
  have htN := (modelSupport_slit_radius lower hρ q.c₁_pos hC hSmall hStartL₀
    hStartL hEndL t ht).2.2.trans hSL
  have huD : u ∈ closedBall (0 : ℂ) q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact huN.trans hSup.le
  have htD : t ∈ closedBall (0 : ℂ) q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact htN.trans hSup.le
  have hU := DU.distortion 0 (mem_closedBall_self hS) u huD
  have hL := DL.distortion 0 (mem_closedBall_self hS) t htD
  rw [DU.zero,sub_zero] at hU
  rw [DL.zero,sub_zero] at hL
  have hU' := hU.trans (mul_le_mul_of_nonneg_left huN q.V_pos.le)
  have hL' := hL.trans (mul_le_mul_of_nonneg_left htN q.V_pos.le)
  have hT₀ := norm_add_le (A-Z u) (Z u-W t)
  have hT₁ := norm_add_le ((A-Z u)+(Z u-W t)) (W t-B)
  have hEq : ((A-Z u)+(Z u-W t))+(W t-B) = A-B := by ring
  rw [hEq] at hT₁
  have hTri := hT₁.trans (add_le_add hT₀ (le_refl ‖W t-B‖))
  rw [norm_sub_rev A (Z u)] at hTri
  nlinarith only [hTips,hDepth,hU',hL',hTri]

end Nuttall.DeficitI
