import Nuttall.DeficitIActualTurnUpperDetourNativeNormalLabel
import Nuttall.DeficitIActualTurnFixedHorizontalClipExteriorLabel
import Nuttall.DeficitIPhysicalMomentSourceGeometry

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation TruncatedDeformation
open scoped Topology
noncomputable section

set_option maxHeartbeats 2600000 in
/-- A single compact physical turn box supports both horizontal
approaches: the open outer pieces below and the entire upper slice
have the same signed native label. The literal source, Cauchy target,
chart radius and Mellin clearance are controlled on the entire box. -/
theorem PhysicalEndpointInverseCertificate.actual_turn_fixed_horizontal_clip_common_guarded_banks
    {q : LensCommonCollar.Scales} {A : ℂ} {L F₁ F₂ : ℂ→ℂ}
    {ρ dlo dhi ℓ t₀ r : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (tipUpper right : Bool)
    (CD : LensCommonCollar.Chart q A (fun z => L (z-A)) F₁ F₂ D.Z D.Z₁ (if tipUpper then 1 else -1))
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (hdlo : 0<dlo) (hdhi : 0<dhi)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) q.R))
    (ht₀ : t₀∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)))
    (hRange : Icc ℓ r ⊆ Icc (q.C₁*ρ) (2*(q.C₁*ρ))) (hlt : ℓ<t₀) (htr : t₀<r)
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    (hLiteral : (M (.inl (tipUpper,false))).closedSource =
      D.Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    {δ a b d : ℝ} {χ : ℝ → ℝ} (hδ : 0<δ)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a) (w : ℂ) :
    let T := D.nativeTurnFrame ρ q.c₁ q.C₁ tipUpper right
    let s := cauchyCurveArclength T.rawVelocity T.start t₀
    let P := T.rawPoint
    let X := fun t : ℝ => (P t).re
    let H := fun t : ℝ => (P t).im
    let z₀ := P t₀
    let θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    let label := fun z : ℂ => endpointTwoLipAngularRegion tipUpper θ (L (z-A))
    let η : ℝ := if tipUpper then -1 else 1
    deriv H t₀=0 → z₀∈ball A q.R →
    z₀ ∉ range (physicalMomentPoint a b χ) → z₀ ≠ w → 128 < d*z₀.re →
    (∀ z∈closedBall z₀ δ, z∈(M (.inl (tipUpper,false))).closedSource → z∈P '' Ioo ℓ r) →
    (∀ z∈closedBall z₀ δ, z₀.im<z.im → z∉(M (.inl (tipUpper,false))).closedSource) →
    StrictMonoOn H (Icc ℓ t₀) → StrictAntiOn H (Icc t₀ r) →
    (StrictMonoOn X (Icc ℓ r) ∨ StrictAntiOn X (Icc ℓ r)) →
    ∃ τ : ℝ, (τ=1 ∨ τ= -1) ∧ 0<(η*τ)*(T.tangent s).re ∧ T.point s=z₀ ∧
      ∃ ε∈Ioc 0 δ, ∃ c>0,
      let Y := z₀.im+ε/4
      let clip := Icc (z₀.re-c) (z₀.re+c)
      let CLabel := if τ=1 then (if right then some false else none) else (if right then none else some true)
      (∀ z∈closedBall z₀ ε, z∈closedBall A q.R ∧ L (z-A)∈Complex.slitPlane ∧
        ‖L (z-A)‖∈Icc (q.C₁*ρ) (2*(q.C₁*ρ)) ∧
        z∉range (physicalMomentPoint a b χ) ∧ z≠w ∧ 128 ≤ d*z.re) ∧
      (∀ x∈clip, ∀ h∈Ioo z₀.im Y, label ((x:ℂ)+(h:ℂ)*I)=CLabel) ∧
      (∀ x∈clip, ∀ h∈Icc (z₀.im-ε/4) Y, (x:ℂ)+(h:ℂ)*I∈ball z₀ ε) ∧
      (∀ᶠ y in 𝓝[<] (H t₀),
        ∃ l∈Ioo ℓ t₀, ∃ k∈Ioo t₀ r, H l=y ∧ H k=y ∧
        X l ≠ X k ∧ X l∈Ioo (z₀.re-c) (z₀.re+c) ∧ X k∈Ioo (z₀.re-c) (z₀.re+c) ∧
        ∀ x∈clip, x<min (X l) (X k) ∨ max (X l) (X k)<x →
          label ((x:ℂ)+(y:ℂ)*I)=CLabel) := by
  intro T s P X H z₀ θ label η hStat hWin hOff hPole hMellin hLocal hAbove hInc hDec hReal
  obtain ⟨τ,hτ,hDir,hPoint,_,dU,hdU,hAnchor⟩ :=
    D.actual_turn_upper_detour_label_from_native_normal tipUpper right CD
      hρ hsmall hCap hdlo hdhi hF ht₀ M hLiteral hδ hStat hWin hAbove
  obtain ⟨dC,hdC,hChart,_,_,_,_⟩ :=
    actual_turn_upper_detour_same_chart_label_with_full_guards CD tipUpper right
      hρ hsmall hCap ht₀ M hLiteral hδ hWin hAbove
  have hEN : ∀ᶠ z in 𝓝 z₀, z∉range (physicalMomentPoint a b χ) ∧ z≠w ∧ 128 < d*z.re := by
    have hs : ∀ᶠ z in 𝓝 z₀, z ∈ (range (physicalMomentPoint a b χ))ᶜ :=
      (physicalMomentPoint_isClosed_range hχ hEnds).isOpen_compl.mem_nhds hOff
    have hp : ∀ᶠ z in 𝓝 z₀, z ∈ ({w} : Set ℂ)ᶜ :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hPole)
    have hmC : Continuous (fun z : ℂ => d*z.re) :=
      continuous_const.mul Complex.continuous_re
    have hm : ∀ᶠ z in 𝓝 z₀, d*z.re ∈ Ioi (128:ℝ) :=
      hmC.continuousAt.tendsto.eventually (Ioi_mem_nhds hMellin)
    filter_upwards [hs,hp,hm] with z hzs hzp hzm
    exact ⟨hzs, by simpa using hzp, hzm⟩
  have hEN' : {z : ℂ | z∉range (physicalMomentPoint a b χ) ∧ z≠w ∧ 128 < d*z.re} ∈ 𝓝 z₀ := hEN
  obtain ⟨dG,hdG,hG⟩ := Metric.mem_nhds_iff.mp hEN'
  let δ' := min δ (min (dU/2) (min (dC/2) (dG/2)))
  have hpU : 0<dU/2 := div_pos hdU.1 (by norm_num)
  have hpC : 0<dC/2 := div_pos hdC.1 (by norm_num)
  have hpG : 0<dG/2 := div_pos hdG (by norm_num)
  have hδ' : 0<δ' := lt_min hδ (lt_min hpU (lt_min hpC hpG))
  have hTail : δ' ≤ min (dU/2) (min (dC/2) (dG/2)) := min_le_right _ _
  have hHalfU : δ' ≤ dU/2 := hTail.trans (min_le_left _ _)
  have hHalfCG : δ' ≤ min (dC/2) (dG/2) := hTail.trans (min_le_right _ _)
  have hHalfC : δ' ≤ dC/2 := hHalfCG.trans (min_le_left _ _)
  have hHalfG : δ' ≤ dG/2 := hHalfCG.trans (min_le_right _ _)
  have hδU : δ'<dU := hHalfU.trans_lt (by linarith only [hdU.1])
  have hδC : δ'<dC := hHalfC.trans_lt (by linarith only [hdC.1])
  have hδG : δ'<dG := hHalfG.trans_lt (by linarith only [hdG])

  have hSub : closedBall z₀ δ'⊆closedBall z₀ δ :=
    fun z hz => Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hz).trans (min_le_left _ _))
  obtain ⟨ε,hε,c,hc,hBox,hSamples⟩ :=
    actual_turn_fixed_horizontal_clip_exterior_has_upper_label CD tipUpper right hρ hsmall hCap
      hRange hlt htr M hLiteral hδ' hWin (fun z hz => hLocal z (hSub hz))
      (fun z hz => hAbove z (hSub hz)) hInc hDec hReal
  let Y := z₀.im+ε/4
  let refPt := ((z₀.re:ℝ):ℂ)+(Y:ℂ)*I
  have hRefEq : refPt-z₀=((ε/4:ℝ):ℂ)*I := by
    dsimp only [refPt,Y]
    push_cast
    linear_combination Complex.re_add_im z₀
  have hQuarter : (0:ℝ)<ε/4 := div_pos hε.1 (by norm_num)
  have hRefBall : refPt∈ball z₀ dU := by
    rw [Metric.mem_ball,dist_eq_norm,hRefEq,Complex.norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQuarter]
    have he : ε<dU := hε.2.trans_lt hδU
    linarith only [he,hdU.1]
  have hRefUp : z₀.im<refPt.im := by
    have H0 : refPt.im=Y := by simp [refPt,Complex.add_im,Complex.mul_im]
    rw [H0]
    exact lt_add_of_pos_right _ hQuarter
  have hL := hAnchor refPt hRefBall hRefUp
  refine ⟨τ,hτ,hDir,hPoint,ε,⟨hε.1,hε.2.trans (min_le_left _ _)⟩,c,hc,?_,?_,hBox,?_⟩
  · intro z hz
    have hbC : z∈ball z₀ dC :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (hε.2.trans_lt hδC))
    have hbG : z∈ball z₀ dG :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (hε.2.trans_lt hδG))
    obtain ⟨hDom,hRad,hSlit,_⟩ := hChart z hbC
    have hG' : z∉range (physicalMomentPoint a b χ) ∧ z≠w ∧ 128 < d*z.re := hG hbG
    obtain ⟨hSource,hNotW,hClear⟩ := hG'
    exact ⟨ball_subset_closedBall hDom,hSlit,Ioo_subset_Icc_self hRad,hSource,hNotW,hClear.le⟩
  · intro x hx y hy
    have hyQ : y∈Icc (z₀.im-ε/4) Y := ⟨by linarith only [hy.1,hQuarter],hy.2.le⟩
    have hz := hBox x hx y hyQ
    have hzB : (x:ℂ)+(y:ℂ)*I∈ball z₀ dU :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans (hε.2.trans_lt hδU))
    exact hAnchor _ hzB (by simpa [Complex.add_im,Complex.mul_im] using hy.1)
  ·
    filter_upwards [hSamples] with y hy
    obtain ⟨l,hl,k,hk,hly,hky,hlClip,hkClip,hOutside⟩ := hy
    have hlt' : l<k := hl.2.trans hk.1
    have hlC : l∈Icc ℓ r := ⟨hl.1.le, hlt'.le.trans hk.2.le⟩
    have hkC : k∈Icc ℓ r := ⟨hl.1.le.trans hlt'.le,hk.2.le⟩
    have hNe : X l≠X k := by
      rcases hReal with hM|hM
      · exact (hM hlC hkC hlt').ne
      · exact (hM hlC hkC hlt').ne.symm
    refine ⟨l,hl,k,hk,hly,hky,hNe,hlClip,hkClip,?_⟩
    intro x hx hout
    exact (hOutside x hx hout).trans hL

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_turn_fixed_horizontal_clip_common_guarded_banks
