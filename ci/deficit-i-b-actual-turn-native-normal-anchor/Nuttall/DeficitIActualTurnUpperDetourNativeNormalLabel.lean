import Nuttall.DeficitIActualTurnUpperDetourSameChartLabel
import Nuttall.DeficitILensNativeTurnAngularSelection

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation
open scoped Topology
noncomputable section

set_option maxHeartbeats 2000000 in
/-- The upper-detour branch is exactly one of the checked C native
normal branches, on the same inverse chart and at the arclength of
the same literal radial turn parameter. Stationarity identifies its
tangent as horizontal; the chosen signed normal points upwards. -/
theorem PhysicalEndpointInverseCertificate.actual_turn_upper_detour_label_from_native_normal
    {q : LensCommonCollar.Scales} {A : ℂ} {L F₁ F₂ : ℂ→ℂ} {ρ dlo dhi t₀ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (tipUpper right : Bool)
    (CD : LensCommonCollar.Chart q A (fun z => L (z-A)) F₁ F₂ D.Z D.Z₁ (if tipUpper then 1 else -1))
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (hdlo : 0<dlo) (hdhi : 0<dhi)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) q.R))
    (ht₀ : t₀∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)))
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    (hLiteral : (M (.inl (tipUpper,false))).closedSource =
      D.Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    {δ : ℝ} (hδ : 0<δ) :
    let T := D.nativeTurnFrame ρ q.c₁ q.C₁ tipUpper right
    let s := cauchyCurveArclength T.rawVelocity T.start t₀
    let z₀ := T.rawPoint t₀
    let θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    let η : ℝ := if tipUpper then -1 else 1
    deriv (fun t : ℝ => (T.rawPoint t).im) t₀=0 →
    z₀∈ball A q.R →
    (∀ z∈closedBall z₀ δ, z₀.im<z.im → z∉(M (.inl (tipUpper,false))).closedSource) →
    ∃ τ : ℝ, (τ=1 ∨ τ= -1) ∧ 0<(η*τ)*(T.tangent s).re ∧
      T.point s=z₀ ∧ (T.tangent s).im=0 ∧
      ∃ ε∈Ioc 0 δ, ∀ z∈ball z₀ ε, z₀.im<z.im →
        endpointTwoLipAngularRegion tipUpper θ (L (z-A)) =
          (if τ=1 then (if right then some false else none) else (if right then none else some true)) := by
  intro T s z₀ θ η hStat hWin hAbove
  have hC : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  let E : CauchyRegularCurveData T.rawPoint T.rawVelocity (T.rawAcceleration D.Z₂)
      T.lo T.start (2*T.start) T.S ((7/8:ℝ)*dhi⁻¹)
      (d8LensTurnAccelCap dlo q.K ρ q.C₁) (d8LensTurnSpeedCap dlo) :=
    D.nativeTurnFrame_regular tipUpper right hρ q.c₁_pos hC hsmall hdlo hdhi hCap
  have htC : t₀∈Icc T.start (2*T.start) := Ioo_subset_Icc_self ht₀
  have ht' := E.compact_subset htC
  have hs : s∈Icc 0 T.len := by
    change cauchyCurveArclength T.rawVelocity T.start t₀ ∈
      Icc 0 (cauchyCurveArclength T.rawVelocity T.start (2*T.start))
    rw [← E.arclength_image]
    exact mem_image_of_mem _ htC
  have hRad : T.rad s=t₀ :=
    cauchyCurveArclengthInv_leftInvOn E.left_mem E.velocity_continuousOn E.regular ht'
  have hPoint : T.point s=z₀ := by rw [T.point_eq_raw,hRad]
  have hImJet : HasDerivAt (fun x => (T.rawPoint x).im) (T.rawVelocity t₀).im t₀ := by
    simpa only [Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (E.curve_deriv t₀ ht')
  have hVim : (T.rawVelocity t₀).im=0 := hImJet.deriv.symm.trans hStat
  have hVne := E.regular t₀ ht'
  have hVre : (T.rawVelocity t₀).re≠0 := by
    intro h
    exact hVne (Complex.ext (by simpa only [Complex.zero_re] using h)
      (by simpa only [Complex.zero_im] using hVim))
  have hTangent : T.tangent s=cauchyCurveUnitTangent (T.rawVelocity t₀) := by
    change cauchyCurveUnitTangent (T.rawVelocity (T.rad s))=_
    rw [hRad]
  have hTim : (T.tangent s).im=0 := by
    rw [hTangent]
    simp [cauchyCurveUnitTangent,Complex.smul_im,hVim]
  have hTre : (T.tangent s).re≠0 := by
    rw [hTangent]
    simpa only [cauchyCurveUnitTangent,Complex.smul_re,Real.smul_def] using
      mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hVne)) hVre
  have hη : η≠0 := by cases tipUpper <;> norm_num [η]
  let τ : ℝ := if 0<η*(T.tangent s).re then 1 else -1
  have hτ : τ=1 ∨ τ= -1 := by
    unfold τ
    split <;> simp
  have hUp : 0<(η*τ)*(T.tangent s).re := by
    by_cases hp : 0<η*(T.tangent s).re
    · simpa only [τ,if_pos hp,mul_one] using hp
    · have hn : η*(T.tangent s).re<0 :=
        lt_of_le_of_ne (le_of_not_gt hp) (mul_ne_zero hη hTre)
      simpa only [τ,if_neg hp,mul_neg,mul_one,neg_mul] using neg_pos.mpr hn
  let v : ℂ := ((η*τ:ℝ):ℂ)*I*(T.tangent s)
  have hv : 0<v.im := by
    simpa [v,Complex.mul_im,Complex.mul_re] using hUp
  obtain ⟨ε,hε,_,_,hLabels,hDir⟩ :=
    actual_turn_upper_detour_same_chart_label CD tipUpper right hρ hsmall hCap ht₀ M hLiteral hδ hWin hAbove
  have hShift (t : ℝ) :
      L (z₀+(t:ℂ)*v-A)=T.normalProbe A L tipUpper s τ t := by
    unfold NativeLensTurnFrame.normalProbe openedLipPhysicalNormal
    rw [hPoint]
    congr 1
    change z₀+(t:ℂ)*(((η*τ:ℝ):ℂ)*I*(T.tangent s))-A =
      z₀+((((η*τ)*t:ℝ):ℂ)*I)*(T.tangent s)-A
    push_cast
    ring
  obtain ⟨hPlus,hMinus⟩ := D.actual_lensTurn_angular_banks tipUpper right
    hρ q.c₁_pos hC hsmall hdlo hdhi hCap hF hs
  have hLabel : ∀ᶠ t in 𝓝[>] (0:ℝ),
      endpointTwoLipAngularRegion tipUpper θ (T.normalProbe A L tipUpper s τ t) =
        (if τ=1 then (if right then some false else none) else (if right then none else some true)) := by
    rcases hτ with hp|hm
    · simpa only [hp,if_true] using hPlus
    · have hne : (-1:ℝ)≠1 := by norm_num
      simpa only [hm,if_neg hne] using hMinus
  refine ⟨τ,hτ,hUp,hPoint,hTim,ε,hε,?_⟩
  intro z hz hzim
  have H := (hDir v hv).and hLabel
  obtain ⟨t,ht,htLabel⟩ := H.exists
  have HEq := hLabels z ⟨hz,hzim⟩ (z₀+(t:ℂ)*v) ht
  exact HEq.trans ((congrArg (endpointTwoLipAngularRegion tipUpper θ) (hShift t)).trans htLabel)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_turn_upper_detour_label_from_native_normal
