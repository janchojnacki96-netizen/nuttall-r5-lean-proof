import Nuttall.DeficitIActualNativeTurnAngularLabelPersistence
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles LensCommonCollar LensPhysicalOrientation
open scoped Topology
noncomputable section

set_option maxHeartbeats 1800000 in
/-- A true strict-max native turn has an upper local detour on the
same physical endpoint chart. The model radius, slit and model
half-plane guards on the whole detour are proved by shrinking at
the exact turn anchor. Pure geometric avoidance enters as an
existing native clip receipt; it is not used in place of the
signed angular classifier. -/
theorem actual_turn_upper_detour_same_chart_label_with_full_guards
    {q : LensCommonCollar.Scales} {a₀ : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q a₀ F FPrime FSecond Z ZPrime σ)
    (tipUpper right : Bool) {ρ t₀ : ℝ}
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (ht₀ : t₀∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)))
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    (hLiteral : (M (.inl (tipUpper,false))).closedSource =
      Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    {δ : ℝ} (hδ : 0<δ) :
    let p₀ := lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) t₀
    let z₀ := Z p₀
    let θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    z₀∈ball a₀ q.R →
    (∀ z∈closedBall z₀ δ, z₀.im<z.im → z∉(M (.inl (tipUpper,false))).closedSource) →
    ∃ ε∈Ioc 0 δ,
      let Q := ball z₀ ε ∩ {z : ℂ | z₀.im<z.im}
      (∀ z∈ball z₀ ε, z∈ball a₀ q.R ∧ ‖F z‖∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)) ∧ F z∈Complex.slitPlane ∧
        (if endpointLensUpper tipUpper right then 0<(F z).arg else (F z).arg<0)) ∧
      IsPreconnected Q ∧
      (∀ z∈Q, ‖F z‖∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)) ∧ F z∈Complex.slitPlane ∧
        (if endpointLensUpper tipUpper right then 0<(F z).arg else (F z).arg<0)) ∧
      (∀ z₁∈Q, ∀ z₂∈Q,
        endpointTwoLipAngularRegion tipUpper θ (F z₁)=endpointTwoLipAngularRegion tipUpper θ (F z₂)) ∧
      (∀ v : ℂ, 0<v.im → ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), z₀+(t:ℂ)*v∈Q) := by
  intro p₀ z₀ θ hWin hAbove
  have hc : 0<q.C₁ := q.c₁_pos.trans_le (by linarith only [hsmall,q.c₁_pos])
  have ht : 0<t₀ := (mul_pos hc hρ).trans ht₀.1
  have hNorm : ‖p₀‖=t₀ := lensPoint_norm t₀ _ _ ht.le
  have hp : p₀∈closedBall (0:ℂ) q.S := by
    simpa only [mem_closedBall,dist_zero_right,hNorm] using ht₀.2.le.trans hCap.le
  have hBase : F z₀=p₀ := D.right _ hp
  have hFc : ContinuousAt F z₀ := ((D.forward z₀ (ball_subset_closedBall hWin)).1).continuousAt
  have B : LensTransitionRange ρ q.c₁ q.C₁ t₀ :=
    ⟨hρ,q.c₁_pos,hc,hsmall,ht₀.1.le,ht₀.2.le⟩
  obtain ⟨hSlit₀,_,hPos,hArg⟩ := actual_lensTransition_arg_anchor B tipUpper right
  have hS : F z₀∈Complex.slitPlane := hBase.symm ▸ hSlit₀
  have hA : ContinuousAt (fun z : ℂ => (F z).arg) z₀ :=
    (Complex.continuousAt_arg hS).comp hFc
  have hRadE : ∀ᶠ z in 𝓝 z₀, ‖F z‖∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)) := by
    have hn : ‖F z₀‖∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)) := by simpa only [hBase,hNorm] using ht₀
    exact hFc.norm.tendsto.eventually (Ioo_mem_nhds hn.1 hn.2)
  have hSlitE : ∀ᶠ z in 𝓝 z₀, F z∈Complex.slitPlane :=
    hFc.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hS)
  have hHalfE : ∀ᶠ z in 𝓝 z₀,
      if endpointLensUpper tipUpper right then 0<(F z).arg else (F z).arg<0 := by
    cases hs : endpointLensUpper tipUpper right
    · have h0 : (F z₀).arg<0 := by
        rw [hBase,hArg]
        simpa only [endpointSignedLipAngle,hs,Bool.false_eq_true,ite_false] using neg_lt_zero.mpr hPos
      filter_upwards [hA.tendsto.eventually (Iio_mem_nhds h0)] with z hz
      simpa only [hs,Bool.false_eq_true,ite_false] using hz
    · have h0 : 0<(F z₀).arg := by
        rw [hBase,hArg]
        simpa only [endpointSignedLipAngle,hs,ite_true] using hPos
      filter_upwards [hA.tendsto.eventually (Ioi_mem_nhds h0)] with z hz
      simpa only [hs,ite_true] using hz
  have hBoxE : ∀ᶠ z in 𝓝 z₀, z∈ball a₀ q.R := isOpen_ball.mem_nhds hWin
  have hE : ∀ᶠ z in 𝓝 z₀, z∈ball a₀ q.R ∧ ‖F z‖∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)) ∧
      F z∈Complex.slitPlane ∧
      (if endpointLensUpper tipUpper right then 0<(F z).arg else (F z).arg<0) := by
    filter_upwards [hBoxE,hRadE,hSlitE,hHalfE] with z hz hr hs hh
    exact ⟨hz,hr,hs,hh⟩
  obtain ⟨e,he,hEball⟩ := Metric.mem_nhds_iff.mp hE
  let ε := min δ e
  have hε : 0<ε := lt_min hδ he
  have hεδ : ε≤δ := min_le_left _ _
  have hεe : ε≤e := min_le_right _ _
  let Q := ball z₀ ε ∩ {z : ℂ | z₀.im<z.im}
  have hFull (z : ℂ) (hz : z∈ball z₀ ε) :=
    hEball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le hεe))
  have hQ (z : ℂ) (hz : z∈Q) := hFull z hz.1
  have hCV : Convex ℝ {z : ℂ | z₀.im<z.im} :=
    convex_halfSpace_gt Complex.imCLM.toLinearMap.isLinear z₀.im
  have hConn : IsPreconnected Q := ((convex_ball z₀ ε).inter hCV).isPreconnected
  have hMiss (z : ℂ) (hz : z∈Q) : z∉(M (.inl (tipUpper,false))).closedSource := by
    apply hAbove z (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz.1).le.trans hεδ)) hz.2
  refine ⟨ε,⟨hε,hεδ⟩,hFull,hConn,(fun z hz => (hQ z hz).2),?_,?_⟩
  · intro u hu v hv
    exact actual_turn_angular_label_constant_in_one_component D tipUpper right hρ hsmall hCap
      M hLiteral hConn (fun z hz => ball_subset_closedBall (hQ z hz).1)
      (fun z hz => Ioo_subset_Icc_self ((hQ z hz).2.1))
      (fun z hz => (hQ z hz).2.2.1) (fun z hz => (hQ z hz).2.2.2) hMiss hu hv
  · intro v hv
    have hT : Tendsto (fun t : ℝ => z₀+(t:ℂ)*v) (𝓝[>] (0:ℝ)) (𝓝 z₀) := by
      have hC : Continuous (fun t : ℝ => z₀+(t:ℂ)*v) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
        (hC.continuousAt (x:= (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hI : Ioi (0:ℝ)∈𝓝[>] (0:ℝ) := self_mem_nhdsWithin
    filter_upwards [hT.eventually (ball_mem_nhds z₀ hε),hI] with t htB htP
    refine ⟨htB,?_⟩
    change z₀.im < (z₀+(t:ℂ)*v).im
    rw [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact lt_add_of_pos_right _ (mul_pos htP hv)


/-- Compatibility theorem returning only the upper half of the guarded disk. -/
theorem actual_turn_upper_detour_same_chart_label
    {q : LensCommonCollar.Scales} {a₀ : ℂ}
    {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : LensCommonCollar.Chart q a₀ F FPrime FSecond Z ZPrime σ)
    (tipUpper right : Bool) {ρ t₀ : ℝ}
    (hρ : 0<ρ) (hsmall : 2*q.c₁≤q.C₁) (hCap : 2*(q.C₁*ρ)<q.S)
    (ht₀ : t₀∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)))
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    (hLiteral : (M (.inl (tipUpper,false))).closedSource =
      Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))))
    {δ : ℝ} (hδ : 0<δ) :
    let p₀ := lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tipUpper right) t₀
    let z₀ := Z p₀
    let θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    z₀∈ball a₀ q.R →
    (∀ z∈closedBall z₀ δ, z₀.im<z.im → z∉(M (.inl (tipUpper,false))).closedSource) →
    ∃ ε∈Ioc 0 δ,
      let Q := ball z₀ ε ∩ {z : ℂ | z₀.im<z.im}
      IsPreconnected Q ∧
      (∀ z∈Q, ‖F z‖∈Ioo (q.C₁*ρ) (2*(q.C₁*ρ)) ∧ F z∈Complex.slitPlane ∧
        (if endpointLensUpper tipUpper right then 0<(F z).arg else (F z).arg<0)) ∧
      (∀ z₁∈Q, ∀ z₂∈Q,
        endpointTwoLipAngularRegion tipUpper θ (F z₁)=endpointTwoLipAngularRegion tipUpper θ (F z₂)) ∧
      (∀ v : ℂ, 0<v.im → ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), z₀+(t:ℂ)*v∈Q) := by
  intro p₀ z₀ θ hWin hAbove
  obtain ⟨ε,hε,_,hRest⟩ := actual_turn_upper_detour_same_chart_label_with_full_guards
    D tipUpper right hρ hsmall hCap ht₀ M hLiteral hδ hWin hAbove
  exact ⟨ε,hε,hRest⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_turn_upper_detour_same_chart_label

#print axioms Nuttall.DeficitI.actual_turn_upper_detour_same_chart_label_with_full_guards
