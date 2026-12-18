import Nuttall.DeficitILensEndpointPhysicalSupport
import Nuttall.DeficitILensActualFullSlitDiskPhase
import Nuttall.DeficitICauchyActualCChartNativeFrame

/-! The actual endpoint frame starts at the physical first exit of
each bank of one inverse chart. On that very frame retain the signed
model support and the exact cut/slit correspondence. No new radius,
local chart, start parameter, or phase is chosen by the caller. -/

namespace Nuttall.DeficitI

open Complex Metric Set
open AnalyticEndpointChart EndpointPositivity TruncatedDeformation CurvedRoot
open RightStripBoundary RightStripGlobalGraph PhaseGraphSlope LowerEndpointGraph
open LensEndpointAngles LensHorizontalOverlap LensPhysicalOrientation LensCommonCollar
open LensActualEndpointSupport LensEndpointActualLift
open LensEndpointActualExit LensEndpointPhysicalSupport

noncomputable section
set_option autoImplicit false

/-- The model axis includes its zero endpoint. Real-part and
imaginary-part tests, rather than nonzero principal powers alone,
give this exact assertion also at the tip. -/
theorem model_negativeAxis_iff_not_slit {S : ℝ} {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) S) :
    (∃ t ∈ Icc (0:ℝ) S, z = -(t:ℂ)) ↔ z ∉ Complex.slitPlane := by
  constructor
  · rintro ⟨t,ht,rfl⟩ hs
    rcases Complex.mem_slitPlane_iff.mp hs with h | h
    · have ht' : 0 < -t := by simpa only [Complex.neg_re,Complex.ofReal_re] using h
      linarith only [ht.1,ht']
    · exact h (by simp only [Complex.neg_im,Complex.ofReal_im,neg_zero])
  · intro h
    have hRe : z.re ≤ 0 := le_of_not_gt (fun hRe =>
      h (Complex.mem_slitPlane_iff.mpr (Or.inl hRe)))
    have hIm : z.im = 0 := by
      by_contra hn
      exact h (Complex.mem_slitPlane_iff.mpr (Or.inr hn))
    let t := -z.re
    have ht : 0 ≤ t := neg_nonneg.mpr hRe
    have he : z = -(t:ℂ) := by
      apply Complex.ext
      · simp only [t,Complex.neg_re,Complex.ofReal_re,neg_neg]
      · simpa only [Complex.neg_im,Complex.ofReal_im,neg_zero] using hIm
    have hNorm : ‖z‖ ≤ S := by simpa only [mem_closedBall,dist_zero_right] using hz
    have htS : t ≤ S := by
      rw [he,norm_neg,Complex.norm_of_nonneg ht] at hNorm
      exact hNorm
    exact ⟨t,⟨ht,htS⟩,he⟩

set_option maxHeartbeats 2800000 in
/-- Produce the true native endpoint frame without any start
assumption. Its native collar start is the first physical circle
exit; quantitative decay and the slit phase refer to this exact
chart and the same cutoff for both banks. -/
theorem exists_actual_sameChart_endpoint_frame_and_phase
    {C E₀ X ρ dlo dhi T mx Acc depth rLift : ℝ}
    {p : PhaseParameterVector} {F₁ F₂ : ℂ→ℂ}
    (q : Scales) (tip : Bool)
    (hE : 0≤E₀) (hX : RightAnchor C E₀ X) (hp : p∈saddleParamDomain C E₀)
    (hρ : ρ ∈ Ioc 0 (d8NativeEndpoint_shortRadius q.ρmax q.C₁ dlo dhi q.K))
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hrLift : 0<rLift)
    (hCsmall : 2*q.c₁≤q.C₁) (hCd : 2*dhi≤q.C₁)
    (hVE : q.V=((8/9:ℝ)*dlo)⁻¹)
    (hDepth : q.V*q.S≤depth) (hDepthB : depth≤p 1)
    (hDepthG : depth≤q.my*(T/2)) (hT : q.t₁<T)
    (hDepthLift : depth≤rLift^2/(2*(1+q.V/q.my)))
    (hsmall : q.c₁*ρ/q.m≤mx*q.t₀/2)
    (D : PhysicalEndpointInverseCertificate
      (supportTip p (sideSign tip)) (supportChart p (sideSign tip)) q.R q.S dlo dhi q.K)
    (DC : Chart q (supportTip p (sideSign tip))
      (fun w => supportChart p (sideSign tip) (w-supportTip p (sideSign tip)))
      F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (Ray : PhysicalInwardRayData
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      (supportTip p (sideSign tip)) (sideSign tip) T mx q.my q.V Acc)
    (G : PhysicalInwardGraphCertificate
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      (supportTip p (sideSign tip)) (sideSign tip) T mx q.my q.V Acc)
    (hChart : ∀ y ∈ Icc 0 (q.my*(T/2)),
      supportChart p (sideSign tip)
        (D.Z (-(G.index y:ℂ))-supportTip p (sideSign tip)) = -(G.index y:ℂ))
    (hLocal : ∀ v ∈ ball (0:ℂ) rLift,
      AnalyticAt ℂ (supportPhase p (sideSign tip)) v ∧
      coverL (supportH p (sideSign tip)) (supportKappa (sideSign tip)) v^3 =
        -(3/4:ℂ)*supportPhase p (sideSign tip) v)
    (hQ : ∀ ξ ∈ closedBall (0:ℂ) q.R, 0<(chartQ (supportH p (sideSign tip)) ξ).re) :
    ∃ E : CauchyLensEndpointAssemblyData,
      E.C = max 1 ((9/8:ℝ)*‖D.Z₁ 0‖*q.C₁) ∧
      E.chart.R = q.S ∧ E.chart.linear = D.Z₁ 0 ∧
      E.chart.Z = D.Z ∧ E.chart.W = D.Z₁ ∧
      E.chart.tip = supportTip p (sideSign tip) ∧ E.ρ = ρ ∧
      E.o = (sideSign tip:ℂ)*Complex.I ∧
      (∀ l ∈ closedBall (0:ℂ) q.S,
        (D.Z l ∈ curvedCut (p 1) (supportCut p X)) ↔
          ∃ t ∈ Icc (0:ℝ) q.S, l = -(t:ℂ)) ∧
      (∀ l ∈ closedBall (0:ℂ) q.S ∩ Complex.slitPlane,
        physicalSupportPhase p X (D.Z l) = -(4/3:ℂ)*l^(3/2:ℂ)) ∧
      ∀ right : Bool,
        let j := endpointLensUpper tip right
        let B := E.collar j
        0 < B.start ∧ B.start < q.C₁*ρ ∧ B.start ≤ q.S ∧ B.stop = q.C₁*ρ ∧
        ‖D.Z (lensRay j B.start)-supportTip p (sideSign tip)‖ = ρ ∧
        B.point '' Icc 0 B.len =
          (fun t => D.Z (lensRay j t)) '' Icc B.start (q.C₁*ρ) ∧
        (∀ t ∈ Icc 0 q.S, t < B.start →
          ‖D.Z (lensRay j t)-supportTip p (sideSign tip)‖ < ρ) ∧
        (∀ t ∈ Icc 0 q.S, B.start < t →
          ρ < ‖D.Z (lensRay j t)-supportTip p (sideSign tip)‖) ∧
        (∀ l ∈ modelSupport ρ q.c₁ q.C₁ B.start q.upper j,
          D.Z l ∉ curvedCut (p 1) (supportCut p X) ∧
          endpointSupportDecayConstant q.V q.c₁ q.C₁*ρ^(3/2:ℝ) ≤
            (physicalSupportPhase p X (D.Z l)).re ∧
          ∀ n : ℝ, 0 ≤ n →
            ‖Complex.exp ((-(n:ℝ):ℂ)*physicalSupportPhase p X (D.Z l))‖ ≤
              Real.exp (-(n*endpointSupportDecayConstant q.V q.c₁ q.C₁*ρ^(3/2:ℝ)))) := by
  have hS : 0 < q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hM : 0 ≤ q.K/((8/9:ℝ)*dlo)^3 :=
    (norm_nonneg (D.Z₂ 0)).trans (D.secondBound 0 (mem_closedBall_self hS.le))
  have hAd := d8NativeEndpoint_shortRadius_admissible q.ρmax_pos hdhi.le q.C₁_nonneg hM
  have hρq : ρ ∈ Ioc 0 q.ρmax := ⟨hρ.1,hρ.2.trans hAd.2.1⟩
  have hlo : q.lower ≤ q.S := by
    unfold Scales.lower
    linarith only [q.t₀_pos,q.t₀_lt_t₁,q.t₁_lt_S]
  have hCut : q.C₁*ρ ≤ q.S :=
    (by linarith only [mul_nonneg q.C₁_nonneg hρ.1.le] :
      q.C₁*ρ ≤ 2*(q.C₁*ρ)).trans ((q.transition_radius hρq).trans hlo)
  have hDecay (right : Bool) := physical_model_support_signed_decay q tip right
    hE hX hp hρq hdlo hdhi hrLift hCsmall hCd hVE hDepth hDepthB hDepthG hT hDepthLift
    hsmall D DC Ray G hChart hLocal hQ
  have hAxis := (hDecay false).1
  choose start hstart using (fun right : Bool => (hDecay right).2)
  have hStart (right : Bool) : start right ∈ Icc 0 q.S ∧
      ‖D.Z (lensRay (endpointLensUpper tip right) (start right))-
        supportTip p (sideSign tip)‖ = ρ :=
    ⟨⟨(hstart right).1.le,(hstart right).2.2.1⟩,(hstart right).2.2.2.1⟩
  obtain ⟨E,hCap,hR,hLinear,hZ,hW,hA,hEρ,ho,hFrame⟩ :=
    d8ActualCChart_nativeEndpointFrameWithUniformCap D DC hdhi hCd hρ start hStart
  have hSlit := actual_phase_on_full_slit_model_disk q tip false
    hE hX hp hρq hdlo hrLift hCsmall hVE hDepth hDepthB hDepthG hT hDepthLift
    hsmall D DC Ray G hChart hLocal hQ
  refine ⟨E,hCap,hR,hLinear,hZ,hW,hA,hEρ,ho,?_,?_,?_⟩
  · intro l hl
    constructor
    · intro hk
      apply (model_negativeAxis_iff_not_slit hl).mpr
      intro hs
      exact (hSlit l ⟨hl,hs⟩).1 hk
    · rintro ⟨t,ht,rfl⟩
      exact hAxis t ht
  · intro l hl
    exact (hSlit l hl).2
  · intro right j B
    obtain ⟨hAt,hStop,hImage⟩ := hFrame right
    change B.start = start right at hAt
    change B.stop = q.C₁*ρ at hStop
    change B.point '' Icc 0 B.len =
      (fun t => D.Z (lensRay j t)) '' Icc (start right) (q.C₁*ρ) at hImage
    obtain ⟨r,_,_,_,_,_,hBefore,_,hUnique⟩ :=
      physical_lens_ray_first_exit D j hdhi hCd hρ.1 hCut
    have hEqual : start right = r :=
      hUnique (start right) (hStart right).1 (hStart right).2
    have hPos : 0 < B.start := by rw [hAt]; exact (hstart right).1
    have hSmall : B.start < q.C₁*ρ := by rw [hAt]; exact (hstart right).2.1
    have hBound : B.start ≤ q.S := by rw [hAt]; exact (hStart right).1.2
    have hOn : ‖D.Z (lensRay j B.start)-supportTip p (sideSign tip)‖ = ρ := by
      rw [hAt]
      exact (hStart right).2
    refine ⟨hPos,hSmall,hBound,hStop,hOn,?_,?_,?_,?_⟩
    · rw [hAt]
      exact hImage
    · intro t ht ht'
      rw [hAt,hEqual] at ht'
      exact hBefore t ht ht'
    · rw [hAt]
      exact (hstart right).2.2.2.2.1
    · rw [hAt]
      exact (hstart right).2.2.2.2.2

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.model_negativeAxis_iff_not_slit
#print axioms Nuttall.DeficitI.exists_actual_sameChart_endpoint_frame_and_phase
