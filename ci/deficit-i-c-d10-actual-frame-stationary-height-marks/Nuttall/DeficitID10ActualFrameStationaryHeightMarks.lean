import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitIActualCanonicalObliqueCollarFinitePullback
import Nuttall.DeficitIActualNativeCircleHeightEventMarks

/-! Actual frame parts of the fixed event calendar. These are the
same two frames of J; the canonical chart parameters are obtained by
dependent transport of the retained inverse, not by a new choice of
ray or contour. No assertion about the refined lip cells is needed. -/
namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensHorizontalOverlap LensEndpointActualLift
open EndpointPositivity RightStripBoundary PhaseGraphSlope AnalyticEndpointChart

noncomputable section
set_option autoImplicit false

private theorem event_inverse_transport
    {A B : ℂ} {L L' Z : ℂ→ℂ} {r s dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    (hA : A=B) (hL : L=L') (hZ : Z=D.Z) :
    ∃ D' : PhysicalEndpointInverseCertificate B L' r s dlo dhi K, Z=D'.Z := by
  subst B
  subst L'
  exact ⟨D,hZ⟩

set_option maxHeartbeats 3600000 in
/-- Nonhorizontal model seeds for the true oblique collars and the
finite stationary-height sets on every *frame* child (circle, collar
and outward ray). The actual positive Mellin epsilon is needed for
the oblique seed, and is not inferred from the closed saddle box. -/
theorem D10ActualNativeGeometry.frame_stationary_height_marks
    {C₀ E₀ X ρ R₀ speed count dlo dhi : ℝ} {Q : Scales}
    {p : PhaseParameterVector} {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hE : 0 ≤ E₀) (hp : p ∈ saddleParamDomain C₀ E₀) (hε : 0 < p 6) :
    let E := J.contour.E
    let R := d8StoppedArcParents E J.N J.R
    let A := CauchyPhysicalNativeCells.physicalSource R
    (∀ (tip k : Bool), ∃ t : ℝ, t ∈ Ioo (-(E tip).chart.R) (E tip).chart.R ∧
       ((E tip).chart.velocity k t).im ≠ 0) ∧
    ∃ S : Bool→CauchyLensEndpointPiece→Set ℝ, (∀ tip j, (S tip j).Finite) ∧
      ∀ tip j (i : Fin (R (Sum.inl (tip,j))).count),
        let k : D8StoppedArcIndex E J.N J.R := ⟨Sum.inl (tip,j),i⟩
        ∀ s ∈ (A k).support, ((A k).tangent s).im = 0 → ((A k).point s).im ∈ S tip j := by
  intro E R A
  classical
  have DP := (saddleParamDomain_inputs hE hp).1
  have hh : 0 ≤ p 3 := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ)<4) DP.u_pos) hn
    linarith only [DP.b_sq,sq_nonneg (p 1),hneg]
  let a := p 0
  let b := p 1
  let κ := (Real.pi:ℂ)*I
  let Lu := chartL (supportH p 1) κ
  let Ll := chartL (supportH p (-1)) (-κ)
  have hAt : (E true).chart.tip = endpointPoint a b 1 := by
    change (J.frame true).E.chart.tip = _
    rw [(J.frame true).center]
    simp [a,b,endpointPoint,d8CircleCenter,cauchyD8CircleCenter]
  have hBt : (E false).chart.tip = endpointPoint a b (-1) := by
    change (J.frame false).E.chart.tip = _
    rw [(J.frame false).center]
    simp [a,b,endpointPoint,d8CircleCenter,cauchyD8CircleCenter]
  have hLu : d10FrameChart p true = Lu := by
    simp [d10FrameChart,supportChart,supportKappa,sideSign,Lu,κ]
  have hLl : d10FrameChart p false = Ll := by
    simp [d10FrameChart,supportChart,supportKappa,sideSign,Ll,κ,neg_mul]
  obtain ⟨U,hZU⟩ := event_inverse_transport (J.frame true).D hAt hLu (J.frame true).Z_eq
  obtain ⟨L,hZL⟩ := event_inverse_transport (J.frame false).D hBt hLl (J.frame false).Z_eq
  have hS : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hR : 0 < Q.R :=
    (mul_pos Q.V_pos (Q.t₀_pos.trans Q.t₀_lt_t₁)).trans Q.physical_clearance
  have hρ₀ : 0 < ρ := by simpa only [(J.frame false).radius] using (J.frame false).E.ρ_pos
  have hUpper : Q.upper < Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
  have hCap : Q.C₁*ρ < Q.S := by
    have hv := (J.stopLower false).1.trans_lt ((J.stops false).1.2.trans hUpper)
    have hn := mul_nonneg Q.C₁_nonneg hρ₀.le
    linarith only [hv,hn]
  have hStop (tip j : Bool) : ((E tip).collar j).stop < (E tip).chart.R := by
    change ((J.frame tip).E.collar j).stop < (J.frame tip).E.chart.R
    rw [(J.frame tip).collarStop j,(J.frame tip).modelRadius]
    exact hCap
  have hSeed := actual_canonical_oblique_collars_nonhorizontal_seed E
    DP.a_nonneg DP.b_pos DP.u_pos hh DP.R_pos hε hS hS hR hAt U L hZU hZL
  have hCollar := actual_canonical_oblique_collars_finite_height_and_stationary E
    DP.a_nonneg DP.b_pos DP.u_pos hh DP.R_pos hε hS hS hR hAt hStop U L hZU hZL
  have hs (tip j : Bool) : ∃ t : ℝ, t ∈ Ioo (-(E tip).chart.R) (E tip).chart.R ∧
      ((E tip).chart.velocity j t).im ≠ 0 := by
    simpa only [(E tip).side j] using hSeed tip j
  refine ⟨hs,?_⟩
  have hEach (tip : Bool) (j : CauchyLensEndpointPiece) :
      ∃ Y : Set ℝ, Y.Finite ∧ ∀ s ∈ ((E tip).analyticSource j).support,
        (((E tip).analyticSource j).tangent s).im=0 →
        (((E tip).analyticSource j).point s).im ∈ Y := by
    rcases j with i | j
    · let B := E tip
      let Y : Set ℝ := {B.chart.tip.im-B.ρ,B.chart.tip.im+B.ρ}
      refine ⟨Y,(finite_singleton _).insert _,?_⟩
      intro s hs hz
      have hm : s ∈ B.support (.inl i) := by
        rwa [← B.analyticSource_support]
      have ht := B.analyticSource_tangent (.inl i) hm
      have hP := B.analyticSource_point (.inl i) hm
      change (B.analyticSource (.inl i)).tangent s = B.cellVel i s at ht
      change (B.analyticSource (.inl i)).point s = B.cellPoint i s at hP
      have hd : deriv (fun t => (B.cellPoint i t).im) s=0 :=
        (actual_circle_native_height_velocity B i s).1.trans ((congrArg Complex.im ht).symm.trans hz)
      have hEvent := (actual_circle_native_finite_parameter_event_marks B i
        (levels := (∅:Set ℝ)) finite_empty).2 s hm hd
      change ((B.analyticSource (.inl i)).point s).im ∈ Y
      rw [hP]
      exact hEvent
    · cases j with
      | none =>
        refine ⟨∅,finite_empty,?_⟩
        intro s hs hz
        have hm : s ∈ (E tip).support (.inr none) := by
          rwa [← (E tip).analyticSource_support]
        have ht := (E tip).analyticSource_tangent (.inr none) hm
        change ((E tip).analyticSource (.inr none)).tangent s = (E tip).o at ht
        rw [ht] at hz
        change (J.frame tip).E.o.im = 0 at hz
        rw [(J.frame tip).orientation] at hz
        cases tip <;> simp at hz
      | some j =>
        let B := (E tip).analyticSource (.inr (some j))
        let Stat := {s∈B.support | (B.tangent s).im=0}
        refine ⟨(fun s => (B.point s).im) '' Stat,(hCollar tip j).2.1,?_⟩
        intro s hs hz
        exact ⟨s,⟨hs,hz⟩,rfl⟩
  let S := fun tip j => Classical.choose (hEach tip j)
  refine ⟨S,(fun tip j => (Classical.choose_spec (hEach tip j)).1),?_⟩
  intro tip j i k s hs hz
  exact (Classical.choose_spec (hEach tip j)).2 s hs hz

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.frame_stationary_height_marks
