import Nuttall.DeficitIIFirstModeActualSignedNativeHeightFibres
import Nuttall.DeficitID10ActualNativeStationaryHeightMarks
import Nuttall.DeficitIActualNativeObliqueCollarFiniteStationary
import Nuttall.DeficitIActualObliqueCollarNativeStationary
import Nuttall.DeficitIActualNativeCircleHeightEventMarks
import Nuttall.DeficitID10ActualNativeHeightFibreGeometry

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI LensCommonCollar EndpointPositivity TruncatedDeformation
open RightStripBoundary LensEndpointActualLift
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Finite stationary-height calendar of every native arc of the same signed realization. The oblique seed certifies an analytic zero set, not monotonicity of the whole collar. -/
theorem firstMode_actual_native_stationary_of_signed_saddle
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (S : TempoA16Saddle e lam)
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (hTip : (J.contour.E true).chart.tip = endpointPoint S.a S.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hU : (J.frame true).D.Z = U.Z) (hL : (J.frame false).D.Z = L.Z)
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi)
    :
    let E := J.contour.E
    let A := d10StoppedSource E J.contour.N J.contour.R
    (∀ tip k : Bool, ∃ t : ℝ, t∈Ioo (-(E tip).chart.R) (E tip).chart.R ∧
      ((E tip).chart.velocity k t).im≠0) ∧
    ∃ marks : D8StoppedArcIndex E J.contour.N J.contour.R → Set ℝ,
      (∀ j, (marks j).Finite) ∧
        ∀ j s, s∈(A j).support → ((A j).tangent s).im=0 → ((A j).point s).im∈marks j := by
  intro E A
  classical
  have hER (tip : Bool) : 0 < (E tip).chart.R := by
    change 0 < (J.frame tip).E.chart.R
    rw [(J.frame tip).modelRadius]
    exact Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hStop (tip k : Bool) : ((E tip).collar k).stop < (E tip).chart.R := by
    change ((J.frame tip).E.collar k).stop < (J.frame tip).E.chart.R
    rw [(J.frame tip).collarStop k,(J.frame tip).modelRadius]
    have hTop : Q.upper<Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
    have hCap := (J.stopLower false).1.trans_lt ((J.stops false).1.2.trans hTop)
    have hn : 0≤Q.C₁*ρ := mul_nonneg Q.C₁_nonneg hρ.le
    linarith only [hCap,hn]
  have hU' : (E true).chart.Z =ᶠ[𝓝 (0:ℂ)] U.Z := by
    have hh := (J.frame true).Z_eq.trans hU
    exact Filter.Eventually.of_forall (fun t => congrFun hh t)
  have hL' : (E false).chart.Z =ᶠ[𝓝 (0:ℂ)] L.Z := by
    have hh := (J.frame false).Z_eq.trans hL
    exact Filter.Eventually.of_forall (fun t => congrFun hh t)
  have hSeed := firstMode_signed_oblique_anchors_of_certified_atlas
    S E U L he heSmall hbudget hER hTip hsu hsl hrl hU' hL'
  refine ⟨hSeed,?_⟩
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
        obtain ⟨t,ht,hn⟩ := hSeed tip ((E tip).collar j).side
        have hK := (actual_oblique_collar_finite_stationary_heights_of_anchor
          (E tip) j (hStop tip j) ht hn).1
        have hf : Stat.Finite := (actual_collar_native_stationary_height_levels (E tip) j hK).1
        exact ⟨(fun s => (B.point s).im) '' Stat,hf.image _,fun s hs hz => ⟨s,⟨hs,hz⟩,rfl⟩⟩
  let marks := fun tip j => Classical.choose (hEach tip j)
  exact J.stationary_height_marks_of_frame hρ hSmall hdlo hdhi marks
    (fun tip j => (Classical.choose_spec (hEach tip j)).1)
    (fun tip j _ s hs hz => (Classical.choose_spec (hEach tip j)).2 s hs hz)

end
end Nuttall.DeficitII
