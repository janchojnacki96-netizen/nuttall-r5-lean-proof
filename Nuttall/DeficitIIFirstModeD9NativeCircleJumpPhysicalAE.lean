import Nuttall.DeficitIIFirstModeD9NativeCircleJumpMeasurable
import Nuttall.DeficitIIFirstModeCircleActualRegularAE

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation
open CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open OuterReflection Airy Airy.Saddle LensEndpointAngles
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- On either exact circle cell, the good set for jump measurability is
the native sphere minus the original source, the actual two internal
sector families and the real axis. No a.e. avoidance is assumed. -/
theorem firstMode_native_circle_jump_aestronglyMeasurable_of_physical_germs
    (G : D10ActualStoppedContour)
    {q : ℕ} {a b u h R lam d ε Xr L η B K : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    {Lc : Bool → ℂ → ℂ} {r S dl dh KD : Bool → ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (G.E t).chart.tip
      (Lc t) (r t) (S t) (dl t) (dh t) (KD t))
    (hFrames : Disjoint (G.E true).closedEnvelope (G.E false).closedEnvelope)
    (hd : ∀ t, 0<dh t) (hC : ∀ t, 2*dh t≤G.Q.C₁)
    (hClip : ∀ t, G.Q.C₁*(G.E t).ρ≤S t)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (tip reverse : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,.inl cell))).count)
    (hTip : (G.E tip).chart.tip=d8CircleCenter a b tip)
    (hρb : (G.E tip).ρ≤b)
    (hCut : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(G.E tip).chart.tip‖=(G.E tip).ρ}={z}) :
    let i : FirstModeArc G := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource G i
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (q:ℝ) (ε^8) a b d χ (G.F true) φ
    let P := if tip then PU else lowerParametrixReflection PU
    (∀ w : ℂ, ‖w-(G.E tip).chart.tip‖=(G.E tip).ρ →
      w ∉ range (physicalMomentPoint a b χ) →
      w ∉ d8InternalAirySectorInterfaces (D false) G.Q.C₁ (G.E false).ρ →
      w ∉ d8InternalAirySectorInterfaces (D true) G.Q.C₁ (G.E true).ρ →
      w.im ≠ 0 → ContinuousAt P w ∧ IsUnit (P w)) →
    AEStronglyMeasurable
      (fun s => firstModeStoppedCircleJump G q a b u h R lam d ε χ tip reverse (A.point s) - 1)
      (volume.restrict A.support) := by
  intro i A φ PU P hP
  let Q : Set ℂ := {w | ‖w-(G.E tip).chart.tip‖=(G.E tip).ρ}
  let O := range (physicalMomentPoint a b χ)
  let SL := d8InternalAirySectorInterfaces (D false) G.Q.C₁ (G.E false).ρ
  let SU := d8InternalAirySectorInterfaces (D true) G.Q.C₁ (G.E true).ρ
  let J : Set ℂ := {w | w.im=0}
  let good := Q ∩ (Oᶜ ∩ (SLᶜ ∩ (SUᶜ ∩ Jᶜ)))
  have hQ : IsClosed Q := isClosed_eq (continuous_id.sub continuous_const).norm continuous_const
  have hO : IsClosed O := physicalMomentPoint_isClosed_range hχ hEnds
  have hSL : IsClosed SL := (d8InternalAirySectorInterfaces_isCompact (D false) (hClip false)).isClosed
  have hSU : IsClosed SU := (d8InternalAirySectorInterfaces_isCompact (D true) (hClip true)).isClosed
  have hJ : IsClosed J := isClosed_eq Complex.continuous_im continuous_const
  have hMeas : MeasurableSet good :=
    hQ.measurableSet.inter
      (hO.measurableSet.compl.inter
        (hSL.measurableSet.compl.inter
          (hSU.measurableSet.compl.inter hJ.measurableSet.compl)))
  apply firstMode_native_circle_jump_aestronglyMeasurable G HS tip reverse cell child good hMeas
  · intro w hw hc
    exact hw.2.1 (by
      change w ∈ range (physicalMomentPoint a b χ)
      rw [physicalMomentPoint_range_eq hEnds]
      exact Or.inl hc)
  · intro w hw
    exact hP w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2
  · have hReg := firstMode_native_circle_ae_off_source_and_internal
      (E:=G.E) (N:=G.N) (R:=G.R) D hFrames hd hC hClip hEnds tip cell child
      hTip hρb hCut (levels:=(∅ : Set ℝ)) Set.finite_empty
    filter_upwards [hReg] with s hs
    have hPar : A.point s ∈ ((G.E tip).analyticSource (.inl cell)).closedSource :=
      (d8StoppedArcParents G.E G.N G.R i.1).source_subset_parent i.2 hs.2.1
    exact ⟨(G.E tip).nativeCircle_closedSource_subset_sphere cell hPar,
      hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.2.1⟩

end
end Nuttall.DeficitII
