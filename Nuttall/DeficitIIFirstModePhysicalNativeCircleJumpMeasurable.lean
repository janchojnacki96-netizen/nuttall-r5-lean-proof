import Nuttall.DeficitIIFirstModeD9NativeCircleJumpPhysicalAE
import Nuttall.DeficitIIFirstModePhysicalNativeJumpFamily

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation
open CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open OuterReflection Airy Airy.Saddle LensEndpointAngles
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- On either exact circle cell, the good set for jump measurability is
the native sphere minus the original source, the actual two internal
sector families and the real axis. No a.e. avoidance is assumed. -/
theorem firstMode_physical_native_circle_jump_measurable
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
    (circle : Bool → ℝ) (tip : Bool) (cell : Fin 24)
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
      (firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle i)
      (volume.restrict A.support) := by
  intro i A φ PU P hP
  have heq : firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle i =
      fun s => firstModeStoppedCircleJump G q a b u h R lam d ε χ tip
        (decide (circle tip=1)) (A.point s) - 1 := by
    funext s
    rfl
  rw [heq]
  exact firstMode_native_circle_jump_aestronglyMeasurable_of_physical_germs
    G HS D hFrames hd hC hClip hEnds hχ tip (decide (circle tip=1)) cell child hTip hρb hCut hP

end
end Nuttall.DeficitII
