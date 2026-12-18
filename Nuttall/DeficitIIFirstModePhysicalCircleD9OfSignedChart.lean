import Nuttall.DeficitIIFirstModePhysicalNativeCircleD9Bound
import Nuttall.DeficitIIFirstModeAiryCircleGeometry
import Nuttall.DeficitIIFirstModeAiryCircleTrace

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LowerEndpointGraph OuterReflection SzegoLocalTubeBound PhysicalCutClearance Airy Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 6200000 in
/-- Derive the paired Airy trace on an arbitrary physical circle
child from the upper inverse chart. For a lower child both the
sphere and the cut are reflected before invoking the same trace. -/
theorem firstMode_physical_native_circle_d9_of_signed_chart
    (G : D10ActualStoppedContour)
    {q : ℕ} (hq : 0 < q)
    {a b u h R lam d ε Xr L η B K r : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r) (firstModeLogDomain d) W)
    (hd : 0 < d) (he : 0 < ε) (hL : 0 ≤ L)
    (hρb : ε^8 ≤ b) (hρr : ε^8 < r) (hEven : ∀ y ∈ Icc (-b) b, χ (-y)=χ y)
    (hRadius : ∀ tip : Bool, (G.E tip).ρ=ε^8)
    (hTip : ∀ tip : Bool, (G.E tip).chart.tip=cartPoint a (if tip then b else -b))
    {Lc F₁ F₂ : ℂ → ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (exteriorPhaseRayPoint a b 1 0)
      Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (exteriorPhaseRayPoint a b 1 0) (G.F true) F₁ F₂ D.Z D.Z₁ 1)
    (hU : G.Q.U=(10/9:ℝ)*dhi)
    (hρR : 2*ε^8≤G.Q.R) (hρS : G.Q.U*(2*ε^8)≤G.Q.S) (hρ₁ : 2*ε^8≤1)
    (hu : 1/2 ≤ u) (hu' : u ≤ 2) (hh : 0 ≤ h) (hh' : h ≤ 2) (hR : 1 ≤ R)
    (hb : 1 ≤ b) (hb3 : b ≤ 3) (hemax : ε ≤ 1/100)
    (ha : a=u-h) (hab : |a|≤20*ε^3) (hb₂ : b^2=4*u*h) (hs : R=u+h) (hlam : lam=h*(2/R+ε))
    (hBranch : ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ Complex.slitPlane,
      phaseWithRoot a u h R lam ε (D.Z l) (curvedRoot a b χ (D.Z l)) = -(4/3:ℂ)*l^(3/2:ℂ))
    (hAxis : ∀ s ∈ Icc 0 G.Q.S, D.Z (-(s:ℂ)) ∈ curvedCut b χ)
    (budget : D7CircleBudget (q:ℝ) (ε^8) (firstModeAiryDecay G.Q) ε
      G.Q.V⁻¹ (firstModeCircleModelCap η B K L) (Real.exp (K/2)) (Real.exp K))
    (circle : Bool → ℝ) (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,.inl cell))).count)
    (aL aV BL BV : ℝ) :
    let i : FirstModeArc G := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource G i
    let Δ := firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle
    let C₀ := firstModeCircleJumpConstant G.Q η B K L
    (∀ᵐ s ∂(volume : Measure ℝ).restrict A.support, A.point s ∉ curvedCut b χ) →
    ∀ᵐ s ∂(volume : Measure ℝ).restrict A.support,
      d9FourJumpBounds (q:ℝ) (ε^8) aL aV C₀ C₀ BL BV ‖Δ i s‖ := by
  intro i A Δ C₀ hOff
  have hOrigin : exteriorPhaseRayPoint a b 1 0 = cartPoint a b := by
    apply Complex.ext <;> simp [exteriorPhaseRayPoint,cartPoint,Complex.mul_re,Complex.mul_im]
  have hOffConj {z : ℂ} (hz : z ∉ curvedCut b χ) : conj z ∉ curvedCut b χ := by
    intro hc
    change (conj z).im ∈ Icc (-b) b ∧ (conj z).re = χ (conj z).im at hc
    have hym : z.im ∈ Icc (-b) b := by
      rw [Complex.conj_im] at hc
      exact ⟨by linarith [hc.1.2],by linarith [hc.1.1]⟩
    exact hz ⟨hym,by simpa only [Complex.conj_re,Complex.conj_im,hEven z.im hym] using hc.2⟩
  apply firstMode_physical_native_circle_d9_bound G q a b u h R lam d ε η B K L
    χ circle i tip cell rfl budget aL aV BL BV
  filter_upwards [hOff,ae_restrict_mem A.support_measurable] with s hMiss hs₀
  let w := if tip then A.point s else conj (A.point s)
  have hPar : A.point s ∈ ((G.E tip).analyticSource (.inl cell)).closedSource :=
    (d8StoppedArcParents G.E G.N G.R i.1).source_subset_parent i.2
      (subset_closure ⟨s,hs₀,rfl⟩)
  have hSphere := (G.E tip).nativeCircle_closedSource_subset_sphere cell hPar
  have hNative : ‖A.point s-(G.E tip).chart.tip‖ = (G.E tip).ρ := hSphere
  have hUpper : ‖w-(G.E true).chart.tip‖=(G.E true).ρ := by
    cases tip
    · have hCt : conj (cartPoint a (-b)) = cartPoint a b := by
        apply Complex.ext <;> simp [cartPoint]
      rw [hTip false,hRadius false] at hNative
      rw [hTip true,hRadius true]
      change ‖conj (A.point s)-cartPoint a b‖=ε^8
      rw [←hCt,←map_sub,Complex.norm_conj]
      exact hNative
    · exact hNative
  have hwCut : w ∉ curvedCut b χ := by
    cases tip
    · exact hOffConj hMiss
    · exact hMiss
  have hSphere₀ : ‖w-exteriorPhaseRayPoint a b 1 0‖=ε^8 := by
    rw [hTip true,hRadius true] at hUpper
    simpa only [hOrigin,if_true] using hUpper
  have hGeom := firstMode_circle_geometry_signed (w:=w) (σ:=1) (Or.inl rfl) D C hU
    (pow_pos he 8) hρR hρS hρ₁ hu hu' hh hh' hR hb hb3 he hemax ha hab hb₂ hs hlam
    hBranch hAxis hSphere₀ hwCut
  obtain ⟨T,_,hA,hB⟩ := firstMode_paired_circle_trace_stopped (h:=h) (R:=R) (lam:=lam)
    G hq HS hd he hL hb3 hρb hρr hEven hRadius hTip hUpper hwCut
    (by simpa [hOrigin] using hGeom)
  exact ⟨T,hA,hB⟩

end
end Nuttall.DeficitII
