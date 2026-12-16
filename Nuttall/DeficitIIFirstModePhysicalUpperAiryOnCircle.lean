import Nuttall.DeficitIIFirstModeUpperAiryOnCircleAnalytic
import Mathlib.Topology.Instances.Matrix
import Nuttall.DeficitIActualUpperPAnalyticOffInternal

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Ordinary continuity of the actual first-mode upper parametrix
on its boundary sphere, using the physical exceptions on that sphere.
The analytic interior theorem, which assumed a strict smaller radius,
does not provide this boundary germ. -/
theorem firstMode_upper_P_continuous_and_unit_at_regular_physical_circle
    {q ρ a b u h R lam d ε Xr L η B G dlo dhi : ℝ}
    {χ : ℝ→ℝ} {Lc chart F₁ F₂ : ℂ→ℂ} {w : ℂ}
    {U V W : Set ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) chart F₁ F₂ D.Z D.Z₁ 1)
    (hChart : chart = fun z => Lc (z-cartPoint a b))
    (hq : 0 < q) (hd : 0 < d) (hρ : 0 < ρ) (hdhi : 0 < dhi) (hC : 2*dhi≤Q.C₁)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hw : ‖w-cartPoint a b‖=ρ)
    (hBad : w∉d8InternalAirySectorInterfaces D Q.C₁ ρ)
    (hb : 0 < b) (hu : 0 < u) (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hSrc : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0) (hDom : w ∈ firstModeLogDomain d)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S) (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hAxis : ∀ t∈Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ) :
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let P := firstModeUpperCircleValue q ρ a b d χ chart φ
    ContinuousAt P w ∧ IsUnit (P w) := by
  intro φ P
  have hR₀ : ρ≤Q.R := by linarith only [hρ,hρR]
  have hS : 0≤Q.S := (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le
  have hwClosed : w∈closedBall (cartPoint a b) ρ := by
    rw [mem_closedBall,dist_eq_norm,hw] <;> exact le_rfl
  have hwR : w∈closedBall (cartPoint a b) Q.R :=
    Metric.closedBall_subset_closedBall hR₀ hwClosed
  have hwM : Lc (w-cartPoint a b)∈closedBall (0:ℂ) Q.S := by
    rw [← show chart w = Lc (w-cartPoint a b) by rw [hChart],
      mem_closedBall,dist_zero_right]
    calc
      _ ≤ Q.U*‖w-cartPoint a b‖ := C.forward_norm_le_dist_tip hwR
      _ ≤ Q.U*(2*ρ) := by
        rw [hw]
        exact mul_le_mul_of_nonneg_left (by linarith only [hρ]) Q.U_pos.le
      _ ≤ Q.S := hρS
  have hG := d8ActualModel_sector_guards_of_offInternalInterfaces D hρ hdhi hC hR₀ hS
    hwClosed hwM hBad
  change Lc (w-cartPoint a b)∈slitPlane ∧ (Lc (w-cartPoint a b)).arg≠0 ∧
    (Lc (w-cartPoint a b)).arg≠2*Real.pi/3 ∧ (Lc (w-cartPoint a b)).arg≠ -(2*Real.pi/3) at hG
  have hGuard : chart w∈slitPlane ∧ (chart w).arg≠0 ∧
    (chart w).arg≠2*Real.pi/3 ∧ (chart w).arg≠ -(2*Real.pi/3) := by
    simpa only [hChart] using hG
  have hNoReal : (chart w).im≠0 := by
    intro hi
    have hL : (Lc (w-cartPoint a b)).im=0 := by simpa only [hChart] using hi
    exact hBad (Or.inl (d8ActualRealModelAxes_admission D hρ hdhi hC hR₀ hS
      hwClosed hwM hL))
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  have hOff : w∉curvedCut b χ := by
    intro hz
    apply hSrc
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hz
  have hNew : w≠cartPoint a b+ρ•I := by
    intro he
    apply hSrc
    rw [physicalMomentPoint_range_eq hEnds,he]
    right
    refine ⟨?_,Or.inr ?_⟩
    · simp [Complex.real_smul,Complex.mul_re,cartPoint_re]
    · simpa [Complex.real_smul,Complex.mul_im,cartPoint_im] using
        (show b≤b+ρ by linarith only [hρ])
  have hRayOff (t : ℝ) (ht : t∈Ioo 0 (2*ρ)) :
      cartPoint a b+t•I ∉ curvedCut b χ := by
    intro hz
    have H := hz.1.2
    have he : (cartPoint a b+t•I).im = b+t := by
      simp [Complex.real_smul,Complex.mul_im,cartPoint_im]
    rw [he] at H
    linarith only [H,ht.1]
  have hPhase : AnalyticAt ℂ φ w :=
    (actual_curvedG_and_phase_analytic_nonreal_off_cut
      (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      hb hu HS.graph.graph_cont hEnds.1 hEnds.2 hRight hOff hIm).2
  obtain ⟨hrat,hgam⟩ := firstMode_factors_analyticAt hd hDom.1
  have hDomN : ∀ᶠ z : ℂ in 𝓝 w, z ∈ firstModeLogDomain d := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hDom.1,
      hrat.continuousAt.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hDom.2.1),
      hgam.continuousAt.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds hDom.2.2)]
      with z h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨hEntries,hUnit⟩ :=
    firstMode_upperCircleValue_analyticAt_regular_circle Q D C hq hd hdhi HS hNoReal
      hGuard.2.2.1 hGuard.2.2.2 hOff hDom hρ hw hρR hρS hSmall hAxis hRayOff
      hNew hDomN hPhase
  refine ⟨continuousAt_pi.2 (fun i => continuousAt_pi.2 (fun j => ?_)), hUnit⟩
  exact (hEntries i j).continuousAt

end
end Nuttall.DeficitII
